import RangeLIS.Machine.Switch

/-!
# The command `encode`: how an inductive type is stored

`encode T` defines `C.T.ty` and proves the rules for the constructors, the case distinction and, for structures, the fields. A value is the number
of its constructor with the fields in nested pairs; for a structure only the fields. Fields may be functions (records of operations): then the
type has the parameters `fk fK`, the constants of all its functions, and, if a function takes functions, `gk gK` for those and `jk` as in `TacBase.lean`.
The command writes Lean text and hands it to Lean.
-/

set_option autoImplicit false

open Lean Meta Elab Command

namespace RangeLIS.Machine.Tr

def runText (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s with
  | .ok stx => do
    let quiet (o : Options) : Options := ((o.set `linter.all false).set `linter.unusedVariables false).set `backward.isDefEq.respectTransparency false
    withScope (fun c => { c with opts := quiet c.opts }) (elabCommand stx)
  | .error e => throwError "{e}\n{s}"

def paren (s : String) : String := "(" ++ s ++ ")"

inductive Kind where
  | prop | self | val (ty : String)

structure Field where
  name : String
  type : String
  kind : Kind

def ppStr (e : Expr) : MetaM String := do
  let f ← withOptions (fun o => (((o.set `pp.fullNames true).set `pp.fieldNotation false).set `pp.fieldNotation.generalized false).set
    `pp.funBinderTypes true) (ppExpr (← instantiateMVars e))
  return f.pretty 100000

/-- The fields of a constructor, as text; the parameters are the variables `ps`. `doms`: the domains of the functions, `domᵢ` or `ndomᵢ`, with types. -/
def fieldsOf (T : Name) (ps : Array Expr) (c : Name) (ctx : Ctx) (ks : Array Expr) (doms : IO.Ref (Array (String × String))) : MetaM (Array Field) := do
  let k := mkAppN (mkConst c ((← getConstInfo c).levelParams.map fun _ => levelZero)) ps
  forallTelescope (← inferType k) fun xs _ => do
    let mut r := #[]
    for h : i in [0:xs.size] do
      let t ← inferType xs[i]
      let high := (← highFields.get).contains (T ++ (← xs[i].fvarId!.getUserName).eraseMacroScopes)
      let ctx := if high then { ctx with g := some (ks[4]!, ks[1]!) } else ctx
      let kind ← if ← isProp t then pure .prop
        else if t.getAppFn.isConstOf T then pure .self
        else do
          let (E, st) ← ((mkTy t (some (ks[2]!, ks[3]!))).run ctx).run {}
          let mut E ← instantiateMVars E
          let mut l ← getLCtx
          for (m, neg) in st.doms do
            let name := s!"{if neg then "n" else ""}dom{(← doms.get).size}"
            let τ ← instantiateMVars (← inferType m)
            doms.modify (·.push (name, ← ppStr τ))
            let x ← mkFreshFVarId
            l := l.mkLocalDecl x (Name.mkSimple name) τ
            E := E.replace fun e => if e == m then some (mkFVar x) else none
          pure (.val (paren <| ← withLCtx l (← getLocalInstances) (ppStr E)))
      r := r.push { name := s!"x{i}", type := ← ppStr t, kind }
    return r

def Kind.isProp : Kind → Bool | .prop => true | _ => false

/-- `V.pair a (V.pair b c)`. -/
def nest (op : String) (unit : String) : List String → String
  | [] => unit
  | [a] => a
  | a :: as => s!"({op} {a} {nest op unit as})"

def encode (T : Name) : CommandElabM Unit := do
  let t0 ← IO.monoMsNow
  let .inductInfo I ← getConstInfo T | throwError "{T} is not an inductive type"
  let single := I.ctors.length == 1 && !I.isRec
  -- parameters: types get a `Ty`, others are kept
  let domsR ← IO.mkRef (#[] : Array (String × String))
  let (ps, ctors) ← liftTermElabM do
    let tys ← readTys
    forallTelescope (← instantiateForall (I.type.instantiateLevelParams I.levelParams (I.levelParams.map fun _ => levelZero)) #[]) fun ps _ => do
    -- the names of the parameters must not be those that are used below
    let mut l ← getLCtx
    for p in ps do l := l.setUserName p.fvarId! (((← p.fvarId!.getUserName).eraseMacroScopes).appendAfter "'")
    withLCtx l (← getLocalInstances) do
    withLocalDeclD `σ (mkConst ``Setting) fun σ => do
    let nat := mkConst ``Nat
    withLocalDeclD `gk nat fun gk => do withLocalDeclD `gK nat fun gK => do withLocalDeclD `jk nat fun jk => do withLocalDeclD `fk nat fun k => do withLocalDeclD `fK nat fun K => do withLocalDeclD `lK nat fun lK => do
      let rec go (i : Nat) (tv : Array (Expr × Expr)) (out : Array (String × String × Bool)) :
          MetaM (Array (String × String × Bool) × List (Name × Array Field)) := do
        if h : i < ps.size then
          let n := toString (← ps[i].fvarId!.getUserName).eraseMacroScopes
          let t ← inferType ps[i]
          if t.isSort then
            withLocalDeclD (Name.mkSimple s!"{n}_ty") (← mkAppM ``Ty #[ps[i]]) fun E => go (i+1) (tv.push (ps[i], E)) (out.push (n, "Type", true))
          else go (i+1) tv (out.push (n, ← ppStr t, false))
        else
          let ctx : Ctx := { rules := {}, tys, σ, lK, g := some (gk, gK), h := some jk, tyVars := tv, demand := fun _ => pure () }
          return (out, ← I.ctors.mapM fun c => do return (c, ← fieldsOf T ps c ctx #[gk, gK, k, K, jk] domsR))
      go 0 #[] #[]
  let doms ← domsR.get
  let da := " " ++ " ".intercalate (doms.toList.map (·.1))
  let db (l r : String) := " " ++ " ".intercalate (doms.toList.map fun d => s!"{l}{d.1} : {d.2}{r}")
  let all := (ctors.flatMap (·.2.toList)).filterMap fun f => match f.kind with | .val s => some s | _ => none
  let hasSub (s t : String) := (s.splitOn t).length > 1
  let fn := all.any fun s => hasSub s "fk"
  let fn₁ := all.any fun s => hasSub s "jk"
  let fn₀ := fn₁ || all.any fun s => hasSub s "gk"
  let later := all.any fun s => hasSub s "lK"
  let types := ps.toList.filter (·.2.2)
  let C := s!"RangeLIS.Machine.C.{T}"
  let bind := " ".intercalate (ps.toList.map fun p => "{" ++ p.1 ++ " : " ++ p.2.1 ++ "}")
  let tyb := " ".intercalate (types.map fun p => s!"({p.1}_ty : Ty {p.1})")
  let kb := (if fn₀ then "(gk gK : ℕ) " else "") ++ (if fn₁ then "(jk : ℕ) " else "") ++ (if fn then "(fk fK : ℕ) " else "") ++ (if later then "(lK : ℕ)" else "") ++ db "(" ")"
  let tya := " ".intercalate (types.map fun p => s!"{p.1}_ty")
  let ka := (if fn₀ then "gk gK " else "") ++ (if fn₁ then "jk " else "") ++ (if fn then "fk fK " else "") ++ (if later then "lK" else "") ++ da
  let Tt := s!"({T} {" ".intercalate (ps.toList.map (·.1))})"
  let named := " ".intercalate ((ps.toList.filter (!·.2.2)).map fun p => s!"({p.1} := {p.1})")
  let args := s!"{named} σ {tya} {ka}"
  let vals (fs : Array Field) := fs.toList.filter fun f => !f.kind.isProp
  let rel (f : Field) (n : String) := match f.kind with
    | .val s => s!"Ty.R {s} {n} {f.name} v{f.name}"
    | _ => s!"{C}.R {args} {n} {f.name} v{f.name}"
  let tyOf (f : Field) := match f.kind with | .val s => s | _ => s!"({C}.ty {args})"
  let code (i : Nat) (fs : Array Field) := let t := nest "V.pair" "(V.int 0)" ((vals fs).map fun f => s!"v{f.name}")
    if single then t else s!"(V.pair (V.int {i}) {t})"
  let xs (fs : Array Field) := " ".intercalate (fs.toList.map (·.name))
  let num := ctors.zipIdx
  -- the relation
  let mut s := s!"def {C}.R {bind} (σ : Setting) {tyb} {kb} (n : ℕ) : {Tt} → V → Prop\n"
  for ((c, fs), i) in num do
    let vs := (vals fs).map fun f => s!"v{f.name}"
    let ex := if vs.isEmpty then "" else s!"∃ {" ".intercalate vs}, "
    let f' := fun f : Field => rel f "n"
    s := s ++ s!"  | @_root_.{c} {" ".intercalate (ps.toList.map fun _ => "_")} {xs fs}, v => {ex}{" ∧ ".intercalate (s!"v = {code i fs}" :: (vals fs).map f')}\n"
  runText s
  let pat (fs : Array Field) := let l := (vals fs).map fun f => s!"v{f.name}"
    if l.isEmpty then "e" else s!"⟨{", ".intercalate (l ++ ["e"] ++ (vals fs).map fun f => s!"h{f.name}")}⟩"
  let out (fs : Array Field) (g : Field → String) := let l := (vals fs).map fun f => s!"v{f.name}"
    if l.isEmpty then "e" else s!"⟨{", ".intercalate (l ++ ["e"] ++ (vals fs).map g)}⟩"
  s := s!"theorem {C}.mono {bind} (σ : Setting) {tyb} {kb} \{m n : ℕ} (h : m ≤ n) : ∀ (x : {Tt}) (v : V), {C}.R {args} n x v → {C}.R {args} m x v\n"
  for ((c, fs), _) in num do
    s := s ++ s!"  | @_root_.{c} {" ".intercalate (ps.toList.map fun _ => "_")} {xs fs}, _, {pat fs} => {out fs fun f => match f.kind with
      | .val t => s!"Ty.mono {t} h h{f.name}" | _ => s!"{C}.mono {args} h _ _ h{f.name}"}\n"
  runText s
  runText s!"@[cert_ty] def {C}.ty {bind} (σ : Setting) {tyb} {kb} : Ty {Tt} := ⟨{C}.R {args}, fun h => {C}.mono {args} h _ _, fun _ => 0⟩"
  let tyi := " ".intercalate (types.map fun p => "{" ++ s!"{p.1}_ty : Ty {p.1}" ++ "}")
  let kbi := (if fn₀ then "{gk gK : ℕ} " else "") ++ (if fn₁ then "{jk : ℕ} " else "") ++ (if fn then "{fk fK : ℕ} " else "") ++ (if later then "{lK : ℕ}" else "") ++ db "{" "}"
  let imp := s!"{bind} \{σ : Setting} {tyi} {kbi}"
  runText s!"instance {C}.free {imp} : Free ({C}.ty {args}) := ⟨fun _ => rfl⟩"
  if !fn then
    let fl := " ".intercalate (types.map fun p => s!"[Flat {p.1}_ty]")
    s := s!"theorem {C}.flat_aux {imp} {fl} \{m n : ℕ} : ∀ (x : {Tt}) (v : V), {C}.R {args} n x v → {C}.R {args} m x v\n"
    for ((c, fs), _) in num do
      s := s ++ s!"  | @_root_.{c} {" ".intercalate (ps.toList.map fun _ => "_")} {xs fs}, _, {pat fs} => {out fs fun f => match f.kind with
        | .val t => s!"Flat.flat (E := {t}) h{f.name}" | _ => s!"{C}.flat_aux (σ := σ) _ _ h{f.name}"}\n"
    runText s
    runText s!"instance {C}.flatI {imp} {fl} : Flat ({C}.ty {args}) := ⟨fun \{m n x v} h => {C}.flat_aux (σ := σ) (n := n) (m := m) x v h⟩"
  -- larger constants
  if single && fn && !fn₀ && !later then
    let args' := s!"{named} σ {tya} fk' fK'{da}"
    let fs := (ctors.head!).2
    let c := (ctors.head!).1
    -- records of functions in the fields
    let subs := all.flatMap fun s => (s.split fun c => c.isWhitespace || c == '(' || c == ')').toList.filter fun t => t.endsWith ".ty" && t.startsWith "RangeLIS.Machine.C."
    let env ← getEnv
    let subs := (subs.map fun t => (t.dropEnd 3).toString ++ ".le").eraseDups.filter fun t => env.contains t.toName
    let step := s!"(by repeat (first | exact Ty.Le.refl _ | {String.join (subs.map fun t => s!"exact {t} hk hK | ")}refine Ty.Le.fn (Ty.Le.refl _) (fun _ h => h) (fun _ => ?_) hk hK))"
    let ps' := fun f : Field => match f.kind with
      | .val t => s!"Ty.Le.R (A := {t}) (B := {(t.replace "fk" "fk'").replace "fK" "fK'"}) {step} h{f.name}" | _ => "trivial"
    s := s!"theorem {C}.le {imp} \{fk' fK' : ℕ} (hk : fk ≤ fk') (hK : fK ≤ fK') : Ty.Le ({C}.ty {args}) ({C}.ty {args'}) := ⟨fun \{n x v} h => match x, v, h with\n"
    s := s ++ s!"  | @_root_.{c} {" ".intercalate (ps.toList.map fun _ => "_")} {xs fs}, _, {pat fs} => {out fs ps'}, fun _ => rfl⟩"
    runText s
  -- the constructors
  let frees := " ".intercalate (types.map fun p => s!"[Free {p.1}_ty]")
  let base := s!"{imp} {frees} \{N K' : ℕ} \{ρ : V}"
  for ((c, fs), i) in num do
    let vs := vals fs
    let hyps := " ".intercalate (fs.toList.map fun f => if f.kind.isProp then s!"\{{f.name} : {f.type}}" else
      s!"\{{f.name} : {f.type}} \{c{f.name} : V} \{k{f.name} : ℕ} (h{f.name} : Cert σ N K' ρ {f.name} c{f.name} {tyOf f} k{f.name})")
    let tag := if single then "" else s!"(both (quote (V.int {i})) "
    let cd := s!"{tag}{nest "both" "(quote (V.int 0))" (vs.map fun f => s!"c{f.name}")}{if single then "" else ")"}"
    let k := " + ".intercalate (vs.map (fun f => s!"k{f.name}") ++ [toString (4 * vs.length + 5)])
    let mut p := "Cert.of_free fun hn => by\n"
    for f in vs do p := p ++ s!"  obtain ⟨v{f.name}, r{f.name}, e{f.name}⟩ := Cert.free h{f.name} hn\n"
    let rec evs : List Field → String
      | [] => "(Ev.quote (V.int 0) ρ)"
      | [f] => s!"e{f.name}"
      | f :: l => s!"(e{f.name}.both {evs l})"
    let ev := if single then evs vs else s!"((Ev.quote (V.int {i}) ρ).both {evs vs})"
    let r := if vs.isEmpty then "rfl" else s!"⟨{", ".intercalate ((vs.map fun f => s!"v{f.name}") ++ ["rfl"] ++ vs.map fun f => s!"r{f.name}")}⟩"
    p := p ++ s!"  exact ⟨_, {r}, {ev}.mono (by tb σ)⟩"
    runText s!"@[cert] theorem {C}.{c.getString!}_rule {base} {hyps} : Cert σ N K' ρ (@_root_.{c} {" ".intercalate (ps.toList.map (·.1))} {xs fs}) {cd} ({C}.ty {args}) ({k}) := {p}"
  -- the case distinction
  let mut hy := ""; let mut p := "fun hn hc => by\n  obtain ⟨v, h1, h2⟩ := Cert.free hl hn\n  cases l with\n"
  for ((c, fs), i) in num do
    let vs := vals fs
    let binders := " ".intercalate (fs.toList.map fun f => s!"({f.name} : {f.type})")
    let all := if fs.isEmpty then "" else s!"∀ {binders} {if vs.isEmpty then "" else "(" ++ " ".intercalate (vs.map fun f => s!"v{f.name}") ++ " : V)"}, "
    let hs := String.join (vs.map fun f => (match f.kind with | .val s => s!"Ty.R {s} N {f.name} v{f.name}" | _ => s!"Ty.R ({C}.ty {args}) N {f.name} v{f.name}") ++ " → ")
    let D := if fs.isEmpty then s!"\{D{i} : γ}" else s!"\{D{i} : ∀ {binders}, γ}"
    let ctor := s!"@_root_.{c} {" ".intercalate (ps.toList.map (·.1))} {xs fs}"
    hy := hy ++ s!" {D} \{d{i} : V} \{q{i} : ℕ} (g{i} : {all}l = {ctor} → {hs}Cert σ N K' (V.pair {code i fs} ρ) (D{i} {xs fs}) d{i} E q{i})"
    let ob := if vs.isEmpty then "obtain rfl := h1" else s!"obtain ⟨{", ".intercalate ((vs.map fun f => s!"v{f.name}") ++ ["rfl"] ++ vs.map fun f => s!"h{f.name}")}⟩ := h1"
    let us := " ".intercalate (fs.toList.map (fun _ => "_") ++ vs.map (fun _ => "_") ++ ["rfl"] ++ vs.map fun f => s!"h{f.name}")
    p := p ++ s!"  | {c.getString!} {xs fs} =>\n    {ob}\n    obtain ⟨w, h3, h4⟩ := g{i} {us} hn hc\n" ++
      (if single then "    exact ⟨w, h3, ((h2.both Ev.ident).seq h4).mono (by tb σ)⟩\n"
       else s!"    exact ⟨w, h3, ((h2.both Ev.ident).seq (sw_ev _ 0 {i} rfl h4)).mono (by tb σ)⟩\n")
  let list := "[" ++ ", ".intercalate (num.map fun (_, i) => s!"d{i}") ++ "]"
  let cd := if single then "(seq (both cl ident) d0)" else s!"(seq (both cl ident) (sw 0 {list}))"
  let k := " + ".intercalate (["kl"] ++ num.map (fun (_, i) => s!"q{i}") ++ [toString (if single then 6 else 24 * ctors.length + 30)])
  runText s!"@[cert] theorem {C}.cases_rule {base} \{γ : Type} \{E : Ty γ} \{l : {Tt}} \{cl : V} \{kl : ℕ} (hl : Cert σ N K' ρ l cl ({C}.ty {args}) kl){hy} : Cert σ N K' ρ (@{T}.casesOn {" ".intercalate (ps.toList.map (·.1))} (fun _ => γ) l {" ".intercalate (num.map fun ((_, _), i) => s!"D{i}")}) {cd} E ({k}) := {p}"
  -- the fields
  if single && isStructure (← getEnv) T then
    let (_, fs) := ctors.head!
    let vs := vals fs
    let names := getStructureFields (← getEnv) T
    for f in vs, j in [0:vs.length] do
      let fi := (f.name.drop 1).toNat!
      let path := "[" ++ ", ".intercalate (List.replicate j "true" ++ (if j + 1 == vs.length then [] else ["false"])) ++ "]"
      let hd := (vs.map fun g => s!"v{g.name}") ++ ["e"] ++ vs.map fun g => s!"h{g.name}"
      runText s!"@[cert] theorem {C}.{names[fi]!}_rule {base} \{x : {Tt}} \{c : V} \{q : ℕ} (h : Cert σ N K' ρ x c ({C}.ty {args}) q) : Cert σ N K' ρ (x.{names[fi]!}) (seq c (path {path})) {tyOf f} (q + {3 * j + 6}) := Cert.of_free fun hn => by\n  obtain ⟨v, ⟨{", ".intercalate hd}⟩, h2⟩ := Cert.free h hn\n  subst e\n  exact ⟨_, h{f.name}, (h2.seq (Ev.path {path} _ rfl)).mono (by simp only [List.length_cons, List.length_nil]; tb σ)⟩"
  -- two types that differ in one constant are then not unfolded to see that they differ (without this: exponential time for nested states)
  liftTermElabM do for x in [`ty, `R] do discard <| getEqnsFor? (C.toName ++ x)
  runText s!"attribute [irreducible] {C}.ty {C}.R"
  logInfo m!"{T}: {(← IO.monoMsNow) - t0} ms"

/-- `encode`, after the types that `T` needs. -/
partial def encodeAll (T : Name) (fuel : Nat := 20) : CommandElabM Unit := do
  if [``Nat, ``Int, ``Bool, ``List, ``Option, ``Prod, ``Array, ``Decidable, ``Steps].contains T then throwError "a construct of {T} has no rule"
  let s ← MonadState.get
  missing.set none
  try encode T catch ex =>
    MonadStateOf.set s
    match ← missing.get with
    | some U => if fuel == 0 || U == T then throw ex else encodeAll U (fuel - 1); encodeAll T (fuel - 1)
    | none => throw ex

elab "encode " ts:ident+ : command => do
  for t in ts do encodeAll (← liftCoreM (realizeGlobalConstNoOverloadWithInfo t))

end RangeLIS.Machine.Tr
