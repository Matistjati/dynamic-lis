import RangeLIS.Machine.Tactic

/-! # The translator, 3: the arguments of a definition, and its side conditions -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace RangeLIS.Machine.Tr

/-- What is known about the arguments of a definition. `comp`: those that are computed, with the way they are stored; `fixed`: the types and the
functions; `ks`: the constants of the functions; `groups`: those of functions that are given to functions. -/
structure Args where
  extra : Array Expr := #[]
  tyVars : Array (Expr × Expr) := #[]
  comp : Array (Expr × Expr) := #[]
  fixed : Array Expr := #[]
  ks : Array Expr := #[]
  groups : Array Expr := #[]
  doms : Array Expr := #[]

/-- The domains `ms` in the types `Es` become variables `name_dom…`, except those that are known (`fixes`). -/
def withDoms {α : Type} (σ : Expr) (name : Name) (fixes : Array (Name × Option Name)) (before : Array Expr) (ms : List (Expr × Bool)) (E : Expr) (k : Array Expr → Expr → MetaM α)
    (i : Nat := 0) (vars : Array Expr := #[]) : MetaM α := do
  match ms with
  | [] => k vars (← instantiateMVars E)
  | (m, neg) :: ms =>
    if ← m.mvarId!.isAssigned then return ← withDoms σ name fixes before ms E k i vars
    let τ ← instantiateMVars (← inferType m)
    let me := name.appendAfter s!"_{if neg then "n" else ""}dom{i}"
    let known ← match fixes.find? (·.1 == me) with
      | some (_, none) => some <$> forallTelescope τ fun ys _ => mkLambdaFVars ys (mkConst ``True)
      | some (_, some o) => if o == halfMark then some <$> halfDom σ τ else (before ++ vars).findM? fun v => return (← v.fvarId!.getUserName).eraseMacroScopes == o
      | none => pure none
    if let some D := known then m.mvarId!.assign D; return ← withDoms σ name fixes before ms E k (i + 1) vars
    withLocalDecl me .implicit τ fun D => do
      withDoms σ name fixes before ms ((← instantiateMVars E).replace fun e => if e == m then some D else none) k (i + 1) (vars.push D)

partial def withArgs {α : Type} (c : Ctx) (xs : List Expr) (a : Args) (k : Args → MetaM α) : MetaM α := do
  match xs with
  | [] => k a
  | x :: xs =>
    let t ← inferType x
    let name := (← x.fvarId!.getUserName).eraseMacroScopes
    if ← isProp t then return ← withArgs c xs a k
    if (← whnf t).isSort then
      withLocalDecl (name.appendAfter "_ty") .implicit (← mkAppM ``Ty #[x]) fun E => do
      withLocalDecl (name.appendAfter "_free") .instImplicit (← mkAppM ``Free #[E]) fun i => do
      withLocalDecl (name.appendAfter "_flat") .instImplicit (← mkAppM ``Flat #[E]) fun j => do
        withArgs c xs { a with extra := a.extra ++ #[E, i, j], tyVars := a.tyVars.push (x, E), fixed := a.fixed.push x } k
    else
      let nat := mkConst ``Nat
      withLocalDecl (name.appendAfter "_fk") .implicit nat fun k₁ => do withLocalDecl (name.appendAfter "_fK") .implicit nat fun K₁ => do
        let own := (← ownGroup.get).contains (c.fn ++ name)
        withLocalDecl (name.appendAfter "_gk") .implicit nat fun g₁ => do withLocalDecl (name.appendAfter "_gK") .implicit nat fun G₁ => do
        let (E, st) ← ((mkTy t (some (k₁, K₁)) (state := (← keepers.get).contains c.fn) (direct := true)).run { c with tyVars := a.tyVars, g := if own then some (g₁, G₁) else c.g }).run {}
        withDoms c.σ name c.fixes a.doms st.doms.toList E fun doms E => do
        let group := #[g₁, G₁].filter fun v => E.containsFVar v.fvarId!
        let used := group ++ #[k₁, K₁].filter fun v => E.containsFVar v.fvarId!
        let E ← if c.frozen && (← synthInstance? (← mkAppM ``Flat #[E])).isNone
          then mkAppM ``Ty.at #[E, mkApp (mkConst ``Setting.lim) c.σ] else pure E
        withArgs c xs { a with
          extra := a.extra ++ used ++ doms, doms := a.doms ++ doms, ks := a.ks ++ used,
          groups := a.groups ++ (if (← keepers.get).contains c.fn then used else group), comp := a.comp.push (x, E), fixed := if used.isEmpty then a.fixed else a.fixed.push x } k

/-- Constants `r` that are not known yet, and proofs of `r ≤ X`. -/
def withBounds {α : Type} (small : LocalContext × LocalInstances) (xs : List Expr) (k : List (Expr × MVarId × Expr) → MetaM α) : MetaM α :=
  match xs with
  | [] => k []
  | x :: xs => do
    let r ← withLCtx small.1 small.2 (mkFreshExprSyntheticOpaqueMVar (mkConst ``Nat))
    withLocalDeclD `hK (← mkAppM ``LE.le #[r, x]) fun h => withBounds small xs fun l => k ((x, r.mvarId!, h) :: l)

/-- The arguments as nested pairs, with the way they are stored. -/
def tuple : List (Expr × Expr) → MetaM (Expr × Expr)
  | [] => return (mkConst ``Unit.unit, mkConst ``Ty.unit)
  | [p] => return p
  | p :: ps => do
    let q ← tuple ps
    return (← mkAppM ``Prod.mk #[p.1, q.1], ← mkAppM ``Ty.prod #[p.2, q.2])

/-- The proof for the nested pairs from those for the arguments. -/
def tupleCert (σ n K ρ : Expr) : List (Expr × Expr) → MetaM Expr
  | [] => mkAppOptM ``Rule.unit #[σ, n, K, ρ]
  | [p] => return p.2
  | p :: ps => do mkAppM ``Cert.pair #[p.2, ← tupleCert σ n K ρ ps]

/-- Introduce the `k` arguments. -/
partial def intoArgs (g : MVarId) (k : Nat) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if k > 1 then
    let r ← mkConstWithFreshMVarLevels ``prodE
    let tr ← inferType r
    let (xs, _, b) ← forallMetaBoundedTelescope tr (tr.getNumHeadForalls - 2)
    let .forallE x tx (.forallE _ _ P _) _ := t | throwError "intoArgs"
    let P := Expr.lam x tx (P.lowerLooseBVars 1 1) .default
    let some p ← xs.findM? fun x => do return (← x.mvarId!.getDecl).userName == `P | throwError "P"
    p.mvarId!.assign P
    unless ← isDefEq b t do throwError "intoArgs {b}"
    g.assign (mkAppN r xs)
    let (_, g) ← xs.back!.mvarId!.introN 2
    intoArgs g (k - 1)
  else return (← g.introN 2).2

def addDef (n : Name) (v : Expr) : MetaM Unit := do
  let v ← instantiateMVars v
  let t ← inferType v
  if v.hasFVar || v.hasExprMVar then throwError "{n} := {v} is not closed"
  addDecl (.defnDecl { name := n, levelParams := [], type := t, value := v, hints := .regular 1, safety := .safe })

/-- `n := fun ks => v`, with only those `ks` that occur in `v`; the result is `n ks`. -/
def addConst (n : Name) (ks : Array Expr) (v : Expr) : MetaM Expr := do
  let v ← instantiateMVars v
  let us := ks.filter fun k => v.containsFVar k.fvarId!
  addDef n (← mkLambdaFVars us v)
  return mkAppN (mkConst n) us

def opaque_ (type : Expr) : MetaM Expr := mkFreshExprSyntheticOpaqueMVar type

/-- All arguments are explicit. -/
def explicit : Expr → Expr
  | .lam n t b _ => .lam n t (explicit b) .default
  | e => e

/-- The side conditions that were met become the definition `name` of the arguments; for a recursion: there is a property of the arguments that gives
the conditions and passes to the arguments of the recursive calls. `pfun` is this property, `hs` the assumption that the arguments have it.
Returns `false` if there are no conditions. -/
def settleSafe (name : Name) (all vary : Array Expr) (pfun hs : Expr) (sides : Array MVarId) : MetaM Bool := do
  let pf := pfun.getAppFn
  let types ← sides.mapM fun h => do instantiateMVars (← h.getType)
  let isSelf (S : Expr) := S.getForallBody.getAppFn == pf
  if let some S := types.find? fun S => !isSelf S && S.hasExprMVar then throwError "the side condition {S} is not known at the end"
  if types.all isSelf then
    pfun.mvarId!.assign (← mkLambdaFVars vary (mkConst ``True))
    for h in sides do h.assign (← forallTelescope (← instantiateMVars (← h.getType)) fun ls _ => mkLambdaFVars ls (mkConst ``True.intro))
    return false
  let me := mkAppN (mkConst name) all
  if types.any isSelf then
    let tp ← inferType pfun
    let S (Pre : Expr) : List Expr := (types.map fun S => S.replace fun e => if e == pf then some Pre else none).toList
    let body (Pre : Expr) : MetaM Expr := do
      let Q := mkAppN Pre vary
      mkLambdaFVars #[Pre] (mkApp2 (mkConst ``And) Q (← mkForallFVars vary (← mkArrow Q (part.conj (S Pre)))))
    addDef name (explicit (← mkLambdaFVars all (← withLocalDeclD `Pre tp fun Pre => do mkAppM ``Exists #[← body Pre])))
    pfun.mvarId!.assign (← mkLambdaFVars vary me)
    for h in sides, T in types, i in [0:sides.size] do
      let T' ← instantiateMVars T
      h.assign (← forallTelescope T' fun ls goal => do
        let k ← withLocalDeclD `Pre tp fun Pre => do
          let b := (← body Pre).beta #[Pre]
          withLocalDeclD `hp b fun hp => do
            let .app (.app _ A) B := b | throwError "Safe"
            let l := mkApp3 (mkConst ``And.left) A B hp
            let r := mkApp3 (mkConst ``And.right) A B hp
            let p := mkAppN (part i (mkApp (mkAppN r vary) l) (S Pre)) ls
            let p ← if isSelf T then do
              let vs := (← instantiateForall T ls).getAppArgs
              let q := mkApp2 (mkConst ``And.intro) ((A.replaceFVars vary vs)) B
              let w := mkApp2 q p r
              mkExpectedTypeHint (← mkAppOptM ``Exists.intro #[tp, (← body Pre).replaceFVars vary vs, Pre, w]) goal
            else pure p
            mkLambdaFVars #[Pre, hp] p
        let ex ← whnfD (← instantiateMVars (← inferType hs))
        mkLambdaFVars ls (mkAppN (mkConst ``Exists.elim [1]) #[tp, ex.appArg!, goal, hs, k]))
  else
    addDef name (explicit (← mkLambdaFVars all (part.conj types.toList)))
    pfun.mvarId!.assign (← mkLambdaFVars vary me)
    for h in sides, i in [0:sides.size] do h.assign (part i hs types.toList)
  return true

end RangeLIS.Machine.Tr
