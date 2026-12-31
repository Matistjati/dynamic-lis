/-! **Is an array read after it was written?**  (COST_MODEL.md: "an array that was written to must not be used again in its old state".)
For every program that is reachable from the roots: which arguments it writes in place (`consumes`: argument, fields), a fixed point over the calls; then, in the order of the steps:
* `AFTER`: the old value is named after the write;
* `SHARED`: a call that writes the argument gets the old value a second time (mostly inside of a function);
* `ALIAS`: a value made from the old one, whose type can hold an array or a function, is used after the write.
* `PART`: a cell of a container is written, and the container is named after it.
* `BESIDE`: the old and the new state stand in one value.
* `LOOP`: the write is inside of a function that is given to a program, which may call it often, each time with the same old state.
A function that writes its own argument, given to a program together with a list or an array of such things (`traverseL (extRow …) G`) or with a first value, writes this list.
The same rules for three checks: check_curve_old.sh, check_short_old.sh (other roots) and check_paper_old.sh (the roots from the statements).
**What it cannot show.**
* A variable that a pattern gives (`some x` from `s.cells[i]?`) is not followed: the cell is a value of trees with path copying, of numbers, and of arrays that nobody writes after they are made.
* A kept function holds one cell and not the array of the cells; the theorems in CCaptures.lean say that it does not read the groups in a large cell.
* What a program in a field of a record does with a state if its result has another type; and array functions of Lean that are not in `prims` (`map`, `mapIdx`, `insertionSort`, …: they work on each cell, so the check for uncounted work sees them).
* A second error of the same kind in a program that already has a line in a list of reasons.
* `Steps` has no notion of an old array: the bounds of the final theorems do not exclude a program that keeps one for free. The rule of COST_MODEL.md does, and this check is for the programs named in curve_filled.lean only.
* The reasons in curve_old_known.txt are by reading. -/
namespace OldState
open Lean Meta Elab Command

abbrev Path := List Name
/-- a variable with fields -/
structure Pl where
  x : FVarId
  p : Path
  deriving BEq, Inhabited
def Path.meets (p q : Path) : Bool := p.isPrefixOf q || q.isPrefixOf p
def Pl.meets (a b : Pl) : Bool := a.x == b.x && Path.meets a.p b.p

/-- programs that write an argument, by definition: name, argument, number of arguments -/
def prims : List (Name × Nat) := [(`RangeLIS.Steps.writeA, 1), (`Array.push, 1), (`Array.set, 1), (`Array.set!, 1), (`Array.setIfInBounds, 1), (`Array.modify, 1), (`Array.swap, 1), (`Array.pop, 1), (`Array.insertIdx, 1), (`Array.insertIdx!, 1), (`Array.insertIdxIfInBounds, 1), (`Array.eraseIdx, 1), (`Array.eraseIdx!, 1), (`Array.eraseIdxIfInBounds, 1), (`Array.fill, 1), (`Array.swapIfInBounds, 1), (`Array.reverse, 1), (`Array.qsort, 1), (`Function.update, 3)]

structure St where
  eats : NameMap (Array (Nat × Path)) := {}
  msgs : Array String := #[]
  now : Name := .anonymous
  loud : Bool := false
  /-- only the true writes in place (`prims`), without the rule "a state that goes in and comes out of an unknown program is written": it sees places that the other mode takes for new states -/
  real : Bool := false
  taint : Std.HashMap FVarId (Array Pl) := {}
  /-- the container from which a variable was read -/
  part : Std.HashMap FVarId (Array Pl) := {}
  /-- what a program names of its arguments -/
  reads : NameMap (Array (Nat × Path)) := {}
  open_ : NameSet := {}
abbrev M := StateRefT St MetaM

def fieldOf (n : Name) : MetaM (Option (Nat × Name)) := do
  match (← getEnv).getProjectionFnInfo? n with
  | some i => return if i.fromClass then none else some (i.numParams, n.componentsRev.head!)
  | none => return none

/-- `x.f.g` as a place; a field of a constructor is looked up -/
partial def place? (e : Expr) : MetaM (Option (Pl ⊕ Expr)) := do
  let e := e.consumeMData.headBeta
  match e with
  | .fvar x => return some (.inl ⟨x, []⟩)
  | .proj S i b => do
    let f := ((getStructureInfo? (← getEnv) S).bind fun s => s.fieldNames[i]?).getD (.num .anonymous i)
    field b f i
  | _ => do
    let .const c _ := e.getAppFn | return none
    let some (k, f) ← fieldOf c | return none
    let a := e.getAppArgs
    if a.size != k + 1 then return none
    let some i := (← getEnv).getProjectionFnInfo? c | return none
    field a[k]! f i.i
where
  field (b : Expr) (f : Name) (i : Nat) : MetaM (Option (Pl ⊕ Expr)) := do
    let b := b.consumeMData.headBeta
    if let .const c _ := b.getAppFn then
      if let some (.ctorInfo v) := (← getEnv).find? c then
        return (b.getAppArgs[v.numParams + i]?).map .inr
    match ← place? b with
    | some (.inl q) => return some (.inl ⟨q.x, q.p ++ [f]⟩)
    | some (.inr e) => field e f i
    | none => return none

def explicitArgs (f : Expr) (a : Array Expr) : MetaM (Array Bool) := do
  let i ← try (do let i ← getFunInfoNArgs f a.size; pure (some i)) catch _ => pure none
  return (Array.range a.size).map fun k => match i with
    | some i => ((i.paramInfo[k]?).map fun p => p.isExplicit && !p.isProp).getD true
    | none => true

def bodyOf (n : Name) : MetaM (Option Expr) := do
  let some (.defnInfo v) := (← getEnv).find? n | return none
  let used := v.value.getUsedConstants
  if used.any fun c => c == n || c.getString! == "brecOn" || c == ``WellFounded.fix || c == ``WellFounded.Nat.fix then
    if let some q ← try getUnfoldEqnFor? n (nonRec := true) catch _ => pure none then
      let t ← inferType (← mkConstWithLevelParams q)
      return ← forallTelescope t fun xs b => do
        let some (_, l, r) := b.eq? | return none
        if l.getAppArgs == xs then return some (← mkLambdaFVars xs r) else return none
  return some v.value

/-- A `match`: what is matched, and the branches; a pattern that is only a variable is replaced by what is matched. -/
def branches (e : Expr) : MetaM (Option (Array Expr × Array Expr)) := do
  let some m ← matchMatcherApp? e | return none
  withLocalDeclD `m (← inferType m.motive) fun mo => do
    let t ← inferType (mkAppN (.const m.matcherName m.matcherLevels.toList) (m.params ++ #[mo] ++ m.discrs))
    forallBoundedTelescope t m.alts.size fun ms _ => do
      let mut out := #[]; let mut plain := m.discrs.map fun _ => true
      for h : j in [0:m.alts.size] do
        let some x := ms[j]? | return none
        let (b, pl) ← forallTelescope (← inferType x) fun ys c => do
          let ps := c.getAppArgs
          let mut b := (mkAppN m.alts[j] ys).headBeta; let mut rest := ys; let mut pl := #[]
          for h : k in [0:m.discrs.size] do
            let q := (ps[k]?).getD x
            if q.isFVar && rest.contains q then b := b.replaceFVar q m.discrs[k]; rest := rest.erase q; pl := pl.push true else pl := pl.push false
          -- a proof that depends on a replaced variable cannot be bound again; it is no value
          return ((← try mkLambdaFVars rest b catch _ => mkLambdaFVars ys (mkAppN m.alts[j] ys)), pl)
        out := out.push b; plain := (plain.zip pl).map fun (a, b) => a && b
      let ds := (m.discrs.zip plain).filterMap fun (d, p) => if p then none else some d
      return some (ds, out ++ m.remaining)

def arityOf (c : Name) : MetaM Nat := do
  let some b ← bodyOf c | return 0
  lambdaTelescope b fun xs _ => return xs.size

mutual
/-- all places that an expression names; a program that gets a whole record names the fields that it reads -/
partial def uses (e : Expr) : M (Array Pl) := do
  let e := e.consumeMData.headBeta
  match ← place? e with
  | some (.inl p) => return #[p]
  | some (.inr e) => uses e
  | none =>
    match e with
    | .lam n t b i => withLocalDecl n i t fun x => do return (← uses (b.instantiate1 x)).filter (·.x != x.fvarId!)
    | .letE _ _ v b _ => uses (b.instantiate1 v)
    | .proj _ _ b => uses b
    | .app .. => do
      if let some (ds, bs) ← branches e then return ← (ds ++ bs).foldlM (fun r x => do return r ++ (← uses x)) #[]
      let f := e.getAppFn; let a := e.getAppArgs
      let ex ← explicitArgs f a
      let mut r ← if f.isConst then pure #[] else uses f
      for h : k in [0:a.size] do
        if ex[k]! then
          let u ← uses a[k]
          match f, ← place? a[k] with
          | .const c _, some (.inl q) => match ← readsOf c with
            | some R => if k ≥ (← arityOf c) then r := r ++ u else for (i, p) in R do if i == k then r := r.push ⟨q.x, q.p ++ p⟩
            | none => r := r ++ u
          | _, _ => r := r ++ u
      return r
    | _ => return #[]
/-- the arguments of a program with the fields that it names; nothing for a constructor, an unknown program, a recursion -/
partial def readsOf (c : Name) : M (Option (Array (Nat × Path))) := do
  if let some r := (← get).reads.find? c then return some r
  if (← get).open_.contains c || (← getEnv).isProjectionFn c then return none
  unless c.getRoot == `RangeLIS || c.getRoot == `DynLIS || c.getRoot == `Old do return none
  modify fun s => { s with open_ := s.open_.insert c }
  let some b ← bodyOf c | return none
  let r ← lambdaTelescope b fun xs b => do
    let u ← uses b
    let mut r := #[]
    for p in u do if let some i := xs.findIdx? (· == .fvar p.x) then unless r.contains (i, p.p) do r := r.push (i, p.p)
    return r
  modify fun s => { s with open_ := s.open_.erase c, reads := s.reads.insert c r }
  return some r
end

/-- can a value of this type hold an array or a function?  Unknown types: yes -/
partial def holds (t : Expr) (d : Nat := 6) (seen : NameSet := {}) : MetaM Bool := do
  if d == 0 then return true
  let t ← whnf t
  if t.isSort || (← isProp t) then return false
  if t.isForall then return true
  let .const c us := t.getAppFn | return true
  if c == ``Array then return true
  if seen.contains c then return ← t.getAppArgs.anyM fun a => do if ← isType a then holds a (d-1) seen else return false
  let some (.inductInfo v) := (← getEnv).find? c | return true
  let a := t.getAppArgs
  for k in v.ctors do
    let ty ← instantiateForall (← inferType (.const k us)) (a.extract 0 v.numParams)
    if ← forallTelescope ty fun xs _ => xs.anyM fun x => do holds (← inferType x) (d-1) (seen.insert c) then return true
  return false

def showPl (p : Pl) : MetaM String := do
  let n ← try (do let d ← p.x.getDecl; pure d.userName) catch _ => pure `_
  return ".".intercalate ((n.eraseMacroScopes :: p.p).map toString)
def say (k : String) (p : Pl) (more : String) : M Unit := do
  if (← get).loud then do
    let s := s!"{k} {(← get).now}: {← showPl p} {more}"
    unless (← get).msgs.contains s do modify fun st => { st with msgs := st.msgs.push s }

/-- `x` of `x.f.g`, also if `x` is no variable -/
partial def strip (e : Expr) : MetaM Expr := do
  let e := e.consumeMData.headBeta
  match e with
  | .proj _ _ b => strip b
  | .app .. => match e.getAppFn with
    | .const c _ => match ← fieldOf c with
      | some (k, _) => if e.getAppNumArgs == k + 1 then strip e.appArg! else return e
      | none => return e
    | _ => return e
  | _ => return e

/-- the container of which `e` reads one cell -/
def cellOf (e : Expr) : M (Array Pl) := do
  let e := e.consumeMData.headBeta
  let box (x : Expr) : M (Array Pl) := do match ← place? x with
    | some (.inl q) => return #[q]
    | _ => return #[]
  if e.isAppOf `RangeLIS.BelowHalf.Store.Table.get then return ← box e.getAppArgs[1]!
  if e.isAppOf `RangeLIS.Short.Dic.getT then return ← box e.getAppArgs[3]!
  if e.isAppOf ``getElem? then return ← box e.getAppArgs[5]!
  if e.isAppOf ``getElem! then return ← box (e.getAppArgs.getD 6 e)
  if e.isAppOf ``getElem then return ← box (e.getAppArgs.getD 5 e)
  if e.isAppOf ``Array.getD then return ← box (e.getAppArgs.getD 1 e)
  match ← place? e with
  | some (.inl q) => return (← get).part.getD q.x #[]
  | _ => return #[]

/-- what is written, seen from outside of the variables `xs`: a part that was taken out of a container counts for the container -/
def outer (xs : Array Expr) (c : Array Pl) : M (Array Pl) := do
  let ts := (← get).part
  let mut r := #[]
  for p in c do
    if xs.contains (.fvar p.x) then for q in ts.getD p.x #[] do unless xs.contains (.fvar q.x) || r.contains q do r := r.push q
    else unless r.contains p do r := r.push p
  return r

/-- the places that are written, in the order of the steps -/
partial def go (e : Expr) : M (Array Pl) := do
  let e := e.consumeMData.headBeta
  match e with
  | .lam n t b i => withLocalDecl n i t fun x => do return (← go (b.instantiate1 x)).filter (·.x != x.fvarId!)
  | .letE _ _ v b _ => go (b.instantiate1 v)
  | .mdata _ b => go b
  | .proj _ _ b => go b
  | .app .. => do
    let f := e.getAppFn; let a := e.getAppArgs
    if f.isConstOf ``Bind.bind && a.size == 6 then
      let m := a[4]!; let c ← go m
      let k := a[5]!.consumeMData
      return ← match k with
      | .lam n t b i => withLocalDecl n i t fun x => do
          let us ← uses m
          let ts := (← get).taint
          let us := us.foldl (fun r p => r ++ #[p] ++ (ts.getD p.x #[])) #[]
          let ce ← cellOf m
          modify fun s => { s with part := s.part.insert x.fvarId! ce }
          if ← holds t then modify fun s => { s with taint := s.taint.insert x.fvarId! (us.filter fun p => !c.any (Pl.meets p)) }
          let b := b.instantiate1 x
          later c b
          -- the result of a program that writes is the new state; what is done with it is not done to the old one
          return c ++ (← outer #[x] (← go b))
      | _ => do later c k; return c ++ (← go k)
    if let some (ds, bs) ← branches e then
      let mut r ← ds.foldlM (fun r x => do return r ++ (← go x)) #[]
      let us ← ds.foldlM (fun r x => do return r ++ (← uses x)) #[]
      let ts := (← get).taint
      let us := us.foldl (fun r p => r ++ #[p] ++ (ts.getD p.x #[])) #[]
      let ce ← ds.foldlM (fun r x => do return r ++ (← cellOf x)) #[]
      for b in bs do r := r ++ (← lambdaTelescope b fun xs b => do
        for x in xs do modify fun s => { s with part := s.part.insert x.fvarId! ce }
        for x in xs do if ← (try holds (← inferType x) catch _ => pure true) then modify fun s => { s with taint := s.taint.insert x.fvarId! us }
        outer xs (← go b))
      return r
    let ex ← explicitArgs f a
    let mut r : Array Pl := #[]
    -- which arguments does the call write?
    let mut w : Array (Nat × Path) := #[]
    match f with
    | .const c _ =>
      if let some i := (prims.find? (·.1 == c)) then w := #[(i.2, [])]
      else if c == ``HAppend.hAppend && a.size == 6 && a[0]!.isAppOf ``Array then w := #[(4, [])]
      -- a field of a record of programs (`Maker.act`, `HighTool.event`, `Mem.put`, …): a state that goes in and comes out is written
      else if (← getEnv).isProjectionFn c then w ← stateArgs e a
      else w := ((← get).eats.find? c).getD #[]
    | .fvar _ => w ← stateArgs e a
    | _ => pure ()
    if !f.isConstOf ``dite && !f.isConstOf ``ite then for h : k in [0:a.size] do if ex[k]! then
      if (← try whnfR (← inferType a[k]) catch _ => pure a[k]).isForall then
        let js ← try lambdaTelescope (← etaExpand a[k]) fun xs b => do
            let c ← go b
            let mut js : Array Nat := #[]
            for x in xs do if c.any (.fvar ·.x == x) then
              let ty ← inferType x
              for h : j in [0:a.size] do if j != k && ex[j]! && !js.contains j then
                let tj ← try whnfR (← inferType a[j]) catch _ => continue
                let inside := (tj.isAppOfArity ``List 1 || tj.isAppOfArity ``Array 1 || tj.isAppOfArity ``Option 1)
                if ← withReducible (isDefEq (if inside then tj.appArg! else tj) ty) then js := js.push j
            return js
          catch _ => pure #[]
        for j in js do unless w.contains (j, []) do w := w.push (j, [])
    for (i, p) in w do
      let some x := a[i]? | continue
      for q in ← follow x p do
        for h : k in [0:a.size] do
          if k != i && ex[k]! then
            if (← uses a[k]).any (Pl.meets q) then if ← (try holds (← inferType a[k]) catch _ => pure true) then say "SHARED" q s!"written by {f.constName?.getD `variable} and named in its argument {k}"
        r := r.push q
    let env ← getEnv
    let made := match f with
      | .const c _ => c == ``Pure.pure || (match env.find? c with | some (.ctorInfo _) => true | _ => false)
      | _ => false
    for h : k in [0:a.size] do if ex[k]! then
      let ck ← go a[k]
      if !ck.isEmpty && !f.isConstOf ``dite && !f.isConstOf ``ite then
        if (← try whnfR (← inferType a[k]) catch _ => pure a[k]).isForall then
          for q in ck do say "LOOP" q s!"is written inside of a function that is given to {f.constName?.getD `variable}"
      r := r ++ ck
      if made && !ck.isEmpty then
        for h : j in [0:a.size] do if j != k && ex[j]! then
          for q in ck do if (← uses a[j]).any (Pl.meets q) then if ← (try holds (← inferType a[j]) catch _ => pure true) then say "BESIDE" q s!"is written in one part of a value and named in another"
    if !f.isConst && !f.isFVar then r := r ++ (← go f)
    return r
  | _ => return #[]
where
  later (c : Array Pl) (b : Expr) : M Unit := do
    if c.isEmpty || !(← get).loud then return
    let u ← uses b
    for p in c do
      for w in (← get).part.getD p.x #[] do
        if let some q := u.find? (Pl.meets w) then say "PART" w s!"had the written {← showPl p} as a cell, then {← showPl q} is named"
      if let some q := u.find? (Pl.meets p) then say "AFTER" p s!"is written, then {← showPl q} is named"
      for q in u do
        if ((← get).taint.getD q.x #[]).any (Pl.meets p) then say "ALIAS" p s!"is written, then {← showPl q}, made from it, is used"
  follow (x : Expr) (p : Path) : M (Array Pl) := do
    match ← place? x with
    | some (.inl q) => return #[⟨q.x, q.p ++ p⟩]
    | some (.inr y) => follow y p
    | none =>
      -- `{ s with … }`: the field that is written, or all of them
      if let .const c _ := x.consumeMData.getAppFn then
        if let some (.ctorInfo v) := (← getEnv).find? c then
          if let some s := getStructureInfo? (← getEnv) v.induct then
            let mut r := #[]
            for h : i in [0:s.fieldNames.size] do
              let some y := x.consumeMData.getAppArgs[v.numParams + i]? | continue
              match p with
              | g :: p' => if s.fieldNames[i] == g then r := r ++ (← follow y p')
              | [] => if ← (try holds (← inferType y) catch _ => pure true) then r := r ++ (← follow y [])
            return r
      let b ← strip x
      if (← place? b) matches some (.inl _) then return #[]
      cellOf b
  /-- the arguments of an unknown program that come back in its result -/
  stateArgs (e : Expr) (a : Array Expr) : M (Array (Nat × Path)) := do
    if (← get).real then return #[]
    let t ← try whnfR (← inferType e) catch _ => return #[]
    unless t.isAppOfArity `RangeLIS.Steps 1 do return #[]
    let rec parts (t : Expr) : List Expr := if t.isAppOfArity ``Prod 2 then parts t.appFn!.appArg! ++ parts t.appArg! else [t]
    let ps := parts t.appArg!
    let mut r := #[]
    for h : i in [0:a.size] do
      let ty ← try inferType a[i] catch _ => continue
      if ← ps.anyM (fun p => withReducible (isDefEq p ty)) then if ← holds ty then r := r.push (i, [])
    return r

def look (n : Name) : M (Array (Nat × Path)) := do
  modify fun s => { s with now := n, taint := {}, part := {} }
  let some b ← bodyOf n | return #[]
  lambdaTelescope b fun xs b => do
    let c ← go b
    let mut r := #[]
    for p in c do
      if let some i := xs.findIdx? (· == .fvar p.x) then unless r.contains (i, p.p) do r := r.push (i, p.p)
    return r

/-- the definitions that a root reaches, without proofs and statements -/
partial def reach (n : Name) : StateRefT NameSet MetaM Unit := do
  if (← get).contains n then return
  let r := n.getRoot
  unless r == `RangeLIS || r == `DynLIS || r == `WaveLIS || r == `Old || r == `Filled || r == `Planted do return
  let some (.defnInfo v) := (← getEnv).find? n | return
  if ← isProp v.type then return
  if ← forallTelescope v.type fun _ t => return t.isSort then return
  if (← getEnv).isProjectionFn n || isMatcherCore (← getEnv) n then return
  modify (·.insert n)
  for c in v.value.getUsedConstants do reach c

def run (roots : List Name) (all : Bool) (real : Bool := false) : MetaM (Array Name × St) := do
  let env ← getEnv
  let mut rs := roots
  if all then
    for (n, c) in env.constants.map₁.toList do
      if (`RangeLIS.Curve).isPrefixOf n && !n.isInternal && c matches .defnInfo _ then
        if ← forallTelescope c.type fun _ t => return t.getAppFn.isConstOf `RangeLIS.Steps then rs := n :: rs
  let (_, seen) ← (rs.forM reach).run {}
  let L := seen.toList.toArray.filter fun n => n.componentsRev.head? != some `_f
  let work : M Unit := do
    for _ in [0:12] do
      let mut ch := false
      for n in L do
        let r ← try look n catch _ => pure #[]
        let o := ((← get).eats.find? n).getD #[]
        let r' := r.foldl (fun o x => if o.contains x then o else o.push x) o
        if r'.size != o.size then ch := true; modify fun s => { s with eats := s.eats.insert n r' }
      unless ch do break
    modify fun s => { s with loud := true }
    for n in L do try discard <| look n catch x => do
      let m ← x.toMessageData.toString
      modify fun s => { s with msgs := s.msgs.push s!"FAILED {n}: {m.take 200}" }
  let (_, s) ← work.run { real := real }
  return (L, s)

elab "#old " all:(&"all")? x:ident* : command => liftTermElabM <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) do
  let (L, s) ← run (x.toList.map (·.getId)) all.isSome
  let w := s.eats.toList.map fun (n, a) => s!"WRITES {n}: {", ".intercalate (a.toList.map fun (i, p) => s!"{i}.{".".intercalate (p.map toString)}")}"
  logInfo s!"OLDSTATE {L.size} definitions, {s.eats.size} write an argument, {s.msgs.size} complaints\n{"\n".intercalate w}\n{"\n".intercalate (s.msgs.qsort (· < ·)).toList}"

elab "#old_true " all:(&"all")? x:ident* : command => liftTermElabM <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) do
  let (L, s) ← run (x.toList.map (·.getId)) all.isSome true
  let w := s.eats.toList.map fun (n, a) => s!"WRITES {n}: {", ".intercalate (a.toList.map fun (i, p) => s!"{i}.{".".intercalate (p.map toString)}")}"
  logInfo s!"OLDSTATE {L.size} definitions, {s.eats.size} write an argument, {s.msgs.size} complaints\n{"\n".intercalate w}\n{"\n".intercalate (s.msgs.qsort (· < ·)).toList}"

/-- which fields of its arguments a function names, at any time when it is called -/
elab "#old_reads " xs:ident* : command => liftTermElabM do
  for x in xs do
    let n := x.getId
    let (r, _) ← (readsOf n).run {}
    let some b ← bodyOf n | throwError "{n}"
    let names ← lambdaTelescope b fun ys _ => ys.mapM fun y => do return (← y.fvarId!.getDecl).userName.eraseMacroScopes
    logInfo s!"READS {n}: {", ".intercalate ((r.getD #[]).toList.map fun (i, p) => ".".intercalate ((names[i]! :: p).map toString))}"

elab "#old_refused " x:ident k:str : command => liftTermElabM do
  let (_, s) ← run [x.getId] false
  if s.msgs.any fun m => m.startsWith k.getString then logInfo s!"REFUSED {x.getId}: {s.msgs[0]!}" else throwError "ACCEPTED {x.getId}: {s.msgs}"
elab "#old_fine " x:ident : command => liftTermElabM do
  let (_, s) ← run [x.getId] false
  if s.msgs.isEmpty then logInfo s!"FINE {x.getId}" else throwError "COMPLAINT {x.getId}: {s.msgs}"
end OldState
