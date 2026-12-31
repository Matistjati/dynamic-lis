module

public import RangeLIS.Corridor.SizeClosed
public import RangeLIS.Corridor.SizeLane
public meta import RangeLIS.Corridor.SizeClosed
public meta import RangeLIS.Corridor.SizeLane

@[expose] public section

set_option autoImplicit false

/-! ### All fields with a number, from the types themselves

The program starts from the type of the state, takes apart every type that occurs (`Body` at the heights 0 and 1), and prints each constructor with the fields whose type is a number or a container of numbers. If a
type gets a new field, this list changes, and `Words` must be looked at again. -/

open Lean Meta Elab Command in
/-- Is `T` a number, or a list, an array, an option or a pair with a number in it? -/
partial def hasNumber (T : Expr) : MetaM Bool := do
  let T ← whnf T
  if T.isConstOf ``Nat || T.isConstOf ``Int then return true
  match T.getAppFnArgs with
  | (``List, #[A]) | (``Array, #[A]) | (``Option, #[A]) => hasNumber A
  | (``Prod, #[A, B]) => return (← hasNumber A) || (← hasNumber B)
  | (``Lex, #[A]) => hasNumber A
  | _ => return false

open Lean Meta Elab Command in
partial def walk (T : Expr) (seen : Array Expr) (out : Array String) : MetaM (Array Expr × Array String) := do
  let T ← whnf T
  if T.isConstOf ``Nat || T.isConstOf ``Int then return (seen, out)
  for s in seen do if ← isDefEq s T then return (seen, out)
  let .const n us := T.getAppFn | return (seen, out.push s!"NOT A TYPE THAT CAN BE TAKEN APART: {← ppExpr T}")
  let some (.inductInfo I) := (← getEnv).find? n | return (seen, out.push s!"NO CONSTRUCTORS: {n}")
  let mut seen := seen.push T
  let mut out := out
  let box := [``List, ``Array, ``Option, ``Prod].contains n
  for c in I.ctors do
    let t ← instantiateForall (← instantiateTypeLevelParams ((← getEnv).find? c |>.get!).toConstantVal us) (T.getAppArgs.extract 0 I.numParams)
    let (fs, ts) ← forallTelescope t fun xs _ => do
      let mut fs := #[]
      let mut ts := #[]
      for x in xs do
        let X ← inferType x
        if ← hasNumber X then fs := fs.push (toString (← x.fvarId!.getUserName))
        -- the root has the height `j + 1`, and `j` is a field: heights 0 and 1 are enough, since `Body (j + 1)` is a list of blocks of height `j`
        for h in [0, 1] do
          ts := ts.push (X.replaceFVars xs (xs.map fun _ => mkNatLit h))
      return (fs, ts)
    let line := s!"{c.componentsRev.tail.head!}.{c.componentsRev.head!}: {", ".intercalate fs.toList}"
    unless box || fs.isEmpty || out.contains line do out := out.push line
    for t in ts do
      let (s, o) ← walk t seen out
      seen := s; out := o
  return (seen, out)

/-- info: State.mk: arr, log, period, budget, age
Snap.mk: n, arr, keys, j
Block.mk: cnt, d
WinNode.mk: keys
WIdx.mk: n
WavTree.leaf: x
WavTree.node: mid, low
Split.mk: cs
SwTree.node: cut
LeafBody.mk: old, new
Lists.mk: old, new, stamp, gen
Later.mk: result, unpaid -/
#guard_msgs in
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let (_, out) ← walk (← mkAppM ``RangeLIS.Corridor.Worst.State #[mkConst ``RangeLIS.Corridor.corridor]) #[] #[]
  logInfo ("\n".intercalate out.toList)

/-! ### A number above the bound is refused

One example for each field of the list. `State.arr` and `Snap.arr` hold values of the array and have no condition; so has the first component of a key of a snapshot. -/

namespace RangeLIS.Corridor.Words

open Alg

variable {B X P G C : ℕ}

theorem above {a b : ℕ} (h : b < a) : ¬ a ≤ b := not_le.2 h

/-! Kernels and selectors. -/

example {x : ℕ} (h : B < x) : ¬ wav B (.leaf x) := above h
example {mid : ℕ} {low : Array ℕ} {l r : WavTree} (h : B < mid) : ¬ wav B (.node mid low l r) := fun w => above h w.1
example {mid x : ℕ} {low : Array ℕ} {l r : WavTree} (hx : x ∈ low) (h : B < x) : ¬ wav B (.node mid low l r) := fun w => above h (w.2.1 x hx)
example {mid : ℕ} {low : Array ℕ} {l r : WavTree} (h : ¬ wav B l ∨ ¬ wav B r) : ¬ wav B (.node mid low l r) := fun w => h.elim (· w.2.2.1) (· w.2.2.2)
example {I : WIdx} (h : B < I.n) : ¬ oracle B I := fun w => above h w.1
example {I : WIdx} (h : ¬ wav B I.tree) : ¬ oracle B I := fun w => h w.2
example {K : Ker} (h : ¬ oracle B K.idx) : ¬ ker B K := fun w => h w.2
/-- The height in a key of a kernel, and the place. -/
example {K : Ker} {k : Key} (hk : k ∈ K.keys) (h : (B : ℤ) < |(ofLex k).1|) : ¬ ker B K := fun w => not_le.2 h (w.1 k hk).1
example {K : Ker} {k : Key} (hk : k ∈ K.keys) (h : (B : ℤ) < |(ofLex k).2|) : ¬ ker B K := fun w => not_le.2 h (w.1 k hk).2
example {cut : ℕ} {l r : SwTree} (h : B < cut) : ¬ switch B (.node cut l r) := fun w => above h w.1
example {cut : ℕ} {l r : SwTree} (h : ¬ switch B l ∨ ¬ switch B r) : ¬ switch B (.node cut l r) := fun w => h.elim (· w.2.1) (· w.2.2)
example {S : Split} {c : ℕ} (hc : c ∈ S.cs) (h : B < c) : ¬ split B S := fun w => above h (w.1 c hc)
example {S : Split} {t : SwTree} (ht : t ∈ S.trees) (h : ¬ switch B t) : ¬ split B S := fun w => h (w.2.2.2 t ht)
example {S : Split} (h : ¬ ker B S.left ∨ ¬ ker B S.right) : ¬ split B S := fun w => h.elim (· w.2.1) (· w.2.2.1)

/-! Blocks: `b'` is anywhere below `b`. -/

inductive Below : {i j : ℕ} → Blk i → Blk j → Prop
  | self {j : ℕ} (b : Blk j) : Below b b
  | child {i j : ℕ} {b' : Blk i} {c : Blk j} {b : Blk (j + 1)} : c ∈ (show List (Blk j) from b.body) → Below b' c → Below b' b

theorem Below.small {i j : ℕ} {b' : Blk i} {b : Blk j} (h : Below b' b) : blk B j b → blk B i b' := by
  induction h with
  | self => exact id
  | child hc _ ih => exact fun w => ih (w.2.2.2.2.2.2 _ hc)

section
variable {i j : ℕ} {b' : Blk i} {b : Blk j}
example (hb : Below b' b) (h : B < b'.cnt) : ¬ blk B j b := fun w => above h (hb.small w).1
example (hb : Below b' b) (h : B < b'.d) : ¬ blk B j b := fun w => above h (hb.small w).2.1
example (hb : Below b' b) (h : ¬ ker B b'.ker ∨ ¬ ker B b'.kerR) : ¬ blk B j b := fun w => h.elim (· (hb.small w).2.2.1) (· (hb.small w).2.2.2.1)
example (hb : Below b' b) (h : ¬ split B b'.sel ∨ ¬ split B b'.selR) : ¬ blk B j b := fun w => h.elim (· (hb.small w).2.2.2.2.1) (· (hb.small w).2.2.2.2.2.1)
end

section
variable {j x : ℕ} {l : Blk 0} {b : Blk j}
theorem leaf_of (hb : Below l b) (w : blk B j b) : leafBody B (show LeafBody from l.body) := (hb.small w).2.2.2.2.2.2
example (hb : Below l b) (hx : x ∈ (show LeafBody from l.body).old) (h : B < x) : ¬ blk B j b := fun w => above h ((leaf_of hb w).1 x hx)
example (hb : Below l b) (hx : x ∈ (show LeafBody from l.body).new) (h : B < x) : ¬ blk B j b := fun w => above h ((leaf_of hb w).2.1 x hx)
example (hb : Below l b) (h : ¬ ker B (show LeafBody from l.body).live ∨ ¬ ker B (show LeafBody from l.body).liveR) : ¬ blk B j b := fun w => h.elim (· (leaf_of hb w).2.2.1) (· (leaf_of hb w).2.2.2)
end

/-! The snapshot. -/

example {S : Snap} (h : B < S.n) : ¬ snap B S := fun w => above h w.1
example {S : Snap} {k : Key} (hk : k ∈ S.keys) (h : (B : ℤ) < |(ofLex k).2|) : ¬ snap B S := fun w => not_le.2 h (w.2.1 k hk)
example {S : Snap} (h : B < S.j) : ¬ snap B S := fun w => above h w.2.2.1
example {S : Snap} (h : ¬ blk B (S.j + 1) S.root) : ¬ snap B S := fun w => h w.2.2.2

/-! The state. -/

section
variable {W : Worst.State corridor} {x : ℕ}
example (h : ¬ snap B (show Snap from W.inst)) : ¬ state B X P G C W := fun w => h w.1
example (h : ¬ snap B (show Snap from W.job.result.1)) : ¬ state B X P G C W := fun w => h w.2.2.2.1.1
example (hx : x ∈ W.lists.old) (h : B < x) : ¬ state B X P G C W := fun w => above h (w.2.1.1 x hx)
example (hx : x ∈ W.lists.new) (h : B < x) : ¬ state B X P G C W := fun w => above h (w.2.1.2.1 x hx)
example (hx : x ∈ W.lists.stamp) (h : G < x) : ¬ state B X P G C W := fun w => above h (w.2.1.2.2.1 x hx)
example (h : G < W.lists.gen) : ¬ state B X P G C W := fun w => above h w.2.1.2.2.2
example {v : Option ℤ} (hx : (x, v) ∈ W.log) (h : X < x) : ¬ state B X P G C W := fun w => above h (w.2.2.1 (x, v) hx)
example (h : C < W.job.unpaid) : ¬ state B X P G C W := fun w => above h w.2.2.2.1.2
example (h : P < W.period) : ¬ state B X P G C W := fun w => above h w.2.2.2.2.1
example (h : C < W.budget) : ¬ state B X P G C W := fun w => above h w.2.2.2.2.2.1
example (h : P < W.age) : ¬ state B X P G C W := fun w => above h w.2.2.2.2.2.2
end

end RangeLIS.Corridor.Words

/-! ### A run: the largest number in the snapshots, against the bound `2 n + 2` -/

open RangeLIS RangeLIS.Corridor RangeLIS.Corridor.Alg

def top (l : List ℕ) : ℕ := l.foldl max 0

def tWav : WavTree → ℕ
  | .nil => 0
  | .leaf x => x
  | .node mid low l r => top [mid, top low.toList, tWav l, tWav r]

def tKer (K : Ker) : ℕ := top [top (K.keys.toList.map fun k => max (ofLex k).1.natAbs (ofLex k).2.natAbs), K.idx.n, tWav K.idx.tree]

def tSw : SwTree → ℕ
  | .leaf => 0
  | .node cut l r => top [cut, tSw l, tSw r]

def tSplit (S : Split) : ℕ := top [top S.cs.toList, tKer S.left, tKer S.right, top (S.trees.toList.map tSw)]

def tBlock {C : Type} (f : C → ℕ) (b : Block C) : ℕ := top [b.cnt, b.d, tKer b.ker, tKer b.kerR, tSplit b.sel, tSplit b.selR, f b.body]

def tBody : (j : ℕ) → Body j → ℕ
  | 0, b => top [top (LeafBody.old b), top (LeafBody.new b), tKer (LeafBody.live b), tKer (LeafBody.liveR b)]
  | j + 1, l => top ((show List (Blk j) from l).map (tBlock (tBody j)))

def tSnap (S : Snap) : ℕ := top [S.n, top (S.keys.toList.map fun k => (ofLex k).2.natAbs), S.j, tBlock (tBody (S.j + 1)) S.root]

/-- After every assignment: the serving snapshot, the next one, and the root that a query makes; the number of the period. -/
def runOne (n E s : ℕ) : IO Unit := do
  let a₀ : Arr := (List.range n).map fun i => some ((i * 7 % (n + 1) : ℕ) : ℤ)
  let mut W := (Worst.build corridor (Wrap.fixed E) (Worst.phiS 149) a₀).val
  let mut big := 0
  let mut blocks := 0
  let mut bad := 0
  for i in [0:s] do
    let v : Option ℤ := if i % 5 = 4 then none else some ((i * 11 % 13 : ℕ) : ℤ)
    W := (Worst.assign corridor W (i * 3 % (n + 1)) v).val
    let S : Snap := W.inst
    let S' : Snap := W.job.result.1
    big := max big (max (tSnap S) (tSnap S'))
    blocks := max blocks (tBlock (tBody (S.j + 1)) (edited S (W.lists.old.map fun x => (x, W.arr.getD x none))).val)
    if W.lists.gen ≠ (i + 1) / E + 2 ∨ W.budget ≠ Worst.share n E (Phi 149 n) ∨ W.age ≠ (i + 1) % E then bad := bad + 1
  IO.println s!"n = {n}, E = {E}, {s} assignments: largest number {big} in the snapshots, {blocks} in the roots with edits, bound {2 * n + 2}; period number {W.lists.gen}; {bad} wrong"
  unless bad = 0 ∧ big ≤ 2 * n + 2 ∧ blocks ≤ 2 * n + 2 ∧ 2 * n ≤ big do throw (IO.userError "FAILED")

#eval runOne 1 1 6
#eval runOne 5 3 30
#eval runOne 12 5 40
