module

public import RangeLIS.Corridor.Spec
public import RangeLIS.Renew

/-!
# From a structure for one snapshot to the dynamic structure: the algorithm (definitions only)

`S : SnapAlg` (`Corridor/Spec.lean`) is made once for an array, the *snapshot*, and answers `LIS(A[l..r])` when it is given the cells
that have changed since. The structure keeps the current array, `S` for a snapshot, and the list of the cells that were assigned since
the snapshot, each once; an array of marks says which cells are in the list. At every `E`-th assignment `S` is made again from the
current array. `E`, the period, is computed once from the number of cells (`per`).

Everything is counted in the shared cost model (`COST_MODEL.md`). Proofs: `Corridor/Wrap.lean`.
-/

@[expose] public section

namespace RangeLIS.Corridor.Wrap

open Steps

/-- The state. -/
structure State (S : SnapAlg) where
  /-- `S` for the snapshot -/
  inst : S.St
  /-- the current array -/
  arr : Array (Option ℤ)
  /-- one entry per cell: was it assigned since the snapshot? -/
  mark : Array Bool
  /-- the cells assigned since the snapshot, each once -/
  dirty : List ℕ
  /-- the period `E` -/
  period : ℕ
  /-- the number of assignments since the snapshot -/
  age : ℕ

/-- `n` marks, none set. -/
def noMarks (n : ℕ) : Steps (Array Bool) := do
  let l ← replicateL n false
  toArrayL l

/-- Preprocessing: the first snapshot is the initial array. -/
def build (S : SnapAlg) (per : ℕ → Steps ℕ) (a : Arr) : Steps (State S) := do
  tick
  let A ← toArrayL a
  let E ← per A.size
  let s ← S.build a
  let m ← noMarks A.size
  return ⟨s, A, m, [], E, 0⟩

/-- The assignment `A[x] := v` (no effect on the array for `x ≥ n`, but it counts for the period). The `E`-th one after a snapshot
takes a new snapshot. -/
def assign (S : SnapAlg) (W : State S) (x : ℕ) (v : Option ℤ) : Steps (State S) := do
  tick
  let A ← writeA W.arr x v
  if W.age + 1 < W.period then
    -- outside the array there is no mark; nothing is put into the list
    if W.mark.getD x true then return ⟨W.inst, A, W.mark, W.dirty, W.period, W.age + 1⟩
    else
      let m ← writeA W.mark x true
      return ⟨W.inst, A, m, x :: W.dirty, W.period, W.age + 1⟩
  else
    let a ← Renew.cells A 0 A.size
    let s ← S.build a
    let m ← noMarks A.size
    return ⟨s, A, m, [], W.period, 0⟩

/-- `LIS(A[l..r])` (both ends included; `0` for `l > r`): `S` is asked with the changed cells and their present contents. -/
def query (S : SnapAlg) (W : State S) (l r : ℕ) : Steps ℕ := do
  tick
  let ch ← mapL (fun x => (x, W.arr.getD x none)) W.dirty
  S.ask W.inst ch l r

/-- The structure after the assignments `ops`, applied one by one to the structure of `a₀`. -/
def run (S : SnapAlg) (per : ℕ → Steps ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : State S :=
  ops.foldl (fun W o => (assign S W o.1 o.2).val) (build S per a₀).val

/-! ### Two ways to choose the period -/

/-- The period is a number that the structure is given. -/
def fixed (E : ℕ) : ℕ → Steps ℕ := fun _ => pure E

/-- The period `⌊√n⌋ + 1`, computed by binary search. -/
def rootPer (n : ℕ) : Steps ℕ := do
  tick
  let s ← SqrtAlg.rootS n
  return s + 1

/-! ### What is measured over a run -/

/-- One assignment `o`; beside the structure, the steps of all assignments and the steps since everything was last made anew. -/
def book (S : SnapAlg) (B : State S × ℕ × ℕ) (o : ℕ × Option ℤ) : State S × ℕ × ℕ :=
  let r := assign S B.1 o.1 o.2
  (r.val, B.2.1 + r.cost, if r.val.age = 0 then r.cost else B.2.2 + r.cost)

/-- The run with its book. -/
def booked (S : SnapAlg) (per : ℕ → Steps ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : State S × ℕ × ℕ :=
  ops.foldl (book S) ((build S per a₀).val, 0, (build S per a₀).cost)

/-- The steps of all assignments `ops` together. -/
def total (S : SnapAlg) (per : ℕ → Steps ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : ℕ := (booked S per a₀ ops).2.1

/-- The steps spent on what is stored after the assignments `ops`, since it was last made from an array (the second measure of memory in
`COST_MODEL.md`). A new snapshot reads every cell of the current array. -/
def memory (S : SnapAlg) (per : ℕ → Steps ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : ℕ := (booked S per a₀ ops).2.2

/-! ### Which cells have changed, without reference to the state -/

/-- With the period `E`, the snapshot after the assignments `ops` is the array after the first `⌊|ops| / E⌋ · E` of them. -/
def snapAt (E : ℕ) (ops : List (ℕ × Option ℤ)) : ℕ := ops.length / E * E

/-- The cells of an array of `n` cells that `rs` assigns to. -/
def touched (n : ℕ) (rs : List (ℕ × Option ℤ)) : Finset ℕ := (rs.map Prod.fst).toFinset.filter (· < n)

/-- The number of different cells that were assigned since the snapshot. -/
def changed (E n : ℕ) (ops : List (ℕ × Option ℤ)) : ℕ := (touched n (ops.drop (snapAt E ops))).card

end RangeLIS.Corridor.Wrap
