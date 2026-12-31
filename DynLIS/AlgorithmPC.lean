module

public import DynLIS.AlgorithmTree
public import DynLIS.PathCopy

/-!
# The algorithm model with path-copying replays

The refinement of `AlgorithmTree.lean` for the replay in a search tree. **Trusted surface**: every definition in this file, and every definition in
`PathCopy.lean`. The statements about it are in `CorrectnessPC.lean`; this file contains
definitions only.

The state is the probe-tree model's `TState` plus one balanced search tree per tails set
(§9 "State": `T_k` in an order-statistic tree; the trees are independent, so step 3 may
change them in place). A phase differs from `phaseT` in step 1 only:
* `replayR` is step 1 of an update: two replays (`treeReplay`), one over the
  old and one over the new contents of block `k₀`, both from the tree of `T_{k₀−1}`, and
  the pair `(α, β)` is read off the symmetric difference of their cancelled change lists.
  It receives that one tree and the block contents (`arr`, `b`); it does not read the
  state's `Finset` tails, and it returns no tree.
* Step 3 also applies every record to the tails trees (`changeTree`: one insert and one
  erase, mirroring `changeSet`).

-/

@[expose] public section

namespace DynLIS

/-- Step 1 of an update. `T` is the tree of `T_{k₀−1}`. Replays block `k₀`'s old and
new contents on `T`; `up` and `dn` are the values the new replay's result has and the old
one's lacks, and conversely (symmetric difference of the cancelled change lists). `T̂ ∖ T`
is `dn` in the deletion phase and `up` in the insertion phase. Returns the `Replayed` of
`replay` (`calls` = the new replay's steps), the number of successor queries of both
replays, and the number of nodes they visited. -/
def replayR (s : State) (T : Ordnode ℤ) (x : ℕ) (new : Option ℤ) : Replayed × ℕ × ℕ :=
  let s1 := { s with arr := s.arr.set x new }
  let k₀ := x / s.b + 1
  let ro := treeReplay (blk s k₀) T
  let rn := treeReplay (blk s1 k₀) T
  let co := cancel ro.ev
  let cn := cancel rn.ev
  let up := (cn.1 \ co.1) ∪ (co.2 \ cn.2)
  let dn := (co.1 \ cn.1) ∪ (cn.2 \ co.2)
  let del := new.isNone
  let A := if del then dn else up
  let B := if del then up else dn
  let pair : Option (ℤ × WithTop ℤ) :=
    match A.min with
    | ⊤ => none
    | (α : ℤ) => some (α, B.min)
  ({ s := s1, del, k₀, pair, calls := rn.succs }, ro.succs + rn.succs, ro.work + rn.work)

/-- One recorded change of one tails tree, as `changeSet` changes the `Finset`. -/
def changeTree (del : Bool) (α : ℤ) (β : WithTop ℤ) (t : Ordnode ℤ) : Ordnode ℤ :=
  if del then
    match β with
    | ⊤ => Ordnode.erase α t
    | (u : ℤ) => Ordnode.insert u (Ordnode.erase α t)
  else
    match β with
    | ⊤ => Ordnode.insert α t
    | (u : ℤ) => Ordnode.insert α (Ordnode.erase u t)

end DynLIS
