module

public import DynLIS.Patience
public import DynLIS.Window

/-!
# The algorithm model

A part of a larger file of the development: only what the theorems and tests of this project use, `arr`, `b`, `W`,
`count`, `State`, `tails`, `mk`, `blk`, `pair`, `s`, `calls`, `Replayed` and 5 more.
-/

@[expose] public section

namespace DynLIS

/-- The algorithm's state. `tails` holds `T_0, …, T_K` (`T_0 = ∅`, `K` = number of blocks). -/
structure State where
  b : ℕ
  arr : Arr
  tails : List (Finset ℤ)
  W : Finset ℤ
  count : ℕ

/-- Block `k` (1-based): positions `[(k−1)b, kb)` of the current array, absent dropped. -/
def blk (s : State) (k : ℕ) : List ℤ := vals ((s.arr.drop ((k - 1) * s.b)).take s.b)

/-- Result of `replay`: the state with position `x` already set, the phase direction, the
touched block `k₀`, the pair at `k₀` (`none` if `T_{k₀}` did not change), and the number of
`phi` applications. -/
structure Replayed where
  s : State
  del : Bool
  k₀ : ℕ
  pair : Option (ℤ × WithTop ℤ)
  calls : ℕ

/-- The patience steps of a replay: folds `phi` over `l` from `T` and counts the steps.
This is the only place `phi` is applied. -/
def phiFold (l : List ℤ) (T : Finset ℤ) : Finset ℤ × ℕ :=
  l.foldl (fun p z => (phi z p.1, p.2 + 1)) (T, 0)

/-- Step 1 of an update: write the position, replay block `k₀` from the stored `T_{k₀−1}`, and read
the pair `(α, β)` off the symmetric difference with the stored `T_{k₀}`. `T̂` is the set of
the array in which position `x` is present: the old one in the deletion phase
(`new = none`), the new one in the insertion phase. `replay` writes only `arr`. -/
def replay (s : State) (x : ℕ) (new : Option ℤ) : Replayed :=
  let s1 := { s with arr := s.arr.set x new }
  let k₀ := x / s.b + 1
  let rp := phiFold (blk s1 k₀) (s.tails.getD (k₀ - 1) ∅)
  let Tnew := rp.1
  let Told := s.tails.getD k₀ ∅
  let del := new.isNone
  let Th := if del then Told else Tnew
  let T := if del then Tnew else Told
  let pair : Option (ℤ × WithTop ℤ) :=
    match (Th \ T).min with
    | ⊤ => none
    | (α : ℤ) => some (α, (T \ Th).min)
  { s := s1, del, k₀, pair, calls := rp.2 }

/-- One recorded change of one tails set: one erase and one insert. Deletion phase: the
stored `T̂` becomes `T = T̂ ∖ {α} ∪ {β}`. Insertion phase: the stored `T` becomes
`T̂ = T ∖ {β} ∪ {α}`. (`β = ⊤` means nothing is inserted or erased on that side.) -/
def changeSet (del : Bool) (α : ℤ) (β : WithTop ℤ) (T : Finset ℤ) : Finset ℤ :=
  if del then
    match β with
    | ⊤ => T.erase α
    | (t : ℤ) => insert t (T.erase α)
  else
    match β with
    | ⊤ => insert α T
    | (t : ℤ) => insert α (T.erase t)

end DynLIS
