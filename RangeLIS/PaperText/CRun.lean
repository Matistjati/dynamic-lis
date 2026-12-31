import RangeLIS.PaperText.CAlg

/-! # The structure of §"The chain of blocks" with an adversary, and its true history

The operations `Local` and `External` of a copy are given as a black box `Ops`: this is how the proof of `lem:true-history`
uses `thm:block`. `CBlock.lean` proves that the procedures of the text are such operations.

**What is modelled:** `Event` with its loop, the moves of one tail (`moveTail`), the order of the two events of an assignment, the building after `⌊S/2⌋` local
events, the report, one table of random numbers for all blocks and builds. **What is not:** a copy is the list of its point sets since the build, so "build" is
a new list; `External` gets the profiles before and after the change and finds the interval `I` from them, the text passes `I`; preprocessing starts with
the true tails (`Par.init`), and that inserting the points one by one gives them is not proved here. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

/-- The array: position ↦ value or empty. Only the positions `1, …, n` count. -/
abbrev Arr : Type := ℕ → Option ℤ

/-- `LIS(A[1..n])`, by brute force: the largest number of positions, all non-empty, along which the values strictly increase. -/
def lisArr (n : ℕ) (A : Arr) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter fun I => (∀ i ∈ I, (A i).isSome) ∧
    ∀ i ∈ I, ∀ j ∈ I, i < j → (A i).getD 0 < (A j).getD 0).sup Finset.card

/-- The integer key of the cell at position `h` with the value `v`: `(v+U)(n+1) + (n+1-h)`. -/
def key (n U h : ℕ) (v : ℤ) : ℕ := (v + U).toNat * (n + 1) + (n + 1 - h)

/-- The largest key `Y = (2U+1)(n+1)`. -/
def keyMax (n U : ℕ) : ℕ := (2 * U + 1) * (n + 1)

/-- The points of an array: `(h, key of h)` for the non-empty positions `h`. -/
def pts (n U : ℕ) (A : Arr) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 n).filter fun h => (A h).isSome).image fun h => (h, key n U h ((A h).getD 0))

/-- All values have absolute value at most `U`. -/
def Small (n U : ℕ) (A : Arr) : Prop := ∀ h v, 1 ≤ h → h ≤ n → A h = some v → |v| ≤ U

/-- An adversary: a function from the lengths reported so far (the oldest first) to the next assignment. -/
def IsAdv (n U : ℕ) (adv : List ℕ → ℕ × ℤ) : Prop := ∀ r, 1 ≤ (adv r).1 ∧ (adv r).1 ≤ n ∧ |(adv r).2| ≤ U

/-- All sets of points of a block since its copy was built, the newest first; the last one is the set `P₀` of the build. -/
abbrev Hist : Type := List (Finset (ℕ × ℕ))

/-- The set `P₀` at the build. -/
def Hist.base (H : Hist) : Finset (ℕ × ℕ) := H.getLastD ∅

/-- The parameters: number of positions, bound for the values, `S`. `M = S²`, `n' = ⌈n/M⌉`. -/
structure Par where
  n : ℕ
  U : ℕ
  S : ℕ

namespace Par
def M (c : Par) : ℕ := c.S ^ 2
def n' (c : Par) : ℕ := (c.n + c.M - 1) / c.M
def Y (c : Par) : ℕ := keyMax c.n c.U
/-- The block of a position. -/
def blockOf (c : Par) (h : ℕ) : ℕ := (h - 1) / c.M + 1
end Par

/-- The operations of a copy that change something. `loc χ H f`: the local event that leads from the second set of `H` to the first
one, with the incoming profile `f`. `ext χ H f f'`: the incoming profile changes from `f` to `f'`. Both return an interval. -/
structure Ops (Q : ℕ) where
  loc : (Fin Q → ℕ) → Hist → (ℕ → ℕ) → Option (ℕ × ℕ)
  ext : (Fin Q → ℕ) → Hist → (ℕ → ℕ) → (ℕ → ℕ) → Option (ℕ × ℕ)

/-- The hypotheses of `thm:block`: at most `S` local events since the build, and all sets of points since the build are covered. -/
structure GoodHist (S M Y : ℕ) {Q : ℕ} (χ : Fin Q → ℕ) (H : Hist) : Prop where
  ne : H ≠ []
  pts : ∀ P ∈ H, IsPts M Y P
  ev : H.IsChain fun P' P => Event P P'
  age : H.length ≤ S + 1
  cov : ∀ P ∈ H, Covered S M Y H.base χ P

/-- A call of an operation: a local event with the incoming profile `f`, or an external event that changes the incoming profile from `f` to `f'`. `H` lists the
point sets of the copy since its build. -/
inductive Call : Type
  | loc (H : Hist) (f : ℕ → ℕ)
  | ext (H : Hist) (f f' : ℕ → ℕ)

/-- The call meets all hypotheses of `thm:block`: `GoodHist`, right profiles, a local event is one, an external event changes `f` by one on an interval. -/
def Call.Good (S M Y : ℕ) {Q : ℕ} (χ : Fin Q → ℕ) : Call → Prop
  | loc H f => GoodHist S M Y χ H ∧ IsProf Y f ∧ ∃ P' P r, H = P' :: P :: r
  | ext H f f' => GoodHist S M Y χ H ∧ IsProf Y f ∧ IsProf Y f' ∧ ∃ x1 x2, (∀ x ≤ Y, f' x = f x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0) ∨
      (∀ x ≤ Y, f x = f' x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0)

/-- "All operations return the right results": the interval on which `f̂` changes. -/
structure Right (S M Y : ℕ) {Q : ℕ} (o : Ops Q) : Prop where
  loc : ∀ χ H P' P r f, GoodHist S M Y χ H → H = P' :: P :: r → IsProf Y f →
    (∀ a b, o.loc χ H f = some (a, b) → a ≤ b ∧ b ≤ Y) ∧
    ∀ z ≤ Y, InI (o.loc χ H f) z ↔ fo M P' f z ≠ fo M P f z
  ext : ∀ χ H P r f f', GoodHist S M Y χ H → H = P :: r → IsProf Y f → IsProf Y f' →
    (∃ x1 x2, (∀ x ≤ Y, f' x = f x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0) ∨
      (∀ x ≤ Y, f x = f' x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0)) →
    (∀ a b, o.ext χ H f f' = some (a, b) → a ≤ b ∧ b ≤ Y) ∧
    ∀ z ≤ Y, InI (o.ext χ H f f') z ↔ fo M P f' z ≠ fo M P f z

/-- The number of tails `≤ z`: the profile that a set of tails describes. -/
def cnt (t : Finset ℕ) (z : ℕ) : ℕ := #(t.filter (· ≤ z))

/-- "Move one tail, such that `f_k` changes by `±1` on `[a,b]`." -/
def moveTail (Y : ℕ) (up : Bool) (a b : ℕ) (t : Finset ℕ) : Finset ℕ :=
  if up then insert a (t.erase (b+1)) else (if b < Y then insert (b+1) (t.erase a) else t.erase a)

/-- The part of the state that does not depend on the random numbers: the array and the sets of points of the copies;
`pairs` lists all pairs of a copy (given by its `P₀`) and one of its point sets that have occurred so far. -/
structure Skel where
  A : Arr
  cop : ℕ → Hist
  pairs : List (Finset (ℕ × ℕ) × Finset (ℕ × ℕ))

/-- The state: the skeleton, the sets of tails at the boundaries, and a list of all calls of `Local` and `External`. -/
structure St extends Skel where
  tl : ℕ → Finset ℕ
  calls : List Call

/-- The changed array, block `k`. -/
def Par.newSet (c : Par) (s : Skel) (h : ℕ) (v : Option ℤ) : Finset (ℕ × ℕ) :=
  blk c.M (pts c.n c.U (Function.update s.A h v)) (c.blockOf h)

/-- An event at position `h` (it gets the content `v`), as far as the skeleton is concerned: the block of `h` gets one more set of points;
after `⌊S/2⌋` local events since the build it is built again. -/
def Par.skEvent (c : Par) (s : Skel) (h : ℕ) (v : Option ℤ) : Skel :=
  let k := c.blockOf h
  let H : Hist := c.newSet s h v :: s.cop k
  if H.length - 1 = c.S / 2 then
    ⟨Function.update s.A h v, Function.update s.cop k [c.newSet s h v],
      (c.newSet s h v, c.newSet s h v) :: (Hist.base H, c.newSet s h v) :: s.pairs⟩
  else ⟨Function.update s.A h v, Function.update s.cop k H, (Hist.base H, c.newSet s h v) :: s.pairs⟩

/-- The loop of `Event`: at boundary `k` the interval `I` is known; `m` limits the number of rounds. Returns the tails and the calls. -/
def Par.loop (c : Par) {Q : ℕ} (o : Ops Q) (χ : Fin Q → ℕ) (cop : ℕ → Hist) (up : Bool) :
    ℕ → ℕ → Option (ℕ × ℕ) → (ℕ → Finset ℕ) → (ℕ → Finset ℕ) × List Call
  | 0, _, _, tl => (tl, [])
  | _+1, _, none, tl => (tl, [])
  | m+1, k, some (a, b), tl =>
    if k ≤ c.n' then
      let tl' := Function.update tl k (moveTail c.Y up a b (tl k))
      if k + 1 ≤ c.n' then
        let r := c.loop o χ cop up m (k+1) (o.ext χ (cop (k+1)) (cnt (tl k)) (cnt (tl' k))) tl'
        (r.1, .ext (cop (k+1)) (cnt (tl k)) (cnt (tl' k)) :: r.2)
      else (tl', [])
    else (tl, [])

/-- The procedure `Event`. `up`: a point appears. -/
def Par.event (c : Par) {Q : ℕ} (o : Ops Q) (χ : Fin Q → ℕ) (s : St) (h : ℕ) (v : Option ℤ) (up : Bool) : St :=
  let k := c.blockOf h
  let H := c.newSet s.toSkel h v :: s.cop k
  let r := c.loop o χ s.cop up (c.n' + 1) k (o.loc χ H (cnt (s.tl (k-1)))) s.tl
  { c.skEvent s.toSkel h v with tl := r.1, calls := .loc H (cnt (s.tl (k-1))) :: r.2 ++ s.calls }

/-- An assignment `A[h] := y`: "the old point disappears, and then the new one appears. An assignment to an empty position is one event." -/
def Par.assign (c : Par) {Q : ℕ} (o : Ops Q) (χ : Fin Q → ℕ) (s : St) (a : ℕ × ℤ) : St :=
  if (s.A a.1).isSome then c.event o χ (c.event o χ s a.1 none false) a.1 (some a.2) true
  else c.event o χ s a.1 (some a.2) true

/-- The same for the skeleton alone. -/
def Par.skAssign (c : Par) (s : Skel) (a : ℕ × ℤ) : Skel :=
  if (s.A a.1).isSome then c.skEvent (c.skEvent s a.1 none) a.1 (some a.2) else c.skEvent s a.1 (some a.2)

/-- The true tails at boundary `k`: `{z ≥ 1 : f_k(z) > f_k(z-1)}`. -/
def Par.tails (c : Par) (A : Arr) (k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 c.Y).filter fun z => prof c.M (pts c.n c.U A) k (z-1) < prof c.M (pts c.n c.U A) k z

/-- Preprocessing, the skeleton: a copy of every block. -/
def Par.skInit (c : Par) (A : Arr) : Skel :=
  ⟨A, fun k => [blk c.M (pts c.n c.U A) k],
    (List.range c.n').map fun k => (blk c.M (pts c.n c.U A) (k+1), blk c.M (pts c.n c.U A) (k+1))⟩

/-- Preprocessing: the tails at all boundaries, and a copy of every block. -/
def Par.init (c : Par) (A : Arr) : St := { c.skInit A with tl := c.tails A, calls := [] }

/-- The run with the random numbers `χ`: the state and the reported lengths after `i` assignments. The report is the number of tails at
boundary `n'`. -/
def Par.run (c : Par) {Q : ℕ} (o : Ops Q) (χ : Fin Q → ℕ) (A : Arr) (adv : List ℕ → ℕ × ℤ) : ℕ → St × List ℕ
  | 0 => (c.init A, [])
  | i+1 =>
    let r := c.run o χ A adv i
    let s := c.assign o χ r.1 (adv r.2)
    (s, r.2 ++ [#(s.tl c.n')])

/-- The true history: "the sequence of arrays that arises if every reported length is correct". No random numbers, no operations. -/
def Par.true (c : Par) (A : Arr) (adv : List ℕ → ℕ × ℤ) : ℕ → Skel × List ℕ
  | 0 => (c.skInit A, [])
  | i+1 =>
    let r := c.true A adv i
    let s := c.skAssign r.1 (adv r.2)
    (s, r.2 ++ [lisArr c.n s.A])

/-- "All point sets in the true history (of `t` assignments) are covered by their copies." -/
def Par.AllCov (c : Par) {Q : ℕ} (A : Arr) (adv : List ℕ → ℕ × ℤ) (t : ℕ) (χ : Fin Q → ℕ) : Prop :=
  ∀ p ∈ (c.true A adv t).1.pairs, Covered c.S c.M c.Y p.1 χ p.2

end RangeLIS.PaperText.Cube
