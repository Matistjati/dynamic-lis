import RangeLIS.PaperText.CTrueHistory
import RangeLIS.PaperText.DBackground

/-! # "Every single assignment: copies in the background", 3: the true history with two copies of each block

As `CRun.lean`, `CHistory.lean`, `CTrueHistory.lean`, but each block has its present copy (`cop`) and the copy that its job makes (`job`). Both are lists of point sets, the newest first; the
last one is the point set for which the copy was ordered. For a job this list also has the events that are still in the log. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Background

/-- The skeleton with both copies; `pairs` lists all pairs of a copy (given by its `P₀`) and one of its point sets, for both kinds of copies. -/
structure SkelW extends Skel where
  job : ℕ → Hist

/-- An event. Both copies of the block get the new point set. After the `q`-th event since the order the new copy takes over with its whole history, and the next one is ordered, for the point set after
the event. "Each event gives a new set of points to at most two of them", and there is at most one new copy. -/
def Par.skEventW (c : Par) (s : SkelW) (h : ℕ) (v : Option ℤ) : SkelW :=
  let k := c.blockOf h
  let N := c.newSet s.toSkel h v
  let C : Hist := N :: s.cop k
  let J : Hist := N :: s.job k
  if J.length - 1 = qq c.S then
    ⟨⟨Function.update s.A h v, Function.update s.cop k J, (N, N) :: (Hist.base J, N) :: (Hist.base C, N) :: s.pairs⟩, Function.update s.job k [N]⟩
  else ⟨⟨Function.update s.A h v, Function.update s.cop k C, (Hist.base J, N) :: (Hist.base C, N) :: s.pairs⟩, Function.update s.job k J⟩

/-- An assignment: one or two events. -/
def Par.skAssignW (c : Par) (s : SkelW) (a : ℕ × ℤ) : SkelW :=
  c.skEventW (if (s.A a.1).isSome then c.skEventW s a.1 none else s) a.1 (some a.2)

/-- After preprocessing: the first copy and the second one, for the initial point sets. (The two copies of a block have the same pair, so the list has `n'` pairs.) -/
def Par.skInitW (c : Par) (A : Arr) : SkelW := ⟨c.skInit A, (c.skInit A).cop⟩

/-- **The true history**: the adversary gets the true lengths. -/
def Par.trueW (c : Par) (A : Arr) (adv : List ℕ → ℕ × ℤ) : ℕ → SkelW × List ℕ
  | 0 => (c.skInitW A, [])
  | i+1 =>
    let s := c.trueW A adv i
    let s' := c.skAssignW s.1 (adv s.2)
    (s', s.2 ++ [lisArr c.n s'.A])

/-- "All point sets in the true history are covered by their copies", the unfinished copies included. -/
def Par.AllCovW (c : Par) {Q : ℕ} (A : Arr) (adv : List ℕ → ℕ × ℤ) (t : ℕ) (χ : Fin Q → ℕ) : Prop :=
  ∀ p ∈ (c.trueW A adv t).1.pairs, Covered c.S c.M c.Y p.1 χ p.2

end RangeLIS.PaperText.Cube
