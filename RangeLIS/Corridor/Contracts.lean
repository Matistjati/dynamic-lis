module

public import RangeLIS.Corridor.Spec
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Deterministic range-LIS by corridors: the statements between the parts

Each part proves some of these propositions and takes the others as hypotheses, so that all parts can be proved at the same
time. **This file is not a result**: it has no proofs.
-/

@[expose] public section

namespace RangeLIS.Corridor

/-! ### Part 1: transfers of words -/

def TransferStmt : Prop := ∀ w : Word, w.Nodup → IsTransfer (T w)

def ConcatStmt : Prop := ∀ (u v : Word) (x z : ℕ), x ≤ z → T (u ++ v) x z = opt (fun t => T u x t + T v t z) x z

/-- The composition of the transfers of `ws 0, …, ws (k − 1)` is the transfer of the whole word. -/
def JoinsStmt : Prop := ∀ (ws : List Word), ws ≠ [] →
  Joins (fun t => T (ws.getD t [])) ws.length (T ws.flatten)

def FlipStmt : Prop := ∀ (n : ℕ) (w : Word), (∀ h ∈ w, 1 ≤ h ∧ h ≤ n) → ∀ x z, x ≤ n → z ≤ n →
  T (flip n w) (n - z) (n - x) = T w x z

def ArrayStmt : Prop := ∀ (a : Arr) (l r : ℕ), (rangeLis a l r : ℤ) = T (wordOf a) l (r + 1)

/-! ### Part 2: what edits change -/

/-- Along pairs that increase in both coordinates the difference changes at most twice per edit. -/
def RunsStmt : Prop := ∀ (d : ℕ) (w w' : Word), Edits d w w' → ∀ (m : ℕ) (x z : ℕ → ℕ),
  (∀ i < m, x i ≤ x (i + 1) ∧ z i ≤ z (i + 1)) →
  breaks (fun i => T w' (x i) (z i) - T w (x i) (z i)) 0 m ≤ 2 * d

/-- At most two of a list of ordered boxes per edit see a difference that is not constant. -/
def NonconstStmt : Prop := ∀ (d : ℕ) (w w' : Word), Edits d w w' → ∀ bs : List Box,
  (∀ b ∈ bs, b.Good ∧ ¬ ∃ c, Const (fun x z => T w' x z - T w x z) b c) → bs.Pairwise Box.Before →
  bs.length ≤ 2 * d

/-- Weighted optima of ordered boxes with unrelated weights: at most four breaks per edit, over all boxes. -/
def GainStmt : Prop := ∀ (d : ℕ) (w w' : Word), Edits d w w' → ∀ js : List (Box × (ℕ → ℤ)),
  (∀ j ∈ js, j.1.Good) → (js.map Prod.fst).Pairwise Box.Before →
  (js.map fun j => breaks (fun x => gain (T w') j.2 j.1 x - gain (T w) j.2 j.1 x) j.1.x0 j.1.x1).sum ≤ 4 * d

/-! ### Part 3: certificates -/

/-- Two pairs of best paths, constancy between them in every child, and agreement at the corners give constancy. -/
def CertStmt : Prop := ∀ (k : ℕ) (A A₀ : ℕ → ℕ → ℕ → ℤ) (C C₀ : ℕ → ℕ → ℤ) (b : Box) (p p' q q' : ℕ → ℕ) (c : ℤ),
  (∀ t < k, IsTransfer (A t) ∧ IsTransfer (A₀ t)) → Joins A k C → Joins A₀ k C₀ → b.Good →
  IsOpt A k C p b.x0 b.z0 → IsOpt A k C p' b.x1 b.z1 → IsOpt A₀ k C₀ q b.x0 b.z0 → IsOpt A₀ k C₀ q' b.x1 b.z1 →
  (∀ t ≤ k, p t ≤ p' t ∧ q t ≤ q' t) →
  (∀ t < k, (∃ e, Const (fun x z => A t x z - A₀ t x z) ⟨p t, p' t, p (t + 1), p' (t + 1)⟩ e) ∧
    ∃ e, Const (fun x z => A t x z - A₀ t x z) ⟨q t, q' t, q (t + 1), q' (t + 1)⟩ e) →
  C b.x0 b.z0 - C₀ b.x0 b.z0 = c → C b.x1 b.z1 - C₀ b.x1 b.z1 = c →
  ((∀ t ≤ k, max (p t) (q t) ≤ min (p' t) (q' t)) ∨
    (C b.x0 b.z1 - C₀ b.x0 b.z1 = c ∧ C b.x1 b.z0 - C₀ b.x1 b.z0 = c)) →
  Const (fun x z => C x z - C₀ x z) b c

/-- If the two pairs of paths miss each other at some boundary, every pair of the box is feasible. -/
def ApartStmt : Prop := ∀ (k : ℕ) (b : Box) (p p' q q' : ℕ → ℕ),
  IsPath k p b.x0 b.z0 → IsPath k p' b.x1 b.z1 → IsPath k q b.x0 b.z0 → IsPath k q' b.x1 b.z1 →
  (∀ t ≤ k, p t ≤ p' t ∧ q t ≤ q' t) → (∃ t ≤ k, min (p' t) (q' t) < max (p t) (q t)) → b.x1 ≤ b.z0

/-- The same with a weighted end: agreement at the first and the last start is enough. -/
def CertWStmt : Prop := ∀ (k : ℕ) (A A₀ : ℕ → ℕ → ℕ → ℤ) (C C₀ : ℕ → ℕ → ℤ) (β : ℕ → ℤ) (b : Box) (p p' q q' : ℕ → ℕ) (c : ℤ),
  (∀ t < k, IsTransfer (A t) ∧ IsTransfer (A₀ t)) → Joins A k C → Joins A₀ k C₀ → b.Good →
  IsOptW A k C β b p b.x0 → IsOptW A k C β b p' b.x1 → IsOptW A₀ k C₀ β b q b.x0 → IsOptW A₀ k C₀ β b q' b.x1 →
  (∀ t ≤ k, p t ≤ p' t ∧ q t ≤ q' t) →
  (∀ t < k, (∃ e, Const (fun x z => A t x z - A₀ t x z) ⟨p t, p' t, p (t + 1), p' (t + 1)⟩ e) ∧
    ∃ e, Const (fun x z => A t x z - A₀ t x z) ⟨q t, q' t, q (t + 1), q' (t + 1)⟩ e) →
  gain C β b b.x0 - gain C₀ β b b.x0 = c → gain C β b b.x1 - gain C₀ β b b.x1 = c →
  ∀ x, b.x0 ≤ x → x ≤ b.x1 → gain C β b x - gain C₀ β b x = c

/-! ### Part 4: canonical paths and the change of weights (4, 5) -/

/-- Canonical paths of ordered requests are ordered at every boundary; the two requests may have unrelated weights. -/
def CanonMonoStmt : Prop := ∀ (k : ℕ) (A : ℕ → ℕ → ℕ → ℤ) (P : ℕ → ℕ → ℕ → ℤ) (β β' : ℕ → ℤ) (b b' : Box)
    (p p' : ℕ → ℕ) (x x' : ℕ),
  1 ≤ k → (∀ t < k, IsTransfer (A t)) → (∀ t, 1 ≤ t → t ≤ k → IsTransfer (P t) ∧ Joins A t (P t)) → b.Good → b'.Good →
  ((b = b' ∧ β = β') ∨ b.Before b') → b.x0 ≤ x → x ≤ b.x1 → b'.x0 ≤ x' → x' ≤ b'.x1 → x ≤ x' →
  Canon A k P β b p x → Canon A k P β' b' p' x' → ∀ t ≤ k, p t ≤ p' t

/-- The best end in an interval `[lo, hi]` against the best end anywhere up to `y`: nondecreasing in the start while the
unrestricted least winner is left of the interval, nonincreasing from then on. -/
def ConvertStmt : Prop := ∀ (A B : ℕ → ℕ → ℤ) (lo hi y x x' m m' : ℕ),
  IsTransfer A → IsTransfer B → lo ≤ hi → hi ≤ y → x ≤ x' → x' ≤ hi →
  IsLeast (fun z => A x z + B z y) x y m → IsLeast (fun z => A x' z + B z y) x' y m' →
  let r := fun x => opt (fun z => A x z + B z y) (max x lo) hi - opt (fun z => A x z + B z y) x y
  m ≤ m' ∧ (m' < lo → r x ≤ r x') ∧ (lo ≤ m → r x' ≤ r x)

/-! ### Part 6: from a snapshot structure to the dynamic structure -/

/-- The subpolynomial factor `2^(c √(log n · log log n))`. -/
def Phi (c n : ℕ) : ℕ := 2 ^ (c * Nat.sqrt (lg n * lg (lg n)))

/-- `Phi` is `n^{o(1)}`. -/
def PhiStmt : Prop := ∀ (c : ℕ) (ε : ℝ), 0 < ε → ∃ K : ℝ, ∀ n : ℕ, (Phi c n : ℝ) ≤ K * ((n : ℝ) + 1) ^ ε

end RangeLIS.Corridor
