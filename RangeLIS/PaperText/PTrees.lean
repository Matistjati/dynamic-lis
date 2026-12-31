import RangeLIS.PaperText.PMonge

/-!
# The two trees of a layer

* `Heights`: the array of the heights; `marks_of`: the three searches of the program find what `Marks` says.
* `reads_low`, `reads_high`: the readers `srcLow`, `srcHigh` are right for the two sublists (`half_low`, `half_high`), at the price of one search and one read of a leg.
* `Trees`: what is known of the trees since their build at the points `P₀`; **`startT_does`**: "Thus a build costs `O~(1+k+H)`."
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.Pick

open RangeLIS.Steps RangeLIS.BelowHalf.Ord RangeLIS.BelowHalf.Sel
open RangeLIS.PaperText.E (OnePer Anti ch len)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (first last first_iff last_iff first_range last_range first_cost_le last_cost_le Cheap)

variable {σ : Type} {q : PickBox} {L : PickLegs σ} {a b : ℤ} {k H κ : ℕ} {p : ℤ → E.Pt} {P : Finset E.Pt} {s : σ} {ys : Array ℤ}

/-- The array has the heights of the pivots. -/
structure Heights (k : ℕ) (p : ℤ → E.Pt) (ys : Array ℤ) : Prop where
  size : ys.size = k
  get : ∀ i : ℕ, i < k → ys.getD i 0 = hgt p i

theorem Heights.at (h : Heights k p ys) {i : ℤ} (h1 : 0 ≤ i) (h2 : i < k) : ys.getD i.toNat 0 = hgt p i := by
  have := h.get i.toNat (by omega)
  rwa [Int.toNat_of_nonneg h1] at this

/-- the first pivot with height `≥ w` -/
def firstAt (ys : Array ℤ) (w : ℤ) : Steps ℤ := first 0 ((ys.size : ℤ) - 1) fun i => return decide (w ≤ ys.getD i.toNat 0)

/-- the last pivot with height `≤ z` -/
def lastAt (ys : Array ℤ) (z : ℤ) : Steps ℤ := last 0 ((ys.size : ℤ) - 1) fun i => return decide (ys.getD i.toNat 0 ≤ z)

/-- one search -/
def look (n : ℕ) : ℕ := lg (2 * n) * (0 + 1) + 1

section
variable (hq : PickLayer q a b k p) (hy : Heights k p ys)
include hq hy

theorem firstAt_does (w : ℤ) : (0 ≤ (firstAt ys w).val ∧ (firstAt ys w).val ≤ k) ∧ (∀ i : ℤ, 0 ≤ i → i < k → (w ≤ hgt p i ↔ (firstAt ys w).val ≤ i)) ∧ (firstAt ys w).cost ≤ look q.n := by
  have hs := hy.size
  refine ⟨?_, fun i h1 h2 => ?_, first_cost_le (by have := size_le hq; omega) fun i _ _ => le_rfl⟩
  · have := first_range (fun i => (return decide (w ≤ ys.getD i.toNat 0) : Steps Bool)) (show (0 : ℤ) ≤ (ys.size : ℤ) - 1 + 1 by omega)
    unfold firstAt; omega
  · unfold firstAt
    rw [← first_iff (fun i j c1 c2 c3 h => ?_) h1 (by omega)]
    · simp only [val_pure, decide_eq_true_eq, hy.at h1 h2]
    · simp only [val_pure, decide_eq_true_eq, hy.at c1 (by omega), hy.at (c1.trans c2) (by omega)] at h ⊢
      exact h.trans (hgt_le hq c1 c2 (by omega))

theorem lastAt_does (z : ℤ) : (-1 ≤ (lastAt ys z).val ∧ (lastAt ys z).val ≤ k - 1) ∧ (∀ i : ℤ, 0 ≤ i → i < k → (hgt p i ≤ z ↔ i ≤ (lastAt ys z).val)) ∧ (lastAt ys z).cost ≤ look q.n := by
  have hs := hy.size
  refine ⟨?_, fun i h1 h2 => ?_, last_cost_le (by have := size_le hq; omega) fun i _ _ => le_rfl⟩
  · have := last_range (fun i => (return decide (ys.getD i.toNat 0 ≤ z) : Steps Bool)) (show (0 : ℤ) ≤ (ys.size : ℤ) - 1 + 1 by omega)
    unfold lastAt; omega
  · unfold lastAt
    rw [← last_iff (fun i j c1 c2 c3 h => ?_) h1 (by omega)]
    · simp only [val_pure, decide_eq_true_eq, hy.at h1 h2]
    · simp only [val_pure, decide_eq_true_eq, hy.at c1 (by omega), hy.at (c1.trans c2) (by omega)] at h ⊢
      exact (hgt_le hq c1 c2 (by omega)).trans h

theorem marks_of : Marks q k p (firstAt ys q.z1).val (fun x => (firstAt ys x).val) fun z => (lastAt ys z).val where
  mid_in := (firstAt_does hq hy _).1
  mid := (firstAt_does hq hy _).2.1
  lo_in x := (firstAt_does hq hy x).1
  lo x := (firstAt_does hq hy x).2.1
  hi_in z := (lastAt_does hq hy z).1
  hi z := (lastAt_does hq hy z).2.1

end

/-- a read of a leg, with the number of the pivot as an integer -/
theorem PickReads_at (h : PickReads L κ q a b k p s P) {i : ℤ} (h1 : 0 ≤ i) (h2 : i < k) :
    (∀ x, q.x1 ≤ x → x ≤ hgt p i → (L.F s i.toNat x).val = fL a p P i x ∧ (L.F s i.toNat x).cost ≤ κ) ∧
      ∀ z, hgt p i ≤ z → z ≤ q.z2 → (L.B s i.toNat z).val = bL b p P i z ∧ (L.B s i.toNat z).cost ≤ κ := by
  have := h i.toNat (by omega)
  rw [Int.toNat_of_nonneg h1] at this
  exact this

/-- one read of a reader of `srcLow` or `srcHigh` -/
def one (n κ : ℕ) : ℕ := κ + look n

section
variable (hq : PickLayer q a b k p) (hy : Heights k p ys) (hr : PickReads L κ q a b k p s P)
include hq hy hr

theorem reads_low : (srcLow q L ys s).Reads (one q.n κ) (frameLow q (firstAt ys q.z1).val) (lowF q a p P (firstAt ys q.z1).val fun x => (firstAt ys x).val)
    (lowM q b p P (firstAt ys q.z1).val) (fun x => (firstAt ys x).val) fun _ => q.z1 where
  F x i h := by
    obtain ⟨a1, a2, a3⟩ := h
    have m := marks_of hq hy; have := m.mid_in
    obtain ⟨e, c⟩ := (PickReads_at hr a2.1 (by omega)).1 x a1.1 ((m.lo x i a2.1 (by omega)).2 a3)
    exact ⟨e, c.trans (Nat.le_add_right _ _)⟩
  M i z h := by
    obtain ⟨a1, a2⟩ := h
    have m := marks_of hq hy; have := m.mid_in
    have c := (m.mid i a1.1 (by omega)).not.2 (by omega)
    obtain ⟨e, c⟩ := (PickReads_at hr a1.1 (by omega)).2 z (by omega) a2.2
    exact ⟨e, c.trans (Nat.le_add_right _ _)⟩
  low x _ _ := ⟨rfl, (firstAt_does hq hy x).2.2.trans (Nat.le_add_left _ _)⟩
  adm _ _ _ := ⟨rfl, Nat.zero_le _⟩

theorem reads_high : (srcHigh q L ys s).Reads (one q.n κ) (frameHigh q ys.size (firstAt ys q.z1).val) (highF q b k p P (firstAt ys q.z1).val fun z => (lastAt ys z).val)
    (highM q a k p P (firstAt ys q.z1).val) (fun z => -(lastAt ys (-z)).val) fun _ => -q.x2 where
  F z i h := by
    obtain ⟨a1, a2, a3⟩ := h
    beta_reduce at a3
    have m := marks_of hq hy; have := m.mid_in
    obtain ⟨e, c⟩ := (PickReads_at hr (i := -i) (by omega) (by omega)).2 (-z) ((m.hi (-z) (-i) (by omega) (by omega)).2 (by omega)) (by omega)
    exact ⟨e, c.trans (Nat.le_add_right _ _)⟩
  M i x h := by
    obtain ⟨a1, a2⟩ := h
    have m := marks_of hq hy; have := m.mid_in; have := hq.order
    have c := (m.mid (-i) (by omega) (by omega)).2 (by omega)
    obtain ⟨e, c⟩ := (PickReads_at hr (i := -i) (by omega) (by omega)).1 (-x) (by omega) (by omega)
    exact ⟨e, c.trans (Nat.le_add_right _ _)⟩
  low z _ _ := ⟨rfl, by
    have := (lastAt_does hq hy (-z)).2.2
    exact (show ((srcHigh q L ys s).low z).cost ≤ look q.n by simpa [srcHigh, lastAt] using this).trans (Nat.le_add_left _ _)⟩
  adm _ _ _ := ⟨rfl, Nat.zero_le _⟩

end

/-- **The trees since their build**, at the points `P₀`: the saved legs are right for `P₀`, and both trees answer right for the scores of `P₀`. -/
structure Trees (q : PickBox) (L : PickLegs σ) (κ : ℕ) (a b : ℤ) (k : ℕ) (p : ℤ → E.Pt) (ys : Array ℤ) (U : ℕ) (P₀ : Finset E.Pt) (B : Big σ) : Prop where
  low : HalfOk (srcLow q L ys B.old) (frameLow q (firstAt ys q.z1).val) (lowF q a p P₀ (firstAt ys q.z1).val fun x => (firstAt ys x).val) (lowM q b p P₀ (firstAt ys q.z1).val) U B.low
  high : HalfOk (srcHigh q L ys B.old) (frameHigh q ys.size (firstAt ys q.z1).val) (highF q b k p P₀ (firstAt ys q.z1).val fun z => (lastAt ys z).val)
    (highM q a k p P₀ (firstAt ys q.z1).val) U B.high

/-- **The two trees**: "a build costs `O~(1+k+H)`", and then every question about the scores of the build has its price. -/
theorem startT_does {R : Price} (hR : SelGood R) (hq : PickLayer q a b k p) (hy : Heights k p ys) (hP : OnePer P) (hH : len P ≤ H) (hr : PickReads L κ q a b k p s P) :
    let r := startT q L ys (firstAt ys q.z1).val s
    (r.val.log = [] ∧ r.val.num = 0) ∧ Trees q L κ a b k p ys (R.unit (2 * q.n) (one q.n κ)) P r.val ∧ r.cost ≤ 2 * (R.unit (2 * q.n) (one q.n κ) + 1) * (1 + k + H) := by
  have m := marks_of hq hy
  have hk := size_le hq
  have o := hq.order; have w := hq.keys; have hs := hy.size; have c := m.mid_in
  obtain ⟨l1, l2⟩ := halfT_does (n := 2 * q.n) (k := k) hR (half_low hq hP hH m) (reads_low hq hy hr) (by simp only [frameLow]; push_cast; omega) (by simp only [frameLow]; omega)
    (by simp only [frameLow]; push_cast; omega) (by simp only [frameLow]; omega)
  have hh := half_high hq hP hH m
  have rh := reads_high hq hy hr
  rw [hs] at rh
  obtain ⟨h1, h2⟩ := halfT_does (n := 2 * q.n) (k := k) hR hh rh (by simp only [frameHigh]; push_cast; omega) (by simp only [frameHigh]; omega)
    (by simp only [frameHigh]; push_cast; omega) (by simp only [frameHigh]; omega)
  simp only [startT, val_bind, cost_bind, val_pure, cost_pure, hs]
  refine ⟨⟨trivial, trivial⟩, ⟨l1, by rw [hs]; exact h1⟩, ?_⟩
  rw [mul_assoc, two_mul]; omega

end RangeLIS.PaperText.Below.Pick
