import RangeLIS.Curve.USFamDefs
import RangeLIS.Curve.USSide
import RangeLIS.Curve.USClip
import RangeLIS.Curve.IKit

/-!
# The incoming family at one term: what the solvers may assume

**Paper:** `lem:joint`, `lem:layer-solvers`.

`Fam.Ok`: clips that do not decrease, increasing differences, terminal steps zero or one.  Here for a term with the sites `r₁ … r₂` and the family continued below its clips:

* `steep_rising`, `steep_reads`, `steep_bent`: the hypotheses of R2 and of a birth with clips (`Bent`);
* `local_change`: a change of the family by intervals changes the normalized weights by the intervals of `localize`, and by nothing if no interval begins or ends between two sites.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.Curve.Ind (Fam Lent)

variable {φ : Fam} {I : Ind.Place} {n S π κ : ℕ} {Λ : ℤ}

/-- The family of a period, continued. -/
abbrev cont (φ : Fam) (Λ : ℤ) (π : ℕ) : Mat := High.low φ.lo Λ (φ.f π)

theorem fam_feas {i x e : ℤ} : (φ.shape e).Feas i x ↔ (φ.n₀ ≤ i ∧ i ≤ φ.n₁) ∧ φ.lo i ≤ x ∧ x ≤ e := by
  simp only [Fam.shape, Shape.Feas, Shape.Row, Shape.Col]
  omega

/-- The steps add up. -/
theorem fam_steps (h : φ.Ok I n S π) {i : ℤ} (hi : φ.n₀ ≤ i ∧ i ≤ φ.n₁) {x y : ℤ} (h1 : φ.lo i ≤ x) (h2 : x ≤ y) (h3 : y ≤ I.e) : φ.f π i x ≤ φ.f π i y ∧ φ.f π i y - φ.f π i x ≤ y - x := by
  induction y, h2 using Int.leInduction with
  | base => exact ⟨le_rfl, by omega⟩
  | succ y hy ih =>
    have a := ih (by omega)
    have b := h.steps i y (fam_feas.2 ⟨hi, h1.trans hy, by omega⟩) (fam_feas.2 ⟨hi, by omega, h3⟩)
    omega

theorem steep_reads {q : Lent} {W : Ind.Truth} (hq : q.Right φ W I κ π) (h : φ.Ok I n S π) {i x : ℤ} (hi : φ.n₀ ≤ i ∧ i ≤ φ.n₁) (hx : x ≤ I.e) :
    (steepT q.low Λ (q.read π) i x).val = cont φ Λ π i x ∧ (steepT q.low Λ (q.read π) i x).cost ≤ 2 * κ := by
  obtain ⟨l1, l2⟩ := hq.low i hi.1 hi.2
  have c := (h.clip i i hi.1 le_rfl hi.2)
  simp only [steepT, val_bind, cost_bind, l1, cont, High.low]
  by_cases k : x < φ.lo i
  · obtain ⟨a, b⟩ := hq.read i (φ.lo i) (fam_feas.2 ⟨hi, le_rfl, c.2.2⟩)
    simp only [if_pos k, val_bind, val_pure, cost_bind, cost_pure, a]
    exact ⟨trivial, by omega⟩
  · obtain ⟨a, b⟩ := hq.read i x (fam_feas.2 ⟨hi, not_lt.1 k, hx⟩)
    simp only [if_neg k]
    exact ⟨a, by omega⟩

theorem steep_rising (h : φ.Ok I n S π) (hΛ : 1 ≤ Λ) {r₁ r₂ : ℤ} (hr : r₂ ≤ I.e) : Rising (full φ.n₀ φ.n₁ r₁ r₂) (cont φ Λ π) := by
  have R := High.low_rising (c := r₁) (l := φ.lo) (Λ := Λ) (M := φ.f π) (a := φ.n₀) (b := φ.n₁) (d := I.e) (fun s t h1 h2 h3 => (h.clip s t h1 h2 h3).2.1) h.rises (fun s x h1 h2 h3 h4 => by
      have := (fam_steps h ⟨h1, h2⟩ h3 (show x ≤ x + 1 by omega) (by omega)).2; omega) fun s h1 h2 => (h.clip s s h1 le_rfl h2).2.2
  rw [rising_full] at R ⊢
  exact fun s t j k h1 h2 h3 h4 h5 h6 => R s t j k h1 h2 h3 h4 h5 (h6.trans hr)

/-- **The weights of a term are bent at their clip.**  `N`: more than every score. -/
theorem steep_bent (h : φ.Ok I n S π) {r₁ r₂ L N : ℤ} (hr : r₁ ≤ r₂ ∧ r₂ ≤ I.e) (hN : 0 ≤ N) (h1 : r₂ - r₁ + N < L) (h2 : L + N < Λ) {i : ℤ} (hi : φ.n₀ ≤ i ∧ i ≤ φ.n₁) (x₀ : ℤ) :
    Bent r₁ r₂ (termClip r₁ r₂ (φ.lo i)) Λ L N (rooted x₀ (cont φ Λ π) i) := by
  have c := h.clip i i hi.1 le_rfl hi.2
  have low_at : ∀ x, x ≤ φ.lo i → cont φ Λ π i x = φ.f π i (φ.lo i) - Λ * (φ.lo i - x) := fun x hx => by
    simp only [cont, High.low]
    split_ifs with k
    · rfl
    · rw [show x = φ.lo i by omega]; ring
  have high_at : ∀ x, φ.lo i ≤ x → cont φ Λ π i x = φ.f π i x := fun x hx => by simp only [cont, High.low]; rw [if_neg (not_lt.2 hx)]
  unfold termClip
  refine ⟨⟨le_max_left _ _, max_le hr.1 (min_le_right _ _)⟩, fun x x1 x2 => ?_, fun x y x1 x2 x3 => ?_, h2, hN⟩
  · have k : max r₁ (min (φ.lo i) r₂) = min (φ.lo i) r₂ := max_eq_right (by by_contra k; rw [max_eq_left (by omega)] at x2; omega)
    rw [k] at x2 ⊢
    have m := min_le_left (φ.lo i) r₂
    simp only [rooted, low_at x (by omega), low_at _ m]
    ring
  · by_cases k : φ.lo i ≤ r₂
    · have l : φ.lo i ≤ x := by rw [min_eq_left k] at x1; exact (le_max_right _ _).trans x1
      have := fam_steps h hi l x2 (x3.trans hr.2)
      simp only [rooted, high_at x l, high_at y (l.trans x2)]
      have := (le_max_left r₁ (min (φ.lo i) r₂)).trans x1
      omega
    · rw [min_eq_right (by omega), max_eq_right hr.1] at x1
      have e : x = y := by omega
      subst e
      omega

theorem termClip_mono (h : φ.Ok I n S π) {r₁ r₂ i k : ℤ} (h1 : φ.n₀ ≤ i) (h2 : i ≤ k) (h3 : k ≤ φ.n₁) : termClip r₁ r₂ (φ.lo i) ≤ termClip r₁ r₂ (φ.lo k) :=
  max_le_max le_rfl (min_le_min (h.clip i k h1 h2 h3).2.1 le_rfl)

/-! ### Changes of the family -/

/-- A change begins or ends between two sites of the term (`touch`). -/
def Cuts (r₁ r₂ : ℤ) (u : Shift) : Prop := (r₁ < u.2.1 ∧ u.2.1 ≤ r₂) ∨ (r₁ ≤ u.2.2.1 ∧ u.2.2.1 < r₂)

instance (r₁ r₂ : ℤ) (u : Shift) : Decidable (Cuts r₁ r₂ u) := by unfold Cuts; infer_instance

/-- The value of one change at `x`. -/
def oneShift (u : Shift) (i x : ℤ) : ℤ := if u.1 = i ∧ u.2.1 ≤ x ∧ x ≤ u.2.2.1 then u.2.2.2 else 0

theorem nameLine_cons (u : Shift) (L : List Shift) (i x : ℤ) : nameLine (u :: L) i x = oneShift u i x + nameLine L i x := by
  simp only [nameLine, List.map_cons, List.sum_cons, oneShift]

/-- **One change**: at the usable sites `max x l` against the first one. -/
theorem localize_spec {r₁ r₂ l i x : ℤ} (u : Shift) (h1 : r₁ ≤ x) (h2 : x ≤ r₂) :
    oneShift u i (max x l) - oneShift u i (max r₁ l) = (((localize r₁ r₂ l u).toList.map fun v => oneShift v i x).sum) ∧ (¬ Cuts r₁ r₂ u → oneShift u i (max x l) - oneShift u i (max r₁ l) = 0) := by
  obtain ⟨a, y, y', δ⟩ := u
  have m1 : r₁ ≤ max r₁ l := le_max_left _ _
  have m2 : l ≤ max r₁ l := le_max_right _ _
  have m3 : max x l = x ∨ max x l = l ∧ x ≤ l := by omega
  have m4 : max r₁ l = r₁ ∨ max r₁ l = l ∧ r₁ ≤ l := by omega
  have m5 : l ≤ max x l := le_max_right _ _
  have m6 : x ≤ max x l := le_max_left _ _
  unfold localize Cuts
  simp only
  by_cases e : a = i
  · by_cases c : max r₁ l < y
    · simp only [if_pos c, Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, oneShift, e, true_and, add_zero]
      constructor
      · split_ifs <;> omega
      · intro n; split_ifs <;> omega
    · by_cases c' : max r₁ l ≤ y'
      · simp only [if_neg c, if_pos c', Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, oneShift, e, true_and, add_zero]
        constructor
        · split_ifs <;> omega
        · intro n; split_ifs <;> omega
      · simp only [if_neg c, if_neg c', Option.toList_none, List.map_nil, List.sum_nil, oneShift, e, true_and]
        constructor
        · split_ifs <;> omega
        · intro n; split_ifs <;> omega
  · split_ifs <;> simp [oneShift, e]

/-- **The changes of one term**: those that cut it, as intervals of the normalized weights. -/
def localOf (lo : ℤ → ℤ) (r₁ r₂ : ℤ) (L : List Shift) : List Shift := L.flatMap fun u => (localize r₁ r₂ (lo u.1) u).toList

theorem localOf_line (lo : ℤ → ℤ) {r₁ r₂ i x : ℤ} (h1 : r₁ ≤ x) (h2 : x ≤ r₂) (L : List Shift) :
    nameLine (localOf lo r₁ r₂ (L.filter fun u => decide (Cuts r₁ r₂ u))) i x = nameLine L i (max x (lo i)) - nameLine L i (max r₁ (lo i)) := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    rw [nameLine_cons, nameLine_cons]
    have same : oneShift u i (max x (lo u.1)) = oneShift u i (max x (lo i)) ∧ oneShift u i (max r₁ (lo u.1)) = oneShift u i (max r₁ (lo i)) := by
      by_cases e : u.1 = i
      · rw [e]; exact ⟨rfl, rfl⟩
      · simp [oneShift, e]
    obtain ⟨s1, s2⟩ := localize_spec (i := i) (l := lo u.1) u h1 h2
    rw [same.1, same.2] at s1 s2
    by_cases c : Cuts r₁ r₂ u
    · rw [List.filter_cons_of_pos (by simpa using c)]
      have : nameLine (localOf lo r₁ r₂ (u :: L.filter fun u => decide (Cuts r₁ r₂ u))) i x = ((localize r₁ r₂ (lo u.1) u).toList.map fun v => oneShift v i x).sum + nameLine (localOf lo r₁ r₂ (L.filter fun u => decide (Cuts r₁ r₂ u))) i x := by
        simp only [localOf, List.flatMap_cons, nameLine, List.map_append, List.sum_append, oneShift]
      rw [this, ih, ← s1]; ring
    · rw [List.filter_cons_of_neg (by simpa using c), ih]
      have := s2 c
      omega

/-- **A new family at one term** (R5, B5). -/
theorem local_change {f f' : Mat} {lo : ℤ → ℤ} {L : List Shift} {r₁ r₂ e i x : ℤ} (hf : ∀ y, lo i ≤ y → y ≤ e → f' i y = f i y + nameLine L i y) (he : r₂ ≤ e) (hl : lo i ≤ e) (h1 : r₁ ≤ x) (h2 : x ≤ r₂) :
    rooted r₁ (High.low lo Λ f') i x = rooted r₁ (High.low lo Λ f) i x + nameLine (localOf lo r₁ r₂ (L.filter fun u => decide (Cuts r₁ r₂ u))) i x := by
  have at_ : ∀ y, y ≤ e → High.low lo Λ f' i y = High.low lo Λ f i y + nameLine L i (max y (lo i)) := fun y hy => by
    unfold High.low
    split_ifs with c
    · rw [max_eq_right c.le, hf (lo i) le_rfl hl]; ring
    · rw [max_eq_left (not_lt.1 c), hf y (not_lt.1 c) hy]
  rw [localOf_line lo h1 h2]
  simp only [rooted]
  rw [at_ x (h2.trans he), at_ r₁ ((h1.trans h2).trans he)]
  ring

end RangeLIS.Curve.Quest
