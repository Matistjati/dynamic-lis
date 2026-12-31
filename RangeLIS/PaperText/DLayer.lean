import RangeLIS.PaperText.DLegs
import RangeLIS.PaperText.DExist

/-!
# `lem:layer`: the structure for the legs of a layer

* `lem_layer_ii`: property (ii), "a local event … returns for each `i` the interval where `b_i` changes" (what the
  procedure computes, in every strip and at the end);
* `lem_layer_i`: property (i), "a value is a stored value plus a sum over a search tree";
* `lem_layer_time`: the arithmetic of the time bounds;
* `first_leg_turn`: "The first legs are second legs in the block that is turned by 180 degrees".
-/

namespace RangeLIS.PaperText

open Legs

variable {M Y r : ℕ} {p : Fin r → Pair} {P₀ P : Finset Pair} {S g : ℕ} {Γ : ℕ → Staircase M Y} {c : Pair}

/-- A point that is not relevant changes no second leg. -/
theorem layer_not_relevant (h : ¬ Relevant p c) (i : Fin r) (v : Pair) : ch (insert c P) (p i) v = ch P (p i) v := by
  by_contra hne
  exact h ⟨i, (Gain.dom hne).1⟩

/-- `(M,z)` is the vertex number `z` of `Γ_g`. -/
theorem top_vertex (hΓ : LayerStairs p P₀ S g Γ) {z : ℕ} (hz : z ≤ Y) : Γ g z = ((M : ℤ), (z : ℤ)) := by
  have hv : IsVertex M Y ((M : ℤ), (z : ℤ)) := ⟨by simp, le_rfl, by simp, by simp only; omega⟩
  have h := (under_iff_diag (s := z) (by omega) (by simp only)).mp (under_top hΓ hv)
  have h1 := (Γ g).vert (show z ≤ M + Y by omega)
  have h2 := (Γ g).diag (show z ≤ M + Y by omega)
  have h3 := h.1; have h4 := h.2
  have h5 := h1.2.1
  exact Prod.ext (by simp only at *; omega) (by simp only at *; omega)

/-- **lem:layer (ii)**, what is computed.  The point `c` lies in strip `ν₀` and appears or disappears (`P` is the set
without `c`).  In the strips before `ν₀` nothing changes; after strip `ν₀ + k` the interval `H_i` of the procedure is
the set of the columns where `d_{ν₀+k}(i,·)` changes; and at the end it is the set of the `z` where `b_i` changes.
Difference: none for the results.  (A search is the function `first`; the time of the procedure is not modelled.) -/
theorem lem_layer_ii (hp : Pivots M Y p) (h₀ : PointSet M Y P₀) (hΓ : LayerStairs p P₀ S g Γ)
    (hc : c ∉ P) (hP : PointSet M Y (insert c P)) {ν₀ : ℕ} (hν : 1 ≤ ν₀) (hν' : ν₀ ≤ g)
    (hcs : c ∈ strip p Γ (insert c P) ν₀) {r₀ r₁ : ℕ → ℕ}
    (hr : IsRows (Γ (ν₀ - 1)) (Γ ν₀) (strip p Γ P ν₀) c r₀ r₁) (i : Fin r) :
    (∀ ν < ν₀, ∀ s ≤ M + Y, dd p Γ (insert c P) ν i s = dd p Γ P ν i s) ∧
    (∀ k, ν₀ + k ≤ g → ∀ t ≤ M + Y, p i ≤ Γ (ν₀ + k) t →
      (dd p Γ (insert c P) (ν₀ + k) i t ≠ dd p Γ P (ν₀ + k) i t ↔
        (legsH p Γ P c r₀ r₁ ν₀ k i).1 ≤ t ∧ t ≤ (legsH p Γ P c r₀ r₁ ν₀ k i).2)) ∧
    ∀ z : ℕ, (p i).2 ≤ z → z ≤ Y →
      (secondLeg (M := M) p (insert c P) i z ≠ secondLeg (M := M) p P i z ↔
        (legsH p Γ P c r₀ r₁ ν₀ (g - ν₀) i).1 ≤ z ∧ z ≤ (legsH p Γ P c r₀ r₁ ν₀ (g - ν₀) i).2) := by
  have main : ∀ k, ν₀ + k ≤ g → ∀ t ≤ M + Y, p i ≤ Γ (ν₀ + k) t →
      (dd p Γ (insert c P) (ν₀ + k) i t ≠ dd p Γ P (ν₀ + k) i t ↔
        (legsH p Γ P c r₀ r₁ ν₀ k i).1 ≤ t ∧ t ≤ (legsH p Γ P c r₀ r₁ ν₀ k i).2) := by
    intro k
    induction k with
    | zero => intro _ t ht hpt; exact layer_first hp h₀ hc hP hΓ hν' hcs hr i ht hpt
    | succ k ih =>
      intro hk t ht hpt
      exact layer_later hp h₀ hP hΓ hν hν' hcs r₀ r₁ i hk (ih (by omega)) ht hpt
  refine ⟨fun ν hν s hs => layer_before hp h₀ hΓ hν' hcs hν i hs, main, fun z hz hzY => ?_⟩
  have h := main (g - ν₀) (by omega) z (by omega)
  rw [show ν₀ + (g - ν₀) = g by omega] at h
  unfold dd at h
  rw [top_vertex hΓ hzY] at h
  exact h ⟨(hp.vert i).2.1, hz⟩

/-- The sign of the change: `+1` when `c` appears, so `-1` when it disappears. -/
theorem layer_sign (ν : ℕ) (i : Fin r) (t : ℕ) (h : dd p Γ (insert c P) ν i t ≠ dd p Γ P ν i t) :
    dd p Γ (insert c P) ν i t = dd p Γ P ν i t + 1 := Gain.eq h

/-- **lem:layer (i)**, what is stored: "We store `d_ν(i,s)` as the value at the build plus a sum of `±1` for the
intervals on which it has changed since then."  `Q j` is the set of points after `j` events, `x j` the interval that
event `j` returned for `(i,ν)`, and `e j = ±1`. -/
theorem lem_layer_i (Q : ℕ → Finset Pair) (x : ℕ → ℕ × ℕ) (e : ℕ → ℤ) (ν : ℕ) (i : Fin r) (t k : ℕ)
    (h : ∀ j < k, dd p Γ (Q (j + 1)) ν i t = dd p Γ (Q j) ν i t + if (x j).1 ≤ t ∧ t ≤ (x j).2 then e j else 0) :
    dd p Γ (Q k) ν i t = dd p Γ (Q 0) ν i t +
      ∑ j ∈ Finset.range k, if (x j).1 ≤ t ∧ t ≤ (x j).2 then e j else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, h k (by omega), ih fun j hj => h j (by omega)]
    ring

/-- `g = max(1,⌈Λ/S⌉) = O(1+D/S)`: with `Λ ≤ 800D` there are at most `1+800D/S` strips, and at most `1+m/S`, where
`m` is the number of the points of the window at the build. -/
theorem layer_strips (hΓ : LayerStairs p P₀ S g Γ) (hS : 1 ≤ S) :
    (g : ℚ) ≤ 1 + (len (rel p P₀) : ℚ) / S ∧ (g : ℚ) ≤ 1 + (P₀.card : ℚ) / S := by
  have hS' : (0 : ℚ) < S := by exact_mod_cast hS
  have h1 : (g : ℚ) ≤ 1 + (len (rel p P₀) : ℚ) / S := by
    have e := hΓ.g_eq
    rw [sup_rankIn] at e
    have h0 : (0 : ℚ) ≤ (len (rel p P₀) : ℚ) / S := by positivity
    rw [e]
    push_cast
    rw [max_le_iff]
    refine ⟨by linarith, ?_⟩
    have := (Nat.ceil_lt_add_one h0).le
    linarith
  refine ⟨h1, h1.trans ?_⟩
  have h2 : len (rel p P₀) ≤ P₀.card := by
    rw [len_le_iff]
    exact fun C hC _ => Finset.card_le_card (hC.trans (Finset.filter_subset _ _))
  have h3 : (len (rel p P₀) : ℚ) ≤ P₀.card := by exact_mod_cast h2
  have := div_le_div_of_nonneg_right h3 hS'.le
  linarith

/-- **lem:layer**, the sums of the times.  An event costs `S` for the matrix, `S+r` for the selector of strip `ν₀`,
and `1` for each of the `r·g` pairs `(i,ν)`; together at most `802·(S+(r+1)(1+D/S))`.  The build costs `m_ν+1` for each
strip, `1` for the empty search tree of each of the `g+1` staircases, and `m+r` for the static scores and the staircases;
together at most `5(m+1)` if `r ≤ m`.
Difference: this is a sum of the summands that the text names, not a theorem about steps (that is `lem_layer_printed`).
The search trees need *one tree for each `ν`*, "sorted by `i` and then by their ends".  The first version of the text had
one for each pair `(i,ν)` and did not count them; with `r ≤ m` and `g ≤ 1+m/S` alone they are too many (`many_pairs`), and
with `rD ≤ m_W` they are few enough (`pairs_linear`). -/
theorem lem_layer_time (hΓ : LayerStairs p P₀ S g Γ) (hS : 1 ≤ S) (D : ℕ) (hD : len (rel p P₀) ≤ 800 * D) :
    ((S : ℚ) + (S + r) + r * g ≤ 802 * (S + (r + 1) * (1 + (D : ℚ) / S))) ∧
    ∀ m : ℕ, P₀.card ≤ m → r ≤ m → ((m : ℚ) + g) + (g + 1) + (m + r) ≤ 5 * (m + 1) := by
  have hS' : (1 : ℚ) ≤ S := by exact_mod_cast hS
  obtain ⟨h1, h2⟩ := layer_strips hΓ hS
  have hq : (0 : ℚ) ≤ (D : ℚ) / S := by positivity
  have hr : (0 : ℚ) ≤ r := by positivity
  constructor
  · have h3 : (len (rel p P₀) : ℚ) / S ≤ 800 * ((D : ℚ) / S) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hD) (by linarith)
    have h4 : (g : ℚ) ≤ 1 + 800 * ((D : ℚ) / S) := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hr
    have h6 : (0 : ℚ) ≤ r * ((D : ℚ) / S) := by positivity
    nlinarith
  · intro m hm hrm
    have h3 : (P₀.card : ℚ) / S ≤ m := by
      have a : (P₀.card : ℚ) ≤ m := by exact_mod_cast hm
      exact (div_le_self (by positivity) hS').trans a
    have h4 : (r : ℚ) ≤ m := by exact_mod_cast hrm
    linarith

/-! ### The first legs -/

namespace Legs

/-- The turn of a point: `c` becomes `(M+1-c₁, Y+1-c₂)`. -/
def turnPt (M Y : ℕ) (c : Pair) : Pair := (M + 1 - c.1, Y + 1 - c.2)
/-- The turn of a vertex: `u` becomes `(M-u₁, Y-u₂)`. -/
def turnV (M Y : ℕ) (u : Pair) : Pair := (M - u.1, Y - u.2)

theorem turnPt_invol (c : Pair) : turnPt M Y (turnPt M Y c) = c := by
  unfold turnPt; exact Prod.ext (by simp only; ring) (by simp only; ring)

theorem turnPt_inj : Function.Injective (turnPt M Y) := fun a b h => by
  rw [← turnPt_invol (M := M) (Y := Y) a, h, turnPt_invol]

theorem len_turn_le (A : Finset Pair) : len A ≤ len (A.image (turnPt M Y)) := by
  rw [len_le_iff]
  intro C hC hc
  rw [← Finset.card_image_of_injective C (turnPt_inj (M := M) (Y := Y))]
  refine card_le_len (Finset.image_subset_image hC) ?_
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  have hab : a ≠ b := fun e => hxy (by rw [e])
  unfold turnPt
  rcases hc a ha b hb hab with h | h
  · right; exact ⟨by have := h.1; simp only; omega, by have := h.2; simp only; omega⟩
  · left; exact ⟨by have := h.1; simp only; omega, by have := h.2; simp only; omega⟩

theorem len_turn (A : Finset Pair) : len (A.image (turnPt M Y)) = len A := by
  apply le_antisymm _ (len_turn_le A)
  have := len_turn_le (M := M) (Y := Y) (A.image (turnPt M Y))
  rw [Finset.image_image] at this
  have e : (turnPt M Y ∘ turnPt M Y) = id := funext fun c => turnPt_invol c
  rwa [e, Finset.image_id] at this

/-- A score is the score between the turned vertices, in the other order. -/
theorem ch_turn (P : Finset Pair) (u v : Pair) :
    ch (P.image (turnPt M Y)) (turnV M Y v) (turnV M Y u) = ch P u v := by
  unfold ch
  have hiff : turnV M Y v ≤ turnV M Y u ↔ u ≤ v := by
    unfold turnV
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by simp only at h1; omega, by simp only at h2; omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨by simp only; omega, by simp only; omega⟩
  by_cases h : u ≤ v
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
    have : ((P.image (turnPt M Y)).filter fun c => turnV M Y v ≺ c ∧ c ≤ turnV M Y u) =
        (P.filter fun c => u ≺ c ∧ c ≤ v).image (turnPt M Y) := by
      rw [Finset.filter_image]
      congr 1
      apply Finset.filter_congr
      intro c _
      unfold turnV turnPt
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        simp only at h1 h2 h3 h4
        exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨⟨by simp only; omega, by simp only; omega⟩, by simp only; omega, by simp only; omega⟩
    rw [this, len_turn]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mp h'))]
    unfold turnV; simp only; omega

end Legs

/-- "The first legs are second legs in the block that is turned by 180 degrees: … and the order of the pivots is
reversed."  `a_i(x) = ch((0,x), p_i)` is the second leg of the turned pivot `i' = r-1-i` at `Y-x`.
Finding: in the turned block the pivots are the vertices `(M-p₁, Y-p₂)`, not points of the block. -/
theorem first_leg_turn (hp : Pivots M Y p) (hP : PointSet M Y P) :
    Pivots M Y (fun j => turnV M Y (p j.rev)) ∧ PointSet M Y (P.image (turnPt M Y)) ∧
    ∀ (i : Fin r) (x : ℤ), secondLeg (M := M) (fun j => turnV M Y (p j.rev)) (P.image (turnPt M Y)) i.rev (Y - x) =
      ch P (0, x) (p i) := by
  refine ⟨⟨fun j => ?_, fun i j hij => ?_⟩, ⟨?_, ?_, ?_, ?_⟩, fun i x => ?_⟩
  · obtain ⟨a, b, d, e⟩ := hp.vert j.rev
    exact ⟨by simp only [turnV]; omega, by simp only [turnV]; omega, by simp only [turnV]; omega,
      by simp only [turnV]; omega⟩
  · obtain ⟨a, b⟩ := hp.anti j.rev i.rev (Fin.rev_lt_rev.mpr hij)
    exact ⟨by simp only [turnV]; omega, by simp only [turnV]; omega⟩
  · intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have := hP.pos a ha; simp only [turnPt]; omega
  · intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have := hP.key a ha; simp only [turnPt]; omega
  · intro x hx y hy e
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    simp only [turnPt] at e; rw [hP.injPos a ha b hb (by omega)]
  · intro x hx y hy e
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    simp only [turnPt] at e; rw [hP.injKey a ha b hb (by omega)]
  · unfold secondLeg
    simp only [Fin.rev_rev]
    rw [← ch_turn (M := M) (Y := Y) P (0, x) (p i)]
    simp [turnV]

end RangeLIS.PaperText
