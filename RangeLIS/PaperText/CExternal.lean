import RangeLIS.PaperText.CProbe

/-! # §"Probes and external events": binary search, the number of comparisons of a probe, and external events -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

/-! ## Binary search -/

/-- For a question whose answer is no up to some column and yes from there on, the binary search with `n` questions finds the first yes in `[lo,hi)`, or
`hi`, if the interval has fewer than `2^n` columns. (`bs` asks at most `n` questions: one in each call, and `n` falls.) -/
theorem bs_spec (p : ℕ → Prop) [DecidablePred p] : ∀ (n lo hi : ℕ), lo ≤ hi → hi - lo < 2 ^ n →
    (∀ a b, lo ≤ a → a ≤ b → b < hi → p a → p b) →
    lo ≤ bs p n lo hi ∧ bs p n lo hi ≤ hi ∧ (∀ t, lo ≤ t → t < bs p n lo hi → ¬ p t) ∧ (bs p n lo hi < hi → p (bs p n lo hi)) := by
  intro n; induction n with
  | zero => intro lo hi h1 h2 _; have : lo = hi := by simp at h2; omega
            subst this; simp only [bs]; exact ⟨le_rfl, le_rfl, fun t _ _ => by omega, fun h => absurd h (lt_irrefl _)⟩
  | succ n ih =>
    intro lo hi h1 h2 hm
    rw [pow_succ] at h2
    unfold bs
    by_cases h3 : lo < hi
    · rw [ite_eq_left h3]
      by_cases h4 : p ((lo+hi)/2)
      · rw [ite_eq_left h4]
        obtain ⟨a1, a2, a3, a4⟩ := ih lo ((lo+hi)/2) (by omega) (by omega) fun a b ha hab hb => hm a b ha hab (by omega)
        refine ⟨a1, by omega, a3, fun _ => ?_⟩
        rcases a2.eq_or_lt with h5 | h5
        · rw [h5]; exact h4
        · exact a4 h5
      · rw [ite_eq_right h4]
        obtain ⟨a1, a2, a3, a4⟩ := ih ((lo+hi)/2+1) hi (by omega) (by omega) fun a b ha hab hb => hm a b (by omega) hab hb
        refine ⟨by omega, a2, fun t ht1 ht2 => ?_, a4⟩
        by_cases h5 : t ≤ (lo+hi)/2
        · exact fun h6 => h4 (hm t _ ht1 h5 (by omega) h6)
        · exact a3 t (by omega) ht2
    · rw [ite_eq_right h3]; exact ⟨h1, le_rfl, fun t _ _ => by omega, fun h => absurd h (lt_irrefl _)⟩

theorem lgY_enough (Y : ℕ) {lo hi : ℕ} (h : hi ≤ Y + 1) : hi - lo < 2 ^ lgY Y := by
  have := Nat.lt_pow_succ_log_self (b := 2) (by omega) (Y + 1); unfold lgY; exact lt_of_le_of_lt (by omega) this

/-! ## The function `probe` -/

variable {Q : ℕ} {C : View Q}

/-- `lem:probe` for the function. -/
theorem probe_spec (hC : IsView C) (hcov : Covered C.S C.M C.Y C.P0 C.χ C.P) {z : ℕ} (hz : z ≤ C.Y) :
    (probe C z).val = fo C.M C.P C.f z ∧ (probe C z).lo = lam C.M C.P C.K C.f z ∧ (probe C z).hi = rho C.M C.P C.K C.f z ∧
    ((probe C z).piv = none → ∀ x < z, IsBest C.M C.P C.K C.f z x → ∃ W ∈ windows C.M C.Y C.P0 C.S, W.1 ≤ x ∧ z ≤ W.2) ∧
    ∀ v, (probe C z).piv = some v → IsScale C.S C.M v.1 ∧ 2 * C.S ≤ v.1 ∧ v.2.1 ∈ windows C.M C.Y C.P0 v.1 ∧ v.2.1.1 ≤ z ∧ z ≤ v.2.1.2 ∧
      v.2.2.2 ∈ layer C.P0 v.2.1 v.1 (C.χ v.2.2.1) ∧ v.2.2.2.2 ≤ z ∧ sndVal C.M C.P C.K C.f v.2.1 z v.2.2.2 = fo C.M C.P C.f z := by
  obtain ⟨hex, hall⟩ := lem_probe hC hcov hz
  have h : IsProbe C z (probe C z) := by unfold probe; rw [dite_eq_left hex]; exact hex.choose_spec
  obtain ⟨h1, h2, h3, h4⟩ := hall _ h
  refine ⟨h1, h2, h3, h4, fun v hv => ?_⟩
  obtain ⟨a, a1, a2, a3⟩ := h.piv v hv
  cases a1 with
  | row => simp at a3
  | short => simp at a3
  | layer D W q p p' pb lo hi hD hD2 hW w1 w2 hp hpl hp' hpg hpb hlo hhi =>
    simp only [Option.some.injEq] at a3
    subst a3
    have b := mem_filter.1 hpb.1
    refine ⟨hD, hD2, hW, w1, w2, b.1, b.2, ?_⟩
    dsimp at a2 ⊢
    rw [← h1, ← a2]; exact le_antisymm (hp.2 pb hpb.1) (hpb.2 p hp.1)

/-- "There are `O(log M)` scales". -/
theorem card_scales {S M : ℕ} (hS : 1 ≤ S) : #(scales S M) ≤ Nat.log 2 M + 1 := by
  classical
  have : scales S M ⊆ (range (Nat.log 2 M + 1)).image fun i => S * 2 ^ i := fun D hD => by
    obtain ⟨i, h1, h2⟩ := (mem_filter.1 hD).2
    refine mem_image.2 ⟨i, mem_range.2 (Nat.lt_succ_of_le ?_), h1.symm⟩
    have h3 : 1 * 2 ^ i ≤ S * 2 ^ i := Nat.mul_le_mul_right _ hS
    exact Nat.le_log_of_pow_le (by omega) (by omega)
  exact (card_le_card this).trans (card_image_le.trans (by simp))

theorem mem_scales {S M D : ℕ} : D ∈ scales S M ↔ IsScale S M D := by
  classical
  simp only [scales, mem_filter, mem_range, and_iff_right_iff_imp]
  rintro ⟨i, -, h⟩; omega

/-- The time part of `lem:probe`: "There are `O(log M)` scales, at most three windows for `z` in each, and at most `Q` layers in a window." So a probe
compares at most `3 (Q+1) (log₂ M + 1)` answers besides the row `z`. -/
theorem probe_count (hC : IsView C) {z : ℕ} (hz : z ≤ C.Y) :
    ∑ D ∈ scales C.S C.M, #{W ∈ windows C.M C.Y C.P0 D | W.1 ≤ z ∧ z ≤ W.2} * (Q + 1) ≤ 3 * (Q + 1) * (Nat.log 2 C.M + 1) := by
  calc _ ≤ ∑ _D ∈ scales C.S C.M, 3 * (Q + 1) := sum_le_sum fun D hD => Nat.mul_le_mul_right _
        ((lem_windows hC.hS hC.hY hC.P0 (mem_scales.1 hD)).2.1.2.2.1 z hz)
    _ = #(scales C.S C.M) * (3 * (Q + 1)) := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (card_scales hC.hS)

/-! ## External events -/

/-- **External events, equation (external)**: "Let `f↑ = f↓ + [· ∈ I]` with `I = [x₁,x₂]`. … the interval on which `f̂` changes … is
`{z : λ↑(z) ≥ x₁} ∩ {z : ρ↑(z) ≤ x₂}`. Both sets are found by binary search with `Õ(1)` probes in the higher state." `C` is the view in the higher
state. `External` makes two binary searches with at most `⌊log₂(Y+1)⌋ + 1` probes each. -/
theorem external_spec (hC : IsView C) (hcov : Covered C.S C.M C.Y C.P0 C.χ C.P) {f : ℕ → ℕ} (hf : IsProf C.Y f) {x1 x2 : ℕ}
    (h : ∀ x ≤ C.Y, C.f x = f x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0) :
    (∀ a b, external C x1 x2 = some (a, b) → a ≤ b ∧ b ≤ C.Y) ∧
    ∀ z ≤ C.Y, InI (external C x1 x2) z ↔ fo C.M C.P C.f z ≠ fo C.M C.P f z := by
  classical
  have hm := (lem_rows hC.P hC.K hC.f).2
  have ha := bs_spec (fun z => x1 ≤ (probe C z).lo) (lgY C.Y) 0 (C.Y + 1) (Nat.zero_le _) (lgY_enough _ le_rfl) fun a b _ hab hb h1 => by
    rw [(probe_spec hC hcov (by omega)).2.1] at h1 ⊢; exact h1.trans (hm a b hab (by omega)).1
  have hb := bs_spec (fun z => x2 < (probe C z).hi) (lgY C.Y) 0 (C.Y + 1) (Nat.zero_le _) (lgY_enough _ le_rfl) fun a b _ hab hb h1 => by
    rw [(probe_spec hC hcov (by omega)).2.2.1] at h1 ⊢; exact h1.trans_le (hm a b hab (by omega)).2
  have hm1 : ∀ z ≤ C.Y, (x1 ≤ (probe C z).lo ↔ bs (fun z => x1 ≤ (probe C z).lo) (lgY C.Y) 0 (C.Y + 1) ≤ z) := fun z hz => by
    constructor
    · intro h1; by_contra h2; exact ha.2.2.1 z (Nat.zero_le _) (not_le.1 h2) h1
    · intro h1; have h2 := ha.2.2.2 (by omega)
      rw [(probe_spec hC hcov (by omega)).2.1] at h2 ⊢; exact h2.trans (hm _ z h1 hz).1
  have hm2 : ∀ z ≤ C.Y, (x2 < (probe C z).hi ↔ bs (fun z => x2 < (probe C z).hi) (lgY C.Y) 0 (C.Y + 1) ≤ z) := fun z hz => by
    constructor
    · intro h1; by_contra h2; exact hb.2.2.1 z (Nat.zero_le _) (not_le.1 h2) h1
    · intro h1; have h2 := hb.2.2.2 (by omega)
      rw [(probe_spec hC hcov (by omega)).2.2.1] at h2 ⊢; exact h2.trans_le (hm _ z h1 hz).2
  have key : ∀ z ≤ C.Y, fo C.M C.P C.f z ≠ fo C.M C.P f z ↔
      bs (fun z => x1 ≤ (probe C z).lo) (lgY C.Y) 0 (C.Y + 1) ≤ z ∧ z < bs (fun z => x2 < (probe C z).hi) (lgY C.Y) 0 (C.Y + 1) := fun z hz => by
    rw [(interval_rows (M := C.M) hC.K hf hC.f h hz).2.2, ← hm1 z hz, ← not_le (a := bs _ _ _ _), ← hm2 z hz, not_lt,
      (probe_spec hC hcov hz).2.1, (probe_spec hC hcov hz).2.2.1]
  unfold external
  generalize bs (fun z => x1 ≤ (probe C z).lo) (lgY C.Y) 0 (C.Y + 1) = a at *
  generalize bs (fun z => x2 < (probe C z).hi) (lgY C.Y) 0 (C.Y + 1) = b at *
  dsimp only
  refine ⟨fun c d hcd => ?_, fun z hz => ?_⟩
  · split_ifs at hcd with hab
    simp only [Option.some.injEq, Prod.mk.injEq] at hcd; omega
  · rw [key z hz]; unfold InI
    constructor
    · rintro ⟨c, d, h1, h2, h3⟩
      split_ifs at h1 with hab
      simp only [Option.some.injEq, Prod.mk.injEq] at h1; omega
    · rintro ⟨h1, h2⟩; exact ⟨a, b - 1, ite_eq_left (by omega), h1, by omega⟩

/-- "If neither `x₁` nor `x₂+1` lies in `(α,β]`, then either all its rows are in `I` or none is." -/
theorem ext_window_same {K : Finset ℕ} {W : ℕ × ℕ} {x1 x2 : ℕ} (h1 : ¬ (W.1 < x1 ∧ x1 ≤ W.2)) (h2 : ¬ (W.1 < x2 + 1 ∧ x2 + 1 ≤ W.2)) :
    (∀ x ∈ winRows K W, x1 ≤ x ∧ x ≤ x2) ∨ ∀ x ∈ winRows K W, ¬ (x1 ≤ x ∧ x ≤ x2) := by
  simp only [winRows, mem_filter, mem_Ico]
  by_cases h : x1 ≤ W.1 ∧ W.2 ≤ x2
  · exact Or.inl fun x hx => by omega
  · exact Or.inr fun x hx => by omega

/-- "This leaves at most four windows of each scale." -/
theorem ext_window_count (hC : IsView C) {D : ℕ} (hD : IsScale C.S C.M D) (x1 x2 : ℕ) :
    #{W ∈ windows C.M C.Y C.P0 D | (W.1 < x1 ∧ x1 ≤ W.2) ∨ (W.1 < x2 + 1 ∧ x2 + 1 ≤ W.2)} ≤ 4 := by
  classical
  have h := (lem_windows hC.hS hC.hY hC.P0 hD).2.1.2.1
  rw [filter_or]; exact (card_union_le _ _).trans (Nat.add_le_add (h x1) (h (x2+1)))

/-- "In the tree of a short window, and in the first tree of a layer, there are at most two seams, at the two ends of `I`": the difference of the values of
two rows `x < x'` changes only if `x₁` or `x₂+1` lies in `(x,x']`. (The scores do not change.) -/
theorem ext_seams {Y : ℕ} {f f' : ℕ → ℕ} {x1 x2 x x' : ℕ} (h : ∀ x ≤ Y, f' x = f x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0) (hx : x < x') (hx' : x' ≤ Y)
    (hne : (f' x' : ℤ) - f' x ≠ f x' - f x) : (x < x1 ∧ x1 ≤ x') ∨ (x < x2 + 1 ∧ x2 + 1 ≤ x') := by
  rw [h x' hx', h x (by omega)] at hne
  by_contra hc
  apply hne; push_cast; split_ifs <;> omega

/-- "By `lem:interval` the weights change on an interval of pivots": the pivots ordered by their keys. -/
theorem ext_weights (hC : IsView C) {f : ℕ → ℕ} {x1 x2 : ℕ} (h : ∀ x ≤ C.Y, C.f x = f x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0)
    {D q : ℕ} (hD : 1 ≤ D) {W p1 p p2 : ℕ × ℕ} (hW : W ∈ windows C.M C.Y C.P0 D) (h1 : p1 ∈ layer C.P0 W D q) (hp : p ∈ layer C.P0 W D q)
    (h2 : p2 ∈ layer C.P0 W D q)
    (k1 : p1.2 ≤ p.2) (k2 : p.2 ≤ p2.2) (c1 : wt C.P C.K C.f W p1 ≠ wt C.P C.K f W p1) (c2 : wt C.P C.K C.f W p2 ≠ wt C.P C.K f W p2) :
    wt C.P C.K C.f W p ≠ wt C.P C.K f W p := by
  have hWY := (windows_basic hC.P0 hD hC.hY hW).2.1
  have hY : ∀ {r x}, x ∈ legRows C.K W r → x ≤ C.Y := fun hx => by have := mem_legRows.1 hx; omega
  -- a weight does not change if and only if a best row for the higher weights is outside of `I`
  have same : ∀ r ∈ layer C.P0 W D q, (wt C.P C.K C.f W r = wt C.P C.K f W r ↔
      ∃ x, BestIn (legRows C.K W r) (fstVal C.P C.f r) x ∧ ¬ (x1 ≤ x ∧ x ≤ x2)) := by
    intro r hr
    obtain ⟨y, hy⟩ := exists_bestIn (fstVal C.P f r) (legRows_nonempty hC hr)
    obtain ⟨y', hy'⟩ := exists_bestIn (fstVal C.P C.f r) (legRows_nonempty hC hr)
    have hv : ∀ x ∈ legRows C.K W r, fstVal C.P C.f r x = fstVal C.P f r x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0 := fun x hx => by
      unfold fstVal; rw [h x (hY hx)]; push_cast; ring
    have hyl : fstVal C.P f r y ≤ fstVal C.P C.f r y := by rw [hv y hy.1]; split_ifs <;> omega
    constructor
    · intro he
      rw [wt_eq hy, wt_eq hy'] at he
      refine ⟨y, ⟨hy.1, fun x hx => (hy'.2 x hx).trans (he.trans_le hyl)⟩, fun hin => ?_⟩
      have a := hy'.2 y hy.1; rw [hv y hy.1, ite_eq_left hin] at a; omega
    · rintro ⟨x, hx, hn⟩
      have a := hv x hx.1; rw [ite_eq_right hn, add_zero] at a
      rw [wt_eq hx, wt_eq hy]
      exact le_antisymm (a.trans_le (hy.2 x hx.1)) (hyl.trans (hx.2 y hy.1))
  intro he
  obtain ⟨x, hx, hn⟩ := (same p hp).1 he
  have bx := mem_legRows.1 hx.1
  by_cases hlt : x < x1
  · -- the pivot before `p` also has a best row before `I`
    obtain ⟨y, hy⟩ := exists_bestIn (fstVal C.P C.f p1) (legRows_nonempty hC h1)
    have b := mem_legRows.1 hy.1
    refine c1 ((same p1 h1).2 ?_)
    by_cases hyx : y ≤ x
    · exact ⟨y, hy, by omega⟩
    · have m := leg_cross hC h1 hp k1 (not_le.1 hyx).le b.2.2.2.le (hY hy.1)
      have e := hx.2 y (mem_legRows.2 ⟨b.1, b.2.1, b.2.2.1, by omega⟩)
      exact ⟨x, ⟨mem_legRows.2 ⟨bx.1, bx.2.1, bx.2.2.1, by omega⟩, fun w hw => (hy.2 w hw).trans (by linarith)⟩, hn⟩
  · obtain ⟨y, hy⟩ := exists_bestIn (fstVal C.P C.f p2) (legRows_nonempty hC h2)
    have b := mem_legRows.1 hy.1
    refine c2 ((same p2 h2).2 ?_)
    by_cases hyx : x ≤ y
    · exact ⟨y, hy, by omega⟩
    · have m := leg_cross hC hp h2 k2 (not_le.1 hyx).le bx.2.2.2.le (hY hx.1)
      have e := hx.2 y (mem_legRows.2 ⟨b.1, b.2.1, b.2.2.1, by omega⟩)
      exact ⟨x, ⟨mem_legRows.2 ⟨bx.1, bx.2.1, bx.2.2.1, by omega⟩, fun w hw => (hy.2 w hw).trans (by linarith)⟩, hn⟩

end RangeLIS.PaperText.Cube
