module

public import RangeLIS.Corridor.CertBasic

/-!
# Certificates, part 2: constancy in every child, splicing, and the two exchanges

`Agree A A₀ k lo hi e`: in every child `t < k` the two versions differ by the constant `e t` between the boundary functions `lo`
and `hi`. `Meet` says that two intervals share a height.
-/

@[expose] public section

namespace RangeLIS.Corridor.Cert

open Finset

variable {k : ℕ} {A A₀ : ℕ → ℕ → ℕ → ℤ} {p p' q q' r s : ℕ → ℕ} {e f : ℕ → ℤ}

/-- In every child the difference is constant between `lo` and `hi`. -/
def Agree (A A₀ : ℕ → ℕ → ℕ → ℤ) (k : ℕ) (lo hi : ℕ → ℕ) (e : ℕ → ℤ) : Prop :=
  ∀ t < k, ∀ x z, lo t ≤ x → x ≤ hi t → lo (t + 1) ≤ z → z ≤ hi (t + 1) → x ≤ z → A t x z - A₀ t x z = e t

theorem agree_symm (h : Agree A A₀ k p p' e) : Agree A₀ A k p p' (fun t => -e t) := by
  intro t ht x z h1 h2 h3 h4 h5
  have := h t ht x z h1 h2 h3 h4 h5
  change A₀ t x z - A t x z = -e t
  linarith

theorem agree_of_const (h : ∀ t < k, ∃ e, Const (fun x z => A t x z - A₀ t x z) ⟨p t, p' t, p (t + 1), p' (t + 1)⟩ e) :
    ∃ e, Agree A A₀ k p p' e := by
  classical
  choose! e he using h
  exact ⟨e, fun t ht x z h1 h2 h3 h4 h5 => he t ht x z h1 h2 h3 h4 h5⟩

/-- `r` runs between `lo` and `hi`. -/
def Btw (k : ℕ) (lo r hi : ℕ → ℕ) : Prop := ∀ t ≤ k, lo t ≤ r t ∧ r t ≤ hi t

/-- The two intervals at boundary `t` share a height. -/
def Meet (p p' q q' : ℕ → ℕ) (t : ℕ) : Prop := max (p t) (q t) ≤ min (p' t) (q' t)

/-- Where the intervals meet at both boundaries of a child, its two constants are equal. -/
theorem const_eq {x z x' z' : ℕ} (hp : IsPath k p x z) (hq : IsPath k q x' z') (he : Agree A A₀ k p p' e)
    (hf : Agree A A₀ k q q' f) {t : ℕ} (ht : t < k) (h1 : Meet p p' q q' t) (h2 : Meet p p' q q' (t + 1)) : e t = f t := by
  unfold Meet at h1 h2
  have h3 := hp.2.2 t ht
  have h4 := hq.2.2 t ht
  rw [← he t ht (max (p t) (q t)) (max (p (t + 1)) (q (t + 1))) (by omega) (by omega) (by omega) (by omega) (by omega),
    ← hf t ht (max (p t) (q t)) (max (p (t + 1)) (q (t + 1))) (by omega) (by omega) (by omega) (by omega) (by omega)]

/-- Along a path between `lo` and `hi`, any set of children contributes the sum of its constants. -/
theorem sum_agree {x z : ℕ} (hr : IsPath k r x z) (hb : Btw k p r p') (he : Agree A A₀ k p p' e) (S : Finset ℕ)
    (hS : ∀ t ∈ S, t < k) :
    ∑ t ∈ S, A t (r t) (r (t + 1)) = ∑ t ∈ S, A₀ t (r t) (r (t + 1)) + ∑ t ∈ S, e t := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have ht := hS t ht
  have h1 := hb t ht.le
  have h2 := hb (t + 1) ht
  have := he t ht (r t) (r (t + 1)) h1.1 h1.2 h2.1 h2.2 (hr.2.2 t ht)
  linarith

/-! ### Splicing -/

/-- `s` up to boundary `u`, then `r`. -/
def splice (u : ℕ) (s r : ℕ → ℕ) : ℕ → ℕ := fun t => if t ≤ u then s t else r t

theorem pathVal_split {u : ℕ} (hu : u < k) (B : ℕ → ℕ → ℕ → ℤ) (r : ℕ → ℕ) :
    pathVal B k r = ∑ t ∈ range u, B t (r t) (r (t + 1)) + B u (r u) (r (u + 1)) +
      ∑ t ∈ Ico (u + 1) k, B t (r t) (r (t + 1)) := by
  unfold pathVal
  rw [← sum_range_succ (fun t => B t (r t) (r (t + 1))) u]
  exact (sum_range_add_sum_Ico _ hu).symm

theorem pathVal_splice {u : ℕ} (hu : u < k) (B : ℕ → ℕ → ℕ → ℤ) (s r : ℕ → ℕ) :
    pathVal B k (splice u s r) = ∑ t ∈ range u, B t (s t) (s (t + 1)) + B u (s u) (r (u + 1)) +
      ∑ t ∈ Ico (u + 1) k, B t (r t) (r (t + 1)) := by
  rw [pathVal_split hu]
  congr 1
  · congr 1
    · refine sum_congr rfl fun t ht => ?_
      have ht := mem_range.1 ht
      simp only [splice, ite_eq_left ht.le, ite_eq_left (Nat.succ_le_of_lt ht)]
    · simp only [splice, le_refl, ite_true, ite_eq_right (Nat.not_succ_le_self u)]
  · refine sum_congr rfl fun t ht => ?_
    have ht := mem_Ico.1 ht
    simp only [splice, ite_eq_right (show ¬ t ≤ u by omega), ite_eq_right (show ¬ t + 1 ≤ u by omega)]

theorem path_splice {u x z x' z' : ℕ} (hu : u < k) (hs : IsPath k s x z) (hr : IsPath k r x' z') (h : s u ≤ r (u + 1)) :
    IsPath k (splice u s r) x z' := by
  refine ⟨by simp only [splice, Nat.zero_le, ite_true, hs.1], by simp only [splice, ite_eq_right (show ¬ k ≤ u by omega), hr.2.1],
    fun t ht => ?_⟩
  unfold splice
  rcases lt_trichotomy t u with h1 | h1 | h1
  · rw [ite_eq_left h1.le, ite_eq_left (Nat.succ_le_of_lt h1)]
    exact hs.2.2 t ht
  · subst h1
    rw [ite_eq_left le_rfl, ite_eq_right (Nat.not_succ_le_self t)]
    exact h
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact hr.2.2 t ht

theorem splice_last {u : ℕ} (hu : u < k) (s r : ℕ → ℕ) : splice u s r k = r k := by
  simp only [splice, ite_eq_right (show ¬ k ≤ u by omega)]

/-! ### The exchanges -/

theorem cross_start {B B₀ : ℕ → ℕ → ℤ} (hB : IsTransfer B) (hB₀ : IsTransfer B₀) {a m c u v : ℕ} {e f : ℤ}
    (h1 : a ≤ m) (h2 : m ≤ c) (h3 : c ≤ u) (h4 : u ≤ v)
    (f1 : B a v - B₀ a v = f) (f2 : B m v - B₀ m v = f) (e1 : B m u - B₀ m u = e) (e2 : B c u - B₀ c u = e) :
    B c u + B₀ a v ≤ B a u + B₀ c v := by
  have g1 := hB.monge a m u v h1 (h2.trans h3) h4
  have g2 := hB₀.monge m c u v h2 h3 h4
  linarith

/-- The mirror image: entrances `a ≤ c`, exits `u ≤ m ≤ v`; the current version is certified on `{a} × {m, v}`, the old one on
`{c} × {u, m}`. -/
theorem cross_end {B B₀ : ℕ → ℕ → ℤ} (hB : IsTransfer B) (hB₀ : IsTransfer B₀) {a c u m v : ℕ} {e f : ℤ}
    (h1 : a ≤ c) (h2 : c ≤ u) (h3 : u ≤ m) (h4 : m ≤ v)
    (e1 : B a v - B₀ a v = e) (e2 : B a m - B₀ a m = e) (f1 : B c m - B₀ c m = f) (f2 : B c u - B₀ c u = f) :
    B a v + B₀ c u ≤ B a u + B₀ c v := by
  have g1 := hB₀.monge a c m v h1 (h2.trans h3) h4
  have g2 := hB.monge a c u m h1 h2 h3
  linarith

/-- **Exchange at the start.** Let the current interval lie below the old one at `τ`, and let the intervals meet before `τ`. If the
old path `s` starts no higher than the current path `r`, the two can trade their starts without a total loss. -/
theorem exchange_start (hA : ∀ t < k, IsTransfer (A t) ∧ IsTransfer (A₀ t)) (he : Agree A A₀ k p p' e)
    (hf : Agree A A₀ k q q' f) {xp zp xq zq x z x' z' τ : ℕ} (hp : IsPath k p xp zp) (hq : IsPath k q xq zq)
    (hr : IsPath k r x' z') (hs : IsPath k s x z) (hrb : Btw k p r p') (hsb : Btw k q s q')
    (hτ : τ ≤ k) (hd : p' τ < q τ) (hm : ∀ t < τ, Meet p p' q q' t) (hx : x ≤ x') :
    ∃ r' s', IsPath k r' x z' ∧ IsPath k s' x' z ∧ r' k = r k ∧ s' k = s k ∧
      pathVal A k r + pathVal A₀ k s ≤ pathVal A k r' + pathVal A₀ k s' := by
  classical
  have hex : ∃ t, r t < s t := ⟨τ, by have := hrb τ hτ; have := hsb τ hτ; omega⟩
  have hc := Nat.find_spec hex
  have hle : Nat.find hex ≤ τ := Nat.find_min' hex (by have := hrb τ hτ; have := hsb τ hτ; omega)
  have hne : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, hr.1, hs.1] at hc
    omega
  obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hbefore : ¬ r u < s u := Nat.find_min hex (by omega)
  rw [hu] at hc hle
  have hc : r (u + 1) < s (u + 1) := hc
  have huk : u < k := by omega
  have hr1 := hr.2.2 u huk
  have b1 := hrb u huk.le
  have b2 := hrb (u + 1) huk
  have b3 := hsb u huk.le
  have b4 := hsb (u + 1) huk
  have mu : max (p u) (q u) ≤ min (p' u) (q' u) := hm u (by omega)
  have key := cross_start (hA u huk).1 (hA u huk).2 (a := s u) (m := max (s u) (p u)) (c := r u) (u := r (u + 1))
    (v := s (u + 1)) (e := e u) (f := f u) (by omega) (by omega) hr1 hc.le
    (hf u huk _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
    (hf u huk _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
    (he u huk _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
    (he u huk _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
  refine ⟨splice u s r, splice u r s, path_splice huk hs hr (by omega), path_splice huk hr hs (by omega),
    splice_last huk _ _, splice_last huk _ _, ?_⟩
  have e1 := sum_agree hr hrb he (range u) fun t ht => by have := mem_range.1 ht; omega
  have e2 := sum_agree hs hsb hf (range u) fun t ht => by have := mem_range.1 ht; omega
  have e3 : ∑ t ∈ range u, e t = ∑ t ∈ range u, f t := sum_congr rfl fun t ht => by
    have := mem_range.1 ht
    exact const_eq hp hq he hf (by omega) (hm t (by omega)) (hm (t + 1) (by omega))
  rw [pathVal_splice huk, pathVal_splice huk, pathVal_split huk A r, pathVal_split huk A₀ s]
  linarith

/-- **Exchange at the end.** Let the current interval lie below the old one at `τ`, and let the intervals meet after `τ`. If the old
path `s` ends no higher than the current path `r`, the two can trade their ends without a total loss. -/
theorem exchange_end (hA : ∀ t < k, IsTransfer (A t) ∧ IsTransfer (A₀ t)) (he : Agree A A₀ k p p' e)
    (hf : Agree A A₀ k q q' f) {xp zp xq zq x z x' z' τ : ℕ} (hp : IsPath k p xp zp) (hq : IsPath k q xq zq)
    (hr : IsPath k r x' z') (hs : IsPath k s x z) (hrb : Btw k p r p') (hsb : Btw k q s q')
    (hτ : τ ≤ k) (hd : p' τ < q τ) (hm : ∀ t ≤ k, τ < t → Meet p p' q q' t) (hz : z ≤ z') :
    ∃ r' s', IsPath k r' x' z ∧ IsPath k s' x z' ∧
      pathVal A k r + pathVal A₀ k s ≤ pathVal A k r' + pathVal A₀ k s' := by
  classical
  have hτb := hrb τ hτ
  have hτb' := hsb τ hτ
  have hτk : τ ≠ k := by
    rintro rfl
    rw [← hs.2.1, ← hr.2.1] at hz
    omega
  have hex : ∃ t, τ < t ∧ s t ≤ r t := ⟨k, by omega, by rw [hs.2.1, hr.2.1]; exact hz⟩
  obtain ⟨hc1, hc2⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ k := Nat.find_min' hex ⟨by omega, by rw [hs.2.1, hr.2.1]; exact hz⟩
  obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by omega)
  have hbefore : ¬ (τ < u ∧ s u ≤ r u) := Nat.find_min hex (by omega)
  rw [hu] at hc1 hc2 hle
  have hc2 : s (u + 1) ≤ r (u + 1) := hc2
  have huk : u < k := by omega
  have hac : r u < s u := by
    rcases Nat.lt_or_ge τ u with h | h
    · by_contra h'
      exact hbefore ⟨h, by omega⟩
    · have : u = τ := by omega
      subst this
      omega
  have hs1 := hs.2.2 u huk
  have b1 := hrb u huk.le
  have b2 := hrb (u + 1) huk
  have b3 := hsb u huk.le
  have b4 := hsb (u + 1) huk
  have mu : max (p (u + 1)) (q (u + 1)) ≤ min (p' (u + 1)) (q' (u + 1)) := hm (u + 1) huk (by omega)
  have key := cross_end (hA u huk).1 (hA u huk).2 (a := r u) (c := s u) (u := s (u + 1))
    (m := max (s (u + 1)) (p (u + 1))) (v := r (u + 1)) (e := e u) (f := f u) hac.le hs1 (by omega) (by omega)
    (he u huk _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
    (he u huk _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
    (hf u huk _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
    (hf u huk _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
  refine ⟨splice u r s, splice u s r, path_splice huk hr hs (by omega), path_splice huk hs hr (by omega), ?_⟩
  have e1 := sum_agree hr hrb he (Ico (u + 1) k) fun t ht => (mem_Ico.1 ht).2
  have e2 := sum_agree hs hsb hf (Ico (u + 1) k) fun t ht => (mem_Ico.1 ht).2
  have e3 : ∑ t ∈ Ico (u + 1) k, e t = ∑ t ∈ Ico (u + 1) k, f t := sum_congr rfl fun t ht => by
    have := mem_Ico.1 ht
    exact const_eq hp hq he hf (by omega) (hm t (by omega) (by omega)) (hm (t + 1) (by omega) (by omega))
  rw [pathVal_splice huk, pathVal_splice huk, pathVal_split huk A r, pathVal_split huk A₀ s]
  linarith

end RangeLIS.Corridor.Cert
