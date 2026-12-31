import RangeLIS.PaperText.CTimeExtLay

/-! # Time, 8: a stored layer is right after an external event -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {Q : ℕ} {C : View Q} {W : ℕ × ℕ} {D q τ lam : ℕ} {f : ℕ → ℕ} {x1 x2 : ℕ}

theorem pow_facts (hl : 1 ≤ lam) : 1 ≤ lam ^ 2 * (lam + 2 * τ) ∧ lam * (lam + 2 * τ) ≤ lam ^ 2 * (lam + 2 * τ) := by
  constructor
  · exact Nat.mul_pos (Nat.pow_pos hl) (by omega)
  · exact Nat.mul_le_mul_right _ (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hl)

/-- The two repairs of a layer, if the interval of the pivots whose weight changes is known. The profile changes from `C.f` to `f`, up or down. -/
theorem extLay_core (hC : IsView C) (hf : IsProf C.Y f) (hb : Bump C.Y C.f f x1 x2) (hW : W.2 ≤ C.Y) {K0 : Finset ℕ} {L : Lay} (h : IsLay C K0 W D q lam L)
    {rf : ℕ → Steps ℤ} {ra rb : ℕ → ℕ → Steps ℤ} (hrf : RdF (C.prof f) rf τ) (hra : RdA C W L.second.R ra τ) (hrb : RdB C W L.second.R rb τ) (hl : 1 ≤ lam)
    (h1 : #(winRows C.K W) ≤ 2 ^ lam) (h2 : L.second.R.size ≤ 2 ^ lam) (h3 : W.2 + 1 ≤ 2 ^ lam) {i : ℕ × ℕ}
    (hi : ∀ j < L.second.R.size, wt C.P C.K f W L.second.R[j]! ≠ wt C.P C.K C.f W L.second.R[j]! ↔ i.1 ≤ j ∧ j < i.2)
    (hw : (∀ p ∈ layer C.P0 W D q, wt C.P C.K f W p = wt C.P C.K C.f W p ∨ wt C.P C.K f W p = wt C.P C.K C.f W p + 1) ∨
      ∀ p ∈ layer C.P0 W D q, wt C.P C.K C.f W p = wt C.P C.K f W p ∨ wt C.P C.K C.f W p = wt C.P C.K f W p + 1) :
    let F := repairD id L.second.R.size (evF rf ra) L.first [x1, x2 + 1]
    let T := repairT Prod.snd (W.2 + 1) (evB rf ra rb F.val) L.second [keyAt L.second.R i.1, keyAt L.second.R i.2]
    IsLay (C.prof f) K0 W D q lam ⟨F.val, T.val⟩ ∧ T.val.R = L.second.R ∧ F.cost + T.cost ≤ 1206 * (lam ^ 2 * (lam + 2 * τ)) := by
  rw [keyAt_eq, keyAt_eq]
  intro F T
  have hL := h.listed
  obtain ⟨a1, a2⟩ := extFirst_spec hC hf hb hW hL h.first hrf hra hl h1 h2
  have eB := evB_ok (C := C.prof f) (hC.prof hf) hW hL a1 hrf hra hrb hl
  obtain ⟨b1, b2, b3⟩ := repairT_spec (A := secondTab C W D q) (v' := (secondTab (C.prof f) W D q).v) (cuts := [L.second.R[i.1]!.2, L.second.R[i.2]!.2]) h.second
    (secondTab_ok hC hW) (secondTab_ok (hC.prof hf) hW) eB hl h2 h3 fun x hx y hy hxy j _ _ hne => by
      refine second_seam hL (w := wt C.P C.K C.f W) (w' := wt C.P C.K f W) hi hw hx hy hxy fun e => hne ?_
      change (wt C.P C.K f W y + ch C.P y (C.M, j)) - (wt C.P C.K f W x + ch C.P x (C.M, j)) =
        (wt C.P C.K C.f W y + ch C.P y (C.M, j)) - (wt C.P C.K C.f W x + ch C.P x (C.M, j))
      linarith
  have eR : T.val.R = L.second.R := b1
  refine ⟨⟨?_, b2⟩, b1, ?_⟩
  · change IsDuo (firstTab (C.prof f) W T.val.R) _ _ _; rw [eR]; exact a1
  · change F.cost ≤ _ at a2; change T.cost ≤ _ at b3
    have p := (pow_facts (τ := τ) hl).1
    have e : lam ^ 2 * (lam + (9 * lam + 19 * τ)) ≤ 10 * (lam ^ 2 * (lam + 2 * τ)) := by
      calc _ ≤ lam ^ 2 * (10 * (lam + 2 * τ)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have a := Nat.mul_le_mul_left 100 e
    simp only [List.length_cons, List.length_nil] at b3
    omega

/-- **A layer at an external event.** `C` is the higher state, `f` the lower profile; `up`: the event goes from the lower to the higher state. If the stored trees are
right before, then they are right afterwards, and the change takes `O(λ²(λ+τ))` steps. -/
theorem extLay_spec (hC : IsView C) (hf : IsProf C.Y f) (h : ∀ x ≤ C.Y, C.f x = f x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0) (hW : W.2 ≤ C.Y) (up : Bool)
    {K0 : Finset ℕ} {L : Lay} (hL : IsLay (if up then C.prof f else C) K0 W D q lam L) {rfo rfn : ℕ → Steps ℤ} {ra rb : ℕ → ℕ → Steps ℤ}
    (hrfo : RdF (if up then C.prof f else C) rfo τ) (hrfn : RdF (if up then C else C.prof f) rfn τ) (hra : RdA C W L.second.R ra τ)
    (hrb : RdB C W L.second.R rb τ) (hl : 1 ≤ lam) (h1 : #(winRows C.K W) ≤ 2 ^ lam) (h2 : L.second.R.size ≤ 2 ^ lam) (h3 : W.2 + 1 ≤ 2 ^ lam) :
    IsLay (if up then C else C.prof f) K0 W D q lam (extLay rfo rfn ra rb W.2 x1 x2 up L).val ∧
    (extLay rfo rfn ra rb W.2 x1 x2 up L).val.second.R = L.second.R ∧
    (extLay rfo rfn ra rb W.2 x1 x2 up L).cost ≤ 1250 * (lam ^ 2 * (lam + 2 * τ)) := by
  have p := (pow_facts (τ := τ) hl).2
  have wts : ∀ p ∈ layer C.P0 W D q, wt C.P C.K C.f W p = wt C.P C.K f W p ∨ wt C.P C.K C.f W p = wt C.P C.K f W p + 1 := fun p hp => ext_wt hC h hW hp
  cases up with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at *
    obtain ⟨i1, i2⟩ := findI_spec hC h hW hL.listed hL.first hrfo hra hl h2
    obtain ⟨c1, c2, c3⟩ := extLay_core hC hf (Or.inr h) hW hL hrfn hra hrb hl h1 h2 h3 (fun j hj => ne_comm.trans (i1 j hj)) (Or.inr wts)
    refine ⟨c1, c2, ?_⟩
    simp only [extLay, cost_bind, cost_pure, Bool.false_eq_true, ite_false, add_zero]
    omega
  | true =>
    simp only [ite_true] at *
    have hC' := hC.prof hf
    have hb : Bump C.Y f C.f x1 x2 := Or.inl h
    obtain ⟨a1, -⟩ := extFirst_spec (C := C.prof f) (f := C.f) hC' hC.f hb hW hL.listed hL.first hrfn hra hl h1 h2
    obtain ⟨i1, i2⟩ := findI_spec hC h hW hL.listed a1 hrfn hra hl h2
    obtain ⟨c1, c2, c3⟩ := extLay_core (C := C.prof f) (f := C.f) hC' hC.f hb hW hL hrfn hra hrb hl h1 h2 h3 i1 (Or.inl wts)
    refine ⟨c1, c2, ?_⟩
    simp only [extLay, cost_bind, cost_pure, ite_true, add_zero]
    omega

/-- "If neither `x₁` nor `x₂+1` lies in `(α,β]`": all weights of a layer change by the same amount. -/
theorem wt_same (hC : IsView C) (h : ∀ x ≤ C.Y, C.f x = f x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0) (hW : W.2 ≤ C.Y) (hn : ¬ Hit x1 x2 W) {p p' : ℕ × ℕ}
    (hp : p ∈ layer C.P0 W D q) (hp' : p' ∈ layer C.P0 W D q) : wt C.P C.K C.f W p' - wt C.P C.K C.f W p = wt C.P C.K f W p' - wt C.P C.K f W p := by
  have e := fun r hr => ext_wt hC h hW (D := D) (q := q) (p := r) hr
  rcases ext_window_same (K := C.K) (fun h1 => hn (Or.inl h1)) (fun h2 => hn (Or.inr h2)) with h1 | h1
  · have g : ∀ r ∈ layer C.P0 W D q, wt C.P C.K C.f W r = wt C.P C.K f W r + 1 := fun r hr =>
      (e r hr).resolve_left ((wt_changed hC h hW hr).2 fun x hx => h1 x (mem_filter.1 hx.1).1)
    rw [g p hp, g p' hp']; ring
  · have g : ∀ r ∈ layer C.P0 W D q, wt C.P C.K C.f W r = wt C.P C.K f W r := fun r hr => by
      by_contra hne
      obtain ⟨x, hx⟩ := exists_bestIn (fstVal C.P C.f r) (legRows_nonempty hC hr)
      exact h1 x (mem_filter.1 hx.1).1 ((wt_changed hC h hW hr).1 hne x hx)
    rw [g p hp, g p' hp']

/-- "… and nothing has to be done", for a layer. -/
theorem IsLay.keep (hC : IsView C) (hf : IsProf C.Y f) (h : ∀ x ≤ C.Y, C.f x = f x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0) (hW : W.2 ≤ C.Y) (hn : ¬ Hit x1 x2 W)
    (up : Bool) {K0 : Finset ℕ} {L : Lay} (hL : IsLay (if up then C.prof f else C) K0 W D q lam L) : IsLay (if up then C else C.prof f) K0 W D q lam L := by
  cases up with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at *
    refine ⟨ext_first_keep hC (Or.inr h) hn hW hL.listed hL.first, IsTr.keep (A := secondTab C W D q) (v' := (secondTab (C.prof f) W D q).v) hL.second
      (secondTab_ok hC hW) fun x hx y hy _ j _ _ => ?_⟩
    have := wt_same hC h hW hn hx hy
    change (wt C.P C.K f W y + ch C.P y (C.M, j)) - (wt C.P C.K f W x + ch C.P x (C.M, j)) =
      (wt C.P C.K C.f W y + ch C.P y (C.M, j)) - (wt C.P C.K C.f W x + ch C.P x (C.M, j))
    linarith
  | true =>
    simp only [ite_true] at *
    have hC' := hC.prof hf
    refine ⟨ext_first_keep (C := C.prof f) (f := C.f) hC' (Or.inl h) hn hW hL.listed hL.first,
      IsTr.keep (A := secondTab (C.prof f) W D q) (v' := (secondTab C W D q).v) hL.second (secondTab_ok hC' hW) fun x hx y hy _ j _ _ => ?_⟩
    have := wt_same hC h hW hn hx hy
    change (wt C.P C.K C.f W y + ch C.P y (C.M, j)) - (wt C.P C.K C.f W x + ch C.P x (C.M, j)) =
      (wt C.P C.K f W y + ch C.P y (C.M, j)) - (wt C.P C.K f W x + ch C.P x (C.M, j))
    linarith

end RangeLIS.PaperText.Cube
