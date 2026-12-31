import RangeLIS.PaperText.CTimeLocWin

/-! # Time, 16: one window with `k*` at a local event: all its trees are right afterwards, and the steps

"The time for one window and all its layers is `Õ(S+(r+1)(1+D/S))`" (for each layer), "where `r ≤ m_W/D ≤ M/D`". The bound here is `O((Q+1)(B + M/S + S) λ²(λ+τ))`, where `B` bounds
the steps of the structures of (F1) and (F2), which the text gives as `Õ(S)` and `Õ(S+(r+1)(1+D/S))`. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {Q τ b1 lam B : ℕ} {b2 : ℕ → ℕ → ℕ} {C : View Q} {Sc : Scores C.S C.M C.Y τ b1 b2} {K0 : Finset ℕ} {ag ag1 ag2 : ℕ} {W : ℕ × ℕ} {D q : ℕ} {P' : Finset (ℕ × ℕ)} {c : ℕ × ℕ}

/-- What holds at step 2 of a local event: `P'` is the new set of points, `k*` is in `𝒦` ("both states have the same rows"), and in both states at most `S` points and keys
are new since the build. -/
structure LocOk (C : View Q) (K0 : Finset ℕ) (P' : Finset (ℕ × ℕ)) (c : ℕ × ℕ) : Prop where
  old : IsView C
  next : IsView (C.pts P')
  tog : Toggle c C.P P'
  age : #(C.P \ C.P0) ≤ C.S
  age' : #(P' \ C.P0) ≤ C.S
  keys : #(C.K \ K0) ≤ C.S

/-- "In each window the points have length at most `800 S + S`." -/
theorem len_win (hC : IsView C) (hW : W ∈ windows C.M C.Y C.P0 C.S) {P : Finset (ℕ × ℕ)} (h : #(P \ C.P0) ≤ C.S) : len (inWin P W) ≤ 801 * C.S := by
  have h1 := (lem_windows hC.hS hC.hY hC.P0 (D := C.S) ⟨0, by simp, hC.hSM⟩).1 W hW
  have h2 : inWin P W ⊆ inWin C.P0 W ∪ (P \ C.P0) := fun p hp => by
    have := mem_filter.1 hp
    by_cases h3 : p ∈ C.P0
    · exact mem_union_left _ (mem_filter.2 ⟨h3, this.2⟩)
    · exact mem_union_right _ (mem_sdiff.2 ⟨this.1, h3⟩)
  have := (len_mono h2).trans (len_union_le _ _); have := len_le_card (P \ C.P0); omega

/-- A short window. -/
theorem locShort_all (h : LocOk C K0 P' c) (hW : W ∈ windows C.M C.Y C.P0 C.S) (hk : W.1 < c.2 ∧ c.2 ≤ W.2) {t : Duo ℕ} {s : Sc.σ1} (h1 : IsShort C K0 W lam t)
    (h2 : Sc.is1 C.P W s) {rf : ℕ → Steps ℤ} (hrf : RdF C rf τ) (hl : 1 ≤ lam) (hlam : C.Y + 1 ≤ 2 ^ lam) :
    let r := Sc.tg1 s c
    let t2 := locShort rf (Sc.rt r.val.1) W.2 r.val.2.1 t
    IsShort (C.pts P') K0 W lam t2.val ∧ Sc.is1 P' W r.val.1 ∧ F1b C.M (C.P ∪ P') (C.P ∩ P') W c.2 r.val.2.2 ∧ r.val.2.2.length ≤ b1 ∧
      r.cost + t2.cost ≤ 61 * ((b1 + C.S + 2) * (lam ^ 2 * (lam + 2 * τ))) := by
  dsimp only
  have hC := h.old
  have hWY := (windows_basic hC.P0 hC.hS hC.hY hW).2.1
  have sz := size_rows (K0 := K0) (D := C.S) hC (lam := lam) hlam hWY
  have ex := (extra_le rfl rfl h1).trans h.keys
  have p := pow_facts (τ := τ) hl
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := Sc.tg1_ok h2 hC.P h.next.P h.tog hk.1 hk.2 hWY (len_win hC hW h.age) (len_win hC hW h.age')
  generalize Sc.tg1 s c = r at *
  obtain ⟨v1, -, v3⟩ := locShort_spec (C := C) (P' := P') (l := r.val.2.1) hC h.next hWY h1 (rf := rf) (rt := Sc.rt r.val.1) hrf (fun x z => Sc.rt_ok g1 x z) g2 hl
    (sz _).1 (sz C.K).2.1
  refine ⟨v1, g1, g3, g5, ?_⟩
  have v3' := v3.trans (Nat.mul_le_mul_left 60 (Nat.mul_le_mul_right (lam ^ 2 * (lam + 2 * τ)) (show r.val.2.1.length + t.extra.length + 1 ≤ b1 + C.S + 2 by omega)))
  have g7 : r.cost ≤ (b1 + C.S + 2) * (lam ^ 2 * (lam + 2 * τ)) := g6.trans ((show b1 ≤ b1 + C.S + 2 by omega).trans (Nat.le_mul_of_pos_right _ (by omega)))
  omega

/-- A layer. -/
theorem locLay_all (h : LocOk C K0 P' c) (hD : IsScale C.S C.M D) (hD2 : 2 * C.S ≤ D) (hW : W ∈ windows C.M C.Y C.P0 D) (hk : W.1 < c.2 ∧ c.2 ≤ W.2) {L : Lay} {s : Sc.σ2}
    (h1 : IsLay C K0 W D q lam L) (h2 : Sc.is2 C.P W D L.second.R ag s) (hag : ag < C.S) {rf : ℕ → Steps ℤ} (hrf : RdF C rf τ) (hl : 1 ≤ lam) (hlam : C.Y + 1 ≤ 2 ^ lam)
    (hB : ∀ r, r * D ≤ C.M → b2 D r ≤ B) :
    let r := Sc.tg2 s c
    let L2 := locLay rf (Sc.ra r.val.1) (Sc.rb r.val.1) W.2 r.val.2.1 L
    IsLay (C.pts P') K0 W D q lam L2.val ∧ Sc.is2 P' W D L2.val.second.R (ag+1) r.val.1 ∧ F2b C.M C.P P' W L2.val.second.R r.val.2.2 ∧
      r.cost + L2.cost ≤ 1201 * ((B + C.M / C.S + C.S + 2) * (lam ^ 2 * (lam + 2 * τ))) := by
  dsimp only
  have hC := h.old
  have hWY := (windows_basic hC.P0 (hD.pos hC.hS).1 hC.hY hW).2.1
  have sz := size_rows (K0 := K0) (D := D) hC (lam := lam) hlam hWY
  have ex := (extra_le rfl rfl h1.first).trans h.keys
  have p := pow_facts (τ := τ) hl
  have hR := (sz C.K).2.2 h1
  have eR : L.second.R.size = #(layer C.P0 W D q) := h1.second.rows.size_eq
  have ls := layer_size (W := W) (q := q) hC hD2; rw [← eR] at ls
  obtain ⟨g1, g2, g3, g4⟩ := Sc.tg2_ok h2 hag hC.P h.next.P h.tog hk.1 hk.2 hWY
  generalize Sc.tg2 s c = r at *
  obtain ⟨v1, v2, -, v3⟩ := locLay_spec (C := C) (P' := P') (I := r.val.2.1) hC h.next h.tog.one hWY h1 (rf := rf) (ra := Sc.ra r.val.1) (rb := Sc.rb r.val.1) hrf
    (fun j hj x => Sc.ra_ok g1 j hj x) (fun i hi z => Sc.rb_ok g1 i hi z) g2 hl (sz _).1 hR (sz C.K).2.1
  refine ⟨v1, by rw [v2]; exact g1, by rw [v2]; exact g3, ?_⟩
  have g4' := g4.trans (hB _ ls.1)
  have v3' := v3.trans (Nat.mul_le_mul_left 1200 (Nat.mul_le_mul_right (lam ^ 2 * (lam + 2 * τ)) (show L.second.R.size + L.first.extra.length + 1 ≤ B + C.M / C.S + C.S + 2 by omega)))
  have g7 : r.cost ≤ (B + C.M / C.S + C.S + 2) * (lam ^ 2 * (lam + 2 * τ)) := g4'.trans ((show B ≤ B + C.M / C.S + C.S + 2 by omega).trans (Nat.le_mul_of_pos_right _ (by omega)))
  omega

end RangeLIS.PaperText.Cube
