import RangeLIS.Curve.PCellHigh

/-!
# D4: **`HighOk`** from the list of the statements

**Paper:** `lem:high-step`.

**`high_of`**: the statements of `PCellStatements.lean` with `StayOk` give `Comp.HighOk B highTool`.  The constant `K'` of the statements is taken at a smaller power of the logarithm; the sum over the `≲ 1` layers and over the life costs three more powers and a factor `4`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps Comp
open RangeLIS.PaperText.Below (bits Ev)

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B b κ : ℕ} {I : Place} {q : Plot} {D v : ℕ}

/-- A smaller power of the logarithm, and the constant that belongs to it. -/
theorem Env.low {b' : ℕ} {st : Stage} {K K₁ K' : ℕ} (h : Env B b p st k κ₀ K K₁ K' A Z W I q v) (hb : b' ≤ b) : Env B b' p st k κ₀ K K₁ ((2 * bits p.n) ^ b' * K₁ ^ b') A Z W I q v := by
  have g := (h.less hb).big
  exact ⟨⟨g.par, g.deep, g.place, g.read, le_rfl⟩, h.le, h.kids, h.truth, h.site, h.high, h.rank⟩

/-- The number of layers is a power of the logarithm. -/
theorem draws_pow (B : ℕ) : ∃ e, ∀ n, Sample.draws B n + 1 ≤ (2 * bits n) ^ e := by
  have m : Mild fun n _ => Sample.draws B n + 1 := by
    unfold Sample.draws
    exact ((Mild.const _).mul (Mild.pow ⟨1, fun n K hK => by rw [pow_one, pow_one]; nlinarith [Nat.zero_le (bits n), Nat.mul_le_mul_left (bits n) hK]⟩ 5)).add (Mild.const 1)
  obtain ⟨e, h⟩ := m
  exact ⟨e, fun n => by have := h n 1 le_rfl; rwa [one_pow, mul_one] at this⟩

theorem birth_age : (birthT (A := A) q).val.age = 0 := rfl

theorem high_of (hPicks : PicksOk B) (hBirth : BirthOk B) (hEvent : EventOk B) (hRest : RestOk B) (hClose : CloseOk B) (hDeep : DeepOk B) (hStand : StandOk B) (hStay : StayOk B) (hGrab : GrabOk B) (hShifts : ShiftsOk B) (hGeo : GeoOk B)
    (hSame : SameOk B) (hBill : BillOk B) : HighOk B highTool := by
  obtain ⟨e1, h1⟩ := hPicks
  obtain ⟨e2, h2⟩ := hBirth
  obtain ⟨e3, h3⟩ := hEvent
  obtain ⟨e4, h4⟩ := hRest
  obtain ⟨e5, h5⟩ := hClose
  obtain ⟨e6, h6⟩ := hDeep
  obtain ⟨e7, h7⟩ := hStand
  obtain ⟨e8, h8⟩ := hStay
  obtain ⟨e9, h9⟩ := hGrab
  obtain ⟨e10, h10⟩ := hShifts
  obtain ⟨e11, h11⟩ := hGeo
  obtain ⟨e12, h12⟩ := hSame
  obtain ⟨e13, h13⟩ := hBill
  obtain ⟨e, he⟩ : ∃ e, e = e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10 + e11 + e12 + e13 := ⟨_, rfl⟩
  obtain ⟨b1, h1⟩ := h1 e (by omega)
  obtain ⟨b2, h2⟩ := h2 e (by omega)
  obtain ⟨b3, h3⟩ := h3 e (by omega)
  obtain ⟨b4, h4⟩ := h4 e (by omega)
  obtain ⟨b5, h5⟩ := h5 e (by omega)
  obtain ⟨b6, h6⟩ := h6 e (by omega)
  obtain ⟨b7, h7⟩ := h7 e (by omega)
  obtain ⟨b8, h8⟩ := h8 e (by omega)
  obtain ⟨b9, h9⟩ := h9 e (by omega)
  obtain ⟨b10, h10⟩ := h10 e (by omega)
  obtain ⟨b11, h11⟩ := h11 e (by omega)
  obtain ⟨b12, h12⟩ := h12 e (by omega)
  obtain ⟨b13, h13⟩ := h13 e (by omega)
  obtain ⟨eQ, hQ⟩ := draws_pow B
  obtain ⟨b, hb⟩ : ∃ b, b = b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12 + b13 + eQ := ⟨_, rfl⟩
  refine ⟨b + eQ + 2, fun p st κ₀ K K₁ K' A Z W I M g C q D v shut big le kids hW hn hr hl hg hC hf hP hA => ?_⟩
  simp only [if_true] at hP hA
  obtain ⟨k, E'⟩ := Env.of big le kids hW hn hr hl hg hf
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = (2 * bits p.n) ^ b * K₁ ^ b := ⟨_, rfl⟩
  have E : Env B b p st k κ₀ K K₁ K₀ A Z W I q v := by rw [hK₀]; exact E'.low (by omega)
  have L1 := one_le_bits p.n
  have k1 : 1 ≤ K₁ := (Nat.one_le_pow _ _ (by omega)).trans (big.read.1.trans big.read.2)
  -- the constants
  have one : 1 ≤ K₀ := by rw [hK₀]; exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos k1)
  have Q : W.Q + 1 ≤ (2 * bits p.n) ^ eQ := by rw [hW.layers, hn]; exact hQ p.n
  have up : (2 * bits p.n) ^ eQ * ((2 * bits p.n) ^ 2 * K₀) ≤ K' := by
    refine le_trans (le_of_eq ?_) ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right k1 (show b ≤ b + eQ + 2 by omega))).trans big.up)
    rw [hK₀, pow_add, pow_add]; ring
  have four : 4 ≤ (2 * bits p.n) ^ 2 := (by norm_num : 4 = 2 ^ 2).le.trans (Nat.pow_le_pow_left (by omega) 2)
  have c1 : (K₀ + 1) * (W.Q + 1) ≤ K' := by
    refine le_trans ?_ up
    rw [Nat.mul_comm]
    refine Nat.mul_le_mul Q ((by omega : K₀ + 1 ≤ 4 * K₀).trans (Nat.mul_le_mul_right _ four))
  have c2 : 4 * K₀ ≤ K' := (Nat.mul_le_mul_right _ four).trans ((Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))).trans up)
  have few : W.Q ≤ K₀ := by
    refine (Nat.le_succ _).trans (Q.trans ?_)
    rw [hK₀]
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos k1))
  have hS : 1 ≤ st.N.S := by rw [E.big.place.num.same.1]; exact E.big.par.one.1
  have site := E.site
  have dq := site.dates
  -- the life
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = small W e := ⟨_, rfl⟩
  have life : ∀ u, q.D ≤ u → u ≤ v → Alive (A := A) Z W p k κ₀ B κ I q st.N.S K₀ u := by
    have g2 := h2 p st k κ₀ K K₁ K₀ A Z W I q v (E.less (by omega))
    have g3 := h3 p st k κ₀ K K₁ K₀ A Z W I q v (E.less (by omega))
    have g4 := h4 p st k κ₀ K K₁ K₀ A Z W I q v (E.less (by omega))
    rw [← hκ] at g2 g3 g4
    exact alive_of hS g2 g3 g4 birth_age
  have bill := h13 p st k κ₀ K K₁ K₀ A Z W I q v (E.less (by omega))
  have close := h5 p st k κ₀ K K₁ K₀ A Z W I q v (E.less (by omega))
  rw [← hκ] at bill close
  obtain ⟨gv, X, bX, cX⟩ := life v dq.2.1 le_rfl
  have cost : (run A W I q v).cost ≤ (3 * K₀) * (st.N.S + q.p) + (4 * K₀) * st.N.S * (home I q).loc W v := by
    have := bill _ X gv bX
    obtain ⟨y, hy⟩ : ∃ y, y = (home I q).loc W v := ⟨_, rfl⟩
    rw [← hy] at this cX ⊢
    have a1 : (2 * (K₀ * st.N.S) + 1) * y ≤ 3 * (K₀ * st.N.S) * y := Nat.mul_le_mul_right _ (by have := Nat.mul_pos one hS; omega)
    have a2 : 1 ≤ K₀ * (st.N.S + q.p) := Nat.mul_pos one (by omega)
    have a3 : 3 * K₀ * (st.N.S + q.p) = K₀ * (st.N.S + q.p) + K₀ * (st.N.S + q.p) + K₀ * (st.N.S + q.p) := by ring
    have a4 : 4 * K₀ * st.N.S * y = K₀ * st.N.S * y + 3 * (K₀ * st.N.S) * y := by ring
    omega
  have due : (3 * K₀) * (st.N.S + q.p) + (4 * K₀) * st.N.S * (home I q).loc W v ≤ dueT st.N K' W I q v := by
    unfold dueT
    have a2 := Nat.mul_le_mul_right (st.N.S + q.p) ((Nat.mul_le_mul_right K₀ (by norm_num : 3 ≤ 4)).trans c2)
    have a3 : 4 * K₀ * st.N.S * (home I q).loc W v ≤ K' * st.N.S * (home I q).loc W v := by gcongr
    have a4 : (I.sub q.dom q.D).loc W v = (home I q).loc W v := rfl
    rw [a4]; omega
  -- the state at `v`, closed or not
  obtain ⟨c, hc⟩ : ∃ c, c = ((highTool A).at W I q v shut).val := ⟨_, rfl⟩
  have state : c.Good Z W p k κ₀ B κ I q v ∧ (shut = true → c.Shut W I q κ v) := by
    cases shut
    · exact ⟨by rw [hc]; exact gv, fun h => Bool.noConfusion h⟩
    · obtain ⟨x1, x2, -⟩ := close _ gv
      rw [hc, run_shut.1]
      exact ⟨by rw [x1]; exact gv.shut _, fun _ => x2⟩
  have offer : Offer Z W p st k κ₀ B κ K₀ I q c v shut := by
    have g1 := h1 p st k κ₀ K K₁ K₀ A Z W I q v (E.less (by omega))
    have g6 := h6 p st k κ₀ K K₁ K₀ A Z W I q v (E.less (by omega))
    have g7 := h7 p st k κ₀ K K₁ K₀ A Z W I q v (E.less (by omega))
    have g8 := h8 p st k κ₀ K K₁ K₀ A Z W I q v (E.less (by omega))
    have g9 := h9 p st k κ₀ K K₁ K₀ A Z W I q v (E.less (by omega))
    have g10 := h10 p st k κ₀ K K₁ K₀ A Z W I q v (E.less (by omega))
    have g11 := h11 p st k κ₀ K K₁ K₀ A Z W I q v (E.less (by omega))
    rw [← hκ] at g6 g7 g8 g9 g10 g11
    exact ⟨state.1, state.2, few, g1, g6 c state.1, g7 c state.1, g8 c state.1, g11 c state.1, g10 c state.1, fun L hL => g9 L (state.1.each L hL)⟩
  refine ⟨⟨?_, fun u u1 u2 => ?_⟩, cost.trans due, fun hs => ?_⟩
  · have := offer.term site hS c1 hg hl hC hP hA
    rw [hc] at this; exact this
  · have g12 := h12 p st k κ₀ K K₁ K₀ A Z W I q v (E.less (by omega))
    rw [← hκ] at g12
    have := g12 _ _ u C u2 (life u u1 u2).1 state.1
    rw [hc] at this; exact this
  · obtain ⟨-, -, x3⟩ := close _ gv
    show ((highTool A).at W I q v true).cost ≤ (run A W I q v).cost + _
    rw [run_shut.2]
    refine Nat.add_le_add_left (x3.trans ?_) _
    exact Nat.mul_le_mul ((Nat.le_mul_of_pos_left _ (by norm_num)).trans c2) (Nat.add_le_add_left hl.grown _)

end RangeLIS.Curve.Ind.Tall
