import RangeLIS.Short.AdvanceRec

/-!
# Short proof: the cold start of one layer, as cells

**Paper:** `lem:cold-desk` (b), with `lem:one-column` for the first and the last end: `layer_cold`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open WaveLIS
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.BelowHalf.Sel (Two Frame2 legSrc Marks)
open RangeLIS.Curve.Text (L unit_le)
open DynLIS.CubeBlock.K3 (lg_le_of_lt)
open DynLIS.CubeOuter (Price lg)

/-- **lem:one-column** for the first and the last end of a term. -/
theorem cols_spec (e : ℕ) : ∃ q, ∀ (n : ℕ) (t : Pass.Term) (W : ℤ) (A C : Mat) (a c : Entry), t.C₀ ≤ t.C₁ → t.X₁ - t.X₀ ≤ n → 1 ≤ W → W ≤ n → Rising (full t.X₀ t.X₁ 1 W) A →
    a.Reads (full t.X₀ t.X₁ 1 W) A (L n ^ e) → c.Reads (full 1 W t.C₀ t.C₁) C (L n ^ e) → let E := colsT t W a c
    (∀ x, t.Site x → Picks (E.val.1 x) (fun p => A x p + C p t.C₀) (L n ^ q) 1 W ∧ Picks (E.val.2 x) (fun p => A x p + C p t.C₁) (L n ^ q) 1 W) ∧ E.cost ≤ L n ^ q * (1 + W.toNat) := by
  obtain ⟨q, h⟩ := col_build e
  refine ⟨q + 1, fun n t W A C a c c1 x1 w1 w2 hA ha hc => ?_⟩
  have L2 : 6 ≤ L n := Text.six_le n
  have col := fun (z : ℤ) (z1 : t.C₀ ≤ z ∧ z ≤ t.C₁) => h n t.X₀ t.X₁ 1 W z A (fun p => C p z) a (fun p => c p z) w1 (by omega) (by omega) hA
    (fun x p h1 h2 h3 h4 => ha x p (feas_full.2 ⟨⟨h1, h2⟩, h3, h4⟩)) fun p h1 h2 => hc p z (feas_full.2 ⟨⟨h1, h2⟩, z1⟩)
  obtain ⟨u1, u2⟩ := col t.C₀ ⟨le_rfl, c1⟩
  obtain ⟨v1, v2⟩ := col t.C₁ ⟨c1, le_rfl⟩
  have up : L n ^ q ≤ L n ^ (q + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨fun x hx => ⟨(u2 x hx.1 hx.2).dear up, (v2 x hx.1 hx.2).dear up⟩, ?_⟩
  have eW : (W.toNat : ℤ) = W := by omega
  have u1' : (buildCol a (fun p => c p t.C₀) t.X₀ t.X₁ 1 W t.C₀).cost ≤ L n ^ q * (1 + W.toNat) := by zify; refine u1.trans (le_of_eq ?_); rw [eW]; ring
  have v1' : (buildCol a (fun p => c p t.C₁) t.X₀ t.X₁ 1 W t.C₁).cost ≤ L n ^ q * (1 + W.toNat) := by zify; refine v1.trans (le_of_eq ?_); rw [eW]; ring
  simp only [colsT, cost_bind, cost_pure, add_zero]
  calc _ ≤ 2 * (L n ^ q * (1 + W.toNat)) := by omega
    _ ≤ L n * (L n ^ q * (1 + W.toNat)) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem mx_abs {r0 r1 : ℤ} {Y : ℤ} (h : r0 ≤ r1) {f : ℤ → ℤ} (hf : ∀ x, r0 ≤ x → x ≤ r1 → |f x| ≤ Y) : |Pass.mx r0 r1 f| ≤ Y := by
  obtain ⟨x, hx⟩ := Pass.exists_lbest h f
  rw [hx.mx]; exact hf x hx.1.1 hx.1.2

/-- **lem:cold-desk (b), as cells.** -/
theorem layer_cold (e : ℕ) : ∃ e', ∀ (n d Y : ℕ) (Z : List Point) (a b Ω : ℤ) (t : Pass.Term) (i₀ i₁ : ℤ) (rows : List ℤ) (F : Mat) (f : Entry) (l : LayerView), Sorted Z → (Z.map Prod.snd).Nodup → a ≤ b → 1 ≤ Ω →
    t.X₀ ≤ t.X₁ → t.X₀ ≤ t.C₀ → t.C₀ ≤ t.C₁ → t.X₁ ≤ t.C₁ → t.C₁ - t.X₀ ≤ n → i₁ - i₀ < 2 ^ d → i₁ - i₀ ≤ n → RowsOf Z t.X₀ t.X₁ rows →
    Profiles i₀ i₁ t.X₀ t.X₁ Ω F → f.Reads (full i₀ i₁ t.X₀ t.X₁) F (L n ^ e) → l.W ≤ n → Marks a b 1 l.W l.mk' → (∀ p, 1 ≤ p → p ≤ l.W → t.X₀ ≤ (l.mk' p).2 ∧ (l.mk' p).2 ≤ t.C₁) →
    l.fst.old.Reads (full t.X₀ t.X₁ 1 l.W) (legFirst Z a l.mk' Ω) (L n ^ e) → l.snd.old.Reads (full 1 l.W t.C₀ t.C₁) (legSecond Z b l.mk' Ω) (L n ^ e) →
    1 ≤ Y → n ≤ Y → (|t.X₀| ≤ Y ∧ |t.X₁| ≤ Y) ∧ |t.C₀| ≤ Y ∧ |t.C₁| ≤ Y → (∀ i p, i₀ ≤ i → i ≤ i₁ → t.X₀ ≤ p → p ≤ t.X₁ → |F i p| ≤ Y) → (∀ x p, (full t.X₀ t.X₁ 1 l.W).Feas x p → |legFirst Z a l.mk' Ω x p| ≤ Y) → (∀ p z, (full 1 l.W t.C₀ t.C₁).Feas p z → |legSecond Z b l.mk' Ω p z| ≤ Y) →
    let R := coldLRecT d t i₀ i₁ (edgesOf rows).val f l
    (1 ≤ l.ps.size → (∀ κ', L n ^ e' + d + 1 ≤ κ' → R.val.Fits n κ' (4 * (2 * Y)) t l.W i₀ i₁ ∧ ∀ i, i₀ ≤ i → i ≤ i₁ → R.val.At κ' (4 * (2 * Y)) t l.W i (F i) (legFirst Z a l.mk' Ω) (legSecond Z b l.mk' Ω)) ∧
      R.val.Cols (L n ^ e') t l.W (legFirst Z a l.mk' Ω) (legSecond Z b l.mk' Ω)) ∧ R.cost ≤ L n ^ e' * (1 + (coldSpan Z t).length + l.ps.size) := by
  obtain ⟨P₁, h₁⟩ := layer_picks
  obtain ⟨P₂, h₂⟩ := cel_cold
  obtain ⟨q, h₃⟩ := cols_spec e
  obtain ⟨P, hP⟩ : DynLIS.CubeBlock.K3.Cheap fun n κ => P₁.unit n κ + P₂.unit n (P₁.unit n κ + κ) + 1 := by cheap
  refine ⟨P.c + P.e + e + 1 + q + 1, fun n d Y Z a b Ω t i₀ i₁ rows F f l hZ hd hab hΩ x1 x2 c1 c2 n1 n2 n4 hR hF hf wn hm hin hr hc y1 y2 y3 y4 y5 y6 => ?_⟩
  have pr := hP n (L n ^ e)
  beta_reduce at pr
  set κ := L n ^ e with eκ
  have uL : P.unit n κ ≤ L n ^ (P.c + P.e + e + 1) := unit_le P (lg_le_of_lt (by have := Text.lt_L n; omega)) le_rfl
  have L2 : 6 ≤ L n := Text.six_le n
  have top : P.unit n κ + L n ^ q ≤ L n ^ (P.c + P.e + e + 1 + q + 1) := by
    have a1 : L n ^ (P.c + P.e + e + 1) ≤ L n ^ (P.c + P.e + e + 1 + q) := Nat.pow_le_pow_right (by omega) (by omega)
    have a2 : L n ^ q ≤ L n ^ (P.c + P.e + e + 1 + q) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ (L n) (P.c + P.e + e + 1 + q)]
    nlinarith
  have hn := span_few (Z := Z) hd n1
  intro R
  by_cases w0 : l.W < 1
  · have ek : R = coldLRecT d t i₀ i₁ (edgesOf rows).val f l := rfl
    unfold coldLRecT at ek; dsimp only at ek; rw [if_pos (show (l.ps.size : ℤ) < 1 from w0)] at ek
    have s0 : l.ps.size = 0 := by unfold LayerView.W at w0; omega
    refine ⟨fun w => by omega, ?_⟩
    rw [ek]
    simp only [cost_bind, cost_pure, cost_tick]
    exact le_trans (by omega) (Nat.mul_le_mul_left _ (show 1 ≤ 1 + (coldSpan Z t).length + l.ps.size by omega))
  · have w1 : (1 : ℤ) ≤ l.W := not_lt.1 w0
    have eW : l.W.toNat = l.ps.size := by unfold LayerView.W; omega
    have ek : R = coldLRecT d t i₀ i₁ (edgesOf rows).val f l := rfl
    unfold coldLRecT at ek; dsimp only at ek; rw [if_neg (show ¬ (l.ps.size : ℤ) < 1 from w0)] at ek
    obtain ⟨p1, p2, p3, p4⟩ := h₁ n κ d Z a b Ω t i₀ i₁ l.W l.mk' rows (fun p => return (l.mk' p).2) F f l.fst.old l.snd.old hZ hd hΩ hm hin (fun _ _ _ => ⟨rfl, Nat.zero_le _⟩) w1 wn x1 x2 c1 c2 n1 n4 hn hR hF hf hr hc
    obtain ⟨-, o2, o3, -⟩ := steep_a_order hZ hd hΩ t.X₀ t.X₁ t.C₀ t.C₁ hab hm
    have dbl : ∀ {x : ℤ}, |x| ≤ Y → |x| ≤ ((2 * Y : ℕ) : ℤ) := fun h => h.trans (by push_cast; omega)
    have g1 := h₂ n (P₁.unit n κ + κ) d (2 * Y) i₀ i₁ t.X₀ t.X₁ 1 l.W F (legFirst Z a l.mk' Ω) _ f l.fst.old x1 (by omega) w1 (by omega) n2 o2 (hf.mono (Nat.le_add_left _ _)) (hr.mono (Nat.le_add_left _ _))
      (fun i j q q' a1 a2 a3 a4 a5 a6 a7 => by obtain ⟨b1, -, b3⟩ := p2 i j q q' a1 a2 a3 a4 a5 a6 a7; exact ⟨b1, b3.trans (Nat.le_add_right _ _)⟩)
      (by omega) ⟨⟨dbl y3.1.1, dbl y3.1.2⟩, by rw [abs_le]; push_cast; omega, by rw [abs_le]; push_cast; omega⟩ (fun i p a b c d => dbl (y4 i p a b c d)) fun x p f => dbl (y5 x p f)
    have g2 := h₂ n (P₁.unit n κ + κ) d (2 * Y) i₀ i₁ 1 l.W t.C₀ t.C₁ (firstMax t F (legFirst Z a l.mk' Ω)) (legSecond Z b l.mk' Ω) _ _ l.snd.old w1 (by omega) c1 (by omega) n2 o3 (p3.mono (Nat.le_add_right _ _)) (hc.mono (Nat.le_add_left _ _))
      (fun i j q q' a1 a2 a3 a4 a5 a6 a7 => by obtain ⟨b1, b2⟩ := p4 i j q q' a1 a2 a3 a4 a5 a6 a7; exact ⟨b1, b2.trans (Nat.le_add_right _ _)⟩)
      (by omega) ⟨⟨by rw [abs_le]; push_cast; omega, by rw [abs_le]; push_cast; omega⟩, dbl y3.2.1, dbl y3.2.2⟩ (fun i p a b c d => mx_abs x1 fun x x1 x2 => by
        have h1 := y4 i x a b x1 x2
        have h2 := y5 x p (feas_full.2 ⟨⟨x1, x2⟩, c, d⟩)
        push_cast; rw [abs_le] at *; omega) fun p z f => dbl (y6 p z f)
    obtain ⟨k1, k2⟩ := h₃ n t l.W (legFirst Z a l.mk' Ω) (legSecond Z b l.mk' Ω) l.fst.old l.snd.old c1 (by omega) w1 wn o2 hr hc
    rw [ek]
    simp only [val_bind, cost_bind, val_pure, cost_pure, cost_tick, add_zero]
    refine ⟨fun _ => ⟨fun κ' hκ => ?_, fun x hx => ⟨(k1 x hx).1.dear (by omega), (k1 x hx).2.dear (by omega)⟩⟩, ?_⟩
    · have u1 := g1 κ' (by omega)
      have u2 := g2 κ' (by omega)
      exact ⟨⟨⟨u1.1, rfl⟩, u2.1, rfl⟩, fun i i1 i2 => ⟨u1.2 i i1 i2, u2.2 i i1 i2⟩⟩
    · rw [eW] at p1 k2
      set m := (coldSpan Z t).length
      calc _ ≤ 1 + (P₁.unit n κ * (m + l.ps.size + 1) + L n ^ q * (1 + l.ps.size)) := Nat.add_le_add_left (Nat.add_le_add p1 k2) _
        _ ≤ (1 + P₁.unit n κ + L n ^ q) * (1 + m + l.ps.size) := by nlinarith [Nat.zero_le (L n ^ q * m)]
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end RangeLIS.Short
