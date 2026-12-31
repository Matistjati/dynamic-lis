import RangeLIS.Short.FixedDefs
import RangeLIS.Short.LeafSide

/-!
# lem:fixed, part 13: the live maxima of a group

**Paper:** `lem:fixed`: "The live maxima are started …, by lem:cold-desk (a), after `≲ 1 + m'` time for a group with `m'` points."

**`cold_one`**: `coldOneT` gives them; the kept rows are found by sorting the heights.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Fixed

open RangeLIS.Steps
open WaveLIS (Point Sorted)
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Text (L pow_mono six_le unit_le lg_le_L)
open RangeLIS.BelowHalf.Meet (Mat)
open DynLIS.CubeOuter (lg)
open Pass (Term)

/-- The rows of `coldOneT`. -/
def rowsT (d e : ℤ) (Z : List PaperText.Below.Pt) : Steps (List ℤ) := do
  let hs ← mapL (fun c : PaperText.Below.Pt => c.2 - 1) Z
  let hs ← sortT (fun x y => decide (x ≤ y)) hs
  appendL hs [e]

theorem rows_ok {d e : ℤ} {Z : List PaperText.Below.Pt} (hd : (Z.map Prod.snd).Nodup) (hin : ∀ c ∈ Z, d < c.2 ∧ c.2 ≤ e) (hde : d ≤ e) :
    RowsOf Z d e (rowsT d e Z).val ∧ ∀ N, Z.length ≤ N → (rowsT d e Z).cost ≤ (12 * lg N + 15) * (Z.length + 1) := by
  obtain ⟨s1, s2, s3⟩ := sortT_spec (fun x y : ℤ => decide (x ≤ y)) (Z.map fun c => c.2 - 1)
  have srt := s2 (fun a b c h h' => by rw [decide_eq_true_eq] at *; omega) fun a b => by rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega
  have ev : (rowsT d e Z).val = (sortT (fun x y : ℤ => decide (x ≤ y)) (Z.map fun c => c.2 - 1)).val ++ [e] := by simp [rowsT]
  have nd : (Z.map fun c => c.2 - 1).Nodup := by
    have : (Z.map fun c => c.2 - 1) = (Z.map Prod.snd).map fun y => y - 1 := by rw [List.map_map]; rfl
    rw [this]; exact hd.map fun x y h => by have h : x - 1 = y - 1 := h; omega
  have mem : ∀ x, x ∈ (sortT (fun x y : ℤ => decide (x ≤ y)) (Z.map fun c => c.2 - 1)).val ↔ ∃ c ∈ Z, c.2 - 1 = x := fun x => by rw [s1.mem_iff, List.mem_map]
  refine ⟨⟨?_, fun x => ?_⟩, fun N hN => ?_⟩
  · rw [ev, List.pairwise_append]
    refine ⟨(srt.and (s1.nodup_iff.2 nd)).imp fun h => ?_, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    · obtain ⟨h1, h2⟩ := h
      rw [decide_eq_true_eq] at h1; exact lt_of_le_of_ne h1 h2
    · obtain ⟨c, hc, rfl⟩ := (mem x).1 hx
      rw [List.mem_singleton] at hy; have := hin c hc; omega
  · rw [ev, List.mem_append, mem, List.mem_singleton]
    constructor
    · rintro (⟨c, hc, rfl⟩ | rfl)
      · have := hin c hc; exact ⟨by omega, Or.inr ⟨c, hc, by ring⟩⟩
      · exact ⟨⟨hde, le_rfl⟩, Or.inl rfl⟩
    · rintro ⟨-, rfl | ⟨c, hc, h⟩⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨c, hc, by omega⟩
  · have := s3 N (by rw [List.length_map]; exact hN)
    have l := s1.length_eq
    have ec : (rowsT d e Z).cost = (Z.length + 1) + ((sortT (fun x y : ℤ => decide (x ≤ y)) (Z.map fun c => c.2 - 1)).cost + ((sortT (fun x y : ℤ => decide (x ≤ y)) (Z.map fun c => c.2 - 1)).val.length + 1)) := by
      simp only [rowsT, cost_bind, val_bind, cost_mapL, val_mapL, cost_appendL]
    rw [ec, l]
    rw [List.length_map] at this ⊢
    calc _ ≤ (Z.length + 1) + ((12 * lg N + 13) * (Z.length + 1) + (Z.length + 1)) := by omega
      _ = _ := by ring

/-- **The live maxima of the only term of a group.** -/
theorem cold_one (a : ℕ) : ∃ a', ∀ (n : ℕ) (Z : List PaperText.Below.Pt) (Ω x y d e i₀ i₁ : ℤ) (F : Mat) (f r : Entry), 1 ≤ Ω → Sorted Z → (Z.map Prod.snd).Nodup → (∀ c ∈ Z, d < c.2 ∧ c.2 ≤ e) → x ≤ y → d ≤ e → e - d ≤ n → i₁ - i₀ ≤ n → Z.length ≤ n →
    Profiles i₀ i₁ d e Ω F → f.Reads (full i₀ i₁ d e) F (L n ^ a) → r.Reads (full d e d e) (transfer Z x y Ω) (L n ^ a) →
    let K := coldOneT n d e i₀ i₁ Z f r
    (∃ I, K.val.Good d e d e i₀ i₁ F (transfer Z x y Ω) I (L n ^ a')) ∧ K.cost ≤ L n ^ a' * (Z.length + 1) := by
  obtain ⟨P, hP⟩ := cold_ord
  refine ⟨(P.c + P.e + a + 1) + 3, fun n Z Ω x y d e i₀ i₁ F f r hΩ hZ hd hin hxy hde n1 n2 n3 hF hf hr => ?_⟩
  obtain ⟨r1, r2⟩ := rows_ok hd hin hde
  have r2 := r2 n n3
  have six := six_le n
  have wide : ((n : ℕ) : ℤ) < 2 ^ lg n := by
    have : n < 2 ^ lg n := lt_trans (by omega) (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n + 2))
    exact_mod_cast this
  have sp : (coldSpan Z ⟨d, e, d, e⟩).length ≤ Z.length := List.length_filter_le _ _
  obtain ⟨⟨I, g1⟩, g2⟩ := hP n (L n ^ a) (lg n) Z x y Ω ⟨d, e, d, e⟩ i₀ i₁ (rowsT d e Z).val F f r hZ hd hxy hΩ hde le_rfl hde le_rfl n1 (by dsimp only; omega) (Nat.le_succ _) n2 (sp.trans n3) r1 hF hf hr
  have u : P.unit n (L n ^ a) ≤ L n ^ (P.c + P.e + a + 1) := unit_le P (lg_le_L n) le_rfl
  have ev : (coldOneT n d e i₀ i₁ Z f r).val = (coldOrdT (lg n) ⟨d, e, d, e⟩ i₀ i₁ (rowsT d e Z).val f r).val := rfl
  have ec : (coldOneT n d e i₀ i₁ Z f r).cost = (rowsT d e Z).cost + (coldOrdT (lg n) ⟨d, e, d, e⟩ i₀ i₁ (rowsT d e Z).val f r).cost := by
    simp only [coldOneT, rowsT, cost_bind, val_bind, val_appendL]; omega
  intro K
  refine ⟨⟨I, ?_⟩, ?_⟩
  · rw [show K.val = _ from ev]
    exact g1.mono (u.trans (pow_mono n (by omega)))
  · rw [show K.cost = _ from ec]
    have lgL := lg_le_L n
    have o := L_one n (P.c + P.e + a + 1)
    generalize P.c + P.e + a + 1 = q at *
    have x1 : 12 * lg n + 15 ≤ 15 * L n := by omega
    have x2 : 15 * L n + L n ^ q ≤ L n ^ (q + 3) := by
      have e : L n ^ (q + 3) = L n ^ q * (L n * L n * L n) := by ring
      rw [e]
      have h1 : 36 * L n ≤ L n * L n * L n := Nat.mul_le_mul_right _ (Nat.mul_le_mul six six)
      calc _ ≤ L n ^ q * (15 * L n) + L n ^ q * L n := Nat.add_le_add (Nat.le_mul_of_pos_left _ o) (Nat.le_mul_of_pos_right _ (by omega))
        _ = L n ^ q * (16 * L n) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    calc _ ≤ 15 * L n * (Z.length + 1) + L n ^ q * (Z.length + 1) := Nat.add_le_add (r2.trans (Nat.mul_le_mul_right _ x1)) (g2.trans (Nat.mul_le_mul u (by omega)))
      _ = (15 * L n + L n ^ q) * (Z.length + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ x2

end RangeLIS.Short.Fixed
