import RangeLIS.Short.KindBase
import RangeLIS.Short.LegRectsMain
import RangeLIS.Curve.LTextScreens

/-!
# lem:fixed, part 2: the prepared difference of two dates

**Paper:** `lem:fixed`, "Few points": "we compute … the signed rectangles of the present scores by lem:static-index and prepare the difference to those of `τ₀` by lem:signed. … The difference is a sum of `k` signed patches by lem:event-mask.  So lem:history with a single part gives a screen with `≲ k` flags and price `≲ k`."

`gapT`: the index of `L'` minus `L`; `gap_spec`: its exact test, and the screen `sumScreen [test]`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Fixed

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Text (L pow_mono six_le)
open RangeLIS.BelowHalf.Meet (Mat Shape)

/-- `L'` minus `L`, for the rows `r₀ … r₁` and the columns `c₀ … c₁`. -/
def gapT (r₀ r₁ c₀ c₁ : ℤ) (L' L : List Rect) : Steps RectIndex := do
  let M ← mapL (fun x : Rect => ((x.1, -x.2) : Rect)) L
  let R ← appendL L' M
  rectsT r₀ r₁ c₀ c₁ R

/-- The screen of a prepared difference. -/
def gapScreen (A : RectIndex) : Screen := sumScreen [A.testT]

theorem rectSum_neg (R : List Rect) (x z : ℤ) : rectSum (R.map fun x : Rect => ((x.1, -x.2) : Rect)) x z = -rectSum R x z := by
  unfold rectSum
  induction R with
  | nil => rfl
  | cons a R ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; split_ifs <;> ring

/-- **lem:signed and lem:history with a single part**, for the difference `D` of two descriptions with at most `4 n` rectangles each. -/
theorem gap_spec : ∃ β, ∀ (n : ℕ) (r₀ r₁ c₀ c₁ : ℤ) (L' L₀ : List Rect) (D : Mat) (k : ℕ), Curve.Text.Sizes n r₀ r₁ c₀ c₁ → L'.length ≤ 4 * n + 4 → L₀.length ≤ 4 * n + 4 →
    (∀ x ∈ L', x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂) → (∀ x ∈ L₀, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂) → (∀ i z, (full r₀ r₁ c₀ c₁).Feas i z → D i z = rectSum L' i z - rectSum L₀ i z) → Masks (full r₀ r₁ c₀ c₁) k D → 1 ≤ k →
    let A := gapT r₀ r₁ c₀ c₁ L' L₀
    A.cost ≤ L n ^ β * (1 + L'.length + L₀.length) ∧ Exact A.val.testT (full r₀ r₁ c₀ c₁) D (L n ^ β) ∧ (gapScreen A.val).Good (full r₀ r₁ c₀ c₁) D (L n ^ β) (L n ^ β * k) (L n ^ β * k) := by
  obtain ⟨P, hP⟩ := rectGood
  obtain ⟨Q, hQ⟩ := comparisonGood
  obtain ⟨p, hp⟩ := LegRects.unit_square P
  obtain ⟨q, hq⟩ := LegRects.unit_square Q
  refine ⟨p + q + 1, fun n r₀ r₁ c₀ c₁ L' L₀ D k s h1 h2 b1 b2 hD hm hk => ?_⟩
  have six := six_le n
  set R := L' ++ L₀.map fun x : Rect => ((x.1, -x.2) : Rect) with hR
  have len : R.length = L'.length + L₀.length := by rw [hR, List.length_append, List.length_map]
  have good : ∀ x ∈ R, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂ := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact b1 x hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact b2 y hy
  have eq : ∀ i z, (full r₀ r₁ c₀ c₁).Feas i z → D i z = rectSum R i z := fun i z f => by
    rw [hD i z f, hR, rectSum_append, rectSum_neg]; ring
  have small : n + (8 * n + 8) ≤ 4 * (n + 2) ^ 2 := by nlinarith
  have one : ∀ a, 1 ≤ L n ^ a := fun a => Nat.pow_pos (by omega)
  have u : P.unit (n + R.length) 0 ≤ L n ^ p := hp n _ (by omega)
  have w : Q.unit (n + (8 * n + 8)) 0 ≤ L n ^ q := hq n _ small
  obtain ⟨g1, -, g3⟩ := hP n r₀ r₁ c₀ c₁ R s.rows.1 s.rows.2 s.cols.1 s.cols.2 good
  have H := hQ n (8 * n + 8) r₀ r₁ c₀ c₁ [(R, k)] s.rows.1 s.rows.2 s.cols.1 s.cols.2 fun C hC => by
    obtain rfl := List.mem_singleton.1 hC
    exact ⟨by dsimp only; omega, good, hm.congr fun i z f => (eq i z f).symm, hk⟩
  have e1 : matSum ([(R, k)].map fun C => (rectSum C.1, C.2)) = rectSum R := by funext i z; simp [matSum]
  have e2 : countSum ([(R, k)].map fun C => (rectSum C.1, C.2)) = k := by simp [countSum]
  dsimp only at H
  rw [e1, e2] at H
  have pq : L n ^ p ≤ L n ^ (p + q + 1) := pow_mono n (by omega)
  have qq : L n ^ q ≤ L n ^ (p + q + 1) := pow_mono n (by omega)
  have two : 2 ≤ L n ^ (p + q + 1) := le_trans (by rw [pow_one]; omega : 2 ≤ L n ^ 1) (pow_mono n (by omega))
  intro A
  have ev : A.val = (rectsT r₀ r₁ c₀ c₁ R).val := rfl
  have ec : A.cost = (L₀.length + 1) + ((L'.length + 1) + (rectsT r₀ r₁ c₀ c₁ R).cost) := rfl
  rw [ev, ec]
  refine ⟨?_, fun B hB => ?_, ?_⟩
  · have k1 := g1.trans (Nat.mul_le_mul_right _ u)
    have k2 : 6 * L n ^ p ≤ L n ^ (p + q + 1) := by
      calc _ ≤ L n ^ p * L n := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ six
        _ = L n ^ (p + 1) := (pow_succ _ _).symm
        _ ≤ _ := pow_mono n (by omega)
    have k3 := Nat.mul_le_mul_right (1 + L'.length + L₀.length) k2
    have k4 := Nat.mul_le_mul_right (1 + L'.length + L₀.length) (one p)
    rw [len, show L'.length + L₀.length + 1 = 1 + L'.length + L₀.length by ring] at k1
    rw [Nat.mul_assoc] at k3
    omega
  · obtain ⟨t1, t2⟩ := g3 B hB
    refine ⟨fun c => (t1 c).trans ?_, t2.trans (u.trans pq)⟩
    exact forall₂_congr fun i z => imp_congr_right fun hz => by rw [eq i z (hB.2 i z hz)]
  · have H' : (gapScreen (rectsT r₀ r₁ c₀ c₁ R).val).Good (full r₀ r₁ c₀ c₁) (rectSum R) _ _ _ := H
    refine (Screen.Good.congr ⟨fun X hX o => ?_, fun X hX o => ?_⟩ eq)
    · obtain ⟨a1, a2⟩ := H'.points X hX o
      exact ⟨a1, a2.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (w.trans qq)) (Nat.mul_le_mul_right _ (w.trans qq)))⟩
    · obtain ⟨a1, a2, a3⟩ := H'.test X hX o
      exact ⟨a1, a2.trans (Nat.mul_le_mul_right _ two), a3.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (w.trans qq)) (Nat.mul_le_mul_right _ (w.trans qq)))⟩

end RangeLIS.Short.Fixed
