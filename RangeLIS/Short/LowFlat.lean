import RangeLIS.Short.LowSeats
import RangeLIS.Short.AdvanceStatic

/-!
# Short proof, low calculations, 5: the finished helper

**Paper:** `lem:advance`, last paragraph: "with the description by at most `2V'` rectangles at both saves, `Lemma signed` and `Lemma history` give the finished helper".

**`over_ok`**: from the rectangles of two dates, at most `2V+1` each, `overT` makes the exact test of the change and a screen with `≲ k` flags; it takes `≲ 1 + V` time.
The exponent is a constant: the prices of a finished low rectangle do not depend on the groups inside.
-/

set_option autoImplicit false

namespace RangeLIS.Short.LowT

open Steps
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve (Screen full Rect rectSum Exact Path sumScreen)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

variable {W : Truth} {b u D : ℕ}

/-- Rectangles of one date, as `LowKit.Ok` gives them. -/
def Told (d μ e : ℤ) (V : ℕ) (rs : List Rect) (M : Mat) : Prop := rs.length ≤ 2 * V + 1 ∧ (∀ x ∈ rs, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂) ∧ ∀ x z, (full d (μ - 1) μ e).Feas x z → rectSum rs x z = M x z

theorem over_ok : ∃ a, ∀ (n V k : ℕ) (d μ e : ℤ) (old new : List Rect) (M M' : Mat), d < μ → μ ≤ e → e - d ≤ n → V ≤ n → Told d μ e V old M → Told d μ e V new M' → Path (full d (μ - 1) μ e) k M M' → 1 ≤ k →
    let q := overT d μ e old new
    q.cost ≤ L n ^ a * (1 + V) ∧ Exact q.val.2 (full d (μ - 1) μ e) (fun p j => M' p j - M p j) (L n ^ a) ∧
      q.val.1.Good (full d (μ - 1) μ e) (fun p j => M' p j - M p j) (L n ^ a) (L n ^ a * k) (L n ^ a * k) := by
  obtain ⟨P₁, h₁⟩ := Curve.rectGood
  obtain ⟨P₂, h₂⟩ := Curve.comparisonGood
  refine ⟨(P₁.c + 5 * P₁.e + 0 + 1) + (P₂.c + 5 * P₂.e + 0 + 1) + 3, ?_⟩
  intro n V k d μ e old new M M' hd he hn hV ho hw p k1 q
  obtain ⟨o1, o2, o3⟩ := ho
  obtain ⟨w1, w2, w3⟩ := hw
  obtain ⟨rs, hrs⟩ : ∃ rs, rs = old.map (fun x : Rect => (x.1, -x.2)) ++ new := ⟨_, rfl⟩
  have len : rs.length ≤ 4 * V + 2 := by rw [hrs, List.length_append, List.length_map]; omega
  have six := Curve.Text.six_le n
  have big : DynLIS.CubeOuter.lg (n + (4 * V + 2)) ≤ L n ^ 5 := by
    have h1 := Curve.Text.lt_L n
    have h2 : 2 ^ L n ≤ many n 0 := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ (by omega))
    exact (DynLIS.CubeBlock.K3.lg_mono (by omega : n + (4 * V + 2) ≤ many n 0)).trans (lg_many n 0)
  have S := Curve.leg_screen h₁ h₂ (n := n) (u := 4 * V + 2) (c := k) (r₀ := d) (r₁ := μ - 1) (c₀ := μ) (c₁ := e) (rs := rs) (M := M) (M' := M') (by omega) (by omega) he (by omega)
    (fun x hx => by
      rw [hrs] at hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact o2 y hy
      · exact w2 x hx)
    (fun x z f => by rw [hrs, Curve.rectSum_append, Curve.rectSum_neg, o3 x z f, w3 x z f]; ring) p k1 len
  obtain ⟨s1, s2, s3⟩ := S
  have u1 := unit_pow P₁ big (Nat.zero_le (L n ^ 0))
  have u2 := unit_pow P₂ big (Nat.zero_le (L n ^ 0))
  obtain ⟨A, hA⟩ : ∃ A, A = L n ^ (P₁.c + 5 * P₁.e + 0 + 1) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = L n ^ (P₂.c + 5 * P₂.e + 0 + 1) := ⟨_, rfl⟩
  rw [← hA] at u1
  rw [← hB] at u2
  have A1 : 1 ≤ A := by rw [hA]; exact Nat.one_le_pow _ _ (by omega)
  have B1 : 1 ≤ B := by rw [hB]; exact Nat.one_le_pow _ _ (by omega)
  have eA : L n ^ ((P₁.c + 5 * P₁.e + 0 + 1) + (P₂.c + 5 * P₂.e + 0 + 1) + 3) = A * B * L n ^ 3 := by rw [pow_add, pow_add, ← hA, ← hB]
  rw [eA]
  have l3 : 216 ≤ L n ^ 3 := by calc 216 = 6 ^ 3 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left six 3
  have AB : 1 ≤ A * B := Nat.mul_pos A1 B1
  have b1 : A ≤ A * B * L n ^ 3 := by
    calc A = A * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ B1) (by omega)
  have b2 : 2 * B ≤ A * B * L n ^ 3 := by
    calc 2 * B = 1 * B * 2 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ A1) (by omega)
  have eq : q = (do let rs ← mapL (fun x : Rect => (x.1, -x.2)) old; let rs ← appendL rs new; let R ← Curve.rectsT d (μ - 1) μ e rs; return (sumScreen [R.testT], R.testT)) := rfl
  have qv : q.val = (sumScreen [(Curve.rectsT d (μ - 1) μ e rs).val.testT], (Curve.rectsT d (μ - 1) μ e rs).val.testT) := by
    rw [eq, hrs]; simp only [val_bind, val_mapL, val_appendL, val_pure]
  have qc : q.cost ≤ (Curve.rectsT d (μ - 1) μ e rs).cost + 2 * (old.length + 1) := by
    rw [eq, hrs]; simp only [cost_bind, val_mapL, cost_mapL, val_appendL, cost_appendL, cost_pure, List.length_map]; omega
  rw [qv]
  refine ⟨qc.trans ?_, fun R hR => ⟨(s2 R hR).1, ((s2 R hR).2.trans u1).trans b1⟩, Curve.Little.good_mono s3 (fun _ _ _ => rfl) (u2.trans (by omega)) ?_ ?_⟩
  · have a1 := s1.trans (Nat.mul_le_mul u1 (Nat.succ_le_succ len))
    calc _ ≤ A * (4 * V + 2).succ + 2 * (old.length + 1) := Nat.add_le_add_right a1 _
      _ ≤ A * (4 * V + 3) + A * (4 * V + 4) := Nat.add_le_add_left (le_trans (by omega) (Nat.le_mul_of_pos_left _ A1)) _
      _ ≤ A * (8 * (1 + V)) := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
      _ = A * 1 * 8 * (1 + V) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ B1) (by omega))
  · exact Nat.mul_le_mul_right _ (le_trans (by omega) b2)
  · exact Nat.mul_le_mul_right _ (u2.trans (by omega))

/-- A rectangle has at most `n` as its score. -/
theorem score_small (hW : W.Ok b) {I : Place} (hI : I.Ok W) (D : ℕ) : transAt W I D I.d I.e ≤ W.n := by
  have l := few_pts hW hI D
  have de := hI.labels.2.1
  unfold transAt transfer
  rw [if_pos de]
  exact (Curve.score_le_length _ _ _).trans (by exact_mod_cast l)

/-- The scores of the low rectangle at two dates. -/
theorem low_path (hW : W.Ok b) {I : Place} (hI : I.Ok W) (h : u ≤ D) (x₀ x₁ z₀ z₁ : ℤ) : Path (full x₀ x₁ z₀ z₁) (I.own W u D).length (transAt W I u) (transAt W I D) :=
  (steep_a_path (Ω := Om W.n) (dates_own hW h) (by have := (Om_big W.n).2; omega) x₀ x₁ z₀ z₁ hI.slab.2.1 (marks_ends hI.slab.2.1 z₀ z₁)).1

end RangeLIS.Short.LowT
