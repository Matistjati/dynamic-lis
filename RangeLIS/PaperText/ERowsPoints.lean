import RangeLIS.PaperText.EShared
import RangeLIS.PaperText.EScores

/-!
# `E*.lean`, part 31: the paragraph "Rows without points" after `lem:shared` (a section of an earlier version of the text)

The columns are vertices `v z` of the slab: `v z = (b,z)` for the transfer, `v z = p_z` for the first legs. The rows are heights at the slot `a`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

variable {P : Finset Pt} {a : ℤ}

/-- a bound for the difference between the largest and the smallest value -/
theorem osc_le {F : Frame} {σ : ℤ → ℤ → ℤ} {s : ℤ} {M : ℕ} (h : ∀ z z', F.Feas (s + 1) z → F.Feas (s + 1) z' → (σ s z - σ (s + 1) z) - (σ s z' - σ (s + 1) z') ≤ M) : osc F σ s ≤ M := by
  unfold osc
  rw [Int.toNat_le]
  rcases Set.eq_empty_or_nonempty {d | ∃ z z', F.Feas (s + 1) z ∧ F.Feas (s + 1) z' ∧ d = (σ s z - σ (s + 1) z) - (σ s z' - σ (s + 1) z')} with e | ne
  · rw [e, Int.csSup_empty]; exact Int.natCast_nonneg M
  · exact csSup_le ne fun d ⟨z, z', h1, h2, e⟩ => e ▸ h z z' h1 h2

/-- "two neighbouring rows `s` and `s+1` have the same scores at all common columns unless a point has the height `s+1`" -/
theorem same_scores {v : Pt} {s : ℤ} (h : ∀ c ∈ P, a < c.1 → c ≤ v → c.2 ≠ s + 1) : ch P (a, s) v = ch P (a, s + 1) v :=
  ch_congr fun c => ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, ⟨h2.1, lt_of_le_of_ne (Int.add_one_le_of_lt h2.2) (h c h1 h2.1 h3).symm⟩, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, ⟨h2.1, (lt_add_one s).trans h2.2⟩, h3⟩⟩

/-- "the rows `s` for which `s+1` is the height of a point", in the slab `(a,b]` -/
def IsStep (P : Finset Pt) (a b s : ℤ) : Prop := ∃ c ∈ P, (a < c.1 ∧ c.1 ≤ b) ∧ c.2 = s + 1

/-- "If the weights `ω_i` do not decrease with `s`, then in an interval of rows without such a step the last row is the best." -/
theorem last_best {b : ℤ} {ω : ℤ → ℤ} {v : Pt} (hv : v.1 ≤ b) {y : ℤ} : ∀ (k : ℕ) (s : ℤ), s + k = y → (∀ r, s ≤ r → r < y → ω r ≤ ω (r + 1)) → (∀ r, s ≤ r → r < y → ¬ IsStep P a b r) →
    ω s + ch P (a, s) v ≤ ω y + ch P (a, y) v
  | 0, s, e, _, _ => by obtain rfl : s = y := by omega
                        exact le_rfl
  | k + 1, s, e, hw, hn => by
    have ih := last_best hv k (s + 1) (by push_cast at e; omega) (fun r h1 h2 => hw r (by omega) h2) fun r h1 h2 => hn r (by omega) h2
    have e1 : ch P (a, s) v = ch P (a, s + 1) v := same_scores fun c h1 h2 h3 h4 => hn s le_rfl (by push_cast at e; omega) ⟨c, h1, ⟨h2, h3.1.trans hv⟩, h4⟩
    have := hw s le_rfl (by push_cast at e; omega)
    rw [e1]; omega

/-- "So we build the tree only over the rows `s` for which `s+1` is the height of a point, and over the last row. A question about an interval of rows looks also at the last feasible row of the interval": for every row `s ≤ y` there is
one of the rows of the tree, or the row `y`, between `s` and `y` that is as good. -/
theorem enough_rows {b : ℤ} {ω : ℤ → ℤ} {v : Pt} (hv : v.1 ≤ b) {x y : ℤ} (hw : ∀ r, x ≤ r → r < y → ω r ≤ ω (r + 1)) {s : ℤ} (h1 : x ≤ s) (h2 : s ≤ y) :
    ∃ t, s ≤ t ∧ t ≤ y ∧ (IsStep P a b t ∨ t = y) ∧ ω s + ch P (a, s) v ≤ ω t + ch P (a, t) v := by
  classical
  have ne : ∃ k : ℕ, s + k ≤ y ∧ (IsStep P a b (s + k) ∨ s + k = y) := ⟨(y - s).toNat, by omega, Or.inr (by omega)⟩
  obtain ⟨g1, g2⟩ := Nat.find_spec ne
  refine ⟨s + Nat.find ne, by omega, g1, g2, last_best hv (Nat.find ne) s rfl (fun r r1 r2 => hw r (by omega) (by omega)) fun r r1 r2 st => ?_⟩
  exact Nat.find_min ne (m := (r - s).toNat) (by omega) ⟨by omega, Or.inl (by rwa [show s + ((r - s).toNat : ℤ) = r by omega])⟩

/-- one more point between the rows: one more element in a chain -/
theorem one_between (hP : OnePer P) {b : ℤ} {v : Pt} (hv : v.1 ≤ b) {s t : ℤ} (hst : s < t) (no : ∀ r, s < r → r < t → ¬ IsStep P a b r) :
    ch P (a, t) v ≤ ch P (a, s) v ∧ ch P (a, s) v ≤ ch P (a, t) v + 1 := by
  classical
  refine ⟨ch_mono fun c h1 h2 h3 => ⟨h1, ⟨h2.1, hst.trans h2.2⟩, h3⟩, ?_⟩
  by_cases st : ∃ c ∈ P, (a < c.1 ∧ c.1 ≤ b) ∧ s < c.2 ∧ c.2 ≤ t
  · obtain ⟨d, d1, d2, d3, d4⟩ := st
    refine (ch_erase hP d (a, s) v).2.trans (Nat.add_le_add_right (ch_mono fun c h1 h2 h3 => ?_) 1)
    obtain ⟨n1, n2⟩ := Finset.mem_erase.1 h1
    refine ⟨n2, ⟨h2.1, ?_⟩, h3⟩
    -- the only height between is `s + 1`
    have only : ∀ e ∈ P, (a < e.1 ∧ e.1 ≤ b) → s < e.2 → e.2 ≤ t → e.2 = s + 1 := fun e e1 e2 e3 e4 => by
      by_contra ne
      exact no (e.2 - 1) (by omega) (by omega) ⟨e, e1, e2, by omega⟩
    by_contra le
    have q1 := only c n2 ⟨h2.1, h3.1.trans hv⟩ h2.2 (not_lt.1 le)
    have q2 := only d d1 d2 d3 d4
    exact n1 (hP c n2 d d1 (Or.inr (q1.trans q2.symm)))
  · refine Nat.le_succ_of_le (ch_mono fun c h1 h2 h3 => ⟨h1, ⟨h2.1, ?_⟩, h3⟩)
    by_contra le
    exact st ⟨c, h1, ⟨h2.1, h3.1.trans hv⟩, h2.2, not_lt.1 le⟩

/-- **"Between two rows of this tree there is one point, so `σ` differs by `0` or `1` there. Hence `N` and `Δ` are at most the number of points plus one."**
`q 1 < … < q N` are the rows of the tree: those rows `s` of `[r₀,r₁]` for which `s+1` is the height of a point, and `r₁`. `F` is the frame with these rows; its columns are vertices `v z`, and a row is feasible only at vertices that are not below it.
Difference: none. (`Δ` is even at most the number of points.) -/
theorem rows_without_points (hP : OnePer P) {b r₀ r₁ : ℤ} (rows : r₀ ≤ r₁) {F : Frame} {N : ℤ} (hF : F.r₀ = 1 ∧ F.r₁ = N) {q : ℤ → ℤ} (up : ∀ i j, 1 ≤ i → i < j → j ≤ N → q i < q j)
    (all : ∀ s, (∃ i, (1 ≤ i ∧ i ≤ N) ∧ q i = s) ↔ (r₀ ≤ s ∧ s ≤ r₁) ∧ (IsStep P a b s ∨ s = r₁)) {v : ℤ → Pt} (hv : ∀ z, F.Col z → (v z).1 ≤ b) :
    let points := (P.filter fun c => (a < c.1 ∧ c.1 ≤ b) ∧ r₀ < c.2 ∧ c.2 ≤ r₁).card
    N ≤ points + 1 ∧ (Delta F fun i z => ch P (a, q i) (v z)) ≤ points := by
  classical
  intro points
  have N1 : 1 ≤ N := by
    obtain ⟨i, hi, -⟩ := (all r₁).2 ⟨⟨rows, le_rfl⟩, Or.inr rfl⟩
    omega
  have last : q N = r₁ := by
    obtain ⟨i, hi, e⟩ := (all r₁).2 ⟨⟨rows, le_rfl⟩, Or.inr rfl⟩
    rcases hi.2.eq_or_lt with h | h
    · rw [← h]; exact e
    · have := up i N hi.1 h le_rfl
      have := ((all (q N)).1 ⟨N, ⟨N1, le_rfl⟩, rfl⟩).1
      omega
  have count : (Finset.Ico 1 N).card ≤ points := by
    -- every row but the last has a point just above it
    have ex : ∀ i, 1 ≤ i → i < N → ∃ c ∈ P, (a < c.1 ∧ c.1 ≤ b) ∧ c.2 = q i + 1 := fun i h1 h2 => by
      obtain ⟨-, h | h⟩ := (all (q i)).1 ⟨i, ⟨h1, h2.le⟩, rfl⟩
      · exact h
      · have := up i N h1 h2 le_rfl; omega
    choose! f f1 f2 f3 using ex
    refine Finset.card_le_card_of_injOn f (fun i hi => ?_) fun i hi j hj e => ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
      have g1 := ((all (q i)).1 ⟨i, ⟨h1, h2.le⟩, rfl⟩).1
      have g2 := up i N h1 h2 le_rfl
      have g3 := f3 i h1 h2
      exact Finset.mem_filter.2 ⟨f1 i h1 h2, f2 i h1 h2, by omega, by omega⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
      obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 hj
      have g1 := f3 i h1 h2
      have g2 := f3 j h3 h4
      rw [e] at g1
      rcases lt_trichotomy i j with c | c | c
      · have := up i j h1 c h4.le; omega
      · exact c
      · have := up j i h3 c h2.le; omega
  refine ⟨by rw [Int.card_Ico] at count; omega, ?_⟩
  unfold Delta
  rw [hF.1, hF.2]
  refine le_trans (Finset.sum_le_card_nsmul _ _ 1 fun i hi => osc_le fun z z' h1 h2 => ?_) (by rw [smul_eq_mul, mul_one]; exact count)
  obtain ⟨i1, i2⟩ := Finset.mem_Ico.1 hi
  have no : ∀ r, q i < r → r < q (i + 1) → ¬ IsStep P a b r := fun r r1 r2 st => by
    have b1 := ((all (q i)).1 ⟨i, ⟨i1, i2.le⟩, rfl⟩).1
    have b2 := ((all (q (i + 1))).1 ⟨i + 1, ⟨by omega, by omega⟩, rfl⟩).1
    obtain ⟨j, hj, e⟩ := (all r).2 ⟨⟨by omega, by omega⟩, Or.inl st⟩
    rcases lt_trichotomy j i with c | c | c
    · have := up j i hj.1 c i2.le; omega
    · subst c; omega
    · rcases (Int.add_one_le_of_lt c).eq_or_lt with c' | c'
      · subst c'; omega
      · have := up (i + 1) j (by omega) c' hj.2; omega
  have g1 := one_between hP (hv z h1.2.1) (up i (i + 1) i1 (by omega) (by omega)) no
  have g2 := one_between hP (hv z' h2.2.1) (up i (i + 1) i1 (by omega) (by omega)) no
  push_cast; omega

end E
end RangeLIS.PaperText
