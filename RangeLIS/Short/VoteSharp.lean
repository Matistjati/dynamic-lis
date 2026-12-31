import RangeLIS.Short.VoteExample
import RangeLIS.Short.VoteBox

/-!
# Short proof, §12.5: `m = ηQ` votes are not enough

**Paper:** `lem:group-boxes`, the vote.

`vote_right` (VoteBox.lean) needs more than `m` equal votes.  `vote_sharp`: with exactly `m` votes everything else can hold, and the constant is wrong.  All hypotheses of `vote_right` are the same here; also the last test of the lemma succeeds, for `ΔF^f = 0 = ξ'` at both corners.  With `m = 1`: one vote is wrong.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Pass.VoteExample

open RangeLIS.Curve
open RangeLIS.BelowHalf.Meet (Mat)

/-- The group at a date: one name, heights `0 … 5`. -/
def grp (Z : List (ℤ × ℤ)) : Group := ⟨1, 1, 0, 5, F, T Z⟩
/-- The box: the name `1` and the ends `1 … 5`. -/
def bx : Box := ⟨1, 1, 1, 5⟩

theorem ord_T {Z : List (ℤ × ℤ)} (h : Z = Zo ∨ Z = Zn) : Ord 0 5 0 5 (T Z) := by
  have hZ : (Z.Pairwise fun p q => p.1 < q.1) ∧ (Z.map Prod.snd).Nodup := by rcases h with rfl | rfl <;> decide +kernel
  exact ord_iff.2 (steep_a_order (p₀ := 1) (p₁ := 0) (mk := fun z => (5, z)) hZ.1 hZ.2 (by decide +kernel) 0 5 0 5 (by norm_num) (marks_ends (by norm_num) 1 0)).1

/-- A finite test of `Ord` for few rows and the columns `1 … 5`. -/
theorem ord_of {W : ℤ} {M : Mat} {R : List ℤ} (hR : ∀ s, 1 ≤ s → s ≤ W → s ∈ R)
    (h : ∀ s ∈ R, ∀ t ∈ R, ∀ j ∈ [(1 : ℤ), 2, 3, 4, 5], ∀ k ∈ [(1 : ℤ), 2, 3, 4, 5], s ≤ t → j ≤ k → M s k + M t j ≤ M s j + M t k) : Ord 1 W 1 5 M := fun s t j k h1 h2 h3 h4 h5 h6 =>
  h s (hR s h1 (h2.trans h3)) t (hR t (h1.trans h2) h3) j (by simp; omega) k (by simp; omega) h2 h5

theorem layB_ok {Z : List (ℤ × ℤ)} (h : Z = Zo ∨ Z = Zn) : (layB Z).Ok tm (T Z) where
  fst := fun s t j k h1 h2 h3 _ _ _ => by
    obtain rfl : s = 0 := le_antisymm (h2.trans h3) h1
    obtain rfl : t = 0 := le_antisymm h3 h2
    omega
  snd := ord_of (R := [1, 2]) (fun s h1 (h2 : s ≤ 2) => by simp; omega) (by rcases h with rfl | rfl <;> decide +kernel)
  offer := fun x p z hx h1 (h2 : p ≤ 2) hz => by
    obtain rfl := site hx
    have k : ∀ p ∈ [(1 : ℤ), 2], ∀ z ∈ [(1 : ℤ), 2, 3, 4, 5], (layB Z).fl 0 p + (layB Z).sl p z ≤ T Z 0 z := by rcases h with rfl | rfl <;> decide +kernel
    exact k p (by simp; omega) z (by simpa using ends hz)

theorem layG_ok {Z : List (ℤ × ℤ)} (h : Z = Zo ∨ Z = Zn) : (layG Z).Ok tm (T Z) where
  fst := fun s t j k h1 h2 h3 _ _ _ => by
    obtain rfl : s = 0 := le_antisymm (h2.trans h3) h1
    obtain rfl : t = 0 := le_antisymm h3 h2
    omega
  snd := ord_of (R := [1, 2, 3]) (fun s h1 (h2 : s ≤ 3) => by simp; omega) (by rcases h with rfl | rfl <;> decide +kernel)
  offer := fun x p z hx h1 (h2 : p ≤ 3) hz => by
    obtain rfl := site hx
    have k : ∀ p ∈ [(1 : ℤ), 2, 3], ∀ z ∈ [(1 : ℤ), 2, 3, 4, 5], (layG Z).fl 0 p + (layG Z).sl p z ≤ T Z 0 z := by rcases h with rfl | rfl <;> decide +kernel
    exact k p (by simp; omega) z (by simpa using ends hz)

/-- The least best row, by a finite test. -/
theorem lbest_test {f : ℤ → ℤ} {a b s : ℤ} {R : List ℤ} (hR : ∀ y, a ≤ y → y ≤ b → y ∈ R) (h1 : a ≤ s ∧ s ≤ b) (h : ∀ y ∈ R, (y < s → f y < f s) ∧ f y ≤ f s) : LBest a b f s :=
  ⟨h1, fun y y1 y2 => (h y (hR y y1 (y2.le.trans h1.2))).1 y2, fun y y1 y2 => (h y (hR y (h1.1.trans y1) y2)).2⟩

theorem one_site (f : ℤ → ℤ) : LBest 0 0 f 0 := lbest_test (R := [0]) (fun y h1 h2 => by simp; omega) ⟨le_rfl, le_rfl⟩ (by simp)

theorem setup : Setup (grp Zo) (grp Zn) tm bx 0 0 0 where
  ok := ⟨fun s t j k h1 h2 h3 _ _ _ => by obtain rfl : s = t := by { have : (1 : ℤ) ≤ s := h1; have : t ≤ (1 : ℤ) := h3; omega }; omega, ord_T (Or.inl rfl)⟩
  ok' := ⟨fun s t j k h1 h2 h3 _ _ _ => by obtain rfl : s = t := by { have : (1 : ℤ) ≤ s := h1; have : t ≤ (1 : ℤ) := h3; omega }; omega, ord_T (Or.inr rfl)⟩
  same := ⟨rfl, rfl, rfl, rfl⟩
  term := ⟨by decide, by decide, by decide, by decide, by decide⟩
  ne := by decide
  names := by decide
  ends := by decide
  site₁ := lbest_test (R := [0, 1, 2, 3, 4, 5]) (fun y (h1 : 0 ≤ y) (h2 : y ≤ 5) => by simp; omega) (by decide) (by decide +kernel)
  site₂ := lbest_test (R := [0, 1, 2, 3, 4, 5]) (fun y (h1 : 0 ≤ y) (h2 : y ≤ 5) => by simp; omega) (by decide) (by decide +kernel)
  inX := by unfold Term.Site; decide
  const := fun _ _ _ _ => sub_self _

/-- The weights `w` of a bad layer do not change. -/
theorem w_bad (Z : List (ℤ × ℤ)) (i p : ℤ) : (layB Z).w tm.X₀ tm.X₁ F i p = F i 0 + (layB Z).fl 0 p := (one_site fun x => F i x + (layB Z).fl x p).mx

/-- **A bad layer returns `0`.** -/
theorem bad_returns : Returns tm F F (T Zn) (layB Zo) (layB Zn) bx 0 0 0 0 1 2 0 0 1 2 0 0 0 := by
  have two : ∀ q : ℤ, 1 ≤ q → q ≤ 2 → q ∈ [(1 : ℤ), 2] := fun q h1 h2 => by simp; omega
  have g : ∀ Z, (Z = Zo ∨ Z = Zn) → LBest 1 2 (fun p => (layB Z).w tm.X₀ tm.X₁ F 1 p + (layB Z).sl p 1) 1 ∧ LBest 1 2 (fun p => (layB Z).w tm.X₀ tm.X₁ F 1 p + (layB Z).sl p 5) 2 := fun Z h => by
    simp only [w_bad]
    rcases h with rfl | rfl
    all_goals exact ⟨lbest_test two (by decide) (by decide +kernel), lbest_test two (by decide) (by decide +kernel)⟩
  have go := g Zo (Or.inl rfl)
  have gn := g Zn (Or.inr rfl)
  refine ⟨bad_corners.1, bad_corners.2.1, one_site _, one_site _, fun x p hx hp => ?_, ?_, ?_, Or.inl rfl, go.1, go.2, fun p z hp hz => ?_, ?_, ?_, Or.inl rfl⟩
  · obtain rfl : x = 0 := le_antisymm hx.2 hx.1
    rw [numbers.2.2.1 p (two p hp.1 hp.2)]; exact sub_self _
  · rw [w_bad, w_bad]; decide +kernel
  · rw [w_bad, w_bad]; decide +kernel
  · rw [numbers.2.2.2.1 p (two p hp.1 hp.2) z (by have h1 : (1 : ℤ) ≤ z := hz.1; have h2 : z ≤ (5 : ℤ) := hz.2; simp; omega)]; exact sub_self _
  · have a := go.1.mx; have b := gn.1.mx
    unfold Layer.g
    refine (congrArg₂ (· - ·) b a).trans ?_
    beta_reduce
    rw [w_bad, w_bad]; decide +kernel
  · have a := go.2.mx; have b := gn.2.mx
    unfold Layer.g
    refine (congrArg₂ (· - ·) b a).trans ?_
    beta_reduce
    rw [w_bad, w_bad]; decide +kernel

open Classical in
/-- **`m` votes are not enough**, for every `m ≥ 1` and every number `Q ≥ m` of layers.  All pairs of the term are missed by at most `m` of the `Q` layers at both dates; the `m` layers of `A` return `0`; `ΔF^f` is `0` at both corners of the box; and it is `1` at the end `3`. -/
theorem vote_sharp (m Q : ℕ) (h : m ≤ Q) :
    ∃ (lo l : Fin Q → Layer) (A : Finset (Fin Q)), (∀ γ, (lo γ).Ok tm (T Zo) ∧ (l γ).Ok tm (T Zn) ∧ (lo γ).W = (l γ).W ∧ 1 ≤ (l γ).W) ∧ Dense tm (T Zo) lo m ∧ Dense tm (T Zn) l m ∧ A.card = m ∧
      (∀ γ ∈ A, Returns tm (grp Zo).F (grp Zn).F (T Zn) (lo γ) (l γ) bx 0 0 0 0 1 2 0 0 1 2 0 0 0) ∧
      ((grp Zn).val 1 1 - (grp Zo).val 1 1 = 0 ∧ (grp Zn).val 1 5 - (grp Zo).val 1 5 = 0 ∧ (grp Zn).val 1 3 - (grp Zo).val 1 3 = 1) := by
  have few : (Finset.univ.filter fun γ : Fin Q => γ.val < m).card = m := by
    rw [Fin.card_filter_val_lt, min_eq_right h]
  refine ⟨fun γ => if γ.val < m then layB Zo else layG Zo, fun γ => if γ.val < m then layB Zn else layG Zn, Finset.univ.filter fun γ => γ.val < m, fun γ => ?_, fun x z hx hz => ?_, fun x z hx hz => ?_, few, fun γ hγ => ?_, ?_⟩
  · by_cases c : γ.val < m
    · simp only [c, if_true]; exact ⟨layB_ok (Or.inl rfl), layB_ok (Or.inr rfl), rfl, by decide⟩
    · simp only [c, if_false]; exact ⟨layG_ok (Or.inl rfl), layG_ok (Or.inr rfl), rfl, by decide⟩
  · refine (Finset.card_le_card fun γ hγ => ?_).trans few.le
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
    by_contra c
    rw [if_neg c] at hγ
    exact hγ (good_hits hx hz).1
  · refine (Finset.card_le_card fun γ hγ => ?_).trans few.le
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
    by_contra c
    rw [if_neg c] at hγ
    exact hγ (good_hits hx hz).2
  · have c : γ.val < m := (Finset.mem_filter.1 hγ).2
    simp only [c, if_true]
    exact bad_returns
  · have v : ∀ Z z, (Z = Zo ∨ Z = Zn) → z ∈ [(1 : ℤ), 3, 5] → (grp Z).val 1 z = F 1 0 + T Z 0 z := fun Z z hZ hz => by
      refine LBest.mx (s := 0) (f := fun x => (grp Z).F 1 x + (grp Z).T x z) (lbest_test (R := [0, 1, 2, 3, 4, 5]) (fun y (h1 : 0 ≤ y) (h2 : y ≤ 5) => by simp; omega) (show (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 5 by decide) ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hZ with rfl | rfl <;> rcases hz with rfl | rfl | rfl <;> decide +kernel
    rw [v Zn 1 (Or.inr rfl) (by simp), v Zn 3 (Or.inr rfl) (by simp), v Zn 5 (Or.inr rfl) (by simp), v Zo 1 (Or.inl rfl) (by simp), v Zo 3 (Or.inl rfl) (by simp), v Zo 5 (Or.inl rfl) (by simp)]
    decide +kernel

end RangeLIS.Short.Pass.VoteExample
