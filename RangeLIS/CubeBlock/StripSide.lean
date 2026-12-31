module

public import RangeLIS.CubeBlock.Contracts

/-!
# One node of the strip tree, on one side of a key (`sideStmt`)

**Proved here, with no hypotheses:** `sideStmt`, Theorem Z for the data of a node ("Side").

Let `r₀ = K`, and let `r₁ < … < r_q` be the steps of the last row above `K` (`rr K r`). Three facts:
* *Rows.* No row steps where the last one does not (Monge), so between two of the `r`'s every row is constant; `C s` at `r_j` is `C s K` plus
  the number of `i < j` with `lam i ≤ s` (`row_walk`). Hence only `k = r_j` matters.
* *Envelope.* `U K t` plus the number of `i < j` with `D i ≤ t` is the greatest `i + U r_i t` with `i ≤ j` and `r_i` allowed (`envelope`): one
  more row raises it by at most one, and by definition of `D` exactly from the column `D i` on.
* *Exchange.* The maximum of `g_j + U r_j t` is the maximum of `g_j - j + envelope_j`, because `g` grows by at most one for each index.

For the program that finds the `D i` by binary search: `cols_mono`, the test for `D j` stays true once it is true.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS DirectLIS CubeOuter

namespace K6

/-- The hypotheses of `SideStmt` on the two factors. -/
structure SideHyp (C U : ℤ → ℤ → ℤ) (ok : ℤ → ℤ → Prop) (K top a b c d : ℤ) : Prop where
  step : ∀ s k, a ≤ s → s ≤ b → K ≤ k → k < top → C s k ≤ C s (k + 1) ∧ C s (k + 1) ≤ C s k + 1
  rows : ∀ s s' k, a ≤ s → s ≤ s' → s' ≤ b → K ≤ k → k < top → C s (k + 1) - C s k ≤ C s' (k + 1) - C s' k
  down : ∀ k t, K ≤ k → k < top → c ≤ t → t ≤ d → ok (k + 1) t → ok k t ∧ U (k + 1) t ≤ U k t
  monge : ∀ k k' t t', K ≤ k → k ≤ k' → k' ≤ top → c ≤ t → t ≤ t' → t' ≤ d → ok k' t → ok k' t' ∧ U k' t - U k t ≤ U k' t' - U k t'
  start : ∀ t, c ≤ t → t ≤ d → ok K t

/-- `K`, then the steps. -/
def rr (K : ℤ) (r : ℕ → ℤ) : ℕ → ℤ
  | 0 => K
  | j + 1 => r j

theorem rr_zero (K : ℤ) (r : ℕ → ℤ) : rr K r 0 = K := rfl
theorem rr_succ (K : ℤ) (r : ℕ → ℤ) (j : ℕ) : rr K r (j + 1) = r j := rfl

/-- The number of `i < j` with `D i ≤ t`. -/
def cnt (D : ℕ → ℤ) (t : ℤ) (j : ℕ) : ℤ := (((Finset.range j).filter fun i => D i ≤ t).card : ℤ)

theorem cnt_zero (D : ℕ → ℤ) (t : ℤ) : cnt D t 0 = 0 := by simp [cnt]

theorem cnt_succ (D : ℕ → ℤ) (t : ℤ) (j : ℕ) : cnt D t (j + 1) = cnt D t j + if D j ≤ t then 1 else 0 := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]; push_cast; ring
  · simp

theorem cnt_lip (D : ℕ → ℤ) (t : ℤ) {i j : ℕ} (h : i ≤ j) : cnt D t j - cnt D t i ≤ (j : ℤ) - i := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j _ ih => rw [cnt_succ]; push_cast; split_ifs <;> omega

/-- The test for `D i`: the row `r i` beats all earlier ones. -/
def Beats (U : ℤ → ℤ → ℤ) (ok : ℤ → ℤ → Prop) (K : ℤ) (r D : ℕ → ℤ) (i : ℕ) (t : ℤ) : Prop :=
  ok (r i) t ∧ U K t + cnt D t i < i + 1 + U (r i) t

variable {C U : ℤ → ℤ → ℤ} {ok : ℤ → ℤ → Prop} {K top a b c d : ℤ} {q : ℕ} {r lam D : ℕ → ℤ}

theorem SideHyp.down_le (H : SideHyp C U ok K top a b c d) {k k' t : ℤ} (hk : K ≤ k) (kk : k ≤ k') (hk' : k' ≤ top) (h₁ : c ≤ t) (h₂ : t ≤ d)
    (h : ok k' t) : ok k t ∧ U k' t ≤ U k t := by
  induction k', kk using Int.leInduction with
  | base => exact ⟨h, le_rfl⟩
  | succ k' kk ih =>
    obtain ⟨h3, h4⟩ := H.down k' t (by omega) (by omega) h₁ h₂ h
    obtain ⟨h5, h6⟩ := ih (by omega) h3
    exact ⟨h5, h4.trans h6⟩

/-- The rows are increasing and in range. -/
structure Ladder (K top : ℤ) (q : ℕ) (r : ℕ → ℤ) : Prop where
  mono : ∀ i j, i < j → j < q → r i < r j
  low : ∀ i < q, K < r i
  high : ∀ i < q, r i ≤ top

theorem Ladder.le (L : Ladder K top q r) {i j : ℕ} (ij : i ≤ j) (hj : j ≤ q) : rr K r i ≤ rr K r j := by
  rcases i with _ | i <;> rcases j with _ | j
  · exact le_rfl
  · exact (L.low j (by omega)).le
  · omega
  · rcases (show i ≤ j by omega).eq_or_lt with rfl | h
    · exact le_rfl
    · exact (L.mono i j h (by omega)).le

theorem Ladder.ge (L : Ladder K top q r) {j : ℕ} (hj : j ≤ q) : K ≤ rr K r j := L.le (Nat.zero_le j) hj

theorem Ladder.le_top (L : Ladder K top q r) (hK : K ≤ top) {j : ℕ} (hj : j ≤ q) : rr K r j ≤ top := by
  rcases j with _ | j
  · exact hK
  · exact L.high j (by omega)

/-- The envelope of the first rows, at one column. -/
theorem envelope (H : SideHyp C U ok K top a b c d) (L : Ladder K top q r) (hK : K ≤ top) {t : ℤ} (h₁ : c ≤ t) (h₂ : t ≤ d) {j : ℕ} (hj : j ≤ q)
    (cols : ∀ i < j, D i ≤ t ↔ Beats U ok K r D i t) :
    (∀ i ≤ j, ok (rr K r i) t → i + U (rr K r i) t ≤ U K t + cnt D t j) ∧
      ∃ i ≤ j, ok (rr K r i) t ∧ (i : ℤ) + U (rr K r i) t = U K t + cnt D t j := by
  induction j with
  | zero =>
    refine ⟨fun i hi _ => ?_, 0, le_rfl, H.start t h₁ h₂, ?_⟩
    · obtain rfl : i = 0 := by omega
      simp [cnt_zero, rr]
    · simp [cnt_zero, rr]
  | succ j ih =>
    obtain ⟨up, i₀, hi₀, ok₀, e₀⟩ := ih (by omega) fun i hi => cols i (by omega)
    have cj := cols j (by omega)
    rw [cnt_succ]
    by_cases h : D j ≤ t
    · obtain ⟨okj, lt⟩ := cj.1 h
      have dn := H.down_le (L.ge (by omega : j ≤ q)) (L.le (show j ≤ j + 1 by omega) hj) (L.le_top hK hj) h₁ h₂ okj
      have prev := up j le_rfl dn.1
      have hu : U (rr K r (j + 1)) t = U (r j) t := rfl
      have eq : ((j + 1 : ℕ) : ℤ) + U (rr K r (j + 1)) t = U K t + (cnt D t j + 1) := by push_cast; omega
      simp only [h, ↓reduceIte]
      refine ⟨fun i hi oki => ?_, j + 1, le_rfl, okj, eq⟩
      rcases Nat.lt_or_ge i (j + 1) with g | g
      · have := up i (by omega) oki; omega
      · obtain rfl : i = j + 1 := by omega
        exact eq.le
    · simp only [h, ↓reduceIte, add_zero]
      refine ⟨fun i hi oki => ?_, i₀, by omega, ok₀, e₀⟩
      rcases Nat.lt_or_ge i (j + 1) with g | g
      · exact up i (by omega) oki
      · obtain rfl : i = j + 1 := by omega
        by_contra hn
        have hu : U (rr K r (j + 1)) t = U (r j) t := rfl
        exact h (cj.2 ⟨oki, by push_cast at hn; omega⟩)

/-- The test for `D j` stays true once it is true. -/
theorem cols_mono (H : SideHyp C U ok K top a b c d) (L : Ladder K top q r) (hK : K ≤ top) {j : ℕ} (hj : j < q)
    (cols : ∀ i < j, ∀ t, c ≤ t → t ≤ d → (D i ≤ t ↔ Beats U ok K r D i t)) {t t' : ℤ} (h₁ : c ≤ t) (tt : t ≤ t') (h₂ : t' ≤ d)
    (h : Beats U ok K r D j t) : Beats U ok K r D j t' := by
  obtain ⟨okj, lt⟩ := h
  have m₀ := (H.monge (r j) (r j) t t' (L.low j hj).le le_rfl (L.high j hj) h₁ tt h₂ okj).1
  refine ⟨m₀, ?_⟩
  obtain ⟨_, i, hi, oki, e⟩ := envelope H L hK (h₁.trans tt) h₂ hj.le fun i hi => cols i hi t' (h₁.trans tt) h₂
  have le : rr K r i ≤ r j := L.le (show i ≤ j + 1 by omega) hj
  have oki' := (H.down_le (L.ge (by omega : i ≤ q)) le (L.high j hj) h₁ (tt.trans h₂) okj).1
  have u := (envelope H L hK h₁ (tt.trans h₂) hj.le fun i hi => cols i hi t h₁ (tt.trans h₂)).1 i hi oki'
  have m := (H.monge (rr K r i) (r j) t t' (L.ge (by omega : i ≤ q)) le (L.high j hj) h₁ tt h₂ okj).2
  have : (i : ℤ) ≤ j := by exact_mod_cast hi
  omega

theorem ladder_of_steps (mono : ∀ i j, i < j → j < q → r i < r j)
    (steps : ∀ k, (∃ i < q, r i = k) ↔ K < k ∧ k ≤ top ∧ C b (k - 1) < C b k) : Ladder K top q r :=
  ⟨mono, fun i hi => ((steps (r i)).1 ⟨i, hi, rfl⟩).1, fun i hi => ((steps (r i)).1 ⟨i, hi, rfl⟩).2.1⟩

/-- Every row is constant between two steps of the last row, and counts the `lam` at them. -/
theorem row_walk (H : SideHyp C U ok K top a b c d) (L : Ladder K top q r)
    (steps : ∀ k, (∃ i < q, r i = k) ↔ K < k ∧ k ≤ top ∧ C b (k - 1) < C b k)
    (rows : ∀ i < q, ∀ s, a ≤ s → s ≤ b → (C s (r i - 1) < C s (r i) ↔ lam i ≤ s)) {s : ℤ} (h₁ : a ≤ s) (h₂ : s ≤ b) {k : ℤ}
    (hk : K ≤ k) (hk' : k ≤ top) :
    ∃ j ≤ q, rr K r j ≤ k ∧ (∀ i < q, r i ≤ k → i < j) ∧ C s k = C s K + cnt lam s j := by
  induction k, hk using Int.leInduction with
  | base => exact ⟨0, Nat.zero_le _, le_rfl, fun i hi h => absurd (L.low i hi) (by omega), by simp [cnt_zero]⟩
  | succ k hk ih =>
    obtain ⟨j, hj, h3, h4, h5⟩ := ih (by omega)
    have st := H.step s k h₁ h₂ hk (by omega)
    by_cases h : C b k < C b (k + 1)
    · obtain ⟨i, hi, e⟩ := (steps (k + 1)).2 ⟨by omega, hk', by rwa [add_sub_cancel_right]⟩
      have i1 : ¬ i < j := fun g => by have := L.le (show i + 1 ≤ j by omega) hj; rw [rr_succ] at this; omega
      have i2 : ¬ j < i := fun g => by have := h4 j (by omega) (by have := L.mono j i g hi; omega); omega
      obtain rfl : i = j := by omega
      have rw' := rows i hi s h₁ h₂
      rw [e, add_sub_cancel_right] at rw'
      refine ⟨i + 1, by omega, by rw [rr_succ]; omega, fun i' hi' h => ?_, ?_⟩
      · by_contra g
        have := L.mono i i' (by omega) hi'; omega
      · rw [cnt_succ]
        split_ifs with g
        · have := rw'.2 g; omega
        · have := fun x => g (rw'.1 x); omega
    · have m := H.rows s b k h₁ h₂ le_rfl hk (by omega)
      refine ⟨j, hj, by omega, fun i hi g => ?_, by omega⟩
      rcases g.lt_or_eq with g | g
      · exact h4 i hi (by omega)
      · have := ((steps (r i)).1 ⟨i, hi, rfl⟩).2.2
        rw [g, add_sub_cancel_right] at this
        exact absurd this h

theorem row_at (H : SideHyp C U ok K top a b c d) (L : Ladder K top q r) (hK : K ≤ top)
    (steps : ∀ k, (∃ i < q, r i = k) ↔ K < k ∧ k ≤ top ∧ C b (k - 1) < C b k)
    (rows : ∀ i < q, ∀ s, a ≤ s → s ≤ b → (C s (r i - 1) < C s (r i) ↔ lam i ≤ s)) {s : ℤ} (h₁ : a ≤ s) (h₂ : s ≤ b) {j : ℕ} (hj : j ≤ q) :
    C s (rr K r j) = C s K + cnt lam s j := by
  obtain ⟨j', hj', h3, h4, h5⟩ := row_walk H L steps rows h₁ h₂ (L.ge hj) (L.le_top hK hj)
  obtain rfl : j = j' := by
    rcases j with _ | j
    · rcases j' with _ | j'
      · rfl
      · have := L.low j' (by omega); rw [rr_succ, rr_zero] at h3; omega
    · have := h4 j (by omega) le_rfl
      rcases j' with _ | j'
      · omega
      · by_contra ne
        have := L.mono j j' (by omega) (by omega)
        rw [rr_succ, rr_succ] at h3; omega
  exact h5

theorem gain_eq (lam D : ℕ → ℤ) (s t : ℤ) (j : ℕ) :
    ∑ i ∈ Finset.range j, (((if D i ≤ t then 1 else 0) - if s < lam i then 1 else 0 : ℤ)) = cnt D t j + cnt lam s j - j := by
  induction j with
  | zero => simp [cnt_zero]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, cnt_succ, cnt_succ]
    push_cast
    split_ifs <;> omega

end K6

open K6 in
/-- **Theorem Z for one side of one node.** -/
theorem sideStmt : SideStmt := by
  intro C U ok K top a b c d q r lam D _ hK h1 h2 h3 h4 h5 S s t as sb ct td
  have H : SideHyp C U ok K top a b c d := ⟨h1, h2, h3, h4, h5⟩
  have L := ladder_of_steps S.mono S.steps
  have rows : ∀ i < q, ∀ s, a ≤ s → s ≤ b → (C s (r i - 1) < C s (r i) ↔ lam i ≤ s) := fun i hi => (S.rows i hi).2.2
  have cols : ∀ i < q, D i ≤ t ↔ Beats U ok K r D i t := fun i hi => (S.cols i hi).2.2 t ct td
  obtain ⟨j₀, hj₀, e₀⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := q)) fun j =>
    ∑ i ∈ Finset.range j, (((if D i ≤ t then 1 else 0) - if s < lam i then 1 else 0 : ℤ))
  have hj₀ : j₀ ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj₀)
  have up : ∀ k, K ≤ k → k ≤ top → ok k t → C s k + U k t ≤ C s K + U K t +
      (Finset.range (q + 1)).sup' Finset.nonempty_range_add_one fun j =>
        ∑ i ∈ Finset.range j, ((if D i ≤ t then 1 else 0) - if s < lam i then 1 else 0) := by
    intro k hk hk' okk
    obtain ⟨j, hj, a1, _, a3⟩ := row_walk H L S.steps rows as sb hk hk'
    obtain ⟨o, u⟩ := H.down_le (L.ge hj) a1 hk' ct td okk
    have env := (envelope H L hK ct td hj fun i hi => cols i (by omega)).1 j le_rfl o
    have le := Finset.le_sup' (fun j => ∑ i ∈ Finset.range j, (((if D i ≤ t then 1 else 0) - if s < lam i then 1 else 0 : ℤ)))
      (Finset.mem_range.2 (show j < q + 1 by omega))
    simp only [gain_eq] at le ⊢
    omega
  refine ⟨?_, up⟩
  obtain ⟨i, hi, oki, e⟩ := (envelope H L hK ct td hj₀ fun i hi => cols i (by omega)).2
  refine ⟨rr K r i, L.ge (by omega), L.le_top hK (by omega), oki, le_antisymm (up _ (L.ge (by omega)) (L.le_top hK (by omega)) oki) ?_⟩
  have := row_at H L hK S.steps rows as sb (show i ≤ q by omega)
  have lip := cnt_lip lam s hi
  rw [e₀, gain_eq]
  omega

end DynLIS.CubeBlock
