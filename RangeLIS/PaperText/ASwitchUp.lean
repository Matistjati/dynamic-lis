import RangeLIS.PaperText.ASwitch

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Section 2 of paper 1: `lem:switch` for rows that are feasible *up to* some column

"(If it is feasible for the columns *up to* some non-decreasing `j_i`, we reverse both orders.)" Row `i` is feasible for the columns `j < E i`,
with `E` non-decreasing (so `E i = j_i + 1`; `E i = 0` is a row that is never feasible). The row `i` becomes the row `m-1-i` and the column `j`
the column `N-1-j`; the switch tree is the one of `ASwitchDefs.lean` over the reversed rows. A value costs one step more, for the reversal; so the
constants are twice those of `ASwitch.lean`. The least best row of one order is the greatest of the other.
-/

namespace RangeLIS.PaperText

open Switch

variable {m N : ℕ} {E : ℕ → ℕ} {σ σ' : ℕ → ℕ → ℤ} {ω ω' : ℕ → ℤ} {ev ev' : ℕ → ℕ → Steps ℤ} {τ τ' lam : ℕ}

/-- The feasible pairs: row `i` "is feasible for the columns up to" the last one below `E i`. -/
def feasUp (m N : ℕ) (E : ℕ → ℕ) (i j : ℕ) : Prop := i < m ∧ j < E i ∧ j < N

/-- What is given, as `Switch.Data`, with "up to" in place of "from". -/
structure DataUp (m N : ℕ) (E : ℕ → ℕ) (σ : ℕ → ℕ → ℤ) (ω : ℕ → ℤ) (ev : ℕ → ℕ → Steps ℤ) (τ : ℕ) : Prop where
  mono : ∀ i i', i ≤ i' → i' < m → E i ≤ E i'
  cross : Crossing (feasUp m N E) σ
  value : ∀ i j, feasUp m N E i j → (ev i j).val = ω i + σ i j ∧ (ev i j).cost ≤ τ

/-- The first feasible column of the reversed row. -/
def upJ (m N : ℕ) (E : ℕ → ℕ) (i : ℕ) : ℕ := N - E (m - 1 - i)
/-- The reversed scores. -/
def upσ (m N : ℕ) (σ : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ := σ (m - 1 - i) (N - 1 - j)
/-- The reversed weights. -/
def upω (m : ℕ) (ω : ℕ → ℤ) (i : ℕ) : ℤ := ω (m - 1 - i)
/-- A value of the reversed problem: one step more. -/
def upEv (m N : ℕ) (ev : ℕ → ℕ → Steps ℤ) (i j : ℕ) : Steps ℤ := do
  Steps.tick
  ev (m - 1 - i) (N - 1 - j)

theorem feasUp_iff {i j : ℕ} (hi : i < m) (hj : j < N) : feas m N (upJ m N E) (m - 1 - i) (N - 1 - j) ↔ feasUp m N E i j := by
  unfold feas feasUp upJ
  rw [show m - 1 - (m - 1 - i) = i by omega]
  omega

/-- "we reverse both orders": the reversed problem is of the first kind. -/
theorem DataUp.flip (D : DataUp m N E σ ω ev τ) : Data m N (upJ m N E) (upσ m N σ) (upω m ω) (upEv m N ev) (τ + 1) where
  mono i i' h h' := Nat.sub_le_sub_left (D.mono _ _ (by omega) (by omega)) _
  cross := by
    have key : ∀ i j, i < m ∧ upJ m N E i ≤ j ∧ j < N → feasUp m N E (m - 1 - i) (N - 1 - j) := fun i j h => by
      unfold upJ at h; unfold feasUp; omega
    have key' : ∀ i j, i < m → j < N → feasUp m N E (m - 1 - i) (N - 1 - j) → i < m ∧ upJ m N E i ≤ j ∧ j < N := fun i j h1 h2 h => by
      unfold feasUp at h; unfold upJ; omega
    refine ⟨fun i i' j j' h1 h2 h3 h4 => ?_, fun i i' j j' h1 h2 h3 h4 => ?_⟩
    · have := D.cross.feas (m - 1 - i') (m - 1 - i) (N - 1 - j') (N - 1 - j) (by omega) (by omega) (key _ _ h4) (key _ _ h3)
      exact ⟨key' _ _ h3.1 h4.2.2 this.2, key' _ _ h4.1 h3.2.2 this.1⟩
    · have := D.cross.ineq (m - 1 - i') (m - 1 - i) (N - 1 - j') (N - 1 - j) (by omega) (by omega) (key _ _ h4) (key _ _ h3)
      simp only [upσ]; omega
  value i j h1 h2 h3 := by
    have := D.value (m - 1 - i) (N - 1 - j) (by unfold upJ at h2; unfold feasUp; omega)
    exact ⟨this.1, (Nat.add_comm _ _).trans_le (Nat.succ_le_succ this.2)⟩

/-- The best rows of the two problems, among the rows `p, …, q`. -/
theorem isBest_up {p q i j : ℕ} (hp : p ≤ q) (hq : q < m) (hi : i < m) (hj : j < N) :
    IsBest (fun i j => (m - 1 - q ≤ i ∧ i ≤ m - 1 - p) ∧ feas m N (upJ m N E) i j) (upσ m N σ) (upω m ω) (N - 1 - j) (m - 1 - i) ↔
      IsBest (fun i j => (p ≤ i ∧ i ≤ q) ∧ feasUp m N E i j) σ ω j i := by
  have e : m - 1 - (m - 1 - i) = i := by omega
  have e' : N - 1 - (N - 1 - j) = j := by omega
  unfold IsBest
  simp only [upσ, upω, e, e', feasUp_iff hi hj]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨by omega, h2⟩, fun i' ⟨h4, h5⟩ => ?_⟩
    have hi' := h5.1
    have := h3 (m - 1 - i') ⟨by omega, (feasUp_iff hi' hj).2 h5⟩
    rwa [show m - 1 - (m - 1 - i') = i' by omega] at this
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨by omega, h2⟩, fun i' ⟨h4, h5⟩ => ?_⟩
    have hi' := h5.1
    refine h3 (m - 1 - i') ⟨by omega, (feasUp_iff (by omega) hj).1 ?_⟩
    rw [show m - 1 - (m - 1 - i') = i' by omega]; exact h5

/-- `t` is a switch tree for the rows that are feasible "up to" `E`. -/
def IsTreeUp (m N : ℕ) (E : ℕ → ℕ) (σ : ℕ → ℕ → ℤ) (ω : ℕ → ℤ) (lam : ℕ) (t : SwT) : Prop :=
  IsTree m N (upJ m N E) (upσ m N σ) (upω m ω) lam t

theorem up_le {lam τ : ℕ} (hl : 1 ≤ lam) : lam + (τ + 1) ≤ 2 * (lam + τ) := by omega

/-- **`lem:switch`**, the build, if row `i` is feasible "*up to* some non-decreasing `j_i`". Difference: as in `lem_switch_build`. -/
theorem lem_switch_up_build (D : DataUp m N E σ ω ev τ) (hm : 1 ≤ m) (hl : 1 ≤ lam) (h1 : m ≤ 2 ^ lam) (h2 : N ≤ 2 ^ lam) :
    IsTreeUp m N E σ ω lam (build (upJ m N E) N (upEv m N ev) 0 (m - 1)).val ∧
      (build (upJ m N E) N (upEv m N ev) 0 (m - 1)).cost ≤ 82 * (m * (lam * (lam + τ))) := by
  obtain ⟨c1, c2⟩ := lem_switch_build D.flip hm hl h1 h2
  refine ⟨c1, c2.trans ?_⟩
  calc 41 * (m * (lam * (lam + (τ + 1)))) ≤ 41 * (m * (lam * (2 * (lam + τ)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (up_le hl)))
    _ = _ := by ring

/-- **`lem:switch`**, an interval `p, …, q` of rows, for "up to". The query in the reversed tree for the column `N-1-j`; `m-1-x` is the row in the
old order. The least best row (`st = true`) is the greatest in the reversed order. -/
theorem lem_switch_up_interval (D : DataUp m N E σ ω ev τ) (hm : 1 ≤ m) (hl : 1 ≤ lam) {t : SwT} (ht : IsTreeUp m N E σ ω lam t) (p q j : ℕ)
    (hp : p ≤ q) (hq : q < m) (hN : j < N) :
    let ans := fun st => visit (upJ m N E) (upEv m N ev) (!st) (m - 1 - q) (m - 1 - p) (N - 1 - j) t 0 (m - 1)
    ((ans true).val.elim (∀ i, p ≤ i → i ≤ q → ¬ feasUp m N E i j) fun x =>
      IsLeast {i | IsBest (fun i j => (p ≤ i ∧ i ≤ q) ∧ feasUp m N E i j) σ ω j i} (m - 1 - x.2) ∧
        x.1 = ω (m - 1 - x.2) + σ (m - 1 - x.2) j) ∧
    ((ans false).val.elim (∀ i, p ≤ i → i ≤ q → ¬ feasUp m N E i j) fun x =>
      IsGreatest {i | IsBest (fun i j => (p ≤ i ∧ i ≤ q) ∧ feasUp m N E i j) σ ω j i} (m - 1 - x.2) ∧
        x.1 = ω (m - 1 - x.2) + σ (m - 1 - x.2) j) ∧
    ∀ st, (ans st).cost ≤ 40 * (lam * (lam + τ)) := by
  intro ans
  have e' : N - 1 - (N - 1 - j) = j := by omega
  have eb : ∀ i, i < m → (IsBest (fun i j => (m - 1 - q ≤ i ∧ i ≤ m - 1 - p) ∧ feas m N (upJ m N E) i j) (upσ m N σ) (upω m ω) (N - 1 - j) (m - 1 - i) ↔
      IsBest (fun i j => (p ≤ i ∧ i ≤ q) ∧ feasUp m N E i j) σ ω j i) := fun i hi => by
    exact isBest_up hp hq hi hN
  have none_case : (∀ i, m - 1 - q ≤ i → i ≤ m - 1 - p → ¬ feas m N (upJ m N E) i (N - 1 - j)) → ∀ i, p ≤ i → i ≤ q → ¬ feasUp m N E i j :=
    fun h i h1 h2 h3 => h (m - 1 - i) (by omega) (by omega) ((feasUp_iff (by omega) hN).2 h3)
  obtain ⟨g1, g2, g3⟩ := lem_switch_interval D.flip hm hl ht (m - 1 - q) (m - 1 - p) (N - 1 - j) (by omega)
  have back : ∀ k, IsBest (fun i j => (m - 1 - q ≤ i ∧ i ≤ m - 1 - p) ∧ feas m N (upJ m N E) i j) (upσ m N σ) (upω m ω) (N - 1 - j) k →
      k < m ∧ IsBest (fun i j => (p ≤ i ∧ i ≤ q) ∧ feasUp m N E i j) σ ω j (m - 1 - k) := fun k hk => by
    have h1 : k < m := hk.1.2.1
    exact ⟨h1, (eb (m - 1 - k) (by omega)).1 (by rw [show m - 1 - (m - 1 - k) = k by omega]; exact hk)⟩
  refine ⟨?_, ?_, fun st => (g3 (!st)).trans ?_⟩
  · change Option.elim (visit (upJ m N E) (upEv m N ev) false (m - 1 - q) (m - 1 - p) (N - 1 - j) t 0 (m - 1)).val _ _
    cases h : (visit (upJ m N E) (upEv m N ev) false (m - 1 - q) (m - 1 - p) (N - 1 - j) t 0 (m - 1)).val with
    | none => rw [h] at g2; exact none_case g2
    | some x =>
      rw [h] at g2
      refine ⟨⟨(back _ g2.1.1).2, fun i hi => ?_⟩, by simpa only [upω, upσ, e'] using g2.2⟩
      have h1 : i < m := hi.1.2.1
      have := g2.1.2 ((eb i h1).2 hi)
      omega
  · change Option.elim (visit (upJ m N E) (upEv m N ev) true (m - 1 - q) (m - 1 - p) (N - 1 - j) t 0 (m - 1)).val _ _
    cases h : (visit (upJ m N E) (upEv m N ev) true (m - 1 - q) (m - 1 - p) (N - 1 - j) t 0 (m - 1)).val with
    | none => rw [h] at g1; exact none_case g1
    | some x =>
      rw [h] at g1
      refine ⟨⟨(back _ g1.1.1).2, fun i hi => ?_⟩, by simpa only [upω, upσ, e'] using g1.2⟩
      have h1 : i < m := hi.1.2.1
      have h2 := g1.1.2 ((eb i h1).2 hi)
      have h3 := (back _ g1.1.1).1
      omega
  · calc 20 * (lam * (lam + (τ + 1))) ≤ 20 * (lam * (2 * (lam + τ))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (up_le hl))
      _ = _ := by ring

/-- **`lem:switch`**, one column, for "up to". -/
theorem lem_switch_up_column (D : DataUp m N E σ ω ev τ) (hl : 1 ≤ lam) {t : SwT} (ht : IsTreeUp m N E σ ω lam t) (j : ℕ)
    (hj : ∃ i, feasUp m N E i j) :
    let ans := fun st => ask (upEv m N ev) (!st) t 0 (m - 1) (N - 1 - j)
    IsLeast {i | IsBest (feasUp m N E) σ ω j i} (m - 1 - (ans true).val.2) ∧
    IsGreatest {i | IsBest (feasUp m N E) σ ω j i} (m - 1 - (ans false).val.2) ∧
    ∀ st, (ans st).val.1 = maxAt (feasUp m N E) σ ω j ∧ (ans st).cost ≤ 6 * (lam + τ) := by
  intro ans
  obtain ⟨i₀, h0⟩ := hj
  have hN : j < N := h0.2.2
  have hm : i₀ < m := h0.1
  have eb : ∀ i, i < m → (IsBest (feas m N (upJ m N E)) (upσ m N σ) (upω m ω) (N - 1 - j) (m - 1 - i) ↔ IsBest (feasUp m N E) σ ω j i) := fun i hi => by
    have := isBest_up (E := E) (σ := σ) (ω := ω) (p := 0) (q := m - 1) (by omega) (by omega) hi hN
    have a1 : ∀ i j, (m - 1 - (m - 1) ≤ i ∧ i ≤ m - 1 - 0) ∧ feas m N (upJ m N E) i j ↔ feas m N (upJ m N E) i j := fun i j => by unfold feas; omega
    have a2 : ∀ i j, (0 ≤ i ∧ i ≤ m - 1) ∧ feasUp m N E i j ↔ feasUp m N E i j := fun i j => by unfold feasUp; omega
    simpa only [IsBest, a1, a2] using this
  obtain ⟨g1, g2, g3⟩ := lem_switch_column D.flip hl ht (N - 1 - j) ⟨m - 1 - i₀, (feasUp_iff hm hN).2 h0⟩
  have back : ∀ k, IsBest (feas m N (upJ m N E)) (upσ m N σ) (upω m ω) (N - 1 - j) k → k < m ∧ IsBest (feasUp m N E) σ ω j (m - 1 - k) := fun k hk => by
    have h1 : k < m := hk.1.1
    exact ⟨h1, (eb (m - 1 - k) (by omega)).1 (by rw [show m - 1 - (m - 1 - k) = k by omega]; exact hk)⟩
  refine ⟨⟨(back _ g2.1).2, fun i hi => ?_⟩, ⟨(back _ g1.1).2, fun i hi => ?_⟩, fun st => ⟨?_, ((g3 (!st)).2).trans ?_⟩⟩
  · have h1 : i < m := hi.1.1
    have := g2.2 ((eb i h1).2 hi)
    change m - 1 - (ask (upEv m N ev) false t 0 (m - 1) (N - 1 - j)).val.2 ≤ i
    omega
  · have h1 : i < m := hi.1.1
    have h2 := g1.2 ((eb i h1).2 hi)
    have h3 := (back _ g1.1).1
    change i ≤ m - 1 - (ask (upEv m N ev) true t 0 (m - 1) (N - 1 - j)).val.2
    omega
  · refine (g3 (!st)).1.trans ?_
    rw [g1.1.maxAt_eq, (back _ g1.1).2.maxAt_eq]
    simp only [upω, upσ, show N - 1 - (N - 1 - j) = j by omega]
  · have := up_le (τ := τ) hl; omega

/-- **`lem:switch`**, the repair, for "up to". `S` lists the seams, `i` for the pair of rows `i, i+1`; in the reversed tree this is the pair
`m-2-i, m-1-i`. The list is given in the numbers of the reversed tree; this translation (`S.map`, one step for each seam) is not counted. -/
theorem lem_switch_up_repair (D : DataUp m N E σ ω ev τ') (D' : DataUp m N E σ' ω' ev' τ) (hm : 1 ≤ m) (hl : 1 ≤ lam) (h2 : N ≤ 2 ^ lam) {t : SwT}
    (ht : IsTreeUp m N E σ ω lam t) (S : List ℕ) (hS : ∀ i, i + 1 < m → (∃ j, feasUp m N E i j ∧ feasUp m N E (i + 1) j ∧
      (ω' (i + 1) + σ' (i + 1) j) - (ω' i + σ' i j) ≠ (ω (i + 1) + σ (i + 1) j) - (ω i + σ i j)) → i ∈ S) :
    let r := repair (upJ m N E) N (upEv m N ev') t 0 (m - 1) (S.map fun i => m - 2 - i)
    IsTreeUp m N E σ' ω' lam r.val ∧ r.cost ≤ S.length * (88 * (lam ^ 2 * (lam + τ))) + 1 := by
  intro r
  obtain ⟨c1, c2⟩ := lem_switch_repair D.flip D'.flip hm hl h2 ht (S.map fun i => m - 2 - i) fun i hi ⟨j, h3, h4, h5, h6⟩ => by
    refine List.mem_map.2 ⟨m - 2 - i, hS _ (by omega) ⟨N - 1 - j, ?_, ?_, ?_⟩, by omega⟩
    · unfold upJ at h4 h5; unfold feasUp; rw [show m - 1 - (i + 1) = m - 2 - i by omega] at h5; omega
    · unfold upJ at h4 h5; unfold feasUp; rw [show m - 2 - i + 1 = m - 1 - i by omega]; omega
    · rw [show m - 2 - i + 1 = m - 1 - i by omega]
      simp only [upω, upσ, show m - 1 - (i + 1) = m - 2 - i by omega] at h6
      intro h; exact h6 (by omega)
  refine ⟨c1, c2.trans (Nat.add_le_add_right ?_ 1)⟩
  rw [List.length_map]
  calc S.length * (44 * (lam ^ 2 * (lam + (τ + 1)))) ≤ S.length * (44 * (lam ^ 2 * (2 * (lam + τ)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (up_le hl)))
    _ = _ := by ring

end RangeLIS.PaperText
