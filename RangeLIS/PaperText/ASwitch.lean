import RangeLIS.PaperText.ASwitchCost

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Section 2 of paper 1: `lem:switch`

`lem_switch_build`, `lem_switch_column`, `lem_switch_interval`, `lem_switch_repair`: the four claims of the lemma. `reverse_crossing`: the
remark on rows that are feasible *up to* some column; for them the four claims are in `ASwitchUp.lean`. The tree and its procedures are in `ASwitchDefs.lean`.
-/

namespace RangeLIS.PaperText.Switch

open Steps

variable {N : ℕ} {τ : ℕ}

theorem Lk_le {lam : ℕ} (h1 : 1 ≤ lam) (hN : N ≤ 2 ^ lam) : Lk N τ lam ≤ 38 * (lam * (lam + τ)) := by
  have h2 : Nat.log 2 N ≤ lam := (Nat.log_mono_right hN).trans (Nat.log_pow (by norm_num) lam).le
  have h3 : (Nat.log 2 N + 1) * (2 * lam + 2 * τ + 6) ≤ (2 * lam) * (8 * (lam + τ)) := Nat.mul_le_mul (by omega) (by omega)
  have h4 : 1 ≤ lam * (lam + τ) := Nat.mul_pos (by omega) (by omega)
  have h5 : (2 * lam) * (8 * (lam + τ)) = 16 * (lam * (lam + τ)) := by ring
  unfold Lk; omega

/-- `t` is a switch tree over the rows `0, …, m-1`. -/
structure IsTree (m N : ℕ) (J : ℕ → ℕ) (σ : ℕ → ℕ → ℤ) (ω : ℕ → ℤ) (lam : ℕ) (t : SwT) : Prop where
  good : t.Good J N σ ω 0 (m - 1)
  depth : t.depth ≤ lam

end RangeLIS.PaperText.Switch

namespace RangeLIS.PaperText

open Switch

variable {m N : ℕ} {J : ℕ → ℕ} {σ σ' : ℕ → ℕ → ℤ} {ω ω' : ℕ → ℤ} {ev ev' : ℕ → ℕ → Steps ℤ} {τ τ' lam : ℕ}

/-- The feasible pairs. -/
def feas (m N : ℕ) (J : ℕ → ℕ) (i j : ℕ) : Prop := i < m ∧ J i ≤ j ∧ j < N

/-- **`lem:switch`**, the build. "Let a single value `ω(i)+σ(i,j)` be computable in `τ` time, and let the numbers of rows and of columns be
at most `2^λ`. A switch tree over `m` rows can be built in `O(mλ(λ+τ))` time."

Difference, for all four parts: here row `i` is feasible *from* column `J i` on; the case "*up to* some non-decreasing `j_i`" is in
`ASwitchUp.lean` (`lem_switch_up_build`, …); the constants are explicit; `λ ≥ 1` is assumed (for `λ = 0` the bound of the text would be `0`); times
are steps of the library's cost model; the setting (`Data`) is the one of the paragraph "Switch trees". New proof, as in the text. -/
theorem lem_switch_build (D : Data m N J σ ω ev τ) (hm : 1 ≤ m) (hl : 1 ≤ lam) (h1 : m ≤ 2 ^ lam) (h2 : N ≤ 2 ^ lam) :
    IsTree m N J σ ω lam (build J N ev 0 (m - 1)).val ∧ (build J N ev 0 (m - 1)).cost ≤ 41 * (m * (lam * (lam + τ))) := by
  obtain ⟨c1, c2⟩ := build_cost D (H := lam) lam 0 (m - 1) (by omega) le_rfl (by omega) (by omega)
  refine ⟨⟨build_good D _ 0 (m - 1) le_rfl (by omega) (by omega), c2⟩, c1.trans ?_⟩
  have h3 := Lk_le (τ := τ) hl h2
  have h4 : 1 ≤ lam * (lam + τ) := Nat.mul_pos (by omega) (by omega)
  set Y := lam * (lam + τ)
  calc (m - 1 - 0) * (Lk N τ lam + 2) + 1 ≤ m * (40 * Y) + m * Y := Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_pos hm h4)
    _ = 41 * (m * Y) := by ring

/-- **`lem:switch`**, one column. "It returns the least and the greatest best row at a column in `O(λ+τ)` time". (`st = true`: the
least, `st = false`: the greatest; the first number returned is the maximum.) The column has a feasible row. -/
theorem lem_switch_column (D : Data m N J σ ω ev τ) (hl : 1 ≤ lam) {t : SwT} (ht : IsTree m N J σ ω lam t) (j : ℕ) (hj : ∃ i, feas m N J i j) :
    IsLeast {i | IsBest (feas m N J) σ ω j i} (ask ev true t 0 (m - 1) j).val.2 ∧
    IsGreatest {i | IsBest (feas m N J) σ ω j i} (ask ev false t 0 (m - 1) j).val.2 ∧
    ∀ st, (ask ev st t 0 (m - 1) j).val.1 = maxAt (feas m N J) σ ω j ∧ (ask ev st t 0 (m - 1) j).cost ≤ 3 * (lam + τ) := by
  obtain ⟨i, him, hij, hN⟩ := hj
  have h0 : J 0 ≤ j := (D.mono 0 i (by omega) him).trans hij
  have e : ∀ i, rowsF J (Switch.seg 0 (m - 1)) i j ↔ feas m N J i j := fun i => by unfold rowsF Switch.seg feas; omega
  have e' : ∀ i, IsBest (rowsF J (Switch.seg 0 (m - 1))) σ ω j i ↔ IsBest (feas m N J) σ ω j i := fun i => by unfold IsBest; simp only [e]
  have g : ∀ st, _ := fun st => ask_win D st ht.good (by omega) h0 hN
  refine ⟨by simpa only [Win, ite_true, e'] using (g true).1, by simpa only [Win, Bool.false_eq_true, ite_false, e'] using (g false).1, fun st => ⟨?_, ?_⟩⟩
  · rw [(g st).2, ((e' _).1 (g st).1.best).maxAt_eq]
  · have := ask_cost D st ht.good (by omega) h0 hN
    have := ht.depth
    omega

/-- **`lem:switch`**, an interval of rows. "and those among an interval of rows in `O(λ(λ+τ))` time". The interval is `p, …, q`; if none of
its rows is feasible at `j`, the result is `none`. -/
theorem lem_switch_interval (D : Data m N J σ ω ev τ) (hm : 1 ≤ m) (hl : 1 ≤ lam) {t : SwT} (ht : IsTree m N J σ ω lam t) (p q j : ℕ) (hN : j < N) :
    ((visit J ev true p q j t 0 (m - 1)).val.elim (∀ i, p ≤ i → i ≤ q → ¬ feas m N J i j) fun x =>
      IsLeast {i | IsBest (fun i j => (p ≤ i ∧ i ≤ q) ∧ feas m N J i j) σ ω j i} x.2 ∧ x.1 = ω x.2 + σ x.2 j) ∧
    ((visit J ev false p q j t 0 (m - 1)).val.elim (∀ i, p ≤ i → i ≤ q → ¬ feas m N J i j) fun x =>
      IsGreatest {i | IsBest (fun i j => (p ≤ i ∧ i ≤ q) ∧ feas m N J i j) σ ω j i} x.2 ∧ x.1 = ω x.2 + σ x.2 j) ∧
    ∀ st, (visit J ev st p q j t 0 (m - 1)).cost ≤ 20 * (lam * (lam + τ)) := by
  have e : ∀ i, rowsF J (fun i => Switch.seg 0 (m - 1) i ∧ Switch.seg p q i) i j ↔ (p ≤ i ∧ i ≤ q) ∧ feas m N J i j := fun i => by unfold rowsF Switch.seg feas; omega
  have e' : ∀ i, IsBest (rowsF J (fun i => Switch.seg 0 (m - 1) i ∧ Switch.seg p q i)) σ ω j i ↔ IsBest (fun i j => (p ≤ i ∧ i ≤ q) ∧ feas m N J i j) σ ω j i :=
    fun i => by unfold IsBest; simp only [e]
  have g : ∀ st, _ := fun st => visit_win D st p q j hN t 0 (m - 1) ht.good (by omega) (by omega)
  refine ⟨?_, ?_, fun st => ?_⟩
  · have := g true
    cases h : (visit J ev true p q j t 0 (m - 1)).val with
    | none => rw [h] at this; exact fun i h1 h2 h3 => this i ⟨⟨by omega, by have := h3.1; omega⟩, h1, h2⟩ h3.2.1
    | some x => rw [h] at this; exact ⟨by simpa only [Win, ite_true, e'] using this.1, this.2⟩
  · have := g false
    cases h : (visit J ev false p q j t 0 (m - 1)).val with
    | none => rw [h] at this; exact fun i h1 h2 h3 => this i ⟨⟨by omega, by have := h3.1; omega⟩, h1, h2⟩ h3.2.1
    | some x => rw [h] at this; exact ⟨by simpa only [Win, Bool.false_eq_true, ite_false, e'] using this.1, this.2⟩
  · refine (visit_cost D st p q j hN t 0 (m - 1) ht.good (by omega) (by omega) ht.depth).2.trans ?_
    calc 2 * ((t.depth + 1) * (lam + τ + 4)) ≤ 2 * ((2 * lam) * (5 * (lam + τ))) := by
          have := ht.depth
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      _ = _ := by ring

/-- **`lem:switch`**, the repair. "Suppose that weights and scores change, that the feasible pairs stay the same, and that (eq:crossing)
holds again after the change. We call a pair of neighbouring rows a *seam* if the difference of their values changes at some column where
both are feasible. Then the tree can be repaired in `O(λ²(λ+τ))` time for each seam." `S` is a list with all seams (`Switch.Seam`; the pair
`i, i+1` is given by `i`); without a seam the repair is one step. `τ` bounds the time for a new value. -/
theorem lem_switch_repair (D : Data m N J σ ω ev τ') (D' : Data m N J σ' ω' ev' τ) (hm : 1 ≤ m) (hl : 1 ≤ lam) (h2 : N ≤ 2 ^ lam) {t : SwT}
    (ht : IsTree m N J σ ω lam t) (S : List ℕ) (hS : ∀ i, i + 1 < m → Seam J N σ σ' ω ω' i → i ∈ S) :
    IsTree m N J σ' ω' lam (repair J N ev' t 0 (m - 1) S).val ∧
      (repair J N ev' t 0 (m - 1) S).cost ≤ S.length * (44 * (lam ^ 2 * (lam + τ))) + 1 := by
  have hS' : ∀ i, 0 ≤ i → i < m - 1 → Seam J N σ σ' ω ω' i → i ∈ S := fun i _ h => hS i (by omega)
  obtain ⟨c1, c2⟩ := repair_cost D D' (H := lam) t 0 (m - 1) S ht.good (by omega) hS' ht.depth
  refine ⟨⟨repair_good D D' t 0 (m - 1) S ht.good (by omega) hS', c2.le.trans ht.depth⟩, c1.trans (Nat.add_le_add_right ?_ 1)⟩
  have h3 := Lk_le (τ := τ) hl h2
  have h4 : 1 ≤ lam * (lam + τ) := Nat.mul_pos (by omega) (by omega)
  calc S.length * t.depth * (Lk N τ lam + 6) ≤ S.length * lam * (44 * (lam * (lam + τ))) := by
        have := ht.depth
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ this) (by omega)
    _ = _ := by ring

/-- The setting is possible: 3 rows, 4 columns, row `i` feasible from column `i` on, scores `i·j`, weights `-i²`. The best row is not
always the same: at column `1` the rows `0` and `1` are best, at column `3` the rows `1` and `2`. -/
example : Data 3 4 (fun i => i) (fun i j => (i : ℤ) * j) (fun i => -(i : ℤ) ^ 2) (fun i j => ⟨-(i : ℤ) ^ 2 + i * j, 1⟩) 1 where
  mono _ _ h _ := h
  cross := ⟨fun i i' j j' h1 h2 h3 h4 => by omega, fun i i' j j' h1 h2 _ _ => by
    have h5 : (i : ℤ) < i' := by exact_mod_cast h1
    have h6 : (j : ℤ) < j' := by exact_mod_cast h2
    nlinarith [mul_pos (sub_pos.2 h5) (sub_pos.2 h6)]⟩
  value _ _ _ _ _ := ⟨rfl, le_rfl⟩

/-- "(If it is feasible for the columns *up to* some non-decreasing `j_i`, we reverse both orders.)" Reversing the order of the rows and of
the columns keeps (eq:crossing). -/
theorem reverse_crossing {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] {F : ι → κ → Prop} {σ : ι → κ → ℤ} (h : Crossing F σ) :
    Crossing (ι := ιᵒᵈ) (κ := κᵒᵈ) (fun i j => F (OrderDual.ofDual i) (OrderDual.ofDual j))
      (fun i j => σ (OrderDual.ofDual i) (OrderDual.ofDual j)) where
  feas i i' j j' h1 h2 h3 h4 := (h.feas _ _ _ _ h1 h2 h4 h3).symm
  ineq i i' j j' h1 h2 h3 h4 := by
    have := h.ineq (OrderDual.ofDual i') (OrderDual.ofDual i) (OrderDual.ofDual j') (OrderDual.ofDual j) h1 h2 h4 h3
    omega

end RangeLIS.PaperText
