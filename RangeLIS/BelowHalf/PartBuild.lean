module

public import RangeLIS.BelowHalf.PartTree

/-!
# Range LIS with both operations below `√n`, part 6: the counted construction of the partition

* **`partS_spec`**: from the points with heights in `(a, b]`, by column, `partS` makes a right partition (`IsPart`) with at most `perNode B N` terms at a
  node, numbered without gaps from `id` on.
* **`partS_cost`**: at most `G (2 · splits + 1 + (k + 1) m)` steps for `m ≤ N` points and `b - a < 2 ^ k`, with `G = 8 · perNode B N + 60 lg N`. By
  `IsPart.splits_le` this is a polylogarithm times `1 + m + m / P`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf

open Steps WaveLIS
open DynLIS.CubeOuter (lg)
open DynLIS.CubeBlock.K3 (two_le_lg)

variable {B S P : ℕ} {Z : List Point} {x₀ x₁ : ℤ}

/-- The steps for each point and node. -/
def nodeCost (B N : ℕ) : ℕ := 8 * perNode B N + 60 * lg N

theorem band_band (Z : List Point) {a b a' b' : ℤ} (h1 : a ≤ a') (h2 : b' ≤ b) : band (band Z a b) a' b' = band Z a' b' := by
  unfold band
  rw [List.filter_filter]
  refine List.filter_congr fun z _ => ?_
  rw [Bool.and_eq_left_iff_imp]
  simp only [decide_eq_true_eq]
  omega

theorem band_upto (Z : List Point) {a b c : ℤ} (h : c ≤ b) : (band Z a b).filter (fun z => decide (z.2 ≤ c)) = band Z a c := by
  unfold band
  rw [List.filter_filter]
  refine List.filter_congr fun z _ => ?_
  rw [← Bool.decide_and]
  exact decide_eq_decide.2 (by omega)

theorem band_from (Z : List Point) {a b c : ℤ} (h : a ≤ c) : (band Z a b).filter (fun z => decide (c < z.2)) = band Z c b := by
  unfold band
  rw [List.filter_filter]
  refine List.filter_congr fun z _ => ?_
  rw [← Bool.decide_and]
  exact decide_eq_decide.2 (by omega)

/-! ### One node -/

theorem entriesS_spec (Y : List Point) : ∀ (ts : List Term) (id : ℕ), (entriesS Y id ts).val.map Entry.term = ts ∧
    (entriesS Y id ts).val.map Entry.id = List.range' id ts.length ∧ (∀ e ∈ (entriesS Y id ts).val, e.pts = band Y e.term.l e.term.w) ∧
      (entriesS Y id ts).cost = ts.length * (Y.length + 2) + 1
  | [], id => ⟨rfl, rfl, by simp [entriesS], by simp [entriesS]⟩
  | t :: ts, id => by
    obtain ⟨h1, h2, h3, h4⟩ := entriesS_spec Y ts (id + 1)
    simp only [entriesS, val_bind, val_pure, val_filterL, cost_bind, cost_tick, cost_pure, cost_filterL, List.map_cons, h1, h2, h4, List.length_cons]
    refine ⟨trivial, by rw [List.range'_succ], fun e he => ?_, by ring⟩
    rcases List.mem_cons.1 he with rfl | he
    · rfl
    · exact h3 e he

/-- The number of terms of a node, and the steps for them. -/
theorem crossS_size (hB : 2 ≤ B) (hS : 0 < S) (hZ : Sorted Z) (inside : ∀ z ∈ Z, x₀ < z.1 ∧ z.1 ≤ x₁) {a b c : ℤ} (h1 : a < c) (h2 : c ≤ b) {N : ℕ}
    (hN : Z.length ≤ N) :
    (crossS B S a c b (band Z a c) (band Z c b)).val.length ≤ perNode B N ∧
      (crossS B S a c b (band Z a c) (band Z c b)).cost ≤ 27 * lg N * ((band Z a c).length + (band Z c b).length + 2) + 2 * perNode B N := by
  have hB' : 0 < B := by omega
  obtain ⟨rA, rJ⟩ := sides (B := B) (S := S) hB hS hZ inside h1 h2
  have g := two_le_lg N
  have q6 : 6 ≤ B * (lg N + 1) := Nat.mul_le_mul hB (by omega : 3 ≤ lg N + 1)
  have n1 : (band Z a c).length ≤ N := (List.length_filter_le _ _).trans hN
  have n2 : (band Z c b).length ≤ N := (List.length_filter_le _ _).trans hN
  have lA : (binsS B S (1 - c) (-a) ((band Z a c).map (turnP 0 0))).val.length ≤ B * (lg N + 1) := by
    have h := rA.length
    have k1 : keyDown B S Z x₀ x₁ c (- -a) + 1 ≤ B * (lg N + 1) := by
      refine binNo_le hB' hS ?_
      unfold strip score
      rw [Int.toNat_natCast]
      exact ((DynLIS.lis_le_length _).trans (by rw [List.length_map]; exact List.length_filter_le _ _)).trans hN
    omega
  have lJ := binsS_length hB' hS rJ hN
  have c1 := binsS_cost (B := B) (S := S) (N := N) (1 - c) (-a) ((band Z a c).map (turnP 0 0)) (by rw [List.length_map]; exact n1)
  have c2 := binsS_cost (B := B) (S := S) (N := N) c b (band Z c b) n2
  rw [List.length_map] at c1
  have c3 := lastLow_cost (1 - c) (binsS B S (1 - c) (-a) ((band Z a c).map (turnP 0 0))).val
  have c4 := lastLow_cost c (binsS B S c b (band Z c b)).val
  constructor
  · rw [crossS_val]
    refine (gridS_length _ _ _).trans ?_
    rw [List.length_map, List.length_singleton, perNode, pow_two]
    exact Nat.add_le_add_right (Nat.mul_le_mul lA lJ) 1
  · simp only [crossS, cost_bind, val_mapL, cost_mapL, (gridS_eq _ _ _).2, List.length_map]
    set u := (binsS B S (1 - c) (-a) ((band Z a c).map (turnP 0 0))).val.length
    set w := (binsS B S c b (band Z c b)).val.length
    have m : u * (w + 2) ≤ B * (lg N + 1) * (B * (lg N + 1) + 2) := Nat.mul_le_mul lA (by omega)
    have sq : 6 * (B * (lg N + 1)) ≤ (B * (lg N + 1)) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ q6
    have e1 : B * (lg N + 1) * (B * (lg N + 1) + 2) = (B * (lg N + 1)) ^ 2 + 2 * (B * (lg N + 1)) := by ring
    have e2 : 27 * lg N * ((band Z a c).length + (band Z c b).length + 2) = 26 * lg N * ((band Z a c).length + 1) + 26 * lg N * ((band Z c b).length + 1) +
      lg N * (band Z a c).length + lg N * (band Z c b).length + 2 * lg N := by ring
    have e3 : 2 * (band Z a c).length ≤ lg N * (band Z a c).length := Nat.mul_le_mul_right _ g
    unfold perNode
    omega

/-! ### The partition -/

theorem next_eq (B S P : ℕ) : ∀ (f : ℕ) (a b : ℤ) (id : ℕ) (Y : List Point),
    (partS B S P f a b id Y).val.1.entries.map Entry.id = List.range' id (partS B S P f a b id Y).val.1.entries.length ∧
      (partS B S P f a b id Y).val.2 = id + (partS B S P f a b id Y).val.1.entries.length
  | 0, a, b, id, Y => ⟨rfl, rfl⟩
  | f + 1, a, b, id, Y => by
    by_cases h : Y.length ≤ P
    · simp only [partS, val_bind, val_lenL, h, if_true, val_pure]; exact ⟨rfl, rfl⟩
    · simp only [partS, val_bind, val_lenL, h, if_false, val_pure, val_filterL]
      generalize hts : (crossS B S a ((a + b + 1) / 2) b _ _).val = ts
      obtain ⟨e1, e2, -, -⟩ := entriesS_spec Y ts id
      have e3 : (entriesS Y id ts).val.length = ts.length := by rw [← List.length_map (f := Entry.term), e1]
      rw [e3]
      obtain ⟨l1, l2⟩ := next_eq B S P f a ((a + b + 1) / 2 - 1) (id + ts.length)
        ((Y.filter fun z => decide (z.2 ≤ (a + b + 1) / 2)).filter fun z => decide (z.2 ≤ (a + b + 1) / 2 - 1))
      generalize partS B S P f a ((a + b + 1) / 2 - 1) (id + ts.length) _ = L at *
      obtain ⟨r1, r2⟩ := next_eq B S P f ((a + b + 1) / 2) b L.val.2 (Y.filter fun z => decide ((a + b + 1) / 2 < z.2))
      generalize partS B S P f ((a + b + 1) / 2) b L.val.2 _ = R at *
      simp only [Part.entries, List.map_append, List.length_append, e2, e3, l1, r1, r2, l2]
      refine ⟨?_, by omega⟩
      rw [← Nat.add_assoc, ← List.range'_append_1, ← List.range'_append_1, Nat.add_assoc, List.append_assoc]

/-- **The partition is right.** -/
theorem partS_spec (hB : 2 ≤ B) (hS : 0 < S) (hZ : Sorted Z) (hx : x₀ ≤ x₁) (inside : ∀ z ∈ Z, x₀ < z.1 ∧ z.1 ≤ x₁) {N : ℕ} (hN : Z.length ≤ N) :
    ∀ (f : ℕ) (a b : ℤ) (id : ℕ), a ≤ b → (b - a).toNat < f → IsPart Z x₀ x₁ B S P (perNode B N) a b (partS B S P f a b id (band Z a b)).val.1
  | 0, a, b, id, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, a, b, id, hab, hf => by
    by_cases h : (band Z a b).length ≤ P
    · simp only [partS, val_bind, val_lenL, h, if_true, val_pure]
      exact .leaf hab rfl rfl h
    · have lt : a < b := lt_of_le_of_ne hab fun e => h (by rw [← e, band_empty]; exact Nat.zero_le _)
      simp only [partS, val_bind, val_lenL, h, if_false, val_pure, val_filterL]
      rw [band_upto Z (by omega : (a + b + 1) / 2 ≤ b), band_from Z (by omega : a ≤ (a + b + 1) / 2), band_upto Z (by omega : (a + b + 1) / 2 - 1 ≤ (a + b + 1) / 2)]
      have cr := crossS_spec (B := B) (S := S) hB hS hZ hx inside (a := a) (b := b) (c := (a + b + 1) / 2) (by omega) (by omega)
      have sz := (crossS_size (B := B) (S := S) hB hS hZ inside (a := a) (b := b) (c := (a + b + 1) / 2) (by omega) (by omega) hN).1
      obtain ⟨e1, -, e3, -⟩ := entriesS_spec (band Z a b) (crossS B S a ((a + b + 1) / 2) b (band Z a ((a + b + 1) / 2)) (band Z ((a + b + 1) / 2) b)).val id
      refine .node lt (not_le.1 h) (by rw [e1]; exact cr) (by rw [← List.length_map (f := Entry.term), e1]; exact sz) (fun e he => ?_)
        (partS_spec hB hS hZ hx inside hN f _ _ _ (by omega) (by omega)) (partS_spec hB hS hZ hx inside hN f _ _ _ (by omega) (by omega))
      have m := cr.shape e.term (by rw [← e1]; exact List.mem_map_of_mem he)
      rw [e3 e he, band_band Z m.2.1 m.2.2.2.2.2.2]

/-- **The steps of the construction.** -/
theorem partS_cost (hB : 2 ≤ B) (hS : 0 < S) (hZ : Sorted Z) (inside : ∀ z ∈ Z, x₀ < z.1 ∧ z.1 ≤ x₁) {N : ℕ} (hN : Z.length ≤ N) :
    ∀ (f : ℕ) (a b : ℤ) (id k : ℕ), a ≤ b → (b - a).toNat < f → b - a < 2 ^ k →
      (partS B S P f a b id (band Z a b)).cost ≤ nodeCost B N * (2 * (partS B S P f a b id (band Z a b)).val.1.splits + 1 + (k + 1) * (band Z a b).length)
  | 0, a, b, id, k, _, h, _ => absurd h (Nat.not_lt_zero _)
  | f + 1, a, b, id, k, hab, hf, hk => by
    have g := two_le_lg N
    have q1 : 1 ≤ perNode B N := Nat.le_add_left 1 _
    by_cases h : (band Z a b).length ≤ P
    · have e : (partS B S P (f + 1) a b id (band Z a b)).cost = (band Z a b).length + 2 := by
        simp only [partS, cost_bind, cost_tick, cost_lenL, val_lenL, h, if_true, cost_pure]; omega
      rw [e]
      have m : (band Z a b).length ≤ (k + 1) * (band Z a b).length := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
      have big : 2 ≤ nodeCost B N := by unfold nodeCost; omega
      calc _ ≤ 2 * (2 * (partS B S P (f + 1) a b id (band Z a b)).val.1.splits + 1 + (k + 1) * (band Z a b).length) := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ big
    · have lt : a < b := lt_of_le_of_ne hab fun e => h (by rw [← e, band_empty]; exact Nat.zero_le _)
      obtain ⟨k', rfl, k1, k2⟩ := halves lt hk
      obtain ⟨s1, s2⟩ := crossS_size (B := B) (S := S) hB hS hZ inside (a := a) (b := b) (c := (a + b + 1) / 2) (by omega) (by omega) hN
      simp only [partS, val_bind, cost_bind, cost_tick, cost_lenL, val_lenL, h, if_false, cost_pure, val_pure, val_filterL, cost_filterL, Part.splits]
      rw [band_upto Z (by omega : (a + b + 1) / 2 ≤ b), band_from Z (by omega : a ≤ (a + b + 1) / 2), band_upto Z (by omega : (a + b + 1) / 2 - 1 ≤ (a + b + 1) / 2)]
      set ts := (crossS B S a ((a + b + 1) / 2) b (band Z a ((a + b + 1) / 2)) (band Z ((a + b + 1) / 2) b)).val
      obtain ⟨e1, -, -, e4⟩ := entriesS_spec (band Z a b) ts id
      have e3 : (entriesS (band Z a b) id ts).val.length = ts.length := by rw [← List.length_map (f := Entry.term), e1]
      rw [e3, e4]
      have r1 := partS_cost hB hS hZ inside hN f a ((a + b + 1) / 2 - 1) (id + ts.length) k' (by omega) (by omega) k1
      set L := partS B S P f a ((a + b + 1) / 2 - 1) (id + ts.length) (band Z a ((a + b + 1) / 2 - 1))
      have r2 := partS_cost hB hS hZ inside hN f ((a + b + 1) / 2) b L.val.2 k' (by omega) (by omega) k2
      set R := partS B S P f ((a + b + 1) / 2) b L.val.2 (band Z ((a + b + 1) / 2) b)
      have add := band_add Z (a := a) (u := (a + b + 1) / 2 - 1) (v := (a + b + 1) / 2) (b := b) (by omega) (by omega) (by omega)
      have add' := band_add Z (a := a) (u := (a + b + 1) / 2) (v := (a + b + 1) / 2) (b := b) (by omega) le_rfl (by omega)
      set m := (band Z a b).length
      set m₁ := (band Z a ((a + b + 1) / 2 - 1)).length
      set m₂ := (band Z ((a + b + 1) / 2) b).length
      set m₃ := (band Z a ((a + b + 1) / 2)).length
      -- the work at this node
      have t1 : ts.length * (m + 2) ≤ perNode B N * (m + 2) := Nat.mul_le_mul_right _ s1
      have t2 : 27 * lg N * (m₃ + m₂ + 2) ≤ 27 * lg N * (m + 2) := Nat.mul_le_mul_left _ (by omega)
      have own : 1 + (m + 1) + (m + 1) + (m + 1) + (27 * lg N * (m + 2) + 2 * perNode B N) + (perNode B N * (m + 2) + 1) + (perNode B N + 1) + (m₃ + 1) ≤
          nodeCost B N * (m + 1) := by
        have e5 : nodeCost B N * (m + 1) = 8 * (perNode B N * m) + 8 * perNode B N + 60 * (lg N * m) + 60 * lg N := by unfold nodeCost; ring
        have e6 : 27 * lg N * (m + 2) = 27 * (lg N * m) + 54 * lg N := by ring
        have e7 : perNode B N * (m + 2) = perNode B N * m + 2 * perNode B N := by ring
        have e8 : 2 * m ≤ lg N * m := Nat.mul_le_mul_right _ g
        rw [e5, e6, e7]; omega
      have sum : nodeCost B N * (m + 1) + nodeCost B N * (2 * L.val.1.splits + 1 + (k' + 1) * m₁) + nodeCost B N * (2 * R.val.1.splits + 1 + (k' + 1) * m₂) ≤
          nodeCost B N * (2 * (L.val.1.splits + R.val.1.splits + 1) + 1 + (k' + 1 + 1) * m) := by
        rw [← Nat.mul_add, ← Nat.mul_add]
        refine Nat.mul_le_mul_left _ ?_
        have := Nat.mul_le_mul_left (k' + 1) add
        rw [Nat.mul_add] at this
        have e9 : (k' + 1 + 1) * m = (k' + 1) * m + m := by ring
        omega
      omega

end RangeLIS.BelowHalf
