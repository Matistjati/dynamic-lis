import RangeLIS.PaperText.XGapTradeSize

/-!
# Paper 2 with insertions, deletions and empty places

**`list_trade`** (`ListTradeText`), **`list_powers`** (`ListTradePowers`): `lists_right` for `tradeText` with `2 slotN n` positions and the number `4 S`, and `trade_all` for `B + 3`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.BelowHalf.Odds (tapes numBits)
open RangeLIS.Headline (prob)
open RangeLIS.PaperText.Below.Trade (Fit Bounds tradeText TradeStores trade_all power_fit power_real)

/-- "The factor `O(lg² n)`" and the constants: `X = 6^C |D|` for the constants `C`, `D` of the array. -/
theorem sums {n s w l L X R lgn : ℝ} (hL : 1 ≤ L) (hX : 0 ≤ X) (hR : R * L ^ 2 = l) (hR1 : 1 ≤ R) (hn : 1 ≤ n) (hs : 1 ≤ s) (hw : 1 ≤ w) (hlg0 : 0 ≤ lgn) (hlg : lgn ≤ 3 * L) :
    X * (24 * n) * R + 540 * n ≤ 1000 * (X + 1) * n * l ∧ 5 * lgn ^ 2 * (X * (4 * s) * R + 21) ≤ 1000 * (X + 1) * s * l ∧ X * (6 * w) * R + 2 * lgn + 5 ≤ 1000 * (X + 1) * w * l := by
  subst hR
  have L2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have LL : L ≤ L ^ 2 := by nlinarith
  have R0 : 0 ≤ R := by linarith
  have RL : R ≤ R * L ^ 2 := le_mul_of_one_le_right R0 L2
  have LR : L ^ 2 ≤ R * L ^ 2 := le_mul_of_one_le_left (by positivity) hR1
  have one : 1 ≤ R * L ^ 2 := hR1.trans RL
  have XR : X * R ≤ X * (R * L ^ 2) := mul_le_mul_of_nonneg_left RL hX
  have XR0 : 0 ≤ X * (R * L ^ 2) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · calc X * (24 * n) * R + 540 * n = (24 * (X * R) + 540) * n := by ring
      _ ≤ (1000 * (X * (R * L ^ 2)) + 1000 * (R * L ^ 2)) * n := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = _ := by ring
  · have g : lgn ^ 2 ≤ 9 * L ^ 2 := by nlinarith
    calc 5 * lgn ^ 2 * (X * (4 * s) * R + 21) ≤ 5 * (9 * L ^ 2) * (X * (4 * s) * R + 21) := by gcongr
      _ = 180 * (X * (R * L ^ 2)) * s + 945 * L ^ 2 * 1 := by ring
      _ ≤ 180 * (X * (R * L ^ 2)) * s + 945 * (R * L ^ 2) * s := by gcongr
      _ = (180 * (X * (R * L ^ 2)) + 945 * (R * L ^ 2)) * s := by ring
      _ ≤ (1000 * (X * (R * L ^ 2)) + 1000 * (R * L ^ 2)) * s := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = _ := by ring
  · have g : 2 * lgn + 5 ≤ 11 * (R * L ^ 2) * w := by
      have h1 : 2 * lgn + 5 ≤ 11 * (R * L ^ 2) := by linarith
      exact h1.trans (le_mul_of_one_le_right (by positivity) hw)
    calc X * (6 * w) * R + 2 * lgn + 5 ≤ 6 * (X * R) * w + 11 * (R * L ^ 2) * w := by linarith
      _ = (6 * (X * R) + 11 * (R * L ^ 2)) * w := by ring
      _ ≤ (1000 * (X * (R * L ^ 2)) + 1000 * (R * L ^ 2)) * w := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = _ := by ring

/-- One program and one `n`: from `Bounds` for the array to `ListBounds` for the list. -/
theorem list_bounds {n S K e a C : ℕ} {B D : ℝ} (hB : 1 ≤ B) (h : Fit n S)
    (T : Bounds (tradeText K e a a (4 * S)) (TradeStores K e a a (4 * S)) (B + 3) D C a (2 * slotN n) ((4 * S : ℕ) : ℝ) ((((2 * slotN n : ℕ) : ℝ) / ((4 * S : ℕ) : ℝ) ^ 2) ^ 4 + √(((2 * slotN n : ℕ) : ℝ) / ((4 * S : ℕ) : ℝ)))) (b : ℤ) :
    ListBounds (listTrade K e a a S n b) (ListStores K e a a S n b) b B (1000 * (6 ^ C * |D| + 1)) (C + 2) (numBits a a (2 * slotN n)) n S (((n : ℝ) / (S : ℝ) ^ 2) ^ 4 + √((n : ℝ) / S)) := by
  have hn : 1 ≤ n := by have := n_two h; omega
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have S1 : (1 : ℝ) ≤ S := by exact_mod_cast (by have := h.two; omega : 1 ≤ S)
  have hN : 1 ≤ 2 * slotN n := by have := slotN_ge n; omega
  have N24 : ((2 * slotN n : ℕ) : ℝ) ≤ 24 * n := by exact_mod_cast (by have := slotN_le' hn; omega : 2 * slotN n ≤ 24 * n)
  obtain ⟨o1, o2⟩ := odds_double h hB
  obtain ⟨l1, l2⟩ := log_double h
  have L1 := log_one h
  set L := Real.logb 2 n
  set W := ((n : ℝ) / (S : ℝ) ^ 2) ^ 4 + √((n : ℝ) / S)
  have W1 : 1 ≤ W := one_le_query h
  have X0 : 0 ≤ 6 ^ C * |D| := by positivity
  -- a bound of the array in terms of `n`
  have up : ∀ x y : ℝ, 0 ≤ x → x ≤ y → D * x * Real.logb 2 ((2 * slotN n : ℕ) : ℝ) ^ C ≤ 6 ^ C * |D| * y * L ^ C := fun x y hx hy => by
    calc D * x * Real.logb 2 ((2 * slotN n : ℕ) : ℝ) ^ C ≤ |D| * y * (6 * L) ^ C := by
          refine mul_le_mul (mul_le_mul (le_abs_self D) hy hx (abs_nonneg D)) (pow_le_pow_left₀ l1 l2 C) (by positivity) (mul_nonneg (abs_nonneg D) (hx.trans hy))
      _ = _ := by rw [mul_pow]; ring
  obtain ⟨s1, s2, s3⟩ := sums (n := n) (s := S) (w := W) (l := L ^ (C + 2)) (R := L ^ C) (lgn := lg n) L1 X0 (pow_add L C 2).symm (one_le_pow₀ L1) n1 S1 W1 (Nat.cast_nonneg _) (lg_real h)
  have F := fixed_of_bounds hN T o1
  have uP := up _ (24 * n) (Nat.cast_nonneg _) N24
  have uU := up ((4 * S : ℕ) : ℝ) (4 * S) (Nat.cast_nonneg _) (by push_cast; exact le_rfl)
  have uQ := up _ (6 * W) (by positivity) (query_double h)
  have F' : Fixed (ofService (tradeText K e a a (4 * S))) intsW (fun A => A.length = 2 * slotN n) (IntsOk (2 * slotN n)) (tapes (numBits a a (2 * slotN n))) (⌊(n : ℝ) ^ B⌋₊ * (5 * lg n ^ 2 + 1)) ((n : ℝ) ^ (-B))
      (6 ^ C * |D| * (24 * n) * L ^ C) (6 ^ C * |D| * (4 * S) * L ^ C) (6 ^ C * |D| * (6 * W) * L ^ C) :=
    { right := fun A hA qs hq hl => le_trans (by linarith) (F.right A hA qs hq hl)
      start := fun w hw A hA => (F.start w hw A hA).trans uP
      edits := fun w hw A hA qs hq => (F.edits w hw A hA qs hq).trans (mul_le_mul_of_nonneg_left uU (Nat.cast_nonneg _))
      asks := fun w hw A hA qs hq e he l r hl => (F.asks w hw A hA qs hq e he l r hl).trans uQ }
  have G := lists_right (tradeText K e a a (4 * S)) b hn (by positivity) (by positivity) F'
  intro xs hx hv adv hadv
  refine ⟨fun t ht => G.right xs ⟨hx, hv⟩ adv hadv t (Nat.le_floor ht), fun w hw => ⟨(G.start w hw xs ⟨hx, hv⟩).trans (by linarith), fun t => ⟨?_, ?_, ?_⟩⟩⟩
  · obtain ⟨M, m1, m2⟩ := mem_list (ok := (b < ·)) (mem := memB b (memS (TradeStores K e a a (4 * S)))) (ω := w) (Z := 6 ^ C * |D| * (24 * n) * L ^ C) hn hx hv
      (play_ok (listTrade K e a a S n b) (listW n) adv hadv t _ xs []) fun rs hrs => by
        have g := (startG_spec hn hx).1
        obtain ⟨M, m1, m2⟩ := mem_of_bounds hN T hw (A := twice b (cellsOf (startG n xs).val)) (qs := rs.map (downB b)) (by rw [length_twice, g.length_cells]) fun q hq => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
          exact downB_ok b (hrs p hp)
        exact ⟨M, m1.trans uP, m2⟩
    exact ⟨M, m1.trans (by linarith), m2⟩
  · intro x hx' l r hl
    exact (G.asks w hw xs ⟨hx, hv⟩ adv hadv t x hx' l r hl).trans s3
  · intro k
    exact (G.edits w hw xs ⟨hx, hv⟩ adv hadv t k).trans (mul_le_mul_of_nonneg_left s2 (Nat.cast_nonneg k))

theorem bits_double {n S a : ℕ} {D X : ℝ} (h : Fit n S) (hX : |D| ≤ X) (hb : (numBits a a (2 * slotN n) : ℝ) ≤ D * Real.logb 2 ((2 * slotN n : ℕ) : ℝ) ^ 2) : (numBits a a (2 * slotN n) : ℝ) ≤ 1000 * (X + 1) * Real.logb 2 n ^ 2 := by
  obtain ⟨l1, l2⟩ := log_double h
  have L1 := log_one h
  have L2 : 0 ≤ Real.logb 2 n ^ 2 := by positivity
  calc _ ≤ |D| * (6 * Real.logb 2 n) ^ 2 := hb.trans (mul_le_mul (le_abs_self D) (pow_le_pow_left₀ l1 l2 2) (by positivity) (abs_nonneg D))
    _ = 36 * |D| * Real.logb 2 n ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg D]) L2

theorem ceil_three {B : ℝ} (hB : 1 ≤ B) : ⌈B + 3⌉₊ = ⌈B⌉₊ + 3 := by
  have := Nat.ceil_add_natCast (a := B) (by linarith) 3
  exact_mod_cast this

/-- **Paper 2 with insertions, deletions and empty places, for every given `S`.** -/
theorem list_trade {B : ℝ} (hB : 1 ≤ B) : ListTradeText B := by
  obtain ⟨K, e, C, D, T⟩ := (trade_all (B := B + 3) (by linarith)).1
  refine ⟨K, e, C + 2, 1000 * (6 ^ C * |D| + 1), fun n S h => ?_⟩
  obtain ⟨t1, t2⟩ := T (2 * slotN n) (4 * S) (fit_double h)
  rw [ceil_three hB] at t1 t2
  exact ⟨bits_double h (le_mul_of_one_le_left (abs_nonneg D) (one_le_pow₀ (by norm_num))) t1, list_bounds hB h t2⟩

theorem ListBounds.mono {V : Dyn (List Bool) Arr Edit} {mem : Mem (List Bool) Arr Edit} {b : ℤ} {B D : ℝ} {C bits n : ℕ} {U Q U' Q' : ℝ} (h : ListBounds V mem b B D C bits n U Q) (hD : 0 ≤ D) (hn : 2 ≤ n) (hU : U ≤ 2 * U') (hQ : Q ≤ 2 * Q') :
    ListBounds V mem b B (2 * D) C bits n U' Q' := by
  have L0 : 0 ≤ Real.logb 2 n ^ C := pow_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))) C
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have one : D * n * Real.logb 2 n ^ C ≤ 2 * D * n * Real.logb 2 n ^ C := by linarith [mul_nonneg (mul_nonneg hD n0) L0]
  have two : ∀ x y : ℝ, x ≤ 2 * y → D * x * Real.logb 2 n ^ C ≤ 2 * D * y * Real.logb 2 n ^ C := fun x y hxy =>
    mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hxy hD]) L0
  intro xs hx hv adv hadv
  obtain ⟨h1, h2⟩ := h xs hx hv adv hadv
  refine ⟨h1, fun w hw => ⟨(h2 w hw).1.trans one, fun t => ?_⟩⟩
  obtain ⟨⟨M, m1, m2⟩, h3, h4⟩ := (h2 w hw).2 t
  exact ⟨⟨M, m1.trans one, m2⟩, fun x hx' l r hl => (h3 x hx' l r hl).trans (two _ _ hQ), fun k => (h4 k).trans (mul_le_mul_of_nonneg_left (two _ _ hU) (Nat.cast_nonneg k))⟩

/-- **For powers of `n`**: "`S = ⌈n^α⌉`". -/
theorem list_powers {B : ℝ} (hB : 1 ≤ B) : ListTradePowers B := by
  obtain ⟨K, e, C, D, T⟩ := list_trade hB
  refine ⟨K, e, C, 2 * |D|, fun α h1 h2 n hn => ?_⟩
  have h := power_fit h1 h2 hn
  obtain ⟨p1, p2⟩ := power_real h1 hn
  have L0 : 0 ≤ Real.logb 2 n ^ C := pow_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))) C
  have big : ∀ x : ℝ, 0 ≤ x → D * x * Real.logb 2 n ^ C ≤ |D| * x * Real.logb 2 n ^ C := fun x hx => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self D) hx) L0
  refine ⟨(T n _ h).1.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self D, abs_nonneg D]) (by positivity)), fun b => ?_⟩
  refine ListBounds.mono (U := (⌈(n : ℝ) ^ α⌉₊ : ℕ)) (fun xs hx hv adv hadv => ?_) (abs_nonneg D) hn p1 p2
  obtain ⟨g1, g2⟩ := (T n _ h).2 b xs hx hv adv hadv
  refine ⟨g1, fun w hw => ⟨(g2 w hw).1.trans (big _ (Nat.cast_nonneg n)), fun t => ?_⟩⟩
  obtain ⟨⟨M, m1, m2⟩, h3, h4⟩ := (g2 w hw).2 t
  exact ⟨⟨M, m1.trans (big _ (Nat.cast_nonneg n)), m2⟩, fun x hx' l r hl => (h3 x hx' l r hl).trans (big _ (by positivity)), fun k => (h4 k).trans (mul_le_mul_of_nonneg_left (big _ (Nat.cast_nonneg _)) (Nat.cast_nonneg k))⟩

end RangeLIS.PaperText.XGap
