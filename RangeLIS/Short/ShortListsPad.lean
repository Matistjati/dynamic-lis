import RangeLIS.Short.ShortMore
import RangeLIS.Curve.AAboveLists

/-!
# Short proof, lists 1: one number of random bits for the whole curve

**Paper:** `cor:growth`: "every build draws `polylog n` new random bits".

`shortText` reads `tapeBits b n` bits for `a ≤ 1/2`, and the `numBits q q n` bits of paper 2 for `a > 1/2`.  The lemmas of the finished proof about lists (`lists_facts`, `grow_facts`) are for programs with a tape of `tapeBits b n` bits.  So for `a > 1/2` the program gets such a tape and uses its first part (`cutS`).  Then these lemmas can be applied, and nothing is copied.

**`pad_of`**: `CurveShort` for this program, with a constant `D ≥ 0`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.BelowHalf (Service)
open RangeLIS.BelowHalf.Odds (numBits tapes mem_tapes numDraws)
open RangeLIS.Headline (prob)
open RangeLIS.PaperText.Below.Trade (Stored)
open RangeLIS.PaperText.E (Adversary arr play policy)
open RangeLIS.PaperText.XGap (prob_first log_pow_le)
open RangeLIS.Curve
open RangeLIS.Curve.Top

/-- The first `k` bits of the tape. -/
def takeT : ℕ → List Bool → Steps (List Bool)
  | k + 1, b :: w => do
    tick
    let r ← takeT k w
    return b :: r
  | _, _ => do tick; return []

theorem takeT_spec : ∀ (k : ℕ) (w : List Bool), (takeT k w).val = w.take k ∧ (takeT k w).cost ≤ k + 1
  | 0, w => by cases w <;> simp [takeT]
  | k + 1, [] => by simp [takeT]
  | k + 1, b :: w => by
    obtain ⟨a, c⟩ := takeT_spec k w
    simp only [takeT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, a, List.take_succ_cons, true_and]
    omega

/-- **`S` with a longer tape**: it uses the first `k` bits. -/
def cutS (k : ℕ) (S : Service (List Bool)) : Service (List Bool) where
  State := S.State
  start w xs := do
    let v ← takeT k w
    S.start v xs
  assign := S.assign
  ask := S.ask

/-- What it stores: what `S` stores. -/
def cutStores (k : ℕ) (St : Stored) : Stored := fun w => St (w.take k)

theorem cut_play (k : ℕ) (S : Service (List Bool)) (adv : Adversary) : ∀ (t : ℕ) (σ : S.State) (A : ℕ → ℤ) (seen : List (Option ℕ)), play (cutS k S) adv t σ A seen = play S adv t σ A seen
  | 0, _, _, _ => rfl
  | t + 1, σ, A, seen => by
    simp only [play]
    cases adv seen with
    | assign h y => exact congrArg₂ List.cons rfl (cut_play k S adv t _ _ _)
    | report l r => exact congrArg₂ List.cons rfl (cut_play k S adv t _ _ _)

/-- **All bounds stay**; preprocessing also reads `k` bits. -/
theorem cut_bounds {S : Service (List Bool)} {St : Stored} {B D D' : ℝ} {k k' n : ℕ} {X U V : ℝ} (h : CurveBounds S St B D k n X U V) (hk : k ≤ k') (hX : 0 ≤ X) (hU : 0 ≤ U) (hV : 0 ≤ V) (hD : D ≤ D') (hD' : D * X + (k + 1) ≤ D' * X) :
    CurveBounds (cutS k S) (cutStores k St) B D' k' n X U V := by
  intro A adv valid
  obtain ⟨h1, h2⟩ := h A adv valid
  have st : ∀ w, ((cutS k S).start w (arr n A)).val = (S.start (w.take k) (arr n A)).val ∧ ((cutS k S).start w (arr n A)).cost ≤ k + 1 + (S.start (w.take k) (arr n A)).cost := fun w => by
    obtain ⟨a, c⟩ := takeT_spec k w
    have e1 : ((cutS k S).start w (arr n A)).val = (S.start (takeT k w).val (arr n A)).val := rfl
    have e2 : ((cutS k S).start w (arr n A)).cost = (takeT k w).cost + (S.start (takeT k w).val (arr n A)).cost := rfl
    rw [e1, e2, a]
    exact ⟨rfl, Nat.add_le_add_right c _⟩
  have run : ∀ w t, play (cutS k S) adv t ((cutS k S).start w (arr n A)).val A [] = play S adv t (S.start (w.take k) (arr n A)).val A [] := fun w t => by
    rw [(st w).1]; exact cut_play k S adv t _ A []
  have x1 := mul_le_mul_of_nonneg_right hD hX
  have x2 := mul_le_mul_of_nonneg_right hD hV
  refine ⟨fun t ht => ?_, fun w hw => ?_⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    simp only [run]
    rw [prob_first k j fun v => PaperText.E.AllRight (play S adv t (S.start v (arr n A)).val A [])]
    exact h1 t ht
  · have hv : w.take k ∈ tapes k := mem_tapes.2 (by rw [List.length_take, mem_tapes.1 hw]; omega)
    obtain ⟨c1, c2⟩ := h2 _ hv
    refine ⟨?_, fun t => ?_⟩
    · have : (((cutS k S).start w (arr n A)).cost : ℝ) ≤ (k + 1) + (S.start (w.take k) (arr n A)).cost := by exact_mod_cast (st w).2
      linarith
    · simp only [run]
      obtain ⟨⟨M, m1, m2⟩, q, as⟩ := c2 t
      exact ⟨⟨M, m1.trans x1, m2⟩, fun y hy l r e => (q y hy l r e).trans x2, fun m => (as m).trans (mul_le_mul_of_nonneg_right hD (by positivity))⟩

/-! ### The program for the whole curve -/

/-- The exponent of the tape. -/
noncomputable def padB (N : Consts) (a : ℝ) : ℕ := if a ≤ 1 / 2 then N.b else N.q

noncomputable def padText (O : Nums → Outer) (N : Consts) (a : ℝ) (n : ℕ) : Service (List Bool) := if a ≤ 1 / 2 then shortText O N a n else cutS (shortBits N a n) (shortText O N a n)

noncomputable def PadStores (O : Nums → Outer) (N : Consts) (a : ℝ) (n : ℕ) : Stored := if a ≤ 1 / 2 then ShortStores O N a n else cutStores (shortBits N a n) (ShortStores O N a n)

theorem num_le_tape (q n : ℕ) : numBits q q n ≤ tapeBits q n := by
  have e : tapeBits q n = 16 * (3 * q + 20) * BelowHalf.Odds.wordBits n ^ 5 * BelowHalf.Odds.wordBits n := rfl
  rw [e]
  unfold numBits numDraws
  refine Nat.mul_le_mul_right _ ?_
  generalize BelowHalf.Odds.wordBits n = L
  have h : L ≤ L ^ 5 := by
    rcases Nat.eq_zero_or_pos L with rfl | h
    · simp
    · exact Nat.le_self_pow (by norm_num) L
  calc 8 * ((2 * q + q + 12) * L) ≤ 8 * ((2 * q + q + 12) * L ^ 5) := by gcongr
    _ = 8 * (3 * q + 12) * L ^ 5 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem pad_of {O : Nums → Outer} (H : CurveShort O) (a ε B : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (hε : 0 < ε) (hB : 1 ≤ B) : ∃ (N : Consts) (D : ℝ), 0 ≤ D ∧ (1 / 2 < a → 1 / 2 ≤ a - N.c) ∧ ∀ n : ℕ, 2 ≤ n →
    (tapeBits (padB N a) n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
      CurveBounds (padText O N a n) (PadStores O N a n) B D (tapeBits (padB N a) n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε)) := by
  obtain ⟨N, D, root, h⟩ := H a ε B ha ha' hε hB
  obtain ⟨c, c0, hc⟩ := log_pow_le (k := 6) (by norm_num) one_pos
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 7 * drawC (padB N a) * 3 ^ 6 := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; positivity
  have a0 := abs_nonneg D
  have dd := le_abs_self D
  refine ⟨N, |D| + T + T * c + 1, by positivity, root, fun n hn => ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have L6 : (0 : ℝ) ≤ Real.logb 2 n ^ 6 := by positivity
  have t : (tapeBits (padB N a) n : ℝ) ≤ T * Real.logb 2 n ^ 6 := by rw [hT]; exact tape_len hn
  have Tc : 0 ≤ T * c := mul_nonneg T0 c0
  have X1 : (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by simpa using Real.rpow_le_rpow_of_exponent_le n1 (by linarith : (1 : ℝ) ≤ 1 + ε)
  have p1 : (0 : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by positivity
  have p2 : (0 : ℝ) ≤ (n : ℝ) ^ a := by positivity
  have p3 : (0 : ℝ) ≤ (n : ℝ) ^ (Rates.curve a + ε) := by positivity
  refine ⟨t.trans (mul_le_mul_of_nonneg_right (by linarith) L6), ?_⟩
  obtain ⟨-, g, -⟩ := h n hn
  by_cases c2 : a ≤ 1 / 2
  · have e1 : padText O N a n = shortText O N a n := if_pos c2
    have e2 : PadStores O N a n = ShortStores O N a n := if_pos c2
    have e3 : padB N a = N.b := if_pos c2
    have e4 : shortBits N a n = tapeBits N.b n := if_pos c2
    rw [e1, e2, e3, ← e4]
    exact g.up (by linarith) p1 p2 p3
  · have e1 : padText O N a n = cutS (shortBits N a n) (shortText O N a n) := if_neg c2
    have e2 : PadStores O N a n = cutStores (shortBits N a n) (ShortStores O N a n) := if_neg c2
    have e3 : padB N a = N.q := if_neg c2
    have e4 : shortBits N a n = numBits N.q N.q n := if_neg c2
    have le : shortBits N a n ≤ tapeBits (padB N a) n := by rw [e3, e4]; exact num_le_tape _ _
    rw [e1, e2]
    refine cut_bounds g le p1 p2 p3 (by linarith) ?_
    have b1 : (shortBits N a n : ℝ) ≤ T * c * n := by
      have := hc n n1
      rw [Real.rpow_one] at this
      calc (shortBits N a n : ℝ) ≤ tapeBits (padB N a) n := by exact_mod_cast le
        _ ≤ T * (c * n) := t.trans (mul_le_mul_of_nonneg_left this T0)
        _ = _ := by ring
    have b2 : T * c * n ≤ T * c * (n : ℝ) ^ (1 + ε) := mul_le_mul_of_nonneg_left X1 Tc
    have b3 : D * (n : ℝ) ^ (1 + ε) ≤ |D| * (n : ℝ) ^ (1 + ε) := mul_le_mul_of_nonneg_right dd p1
    have b4 := mul_nonneg T0 p1
    have b5 : (|D| + T + T * c + 1) * (n : ℝ) ^ (1 + ε) = |D| * (n : ℝ) ^ (1 + ε) + T * (n : ℝ) ^ (1 + ε) + T * c * (n : ℝ) ^ (1 + ε) + (n : ℝ) ^ (1 + ε) := by ring
    linarith

end RangeLIS.Short
