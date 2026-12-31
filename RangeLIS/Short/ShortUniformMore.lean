import RangeLIS.Short.ShortUniformCurve
import RangeLIS.Short.ShortListsSharp

/-!
# Short proof, numbers that the program computes, part 7: the other theorems

**Paper:** `cor:third`, Theorem 1.1 of paper 2 in elementary words, arrays with empty positions, `cor:lists`, `cor:growth`.

| the text | here |
|---|---|
| cor:third | `ThirdUniform` |
| thm:main in elementary words | `PlainUniform`: one program, natural constants |
| arrays with empty positions | `CellsUniform` |
| cor:lists for thm:main, for cor:third | `ListsUniform`, `ThirdListsUniform`, with `ListsPrompt`: the first `m` updates without the build |
| cor:lists for thm:above-third | `AboveListsUniform` |
| cor:growth | `GrowUniform` |

The lists need programs that all read a tape of the length `tapeBits b' n`.  **`padU O N`** is `curveU O N` with this: it computes also how many bits its structure needs (`bitCountT`) and gives it only these.  Again it is one program for all `n`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.BelowHalf (Service)
open RangeLIS.BelowHalf.Odds (numBits)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.PaperText.Below.Trade (Stored)
open RangeLIS.PaperText.E (Op Adversary play lisT)
open RangeLIS.PaperText.XGap
open RangeLIS.SqrtIndel (digitsS digitsS_spec)
open RangeLIS.Gap (slotN)
open RangeLIS.Curve
open RangeLIS.Curve.Top
open RangeLIS.Curve.Above (lessS)

variable {O : Nums → Outer} {N : UConsts}

/-- How many bits are read. -/
def bitCountT (N : UConsts) (n S : ℕ) : Steps ℕ := do
  let w ← digitsS (64 * n + 127)
  return if S * S ≤ n then 16 * (3 * N.b + 20) * w ^ 5 * w else 8 * ((2 * N.q + N.q + 12) * w) * w

theorem bitCount_spec (N : UConsts) (n S : ℕ) : (bitCountT N n S).val = uBits N n S ∧ (bitCountT N n S).cost = bits n + 1 := by
  obtain ⟨h1, h2⟩ := digitsS_spec (64 * n + 127)
  have e : (digitsS (64 * n + 127)).val = bits n := h1.trans (Curve.Top.size_bits n)
  refine ⟨?_, by simp only [bitCountT, cost_bind, cost_pure, h2]; rw [Curve.Top.size_bits]⟩
  simp only [bitCountT, val_bind, val_pure, e]
  unfold uBits
  rw [sq]
  exact if_congr Iff.rfl rfl rfl

/-- The numbers, and how many bits are read. -/
def padT (N : UConsts) (n : ℕ) : Steps (Setup × ℕ) := do
  let κ ← curveT N n
  let k ← bitCountT N n κ.S
  return (κ, k)

/-- **The program of the curve with a tape of the same form for all `n`.** -/
def padU (O : Nums → Outer) (N : UConsts) : Service (List Bool) := withNums (padT N) fun x => cutS x.2 (runU O N x.1)

def padStoresU (O : Nums → Outer) (N : UConsts) : Stored := withStores (padT N) fun x => cutStores x.2 (runStores O N x.1)

theorem setup_S (N : UConsts) (S n : ℕ) : (setupT N S n).val.S = S := by
  simp only [setupT, val_bind, val_ite, val_pure]
  split_ifs <;> rfl

theorem padT_val (N : UConsts) (n : ℕ) : (padT N n).val = ((curveT N n).val, uBits N n (N.S n)) := by
  have e : (curveT N n).val.S = N.S n := by rw [curveT_val, setup_S]
  simp only [padT, val_bind, val_pure, e, (bitCount_spec N n _).1]

theorem uBits_tape (N : UConsts) (n S : ℕ) : uBits N n S ≤ tapeBits (N.b + N.q) n := by
  have mono : ∀ {b b' : ℕ}, b ≤ b' → tapeBits b n ≤ tapeBits b' n := fun {b b'} h =>
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega : 3 * b + 20 ≤ 3 * b' + 20)))
  unfold uBits
  split_ifs
  · exact mono (Nat.le_add_right _ _)
  · exact (num_le_tape N.q n).trans (mono (Nat.le_add_left _ _))

/-- The clauses that say which structure is used. -/
def Chosen (N : UConsts) (a : ℝ) : Prop := (a ≤ 1 / 2 → ∀ n : ℕ, 2 ≤ n → N.n₀ ≤ n → N.S n ^ 2 ≤ n) ∧ (1 / 2 < a → ∀ n : ℕ, 2 ≤ n → N.n₀ ≤ n → n < N.S n ^ 2)

theorem padT_cost {n : ℕ} (hn : 1 ≤ n) (r1 : 1 ≤ N.r) : n + 10 + (padT N n).cost ≤ (numC N + 10) * n := by
  have k1 := curve_cost (N := N) (n := n) hn r1
  have k2 : bits n ≤ 3 * n + 6 := (BelowHalf.Odds.wordBits_le n).trans (Nat.add_le_add_right (lg_lin hn) 6)
  have k3 : (padT N n).cost = (curveT N n).cost + (bits n + 1) := by
    simp only [padT, cost_bind, cost_pure, (bitCount_spec N n _).2, Nat.add_zero]
  have e : (numC N + 10) * n = (3 * N.r + N.k + N.p + 29) * n + 21 * n := by unfold numC; ring
  omega

theorem pad_uniform (H : BelowText O) (a ε B : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (hε : 0 < ε) (hB : 1 ≤ B) : ∃ (N : UConsts) (D : ℝ), 0 ≤ D ∧ Chosen N a ∧ ∀ n : ℕ, 2 ≤ n →
    (tapeBits (N.b + N.q) n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
      SharpBounds (padU O N) (padStoresU O N) B D (tapeBits (N.b + N.q) n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε)) := by
  obtain ⟨N, D, r1, D0, s1, s2, h⟩ := curve_run H a ε B ha ha' hε hB
  obtain ⟨c, c0, hc⟩ := log_pow_le (k := 6) (by norm_num) one_pos
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 7 * drawC (N.b + N.q) * 3 ^ 6 := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; positivity
  have Tc : 0 ≤ T * c := mul_nonneg T0 c0
  have E0 : (0 : ℝ) ≤ ((numC N + 10 : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨N, D + T * c + 2 + ((numC N + 10 : ℕ) : ℝ) + T, by linarith, ⟨s1, s2⟩, fun n hn => ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have t : (tapeBits (N.b + N.q) n : ℝ) ≤ T * Real.logb 2 n ^ 6 := by rw [hT]; exact tape_len hn
  have X1 : (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by simpa using Real.rpow_le_rpow_of_exponent_le n1 (by linarith : (1 : ℝ) ≤ 1 + ε)
  have p1 : (0 : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by positivity
  have p2 : (0 : ℝ) ≤ (n : ℝ) ^ a := by positivity
  have p3 : (0 : ℝ) ≤ (n : ℝ) ^ (Rates.curve a + ε) := by positivity
  refine ⟨t.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), ?_⟩
  have le := uBits_tape N n (N.S n)
  have b1 : (uBits N n (N.S n) : ℝ) ≤ T * c * n := by
    have := hc n n1
    rw [Real.rpow_one] at this
    calc (uBits N n (N.S n) : ℝ) ≤ tapeBits (N.b + N.q) n := by exact_mod_cast le
      _ ≤ T * (c * n) := t.trans (mul_le_mul_of_nonneg_left this T0)
      _ = _ := by ring
  have b2 : T * c * n ≤ T * c * (n : ℝ) ^ (1 + ε) := mul_le_mul_of_nonneg_left X1 Tc
  have g : SharpBounds (cutS (padT N n).val.2 (runU O N (padT N n).val.1)) (cutStores (padT N n).val.2 (runStores O N (padT N n).val.1)) B (D + T * c + 2) (tapeBits (N.b + N.q) n) n
      ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε)) := by
    have h1 := h n hn
    rw [padT_val]
    dsimp only
    generalize (curveT N n).val = κ at h1 ⊢
    generalize uBits N n (N.S n) = k at h1 le b1 ⊢
    refine ⟨cut_bounds h1.1 le p1 p2 p3 (by linarith) ?_, (cut_prompt h1.2 le).more (by linarith) p2⟩
    have : (D + T * c + 2) * (n : ℝ) ^ (1 + ε) = D * (n : ℝ) ^ (1 + ε) + T * c * (n : ℝ) ^ (1 + ε) + 2 * (n : ℝ) ^ (1 + ε) := by ring
    linarith
  have pay : ((n + 10 + (padT N n).cost : ℕ) : ℝ) ≤ ((numC N + 10 : ℕ) : ℝ) * (n : ℝ) ^ (1 + ε) := by
    calc _ ≤ (((numC N + 10) * n : ℕ) : ℝ) := Nat.cast_le.2 (padT_cost (by omega) r1)
      _ = ((numC N + 10 : ℕ) : ℝ) * n := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left X1 E0
  have r := with_bounds (P := padT N) (F := fun x => cutS x.2 (runU O N x.1)) (G := fun x => cutStores x.2 (runStores O N x.1)) g p1 p2 p3 pay E0
  exact SharpBounds.more (S := padU O N) (St := padStoresU O N) r (by linarith) p1 p2 p3

/-! ### The statements -/

/-- **cor:third.** -/
def ThirdUniform (O : Nums → Outer) : Prop := ∀ ε B : ℝ, 0 < ε → 1 ≤ B → ∃ (N : UConsts) (D : ℝ), ∀ n : ℕ, 2 ≤ n → (uBits N n (N.S n) : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
  SharpBounds (curveU O N) (curveStores O N) B D (uBits N n (N.S n)) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ (1 / 3 : ℝ)) ((n : ℝ) ^ (1 / 3 + ε : ℝ))

/-- **Arrays with empty positions.** -/
def CellsUniform (O : Nums → Outer) : Prop := ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B → ∃ (N : UConsts) (D : ℝ), Chosen N a ∧ ∀ n : ℕ, 2 ≤ n →
  (uBits N (2 * n) (N.S (2 * n)) : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧ ∀ z : ℤ,
    CellBounds (botV (ofService (curveU O N)) z) (fun _ _ => True) z B D (uBits N (2 * n) (N.S (2 * n))) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε)) ∧
    CellMemory (curveStores O N) z D (uBits N (2 * n) (N.S (2 * n))) n ((n : ℝ) ^ (1 + ε))

/-- **cor:lists for thm:main.** -/
def ListsUniform (O : Nums → Outer) : Prop := ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B → ∃ (N : UConsts) (D : ℝ), let bits := fun n => tapeBits (N.b + N.q) (2 * slotN n)
  Chosen N (lessA a ε) ∧ ∀ n : ℕ, 2 ≤ n → (bits n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧ ∀ z : ℤ,
    ListsBounds (listOf (fun _ => padU O N) n z) (listMem (fun _ => padStoresU O N) n z) z B D (bits n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε)) ∧
    ListsPrompt (listOf (fun _ => padU O N) n z) z D (bits n) n ((n : ℝ) ^ a)

/-- **cor:lists for cor:third.** -/
def ThirdListsUniform (O : Nums → Outer) : Prop := ∀ ε B : ℝ, 0 < ε → 1 ≤ B → ∃ (N : UConsts) (D : ℝ), let bits := fun n => tapeBits (N.b + N.q) (2 * slotN n)
  ∀ n : ℕ, 2 ≤ n → (bits n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧ ∀ z : ℤ,
    ListsBounds (listOf (fun _ => padU O N) n z) (listMem (fun _ => padStoresU O N) n z) z B D (bits n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ (1 / 3 : ℝ)) ((n : ℝ) ^ (1 / 3 + ε : ℝ)) ∧
    ListsPrompt (listOf (fun _ => padU O N) n z) z D (bits n) n ((n : ℝ) ^ (1 / 3 : ℝ))

/-- **cor:growth.** -/
def GrowUniform (O : Nums → Outer) : Prop := ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B → ∃ (N : UConsts) (D : ℝ), Chosen N (lessA a ε) ∧
  ∀ n : ℕ, 2 ≤ n → ∀ z : ℤ, GrowBounds (growOf (fun _ => padU O N) (N.b + N.q) n z) (growMem (fun _ => padU O N) (fun _ => padStoresU O N) (N.b + N.q) n z) z B D n (1 + ε) a (Rates.curve a + ε)

/-- **cor:lists for thm:above-third**, `S` is an input. -/
def AboveListsUniform (O : Nums → Outer) : Prop := ∀ B : ℝ, 1 ≤ B → ∃ (b κB : ℕ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 6 → ∃ (N : UConsts) (κ : ℕ) (D : ℝ), N.b = b ∧ (κ : ℝ) ≤ κB / ε ∧
  ∀ n S : ℕ, 2 ≤ n → (n : ℝ) ^ (1 / 3 + ε) ≤ S → S ≤ n → let L := Real.logb 2 n ^ κ; let bits := uBits N (2 * slotN n) (lessS S (2 * slotN n))
    (bits : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧ ∀ z : ℤ,
      ListsBounds (listOf (fun m => givenU O N (lessS S m)) n z) (listMem (fun m => givenStores O N (lessS S m)) n z) z B D bits n (n * L) (S * L) (√((n : ℝ) / S) * L) ∧
      ListsPrompt (listOf (fun m => givenU O N (lessS S m)) n z) z D bits n (S * L)

open Classical in
/-- **thm:main, written out, for one program.**  For all real numbers `0 < a ≤ 1`, `ε > 0`, `B ≥ 1` there is **one program**, with natural constants `N`, a number `R n ≤ D (log₂ n)^6` of fair bits and a constant `D`, so that for every `n ≥ 2`, every array `A[1..n]` of integers, every adversary that chooses each operation from the answers so far, and every number `t` of operations:
* if `t ≤ n^B`: for at least the part `1 - n^(-B)` of all `2^(R n)` bit strings all answers are right;
* for **every** bit string: preprocessing takes at most `D n^(1+ε)` steps, each query at most `D n^(max(1-2a, (1-a)/2) + ε)`, and the first `m` assignments together at most `D m n^a`, for every `m`. -/
def PlainUniform (O : Nums → Outer) : Prop := ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B →
    ∃ (program : Service (List Bool)) (R : ℕ → ℕ) (D : ℝ),
      (∃ N : UConsts, Chosen N a ∧ program = curveU O N ∧ ∀ n, R n = uBits N n (N.S n)) ∧
      ∀ n : ℕ, 2 ≤ n → (R n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
        ∀ (A : ℕ → ℤ) (adversary : Adversary), (∀ seen, match adversary seen with | .assign h _ => 1 ≤ h ∧ h ≤ n | .report l r => 1 ≤ l ∧ l ≤ r ∧ r ≤ n) → ∀ t : ℕ,
          let start := fun w : Fin (R n) → Bool => program.start (List.ofFn w) ((List.range n).map fun i => A (i + 1))
          let run := fun w => play program adversary t (start w).val A []
          ((t : ℝ) ≤ (n : ℝ) ^ B → (1 - (n : ℝ) ^ (-B)) * 2 ^ (R n) ≤ (Finset.univ.filter fun w => ∀ e ∈ run w, ∀ l r, e.op = .report l r → e.ans = some (lisT e.arr l r)).card) ∧
          ∀ w, ((start w).cost : ℝ) ≤ D * (n : ℝ) ^ (1 + ε) ∧
            (∀ e ∈ run w, ∀ l r, e.op = .report l r → (e.steps : ℝ) ≤ D * (n : ℝ) ^ (max (1 - 2 * a) ((1 - a) / 2) + ε)) ∧
            ∀ m : ℕ, (((((run w).filter fun e => e.op.isAssign).map fun e => e.steps).take m).sum : ℕ) ≤ (D : ℝ) * (m * (n : ℝ) ^ a)

/-! ### The proofs -/

theorem third_uniform (H : CurveUniform O) : ThirdUniform O := fun ε B hε hB => by
  have e : Rates.curve (1 / 3) = 1 / 3 := by unfold Rates.curve; norm_num
  obtain ⟨N, D, -, -, h⟩ := H (1 / 3) ε B (by norm_num) (by norm_num) hε hB
  rw [e] at h
  exact ⟨N, D, h⟩

theorem plain_uniform (H : CurveUniform O) : PlainUniform O := fun a ε B ha ha' hε hB => by
  obtain ⟨N, D, s1, s2, h⟩ := H a ε B ha ha' hε hB
  exact ⟨curveU O N, fun n => uBits N n (N.S n), D, ⟨N, ⟨s1, s2⟩, rfl, fun _ => rfl⟩, fun n hn => ⟨(h n hn).1, sharp_plain (h n hn).2⟩⟩

theorem cells_uniform (H : CurveUniform O) : CellsUniform O := fun a ε B ha ha' hε hB => by
  obtain ⟨N, D, s1, s2, h⟩ := H a ε B ha ha' hε hB
  obtain ⟨D', F⟩ := cells_from (S := fun _ => curveU O N) (St := fun _ => curveStores O N) (nb := fun n => uBits N n (N.S n)) ha ha' hε hB h
  exact ⟨N, D', ⟨s1, s2⟩, F⟩

theorem lists_uniform (H : BelowText O) : ListsUniform O := fun a ε B ha ha' hε hB => by
  obtain ⟨x1, x2, x3, -, -, -, x7, -⟩ := exps ha ha' hε
  obtain ⟨N, D, d0, root, h⟩ := pad_uniform H (lessA a ε) (halfE a ε) (B + 3) x1 x2 x3 (by linarith)
  obtain ⟨D₁, F⟩ := lists_from (S := fun _ => padU O N) (St := fun _ => padStoresU O N) (b := N.b + N.q) ha ha' hε hB d0 fun n hn => ⟨(h n hn).1, (h n hn).2.1⟩
  obtain ⟨D₂, d2, G⟩ := scale_prompt (S := fun _ => padU O N) (nb := tapeBits (N.b + N.q)) d0 x1.le (by linarith) (by have := lt_min hε ha; linarith : 0 < min ε a / 4) fun n hn => (h n hn).2.2
  rw [x7] at G
  have le : D₁ ≤ |D₁| + D₂ := by linarith [le_abs_self D₁]
  have up : ∀ {y : ℝ}, 0 ≤ y → D₁ * y ≤ (|D₁| + D₂) * y := fun hy => mul_le_mul_of_nonneg_right le hy
  refine ⟨N, |D₁| + D₂, root, fun n hn => ⟨(F n hn).1.trans (up (by positivity)), fun z => ⟨fun xs hx hv adv hadv => ?_, fun xs hx hv adv hadv w hw t m => ?_⟩⟩⟩
  · obtain ⟨b1, b2⟩ := (F n hn).2 z xs hx hv adv hadv
    refine ⟨b1, fun w hw => ⟨(b2 w hw).1.trans (up (by positivity)), fun t => ?_⟩⟩
    obtain ⟨⟨M, m1, m2⟩, q, u⟩ := (b2 w hw).2 t
    exact ⟨⟨M, m1.trans (up (by positivity)), m2⟩, fun x hx l r e => (q x hx l r e).trans (up (by positivity)), fun m => (u m).trans (up (by positivity))⟩
  · exact (G n hn z xs hx hv adv hadv w hw t m).trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg D₁]) (by positivity))

theorem third_lists_uniform (H : ListsUniform O) : ThirdListsUniform O := fun ε B hε hB => by
  have e : Rates.curve (1 / 3) = 1 / 3 := by unfold Rates.curve; norm_num
  obtain ⟨N, D, -, F⟩ := H (1 / 3) ε B (by norm_num) (by norm_num) hε hB
  rw [e] at F
  exact ⟨N, D, F⟩

theorem grow_uniform (H : BelowText O) : GrowUniform O := fun a ε B ha ha' hε hB => by
  obtain ⟨x1, x2, x3, -⟩ := exps ha ha' hε
  obtain ⟨N, D, d0, root, h⟩ := pad_uniform H (lessA a ε) (halfE a ε) (2 * B + 3) x1 x2 x3 (by linarith)
  obtain ⟨D', F⟩ := grow_from (S := fun _ => padU O N) (St := fun _ => padStoresU O N) (b := N.b + N.q) ha ha' hε hB d0 fun n hn => ⟨(h n hn).1, (h n hn).2.1⟩
  exact ⟨N, D', root, F⟩

theorem above_lists_uniform (H : AboveUniform O) : AboveListsUniform O := fun B hB => by
  obtain ⟨b, κB, hb⟩ := H (B + 3) (by linarith)
  refine ⟨b, κB + 1, fun ε hε hε' => ?_⟩
  obtain ⟨N, κ, D₀, hN, hκ, h⟩ := hb ε hε hε'
  obtain ⟨D', F⟩ := above_lists_from (P := fun _ S => givenU O N S) (Q := fun _ S => givenStores O N S) (nb := uBits N) hB hε hε' h
  refine ⟨N, κ + 2, D', hN, ?_, F⟩
  rw [le_div_iff₀ hε] at hκ ⊢
  push_cast; linarith

end RangeLIS.Short
