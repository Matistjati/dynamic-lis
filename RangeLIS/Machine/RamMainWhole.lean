import RangeLIS.Machine.RamStatementWhole
import RangeLIS.Machine.RcMain
import RangeLIS.Machine.RamTableWhole
import RangeLIS.Machine.CubeFinalNumbers
import RangeLIS.Machine.CubeFinalJoin

/-!
# The second theorem on the word RAM

`Ram.wholeLIS : Ram.WholeLIS`, without hypotheses: the run of `CubeFinal.claim` (`CubeFinalNumbers.lean`), executed by the RAM program `Second.program` (`Rc.ram_play`, `RcMain.lean`), which
writes the table `Second.tab` of the two programs into its memory (`RamTableWhole.lean`). The conditions `StartOk` and `StepOk` of the two programs of the heap machine are proved in `CubeFinalJoin.lean`.

The word size. The RAM has the words of the heap machine, `(1000 + d) · bits` bits, and the addresses must be words too. The constant `C` of the RAM can be `2 ^ 1000` (`Second.explicit`), and then the
`n · C · d ^ 3 · bits ^ 47` cells of the theorem are fewer than `2 ^ w` (`cells_fit`). The random words are in these cells: they are at most as many as the pairs (`CubeFinal.tape_small`).

`Second.explicit` has the name of the program, and also allows longer words of the RAM. `Second.of_claim`: the same for any two programs of the heap machine for which `CubeFinal.Claim` holds, and any table of
them, if the constant is not too large.

What the theorem does NOT say: that so large a `C` is needed; anything about more than `n ^ a` assignments at one word size.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Second

open RangeLIS.Final (Tree Op Event Correct Each bits)
open RangeLIS.Machine.CubeFinal (start_ok step_ok factor_pos tape_small heapC)

variable {D : ℕ} {es : List Event}

/-! ### Events (as in `RamMain.lean`) -/

/-- The same events, with the times of the RAM. -/
def slow (D : ℕ) (e : Event) : Event := { e with time := D * (e.time + 1) }

theorem correct {ans : List (Option ℤ) → Op → ℕ} : ∀ {es : List Event} {A : List (Option ℤ)}, Correct ans A es → Correct ans A (es.map (slow D))
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨h.1, correct h.2⟩

theorem each {t t' : ℕ} (h : Each t t es) (ht : D * (t + 1) ≤ t') : Each t' t' (es.map (slow D)) := by
  intro e he
  obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
  have h1 : e.time ≤ t := (h e he').trans_eq (ite_self _)
  exact ((Nat.mul_le_mul_left D (Nat.succ_le_succ h1)).trans ht).trans_eq (ite_self _).symm

/-- An assignment has numbers of at most `L` bits. -/
theorem op_fits {n B L : ℕ} (h : n + B < 2 ^ L) {q : Op} (ok : q.Ok n B) (ha : q.isAssign) : q.tree.Fits L := by
  cases q with
  | query l r => cases ha
  | assign x v =>
    cases v with
    | none =>
      have h2 : x < n := ok
      exact ⟨by simp [Tree.Fits], by simp only [Tree.Fits, Int.natAbs_natCast]; omega, by simp [Tree.Fits, Final.cell]⟩
    | some v =>
      obtain ⟨h2, h3⟩ : x < n ∧ |v| ≤ B := ok
      have h4 := Int.abs_eq_natAbs v
      exact ⟨by simp [Tree.Fits], by simp only [Tree.Fits, Int.natAbs_natCast]; omega, by simp only [Tree.Fits]; omega, by simp [Tree.Fits]⟩

/-! ### Numbers -/

theorem abs_small (n : ℕ) {B : ℕ} {y : ℤ} (h : |y| ≤ B) : y.natAbs ≤ n + B := by
  have := Int.abs_eq_natAbs y
  omega

theorem cube_le : ∀ d : ℕ, d ^ 3 ≤ 2 ^ (2 * d)
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | d + 3 => by
    have := cube_le (d + 2)
    rw [show 2 * (d + 3) = 2 * (d + 2) + 2 by ring, pow_add]
    nlinarith [Nat.zero_le (d ^ 3), Nat.zero_le (d ^ 2)]

/-- The constant of the theorem on the RAM. -/
def ramC : ℕ := 2 ^ 1000

/-- **All addresses are words**, of the same size as the numbers of the program. -/
theorem cells_fit {n B d C : ℕ} (hn : 2 ≤ n) (hC : C ≤ ramC) : n * (C * d ^ 3 * bits n B ^ 47) < 2 ^ ((1000 + d) * bits n B) := by
  have h1 := Machine.CubeFinal.lt_pow_bits n B
  have h2 := Machine.CubeFinal.two_le_bits (B := B) hn
  generalize bits n B = β at *
  have h3 : n < 2 ^ β := by omega
  have h4 : β ^ 47 ≤ 2 ^ (β * 47) := by rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have h5 : d * 2 ≤ d * β := Nat.mul_le_mul_left _ h2
  calc n * (C * d ^ 3 * β ^ 47) ≤ n * (ramC * 2 ^ (2 * d) * 2 ^ (β * 47)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hC (cube_le d)) h4)
    _ < 2 ^ β * (ramC * 2 ^ (2 * d) * 2 ^ (β * 47)) := Nat.mul_lt_mul_of_pos_right h3 (by unfold ramC; positivity)
    _ = 2 ^ (β + (1000 + 2 * d + β * 47)) := by unfold ramC; rw [← pow_add, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by rw [Nat.add_mul]; omega)

/-- The constant of the simulation goes into `C`: the times. -/
theorem time_grow {C₀ C f : ℕ} {X : ℝ} (hX : 1 ≤ X) (h1 : 1 ≤ C₀ * f) (h : 4 * D * C₀ ≤ C) : D * (⌊X * (C₀ * f : ℕ)⌋₊ + 1) ≤ ⌊X * (C * f : ℕ)⌋₊ := by
  have h2 := Nat.floor_le (show 0 ≤ X * (C₀ * f : ℕ) by positivity)
  have h3 : (1 : ℝ) ≤ (C₀ * f : ℕ) := by exact_mod_cast h1
  have h4 : 1 ≤ X * (C₀ * f : ℕ) := one_le_mul_of_one_le_of_one_le hX h3
  have h5 : ((D * 2 * (C₀ * f) : ℕ) : ℝ) ≤ (C * f : ℕ) := by
    refine Nat.cast_le.2 (le_trans ?_ (Nat.mul_le_mul_right f h))
    rw [show 4 * D * C₀ * f = D * 4 * (C₀ * f) by ring]
    gcongr; norm_num
  refine Nat.le_floor ?_
  calc ((D * (⌊X * (C₀ * f : ℕ)⌋₊ + 1) : ℕ) : ℝ) = D * (⌊X * (C₀ * f : ℕ)⌋₊ + 1) := by push_cast; ring
    _ ≤ D * (2 * (X * (C₀ * f : ℕ))) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ = X * (D * 2 * (C₀ * f) : ℕ) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by linarith)

/-- The space and preprocessing: four things of at most `n C₀ f`. -/
theorem room_grow {C₀ C f n x : ℕ} (hx : x ≤ 4 * (n * (C₀ * f))) (h : 4 * D * C₀ ≤ C) : D * x ≤ n * (C * f) := by
  calc D * x ≤ D * (4 * (n * (C₀ * f))) := Nat.mul_le_mul_left _ hx
    _ = n * (4 * D * C₀ * f) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)

/-! ### The theorem -/

/-- The body of `Ram.WholeLIS`, word for word but for the word size of the RAM: `v` bits. In `Ram.WholeLIS` it is `w`. The random words and the numbers of the program have `w` bits in any case. -/
def Claim (P : Program) (C : ℕ) : Prop := ∀ (a e n B : ℕ) (A : List (Option ℤ)) (policy : List ℤ → Op) (s : ℕ),
    A.length = n → 2 ≤ n → (∀ y, some y ∈ A → |y| ≤ B) →
    (∀ seen, (policy seen).Ok n B ∧ (policy seen).isAssign ∧ ∀ x, policy seen ≠ .assign x none) → s ≤ n ^ a →
    let d := 2 * a + e + 8
    let w := (1000 + d) * bits n B
    let r := 64 * d * bits n B
    let b := C * d ^ 3 * bits n B ^ 47
    let t := ⌊(n : ℝ) ^ (1 / 3 : ℝ) * b⌋₊
    ∀ v ≥ w, (1 - 1 / (n : ℝ) ^ e) * (2 ^ w) ^ r ≤ Nat.card {ω : Fin r → Fin (2 ^ w) //
      let tape := (List.ofFn ω).map (·.val)
      ∃ es, Play ⟨v, n * b⟩ P w tape A B d policy (n * b) s es ∧ Each t t es ∧ Correct (fun A _ => Final.lis A) A es}

theorem Claim.whole {P : Program} {C : ℕ} (h : Claim P C) : WholeLIS :=
  ⟨P, C, fun a e n B A policy s hN hn hA hp hs => h a e n B A policy s hN hn hA hp hs _ le_rfl⟩

/-- **From the heap machine to the RAM**, for every pair of programs of the heap machine and every table of them. -/
theorem of_claim {T : Final.Heap} {c p : Final.Word} {init prog : Tree} {C₀ : ℕ} (tb : Rc.Table T c p init prog) (h : Machine.CubeFinal.Claim init prog C₀) :
    ∃ D ≤ 113 * T.size + 13000, ∀ C, 4 * D * C₀ ≤ C → C ≤ ramC → Claim (Rc.ram T c p true) C := by
  obtain ⟨D, bD, ram⟩ := Rc.ram_play tb true
  refine ⟨D, bD, ?_⟩
  intro C big le a e n B A policy s hN hn hA hpol hs d w r b t v hv
  have C1 := factor_pos h
  refine (h a e n B A policy s hN hn hA hpol hs).trans (Nat.cast_le.2 (Nat.card_le_card_of_injective (Subtype.map id ?_) (Subtype.map_injective _ Function.injective_id)))
  rintro ω ⟨es, play, ea, co⟩
  -- the numbers
  have nb := Machine.CubeFinal.lt_pow_bits n B
  have b2 := Machine.CubeFinal.two_le_bits (B := B) hn
  have d8 : 8 ≤ d := Nat.le_add_left _ _
  have w1 : bits n B ≤ w := Nat.le_mul_of_pos_left _ (by omega)
  have w2 : d < 2 ^ w := (Nat.lt_two_pow_self (n := d)).trans_le (Nat.pow_le_pow_right (by norm_num) (le_trans (by omega) (Nat.le_mul_of_pos_right (1000 + d) (by omega : 0 < bits n B))))
  have w3 : 2 ^ bits n B ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) w1
  have w4 : 2 ^ w ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) hv
  have w5 : 4 ≤ w := le_trans (by omega : 4 ≤ (1000 + d) * 1) (Nat.mul_le_mul_left _ (by omega))
  have low : n + B < 2 ^ w := (by omega : n + B < 2 ^ bits n B).trans_le w3
  have tape := tape_small C1 (by omega : 1 ≤ n) a e B
  have fit := cells_fit (B := B) (d := d) hn le
  have f1 : 1 ≤ d ^ 3 * bits n B ^ 47 := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have e₀ : ∀ C, C * d ^ 3 * bits n B ^ 47 = C * (d ^ 3 * bits n B ^ 47) := fun C => Nat.mul_assoc _ _ _
  have c1 : 1 ≤ C₀ * (d ^ 3 * bits n B ^ 47) := Nat.mul_pos C1 f1
  have c2 : n ≤ n * (C₀ * (d ^ 3 * bits n B ^ 47)) := Nat.le_mul_of_pos_right _ c1
  have ρ : 1 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have time : D * (⌊(n : ℝ) ^ (1 / 3 : ℝ) * (C₀ * d ^ 3 * bits n B ^ 47 : ℕ)⌋₊ + 1) ≤ t := by
    change _ ≤ ⌊_ * ((C * d ^ 3 * bits n B ^ 47 : ℕ) : ℝ)⌋₊
    rw [e₀, e₀]; exact time_grow ρ c1 big
  have room : ∀ x, x ≤ 4 * (n * (C₀ * (d ^ 3 * bits n B ^ 47))) → D * x ≤ n * b := fun x hx => by
    change _ ≤ n * (C * d ^ 3 * bits n B ^ 47)
    rw [e₀]; exact room_grow hx big
  have len : ((List.ofFn ω).map (·.val)).length = 64 * d * bits n B := by rw [List.length_map, List.length_ofFn]
  change 64 * d * bits n B ≤ _ at tape
  rw [e₀] at tape
  have all : 64 * d * bits n B + n + n * (C₀ * (d ^ 3 * bits n B ^ 47)) + 1 ≤ 4 * (n * (C₀ * (d ^ 3 * bits n B ^ 47))) := by clear le fit low; omega
  have prep : n + n * (C₀ * (d ^ 3 * bits n B ^ 47)) + 1 ≤ 4 * (n * (C₀ * (d ^ 3 * bits n B ^ 47))) := by clear le fit low; omega
  -- the run
  have run := ram ⟨v, n * b⟩ w _ _ s B d _ _ A policy es play List.prefix_rfl (w5.trans hv) hv (fit.trans_le w4) (room _ (by rw [len, hN, e₀]; exact all))
    (fun z hz => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hz; exact x.isLt.trans_le w4) (fun y hy => (abs_small n (hA y hy)).trans_lt low)
    (((Nat.le_add_left B n).trans_lt low).trans_le w4) (w2.trans_le w4) fun seen => op_fits low (hpol seen).1 (hpol seen).2.1
  obtain ⟨c, r1, ⟨k, r2, r3⟩, r4⟩ := run
  exact ⟨_, ⟨c, r1, ⟨k, r2.trans (room _ (by rw [hN, e₀]; exact prep)), r3⟩, r4⟩, each ea time, correct co⟩

/-- **The program**: a constant list of instructions. -/
noncomputable def program : Program := Rc.ram tab.heap (.ptr initAt) (.ptr progAt) true

attribute [local irreducible] Machine.CubeFinal.init Machine.CubeFinal.prog tab in
/-- **The second theorem on the RAM with its program and its constant**, `C = 2 ^ 1000`; also for longer words of the RAM. -/
theorem explicit : Claim program ramC := by
  obtain ⟨D, bD, h⟩ := of_claim table (Machine.CubeFinal.claim start_ok step_ok)
  refine h ramC ?_ le_rfl
  have b1 := tab_size
  have b3 : 4 * D ≤ 2 ^ 49 := by
    clear h
    generalize tab.heap.size = x at *
    omega
  have e : ramC = 2 ^ 49 * heapC := by unfold ramC heapC; rw [← pow_add]
  rw [e]
  exact Nat.mul_le_mul_right _ b3

/-- **The second theorem on the word RAM**, without hypotheses. -/
theorem _root_.RangeLIS.Ram.wholeLIS : WholeLIS := explicit.whole

end RangeLIS.Ram.Second
