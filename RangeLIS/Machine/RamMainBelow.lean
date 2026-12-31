import RangeLIS.Machine.RamStatementBelow
import RangeLIS.Machine.RcFinal
import RangeLIS.Machine.BelowRoomWords

/-!
# The third theorem on the word RAM, from the conditions of the programs

`Ram.belowHalfLIS_of : SafeStmt → Ram.BelowHalfLIS`: the runs of `BelowRoom.below_words` (`BelowRoomWords.lean`), executed by the RAM program `Rc.ram` for a table of the two programs (`Rc.ram_play`, `RcMain.lean`): `of_table`. Here the table is the two trees themselves
(`of_heap`); the small table is in `RamTableBelow.lean`, and the program with a name, `Third.program`, in `RamProgBelow.lean`.

The word size. The RAM has the words of the heap machine, `W · bits` bits, and the addresses must be words too. `Third.explicit`: the program and `k` depend on `a`, `c` only; every `W` from some number on is good; and
`C` is a constant times `W`. So `C` grows only like `W`, and the `n · C · bits ^ k` cells are fewer than `2 ^ (W · bits)` as soon as `W` is large (`cells_fit`).

Any number of operations: `Rc.ram_play` gives the program and its constant first, then the number `s` of operations. Its condition for the memory does not contain `s`. The random bits are in the cells, also after
preprocessing.

**`SafeStmt` is a hypothesis here**; without it: `RamBelowJoin.lean`. What it does NOT say: how large `W`, `C` and `k` are; that is in `RamBelowNumbers.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Third

open RangeLIS.Final (Tree Op Event Correct Amortised bits)
open RangeLIS.Machine.BelowRoom (SafeStmt HeapClaim below_words bits_pos lt_bits)

variable {D : ℕ} {es : List Event}

/-! ### Events (the first two as in `RamMain.lean`) -/

/-- The same events, with the times of the RAM. -/
def slow (D : ℕ) (e : Event) : Event := { e with time := D * (e.time + 1) }

theorem correct {ans : List (Option ℤ) → Op → ℕ} : ∀ {es : List Event} {A : List (Option ℤ)}, Correct ans A es → Correct ans A (es.map (slow D))
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨h.1, correct h.2⟩

theorem amortised {t t' : ℕ} (h : Amortised t es) (ht : D * (t + 1) ≤ t') : Amortised t' (es.map (slow D)) := by
  refine ⟨fun e he ha => ?_, fun k => ?_⟩
  · obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
    exact (Nat.mul_le_mul_left _ (Nat.succ_le_succ (h.1 e he' ha))).trans ht
  · have hk := h.2 k
    dsimp only at hk ⊢
    rw [← List.map_take, List.filter_map]
    have e : (es.take k).filter ((fun e : Event => e.op.isAssign) ∘ slow D) = (es.take k).filter (fun e => e.op.isAssign) := rfl
    rw [e]
    generalize (es.take k).filter (fun e => e.op.isAssign) = us at hk
    have sum : ∀ us : List Event, ((us.map (slow D)).map Event.time).sum = D * ((us.map Event.time).sum + us.length) := fun us => by
      induction us with
      | nil => simp
      | cons u us ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, slow]; ring
    rw [sum, List.length_map]
    calc D * ((us.map Event.time).sum + us.length) ≤ D * (us.length * t + us.length) := Nat.mul_le_mul_left _ (by omega)
      _ = us.length * (D * (t + 1)) := by ring
      _ ≤ us.length * t' := Nat.mul_le_mul_left _ ht

/-- An operation has numbers of at most `L` bits. -/
theorem op_fits {n B L : ℕ} (h : n + B + 1 < 2 ^ L) {q : Op} (ok : q.Ok n B) : q.tree.Fits L := by
  cases q with
  | query l r =>
    obtain ⟨h2, h3⟩ : l ≤ n ∧ r < n := ok
    exact ⟨by simp only [Tree.Fits, Int.natAbs_one]; omega, by simp only [Tree.Fits, Int.natAbs_natCast]; omega, by simp only [Tree.Fits, Int.natAbs_natCast]; omega⟩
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

/-- **All addresses are words**, if `W` is large: twice the logarithm of `K` is enough. -/
theorem cells_fit {n B K k W : ℕ} (hW : 2 * (Nat.log 2 K + k + 2) + 8 ≤ W) : n * (K * W * bits n B ^ k) < 2 ^ (W * bits n B) := by
  have h1 := lt_bits n B
  have h2 := bits_pos n B
  generalize bits n B = β at *
  obtain ⟨m, hm⟩ : ∃ m, m = W / 2 := ⟨_, rfl⟩
  have h3 : n < 2 ^ β := by omega
  have h4 : β ^ k ≤ 2 ^ (β * k) := by rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have h5 : K ≤ 2 ^ (β * (Nat.log 2 K + 1)) := (Nat.lt_pow_succ_log_self (by norm_num) K).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ h2))
  have h6 : W ≤ 2 ^ (β * m) := by
    have g : ∀ i, 2 * (i + 3) + 1 ≤ 2 ^ (i + 3) := fun i => by
      induction i with
      | zero => norm_num
      | succ i ih => rw [show i + 1 + 3 = (i + 3) + 1 by ring, pow_succ]; omega
    have := g (m - 3)
    rw [Nat.sub_add_cancel (by omega)] at this
    exact (by omega : W ≤ 2 ^ m).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ h2))
  have h7 : 1 + (Nat.log 2 K + 1 + m + k) ≤ W := by omega
  calc n * (K * W * β ^ k) ≤ n * (2 ^ (β * (Nat.log 2 K + 1)) * 2 ^ (β * m) * 2 ^ (β * k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h5 h6) h4)
    _ < 2 ^ β * (2 ^ (β * (Nat.log 2 K + 1)) * 2 ^ (β * m) * 2 ^ (β * k)) := Nat.mul_lt_mul_of_pos_right h3 (by positivity)
    _ = 2 ^ ((1 + (Nat.log 2 K + 1 + m + k)) * β) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ h7)

/-- The constant of the simulation goes into the factor `b`: the times. -/
theorem time_grow {b₀ b : ℕ} {X : ℝ} (hX : 1 ≤ X) (h1 : 1 ≤ b₀) (h : D * (2 * b₀) ≤ b) : D * (⌊X * (b₀ : ℕ)⌋₊ + 1) ≤ ⌊X * (b : ℕ)⌋₊ := by
  have h2 := Nat.floor_le (show 0 ≤ X * (b₀ : ℕ) by positivity)
  have h3 : (1 : ℝ) ≤ (b₀ : ℕ) := by exact_mod_cast h1
  have h4 : 1 ≤ X * (b₀ : ℕ) := one_le_mul_of_one_le_of_one_le hX h3
  have h5 : ((D * (2 * b₀) : ℕ) : ℝ) ≤ (b : ℕ) := Nat.cast_le.2 h
  refine Nat.le_floor ?_
  calc ((D * (⌊X * (b₀ : ℕ)⌋₊ + 1) : ℕ) : ℝ) = D * (⌊X * (b₀ : ℕ)⌋₊ + 1) := by push_cast; ring
    _ ≤ D * (2 * (X * (b₀ : ℕ))) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ = X * (D * (2 * b₀) : ℕ) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by linarith)

/-! ### The theorem -/

/-- The body of `Ram.BelowHalfLIS`, word for word. -/
def Claim (a c : ℕ) (P : Program) (W C k : ℕ) : Prop := ∀ (n B : ℕ) (A : List ℤ) (policy : List ℤ → Op), A.length = n → 1 ≤ n → (∀ y ∈ A, |y| ≤ B) →
    (∀ seen, (policy seen).Ok n B ∧ ∀ x, policy seen ≠ .assign x none) →
    let w := W * bits n B
    let b := C * bits n B ^ k
    let r := 512 * (2 * a + c + 12) * bits n B ^ 2
    let play := fun (ω : Fin r → Bool) => Play ⟨w, n * b⟩ P w ((List.ofFn ω).map Bool.toNat) (A.map some) B 0 policy (n * b)
    (∀ ω s, ∃ es, play ω s es ∧ Amortised ⌊(n : ℝ) ^ (4 / 9 : ℝ) * b⌋₊ es) ∧
    (1 - 1 / (64 * ((n : ℝ) + 2)) ^ (c + 1)) * 2 ^ r ≤ Nat.card {ω : Fin r → Bool // ∀ s ≤ n ^ a, ∃ es, play ω s es ∧ Amortised ⌊(n : ℝ) ^ (4 / 9 : ℝ) * b⌋₊ es ∧ Correct Final.answer (A.map some) es}

theorem claim_iff : BelowHalfLIS ↔ ∀ a c : ℕ, ∃ (P : Program) (W C k : ℕ), Claim a c P W C k := Iff.rfl

/-- **From the heap machine to the RAM**, for any two programs `init`, `prog`, any table of them, and one word size. `D` is the constant of the simulation; it does not depend on `W`. -/
theorem of_table {T : Final.Heap} {x y : Final.Word} {init prog : Tree} (tb : Rc.Table T x y init prog) : ∃ D ≤ 113 * T.size + 13000, ∀ {a c W C₀ k K : ℕ}, HeapClaim a c init prog W C₀ k → 1 ≤ k → 1 ≤ C₀ →
    D * (512 * (2 * a + c + 12) + 2 * C₀ + 2) ≤ K * W → 2 * (Nat.log 2 K + max k 2 + 2) + 8 ≤ W → Claim a c (Rc.ram T x y false) W (K * W) (max k 2) := by
  obtain ⟨D, bD, ram⟩ := Rc.ram_play tb false
  refine ⟨D, bD, ?_⟩
  intro a c W C₀ k K h k1 C1 big large n B A policy hA hn hB ok w b r play
  obtain ⟨h1, h2⟩ := h n B A policy hA hn hB ok
  have β1 := bits_pos n B
  have nb := lt_bits n B
  have fit := cells_fit (n := n) (B := B) large
  have w1 : bits n B ≤ w := Nat.le_mul_of_pos_left _ (by omega)
  have w4 : 4 ≤ w := (by omega : 4 ≤ W).trans (Nat.le_mul_of_pos_right _ β1)
  have low : n + B + 1 < 2 ^ w := nb.trans_le (Nat.pow_le_pow_right (by norm_num) w1)
  -- everything against `f = bits ^ max k 2`
  obtain ⟨f, hf⟩ : ∃ f, f = bits n B ^ max k 2 := ⟨_, rfl⟩
  have f1 : 1 ≤ f := hf ▸ Nat.one_le_pow _ _ β1
  have fk : bits n B ^ k ≤ f := hf ▸ Nat.pow_le_pow_right β1 (le_max_left _ _)
  have f2 : bits n B ^ 2 ≤ f := hf ▸ Nat.pow_le_pow_right β1 (le_max_right _ _)
  have hb : b = K * W * f := by rw [hf]
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, b₀ = C₀ * bits n B ^ k := ⟨_, rfl⟩
  have b1 : 1 ≤ b₀ := hb₀ ▸ Nat.mul_pos C1 (Nat.one_le_pow _ _ β1)
  have b2 : b₀ ≤ C₀ * f := hb₀ ▸ Nat.mul_le_mul_left _ fk
  have b3 : r ≤ 512 * (2 * a + c + 12) * f := Nat.mul_le_mul_left _ f2
  have grow : ∀ x, x ≤ (512 * (2 * a + c + 12) + 2 * C₀ + 2) * f → D * x ≤ b := fun x hx => by
    rw [hb]
    calc D * x ≤ D * ((512 * (2 * a + c + 12) + 2 * C₀ + 2) * f) := Nat.mul_le_mul_left _ hx
      _ = D * (512 * (2 * a + c + 12) + 2 * C₀ + 2) * f := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ big
  have room : ∀ x, x ≤ n * ((512 * (2 * a + c + 12) + 2 * C₀ + 2) * f) → D * x ≤ n * b := fun x hx => by
    calc D * x ≤ D * (n * ((512 * (2 * a + c + 12) + 2 * C₀ + 2) * f)) := Nat.mul_le_mul_left _ hx
      _ = n * (D * ((512 * (2 * a + c + 12) + 2 * C₀ + 2) * f)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (grow _ le_rfl)
  have split : (512 * (2 * a + c + 12) + 2 * C₀ + 2) * f = 512 * (2 * a + c + 12) * f + 2 * (C₀ * f) + 2 * f := by ring
  have all : r + n + n * b₀ + 1 ≤ n * ((512 * (2 * a + c + 12) + 2 * C₀ + 2) * f) := by
    have g1 : r ≤ n * (512 * (2 * a + c + 12) * f) := b3.trans (Nat.le_mul_of_pos_left _ hn)
    have g2 : n ≤ n * f := Nat.le_mul_of_pos_right _ f1
    have g3 : n * b₀ ≤ n * (C₀ * f) := Nat.mul_le_mul_left _ b2
    rw [split, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm n 2, Nat.mul_left_comm n 2]
    generalize n * (512 * (2 * a + c + 12) * f) = x1 at *
    generalize n * (C₀ * f) = x2 at *
    generalize n * f = x3 at *
    generalize n * b₀ = x4 at *
    clear fit low nb
    omega
  have time : D * (⌊(n : ℝ) ^ (4 / 9 : ℝ) * (b₀ : ℕ)⌋₊ + 1) ≤ ⌊(n : ℝ) ^ (4 / 9 : ℝ) * (b : ℕ)⌋₊ :=
    time_grow (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)) b1 (grow _ (by rw [split]; clear fit low nb; omega))
  rw [← hb₀] at h1 h2
  -- one run
  have one : ∀ (ω : Fin r → Bool) (s : ℕ) (es : List Event), Final.Play w ((List.ofFn ω).map Bool.toNat) [] init prog (.num B) (A.map some) policy (n * b₀) (n * b₀) s es → play ω s (es.map (slow D)) := by
    intro ω s es run
    have len : ((List.ofFn ω).map Bool.toNat).length = r := by rw [List.length_map, List.length_ofFn]
    have len' : (A.map some).length = n := by rw [List.length_map, hA]
    obtain ⟨c, r1, ⟨k, r2, r3⟩, r4⟩ := ram ⟨w, n * b⟩ w (n * b₀) (n * b₀) s B 0 _ [] (A.map some) policy es run List.nil_prefix w4 le_rfl fit (room _ (by rw [len, len']; exact all))
      (fun z hz => by obtain ⟨v, -, rfl⟩ := List.mem_map.1 hz; exact (Bool.toNat_le v).trans_lt (Nat.one_lt_two_pow (lt_of_lt_of_le (by norm_num) w4).ne'))
      (fun v hv => by
        obtain ⟨y, hy, e⟩ := List.mem_map.1 hv
        cases e
        have := hB _ hy
        have := Int.abs_eq_natAbs v
        exact lt_of_le_of_lt (by omega : v.natAbs ≤ n + B + 1) low)
      (lt_of_le_of_lt (by omega : B ≤ n + B + 1) low) (Nat.two_pow_pos _) fun seen => op_fits low (ok seen).1
    exact ⟨c, r1, ⟨k, r2.trans (room _ (by rw [len']; exact le_trans (by omega) all)), r3⟩, r4⟩
  refine ⟨fun ω s => ?_, h2.trans (Nat.cast_le.2 (Nat.card_le_card_of_injective (Subtype.map id ?_) (Subtype.map_injective _ Function.injective_id)))⟩
  · obtain ⟨es, run, am⟩ := h1 ω s
    exact ⟨_, one ω s es run, amortised am time⟩
  · intro ω hω s hs
    obtain ⟨es, run, am, co⟩ := hω s hs
    exact ⟨_, one ω s es run, amortised am time, correct co⟩

/-- The same with the two trees themselves as the table. -/
theorem of_heap (init prog : Tree) : ∃ (P : Program) (D : ℕ), D ≤ 400 * (init.pairs + prog.pairs) + 13000 ∧ ∀ {a c W C₀ k K : ℕ}, HeapClaim a c init prog W C₀ k → 1 ≤ k → 1 ≤ C₀ → D * (512 * (2 * a + c + 12) + 2 * C₀ + 2) ≤ K * W →
    2 * (Nat.log 2 K + max k 2 + 2) + 8 ≤ W → Claim a c P W (K * W) (max k 2) := by
  obtain ⟨D, bD, h⟩ := of_table (Rc.load_table init prog)
  rw [(Machine.Sim.load_spec prog _).2.2, (Machine.Sim.load_spec init _).2.2] at bD
  have bD : D ≤ 113 * (init.pairs + prog.pairs) + 13000 := by simpa using bD
  exact ⟨_, D, by omega, h⟩

/-- **The third theorem on the RAM, and what depends on what**: the program, `k`, `W₁` and `K` depend on `a`, `c` only; then every `W ≥ W₁` is good, with `C = K · W`. -/
theorem explicit (safe : SafeStmt) (a c : ℕ) : ∃ (P : Program) (k W₁ K : ℕ), ∀ W ≥ W₁, Claim a c P W (K * W) k := by
  obtain ⟨init, prog, k, W₀, K₀, k1, K1, h⟩ := below_words safe a c
  obtain ⟨P, D, -, ram⟩ := of_heap init prog
  obtain ⟨q, hq⟩ : ∃ q, q = 512 * (2 * a + c + 12) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = D * (q + 2 * K₀ + 2) := ⟨_, rfl⟩
  refine ⟨P, max k 2, W₀ + (2 * (Nat.log 2 K + max k 2 + 2) + 8), K, fun W hW => ?_⟩
  have W1 : 1 ≤ W := by omega
  refine ram (h W (by omega)) k1 (Nat.mul_pos K1 W1) ?_ (by omega)
  rw [← hq, hK, Nat.mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  calc q + 2 * (K₀ * W) + 2 ≤ q * W + 2 * (K₀ * W) + 2 * W := by have := Nat.le_mul_of_pos_right q W1; omega
    _ = _ := by ring

/-- **The third theorem on the word RAM**, from the conditions of the three programs of the heap machine. -/
theorem _root_.RangeLIS.Ram.belowHalfLIS_of (safe : SafeStmt) : BelowHalfLIS := fun a c =>
  let ⟨P, k, W₁, K, h⟩ := explicit safe a c
  ⟨P, W₁, K * W₁, k, h W₁ le_rfl⟩

end RangeLIS.Ram.Third
