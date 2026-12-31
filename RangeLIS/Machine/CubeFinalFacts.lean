import RangeLIS.Machine.CubeFinalStmt

/-!
# Facts about the statement `WholeLIS`, for every program

`Claim init prog C`: the part of `WholeLIS` after the quantifiers for the programs and the constant (`whole_iff`: by definition). `factor_pos`: the constant is not `0`. `tape_small`: the tape has at most `n b` words, so
a machine that keeps the tape in its memory needs at most twice the space.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeFinal

open Final (Tree Op Play Each Correct bits)

/-- The body of `WholeLIS`, word for word. -/
def Claim (init prog : Tree) (C : ℕ) : Prop := ∀ (a e n B : ℕ) (A : List (Option ℤ)) (policy : List ℤ → Op) (s : ℕ),
    A.length = n → 2 ≤ n → (∀ y, some y ∈ A → |y| ≤ B) →
    (∀ seen, (policy seen).Ok n B ∧ (policy seen).isAssign ∧ ∀ x, policy seen ≠ .assign x none) → s ≤ n ^ a →
    let d := 2 * a + e + 8
    let w := (1000 + d) * bits n B
    let r := 64 * d * bits n B
    let b := C * d ^ 3 * bits n B ^ 47
    let t := ⌊(n : ℝ) ^ (1 / 3 : ℝ) * b⌋₊
    (1 - 1 / (n : ℝ) ^ e) * (2 ^ w) ^ r ≤ Nat.card {ω : Fin r → Fin (2 ^ w) //
      let tape := (List.ofFn ω).map (·.val)
      ∃ es, Play w tape tape init prog (.pair (.num B) (.num d)) A policy (n * b) (n * b) s es ∧ Each t t es ∧ Correct (fun A _ => Final.lis A) A es}

theorem whole_iff : WholeLIS ↔ ∃ (init prog : Tree) (C : ℕ), Claim init prog C := Iff.rfl

/-- No program returns after `0` steps. -/
theorem no_time {init prog i : Tree} {A : List (Option ℤ)} {policy : List ℤ → Op} {w r S s : ℕ} {x : ℝ} {good : List Final.Event → Prop} (hx : 0 < x)
    (h : x * (2 ^ w) ^ r ≤ Nat.card {ω : Fin r → Fin (2 ^ w) // ∃ es, Play w ((List.ofFn ω).map (·.val)) ((List.ofFn ω).map (·.val)) init prog i A policy 0 S s es ∧ good es}) : False := by
  have pos := (mul_pos hx (by positivity)).trans_le h
  obtain ⟨⟨ω, es, ⟨-, -, -, h', d, ⟨⟨c, z, e⟩, -⟩, -⟩, -⟩⟩ := (Nat.card_pos_iff.1 (Nat.cast_pos.1 pos)).1
  cases e

/-- **The constant is positive.** -/
theorem factor_pos {init prog : Tree} {C : ℕ} (h : Claim init prog C) : 1 ≤ C := by
  by_contra no
  obtain rfl : C = 0 := by omega
  obtain ⟨n, hn⟩ : ∃ n, n = 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 0 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = 1 := ⟨_, rfl⟩
  have h := h a e n 0 (List.replicate n none) (fun _ => .assign 0 (some 0)) 0 (List.length_replicate ..) hn.ge (fun y hy => by simp [List.mem_replicate] at hy)
    (fun _ => ⟨⟨by omega, by simp⟩, rfl, fun x e => by cases e⟩) (Nat.zero_le _)
  have half : (0 : ℝ) < 1 - 1 / (n : ℝ) ^ e := by rw [hn, he]; norm_num
  have zero : ∀ x y z : ℕ, n * (0 * x * y) = 0 := fun x y _ => by rw [Nat.zero_mul, Nat.zero_mul, Nat.mul_zero]
  simp only [zero _ _ 0] at h
  exact no_time half h

/-- **The tape is not longer than the space.** -/
theorem tape_small {C n : ℕ} (hC : 1 ≤ C) (hn : 1 ≤ n) (a e B : ℕ) :
    let d := 2 * a + e + 8
    64 * d * bits n B ≤ n * (C * d ^ 3 * bits n B ^ 47) := by
  intro d
  have hd : 8 ≤ d := Nat.le_add_left _ _
  have β1 : 1 ≤ bits n B := CubeRoom.one_le_bits n B
  generalize bits n B = β at *
  calc 64 * d * β = 8 ^ 2 * d * β ^ 1 := by ring
    _ ≤ d ^ 2 * d * β ^ 47 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd 2)) (Nat.pow_le_pow_right β1 (by norm_num))
    _ = 1 * (1 * d ^ 3 * β ^ 47) := by ring
    _ ≤ _ := by gcongr

end RangeLIS.Machine.CubeFinal
