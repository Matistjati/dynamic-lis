import RangeLIS.Machine.RamBelowNumbers
import RangeLIS.Machine.RamTableBelow

/-!
# The third theorem on the word RAM, with its program

`Third.program a c`: the RAM program of the third theorem as a definite list of instructions, for all `a`, `c`. It writes the table `tab` of `RamTableBelow.lean` into the memory. The table is one constant for all `a`, `c`; only
four numbers are filled in: `limK a c` (`BelowConst.lean`), `211`, `a` and `c` (`program_eq`).

`program_numbers`: the bounds of `Third.numbers` for exactly this list. `Third.numbers`, which only says that a program exists, follows from it (the example at the end).

What it does NOT say: that the constants are needed; that the numbers `limK a c` are small (they have at most `816 + 4 (a + c)` bits).
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Third

open RangeLIS.Machine.BelowConst (limK)
open RangeLIS.Machine.BelowRoom (initV progV tree_of)

/-- The program with any four numbers. -/
noncomputable def programOf (K e a c : ℕ) : Program := Rc.ram (tab.fill (Rc.mark K e a c)).heap (.ptr initAt) (.ptr progAt) false

/-- **The program of the third theorem.** -/
noncomputable def program (a c : ℕ) : Program := programOf (limK a c) 211 a c

theorem program_eq (a c : ℕ) : program a c = Rc.ram (tab.fill (Rc.mark (limK a c) 211 a c)).heap (.ptr initAt) (.ptr progAt) false := rfl

theorem sim_small {x : ℕ} (h : x ≤ 200000) : 113 * x + 13000 ≤ 2 ^ 40 := by omega

attribute [local irreducible] tab initV progV limK in
/-- **The third theorem on the RAM, with its program and with numbers.** -/
theorem program_numbers (a c : ℕ) : ∀ W ≥ 12200 + 32 * (a + c), Claim a c (program a c) W (2 ^ (4112 + 5 * (a + c)) * W) 214 := by
  obtain ⟨I, hI⟩ := tree_of (initV (limK a c) 211 a c)
  obtain ⟨P, hP⟩ := tree_of (progV (limK a c) 211 a c)
  obtain ⟨K, K1, hK, h⟩ := heap_numbers_at a c hI hP
  obtain ⟨D, bD, ram⟩ := of_table (table hI hP)
  have size := tab_size (Rc.mark (limK a c) 211 a c)
  have D1 : D ≤ 2 ^ 40 := bD.trans (sim_small size)
  have hs := room_small a c
  obtain ⟨m, hm⟩ : ∃ m, m = 4070 + 5 * (a + c) := ⟨_, rfl⟩
  rw [← hm] at hK hs
  rw [show 4112 + 5 * (a + c) = m + 42 by omega]
  intro W hW
  have W1 : 1 ≤ W := by omega
  obtain ⟨k, hk⟩ : ∃ k, k = 214 := ⟨_, rfl⟩
  have k2 : max k 2 = k := max_eq_left (by omega)
  have big := ram_big D1 hK hs W1
  have large : 2 * (Nat.log 2 (2 ^ (m + 42)) + max k 2 + 2) + 8 ≤ W := by
    rw [Nat.log_pow (by norm_num), k2]
    clear ram h hK hs D1 size bD hI hP big
    omega
  have hW' := h W hW
  rw [← hk] at hW' ⊢
  have g := ram hW' (by omega) (Nat.mul_pos K1 W1) big large
  rw [k2] at g
  rw [program_eq]
  exact g

/-- `Third.numbers`, from the program with its name. -/
example (a c : ℕ) : ∃ P : Program, ∀ W ≥ 12200 + 32 * (a + c), Claim a c P W (2 ^ (4112 + 5 * (a + c)) * W) 214 := ⟨program a c, program_numbers a c⟩

end RangeLIS.Ram.Third
