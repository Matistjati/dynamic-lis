import RangeLIS.Machine.CubeRoomRun

/-!
# The conditions about the machine can hold

`setting_full`: `cube_setting_exists` of `CubeMachine.lean`, and it also says which numbers fit into a word of the setting and what is on its tape. `Sim.Matches` alone does not say this: it allows a setting that cannot read
the tape, and then `OnTape` is false. So whoever puts `WholeLIS` together needs `setting_full`.

`real_setting`: for every `q`, array, `B`, and every tape with enough words, on every machine with long enough words, all hypotheses of `cube_play` about the machine, the programs and the input hold together.
Not in it: `StartSafe`, `Along`, and the costs `≤ lim`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeRoom

open V
open DynLIS.CubeOuter (side)
open DirectLIS (repetitions)
open Sim

theorem setting_full (M : Final.Machine) (hM : 1872 ≤ M.L) (lim : ℕ) (h1 : 1 ≤ lim) (h2 : lim ≤ 2 ^ (M.L / 2)) :
    ∃ σ : Setting, Matches σ M ∧ σ.W = σ.L ∧ σ.lim = lim ∧ σ.Slow 2 ∧ σ.Room topQ ∧ (∀ z : ℤ, z.natAbs < 2 ^ M.L → σ.fits z) ∧
      ∀ (i k : ℕ), M.tape[i]? = some k → σ.tape i = some (k : ℤ) := by
  have hQ : (topQ + 1) * M.L ≤ 2 ^ (M.L / 2 - 1) := by
    obtain ⟨m, hm⟩ : ∃ m, m = M.L / 8 := ⟨_, rfl⟩
    have h3 : m < 2 ^ m := Nat.lt_two_pow_self
    have hQ : topQ + 1 ≤ 2 ^ m := (by norm_num [topQ] : topQ + 1 ≤ 2 ^ 234).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc (topQ + 1) * M.L ≤ 2 ^ m * 2 ^ (m + 3) := Nat.mul_le_mul hQ (by rw [pow_add]; omega)
      _ = 2 ^ (2 * m + 3) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (M.L / 2 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨_, ofMachine_matches M M.L lim (by omega) (by omega) h1 (h2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))), rfl, rfl, ⟨le_rfl, ?_⟩, ⟨?_, rfl⟩, fun z hz => decide_eq_true hz,
    fun i k h => by change (M.tape[i]?).map _ = _; rw [h]; rfl⟩
  · change lim * 2 ^ (8 * 2) ≤ 2 ^ (M.L - 1)
    refine (Nat.mul_le_mul_right _ h2).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · change (topQ + 1) * M.L * lim ≤ 2 ^ (M.L - 1)
    refine (Nat.mul_le_mul hQ h2).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Every value is the value of a tree, so the two programs are programs of `Statement.lean`. -/
theorem tree_of : ∀ v : V, ∃ t : Final.Tree, t.val = v
  | .int z => ⟨.num z, rfl⟩
  | .pair a b => let ⟨s, hs⟩ := tree_of a; let ⟨t, ht⟩ := tree_of b; ⟨.pair s t, by rw [← hs, ← ht]; rfl⟩

theorem tree_fits : ∀ t : Final.Tree, ∃ L₀, ∀ L ≥ L₀, t.Fits L
  | .num z => ⟨z.natAbs, fun L h => (Nat.lt_two_pow_self (n := z.natAbs)).trans_le (Nat.pow_le_pow_right (by norm_num) h)⟩
  | .pair a b => let ⟨m, hm⟩ := tree_fits a; let ⟨n, hn⟩ := tree_fits b; ⟨max m n, fun L h => ⟨hm L (le_of_max_le_left h), hn L (le_of_max_le_right h)⟩⟩

theorem array_fits : ∀ A : List (Option ℤ), ∃ L₀, ∀ L ≥ L₀, ∀ y : ℤ, some y ∈ A → y.natAbs < 2 ^ L
  | [] => ⟨0, fun _ _ _ h => absurd h List.not_mem_nil⟩
  | o :: A => by
    obtain ⟨m, hm⟩ := array_fits A
    refine ⟨max m ((o.getD 0).natAbs), fun L h y hy => ?_⟩
    rcases List.mem_cons.1 hy with e | e
    · subst e
      exact (Nat.lt_two_pow_self (n := y.natAbs)).trans_le (Nat.pow_le_pow_right (by norm_num) (le_of_max_le_right h))
    · exact hm L (le_of_max_le_left h) y e

/-- **The conditions about the machine hold together** on every machine with long words and enough words on the tape. -/
theorem real_setting (q B : ℕ) (A : List (Option ℤ)) : ∃ I P : Final.Tree, I.val = initU ∧ P.val = progV ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ tape : List ℕ, (∀ k ∈ tape, k < 2 ^ L) →
    repetitions (A.length + 3) q ≤ tape.length → ∃ σ : Setting, Matches σ ⟨L, tape⟩ ∧ σ.W = σ.L ∧ σ.Slow 2 ∧ σ.Room topQ ∧ I.Fits L ∧ P.Fits L ∧ (∀ y, some y ∈ A → σ.fits y) ∧ σ.fits B ∧
      Prep σ A.length q ∧ OnTape σ (repetitions (A.length + 3) q) fun r => tape.getD r 0 := by
  obtain ⟨I, hI⟩ := tree_of initU
  obtain ⟨P, hP⟩ := tree_of progV
  obtain ⟨l1, h1⟩ := tree_fits I
  obtain ⟨l2, h2⟩ := tree_fits P
  obtain ⟨l3, h3⟩ := array_fits A
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ 17 * ((A.length + 3) * (q + 1)) := ⟨_, rfl⟩
  refine ⟨I, P, hI, hP, 1872 + l1 + l2 + l3 + B + 2 * X, fun L hL tape hk hR => ?_⟩
  have big : X ≤ 2 ^ (L / 2) := (Nat.lt_two_pow_self (n := X)).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨σ, m, whole, lim, slow, room, fits, read⟩ := setting_full ⟨L, tape⟩ (by change 1872 ≤ L; omega) X (by rw [hX]; exact Nat.mul_pos (by norm_num) (Nat.mul_pos (by omega) (by omega))) big
  refine ⟨σ, m, whole, slow, room, h1 L (by omega), h2 L (by omega), fun y hy => fits y (h3 L (by omega) y hy), fits B ?_, ?_, fun r hr => read r _ ?_, fun r hr => fits _ ?_⟩
  · exact (Nat.lt_two_pow_self (n := B)).trans_le (Nat.pow_le_pow_right (by norm_num) (by change B ≤ L; omega))
  · unfold Prep; rw [lim, hX]
  · change tape[r]? = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  · have e : tape.getD r 0 = tape[r]'(by omega) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [e]
    exact hk _ (List.getElem_mem _)

end RangeLIS.Machine.CubeRoom
