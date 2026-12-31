import RangeLIS.PaperText.YGapSpaceRun

/-!
# `thm:space` with assignments that empty a position

The structure is the one of `Headline.CubeSpace`, unchanged, for the array with `⊥` in front (`YGapDefs.lean`): `n+1` cells, values up to `U+1`. Every single assignment, also one that empties a position, has the time bound of that theorem, and the memory has its bound, with the same power 46 of the logarithm.
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube Steps
open DynLIS.CubeOuter DirectLIS

namespace Cube.GapSpace

variable {σ γ : Type} {M R : ℕ}

/-- One assignment `A[h] := y`, `a = (h, y)`, with its report; `y = none` empties the position. `B` is the program for the new array. -/
def assignE (U : ℕ) (B : ℕ × ℤ → σ → Steps (σ × ℕ)) (a : ℕ × Option ℤ) (T : σ) : Steps (σ × ℕ) := do
  tick
  let r ← B (Gap.move U a) T
  return (r.1, r.2 - 1)

/-- The run: the state and the reports (the oldest first) after `i` assignments of the adversary. -/
def runE (U : ℕ) (B : ℕ × ℤ → σ → Steps (σ × ℕ)) (T0 : σ) (adv : List ℕ → ℕ × Option ℤ) : ℕ → Steps (σ × List ℕ)
  | 0 => return (T0, [])
  | i+1 => do
    let r ← runE U B T0 adv i
    let s ← assignE U B (adv r.2) r.1
    return (s.1, r.2 ++ [s.2])

/-- Preprocessing for the cells `c`: the new array, and the structure for it. -/
def preE (E : ChainOps γ M R) (ω : Tape (Shared.Scale M) R) (U : ℕ) (c : List (Option ℤ)) : Steps γ := do
  tick
  let a ← mapL (fun o => some (Gap.fill U o)) c
  E.start (U + 1) ω (some (Gap.bot U) :: a)

theorem runE_eq (U : ℕ) (B : ℕ × ℤ → σ → Steps (σ × ℕ)) (T0 : σ) (adv : List ℕ → ℕ × Option ℤ) (i : ℕ) :
    (runE U B T0 adv i).val = ((Gap.runL B T0 (Gap.advF U adv) i).val.1, (Gap.runL B T0 (Gap.advF U adv) i).val.2.map (· - 1)) :=
  (Gap.loop U B (assignE U B) (fun a T => by
    simp only [assignE, val_bind, cost_bind, val_pure, cost_pure, cost_tick]; exact ⟨trivial, by omega⟩) T0 adv (Gap.runL B T0 (Gap.advF U adv)) (runE U B T0 adv) rfl rfl (fun _ => rfl) (fun _ => rfl) i).1

theorem assignE_cost (U : ℕ) (B : ℕ × ℤ → σ → Steps (σ × ℕ)) (T0 : σ) (adv : List ℕ → ℕ × Option ℤ) (i : ℕ) :
    (assignE U B (adv (runE U B T0 adv i).val.2) (runE U B T0 adv i).val.1).cost = Gap.tm B T0 (Gap.advF U adv) i + 1 := by
  rw [runE_eq, assignE, Gap.tm]; simp only [cost_bind, cost_pure, cost_tick]; exact Nat.add_comm _ _

end Cube.GapSpace

open RangeLIS.Headline (prob prob_mono cubePrep cubeMemory)

/-- **`thm:space` with assignments that empty a position.** The array has `n` positions and is given as the list `c` of its cells; a cell may be empty. For `s ≤ n^a` assignments of an adversary that sees the reports, with probability at least `1 - n^{-e}` over the random words:

* all reports are right (brute force);
* preprocessing takes at most `K n log^46(n+U)` steps, with one step for every random bit;
* **every single** assignment, also one that empties a position, takes at most `K n^{1/3} log^46(n+U)` steps;
* **memory**: after every assignment, and before the first, the state is that of `cubeSpace` after the same number of assignments, its memory (`cubeMemory`, `Headline/CubeSpace.lean`), with `n+2` cells for the new array, is at most `K n log^46(n+U)`, and it counts all that is stored (`Space.Recent`). -/
theorem thm_space_empty (a e : ℕ) : ∃ K : ℝ, ∀ n U : ℕ, 2 ≤ n →
    let T := side (n + 1 + 3)
    let R := repetitions (n + 1 + 3) (2 * a + 8 + e)
    let w := Shared.width T (T ^ 2)
    let E := cubeSpace T (T ^ 2) R
    ((w * R : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧
    ∀ c : List (Option ℤ), c.length = n → (∀ v, some v ∈ c → |v| ≤ U) → ∀ adv, IsAdvE n U adv → ∀ s ≤ n ^ a,
      1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ fun words : Fin R → Fin (2 ^ w) =>
        let ω := DynLIS.Headline.ranks T (T ^ 2) words
        let pre := GapSpace.preE E ω U c
        let B := GapSpace.stepB E ω
        let run := GapSpace.runE U B pre.val adv
        let c' := some (Gap.bot U) :: c.map fun o => some (Gap.fill U o)
        let pol := GapSpace.polOf (Gap.advF U adv)
        ((run s).val.2.length = s ∧ ∀ i < s, (run s).val.2[i]? = some (lisArr n (arrAtE (GapList.arrOf c) adv (run s).val.2 (i+1)))) ∧
        ((w * R + pre.cost : ℕ) : ℝ) ≤ K * n * Real.log (n + U) ^ 46 ∧
        (∀ i < s, ((GapSpace.assignE U B (adv (run i).val.2) (run i).val.1).cost : ℝ) ≤ K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ 46) ∧
        ∀ i ≤ s, (run i).val.1 = (Space.reached E pol ω i (E.start (U + 1) ω c').val []).1 ∧
          ((cubeMemory E (U + 1) c' pol T words i + (n + 2) : ℕ) : ℝ) ≤ K * n * Real.log (n + U) ^ 46 ∧
          Space.Recent (cubeSlow T (T ^ 2) R) E pol ω (U + 1) c' i := by
  have h := Headline.CubeSpace.1 a e
  obtain ⟨C, hC, hC0⟩ : ∃ C : ℝ, C = 2 ^ 671 * ((2 * a + 8 + e : ℕ) : ℝ) ^ 2 ∧ 0 ≤ C := ⟨_, rfl, mul_nonneg (pow_nonneg zero_le_two _) (sq_nonneg _)⟩
  rw [← hC] at h
  refine ⟨Gap.constE C 46, fun n U hn => ?_⟩
  intro T R w E
  have hB := (h (List.replicate (n + 1) none) (n + 1) List.length_replicate (by omega)).1
  refine ⟨(Gap.growth_bits hn 46 hB (y := 0) (mul_nonneg hC0 (Real.log_natCast_nonneg _))).1, fun c hc hU adv hadv s hs => ?_⟩
  subst hc
  set n := c.length with hn'
  have ok := Gap.advF_ok hadv
  have hl : (some (Gap.bot U) :: c.map fun o => some (Gap.fill U o)).length = n + 1 := by rw [List.length_cons, List.length_map]
  have g := (h (some (Gap.bot U) :: c.map fun o => some (Gap.fill U o)) (n + 1) hl (by omega)).2 (U + 1) (GapSpace.polOf (Gap.advF U adv)) s
    (GapSpace.front_list_small hU) (fun r => GapSpace.polOf_small ok r) (hs.trans (Nat.pow_le_pow_left (Nat.le_succ n) a))
  have h1 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have pr : 1 - 1 / (n : ℝ) ^ e ≤ 1 - 1 / ((n + 1 : ℕ) : ℝ) ^ e := by
    have : (n : ℝ) ^ e ≤ ((n + 1 : ℕ) : ℝ) ^ e := pow_le_pow_left₀ h1.le (by push_cast; linarith) e
    have := one_div_le_one_div_of_le (pow_pos h1 e) this
    linarith
  refine pr.trans (g.trans (prob_mono fun words _ hw => ?_))
  obtain ⟨⟨g1, g2, g3⟩, g4⟩ := hw
  intro ω pre B run c' pol
  have pv : pre.val = (E.start (U + 1) ω c').val := by change (GapSpace.preE E ω U c).val = _; simp only [GapSpace.preE, val_bind, val_mapL]; rfl
  have pc : pre.cost = n + 2 + (E.start (U + 1) ω c').cost := by
    change (GapSpace.preE E ω U c).cost = _
    simp only [GapSpace.preE, cost_bind, cost_tick, cost_mapL, val_mapL]; change 1 + (n + 1 + (E.start (U + 1) ω c').cost) = _; omega
  have hr : ∀ i, (run i).val = ((Gap.runL B pre.val (Gap.advF U adv) i).val.1, (Gap.runL B pre.val (Gap.advF U adv) i).val.2.map (· - 1)) := GapSpace.runE_eq U B pre.val adv
  have hA : Small n U (GapList.arrOf c) := fun _ v _ _ e => hU v (GapList.arrOf_mem e)
  obtain ⟨c1, c2⟩ := Gap.cbrt hn
  have b1 := (GapSpace.bridge (E := E) (ω := ω) (W₀ := pre.val) (av := Gap.advF U adv) s).2
  refine ⟨?_, ?_, fun i hi => ?_, fun i hi => ⟨?_, ?_, (g4 i hi).2⟩⟩
  · rw [hr]
    refine Gap.reports_front hA hadv ⟨Gap.runL_length _ s, GapSpace.right_of_fine ok ?_⟩
    rw [GapSpace.front_list, pv]; exact g1
  · have : ((w * R + pre.cost : ℕ) : ℝ) = (cubePrep E (U + 1) c' T words : ℝ) + ((n + 2 : ℕ) : ℝ) := by rw [pc, cubePrep]; push_cast; ring
    rw [this]
    exact Gap.growth hn U 46 (m' := ((n + 1 : ℕ) : ℝ)) (Nat.cast_nonneg _) (by push_cast; linarith) (by push_cast; linarith) (g2.trans (le_of_eq (by ring)))
  · rw [GapSpace.assignE_cost]
    obtain ⟨x, x1, x2⟩ := b1 i hi
    rw [x2, show x + 1 + 1 = x + 2 by omega, Nat.cast_add]
    rw [pv] at x1
    exact Gap.growth hn U 46 (by positivity) c2 (by push_cast; linarith) (g3 x x1)
  · have := GapSpace.bridge_state (E := E) (ω := ω) (W₀ := pre.val) (av := Gap.advF U adv) i 0
    rw [Nat.zero_add] at this
    rw [hr, ← this, ← pv]; rfl
  · rw [Nat.cast_add]
    exact Gap.growth hn U 46 (m' := ((n + 1 : ℕ) : ℝ)) (Nat.cast_nonneg _) (by push_cast; linarith) (by push_cast; linarith) ((g4 i hi).1.trans (le_of_eq (by ring)))

end RangeLIS.PaperText
