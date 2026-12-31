import RangeLIS.PaperText.MSizeRun
import RangeLIS.PaperText.CSmall

/-!
# The numbers that the program of `thm_cube_amortised_text` stores are small

As `CSmall.lean`, for `partsT`. **`cubeT_stored_small`**: every number in the state of `Whole.cubePre partsT` and `Whole.cubeRun partsT` is at most `(n+U+Q+2)^16`, for every outcome of the random bits, every legal adversary, every number of assignments.
**`cubeT_stored_bits`**: with `Q ≤ K log n`, as in `thm_cube_amortised_text`, one exponent `c'` with `≤ (n+U+2)^c'`; so each number has `O(log(n+U))` bits. **`cubeT_stored_events`**: the same for the whole state after each single event.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText

open RangeLIS.PaperText Steps

namespace Cube.Whole.Sizes

open RangeLIS.PaperText.Cube.Sizes DynLIS.CubeOuter DynLIS.CubeBlock

variable {B b m g : ℕ}

theorem _root_.RangeLIS.PaperText.Cube.Sizes.Enough.legsN (r : Enough B b m g) {k : ℕ} (hk : k ≤ g) : ∀ {s : LegsN}, legsK b m k s → legs B s
  | none, _ => trivial
  | some _, h => Nums.face_mono r.cap ((K9.grown_mono hk).trans r.grown) h.nums

/-- **A copy with at most `g` events since its build** satisfies the list. -/
theorem _root_.RangeLIS.PaperText.Cube.Sizes.Enough.copyN (r : Enough B b m g) {Q k : ℕ} (hk : k ≤ g) {G : List (Array (Win Q Short LegsN))} (h : copyK b m k G) : copy B (Sizes.short B) (Sizes.legs B) G :=
  copy_mono (by have := r.base; omega) (fun _ => r.short hk) (fun _ => r.legsN hk) h

variable {Q : ℕ} {c : Par} {hS : 1 ≤ c.S} {A : Arr}

/-- **The state without the random numbers.** -/
theorem _root_.RangeLIS.PaperText.Cube.Sizes.Enough.tstN (r : Enough B b (2 * c.M) (c.S / 2)) (hU : c.U ≤ B) (hA : Small c.n c.U A) {T : TSt c Q (cubeScores partsT c hS) (cubeDict partsT c)} (h : Kept b A T) : tst B c hS Q T := by
  obtain ⟨a, tl, cp⟩ := T
  obtain ⟨h1, h2, ⟨h3, h4⟩, -⟩ := h
  have rb := r.base; have ra := r.age
  refine ⟨fun h v e => ?_, fun t ht => (h3 t ht).tree (by exact_mod_cast rb), fun s hs => ?_⟩
  · have i := (Array.getElem?_eq_some_iff.1 e).1
    have e' := getElem!_pos a h i
    rw [Array.getElem?_eq_getElem i] at e
    have e := e'.trans (Option.some.inj e)
    have : |v| ≤ (c.U : ℤ) := by
      rcases Nat.eq_zero_or_pos h with rfl | h0
      · exact h2 v e
      · have hn : h ≤ c.n := by have := h1.1; dsimp only at this i; omega
        exact hA h v h0 hn ((h1.2 h h0 hn).symm.trans e)
    exact this.trans (by exact_mod_cast hU)
  · obtain ⟨G, ks, age⟩ := s
    obtain ⟨g1, g2, g3⟩ := h4 _ hs
    dsimp only at g3
    exact ⟨r.copyN g3 g1, g2.tree (by exact_mod_cast rb), by omega⟩

/-! ### The random numbers -/

/-! ### The numbers -/

/-- **From the invariant to the list**, for any state `T` and any `B ≥ (n+U+Q+2)^16`. -/
theorem state_of {B n U Q : ℕ} (hn : 2 ≤ n) (hB : (n + U + Q + 2) ^ 16 ≤ B) {A : Arr} (hA : Small n U A) (ω : Coins (cubePar n U).M Q) {T : TSt (cubePar n U) Q (cubeScores partsT (cubePar n U) (cubePar_one n U)) (cubeDict partsT (cubePar n U))}
    (hT : Kept (2 * ((cubePar n U).M + (cubePar n U).Y) + Q + 3) A T) : state B (cubePar n U) (cubePar_one n U) Q ((drawS ω (bits (cubePar n U).M)).val, T) := by
  have hs : (cubePar n U).S ≤ n := par_le hn
  have h2 : 2 ≤ (cubePar n U).S := le_max_left _ _
  have hx : 4 ≤ n + U + Q + 2 := by omega
  have hM : (cubePar n U).M ≤ (n + U + Q + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hY : (cubePar n U).Y ≤ 2 * (n + U + Q + 2) ^ 2 :=
    calc (2 * U + 1) * (n + 1) ≤ (2 * (n + U + Q + 2)) * (n + U + Q + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have sq : n + U + Q + 2 ≤ (n + U + Q + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have r := (enough_x (M := (cubePar n U).M) (b := 2 * ((cubePar n U).M + (cubePar n U).Y) + Q + 3) (g := (cubePar n U).S / 2) hx hM (by omega) (by omega)).mono hB
  refine ⟨fun z hz => ?_, r.tstN (by have := Nat.le_self_pow (n := 16) (by norm_num) (n + U + Q + 2); change U ≤ _; omega) hA hT⟩
  have h3 := draw_le (Nat.pos_of_ne_zero (by change (cubePar n U).S ^ 2 ≠ 0; positivity)) ω z hz
  have h4 : 3200 * (n + U + Q + 2) ^ 2 ≤ (n + U + Q + 2) ^ 16 :=
    calc _ ≤ (n + U + Q + 2) ^ 14 * (n + U + Q + 2) ^ 2 := Nat.mul_le_mul_right _ ((by norm_num : 3200 ≤ 4 ^ 14).trans (Nat.pow_le_pow_left hx 14))
      _ = _ := by rw [← pow_add]
  exact h3.trans (((Nat.mul_le_mul_left _ hM).trans h4).trans hB)

/-- **The invariant after `t` assignments.** -/
theorem run_kept {n U Q : ℕ} {A : Arr} (hA : Small n U A) {a : Array (Option ℤ)} (ha : Cells (cubePar n U) A a) (h0 : ∀ v, a[0]! = some v → |v| ≤ U) {adv : List ℕ → ℕ × ℤ} (hadv : IsAdv n U adv) (ω : Coins (cubePar n U).M Q) (t : ℕ) :
    ∃ A', Small n U A' ∧ Kept (2 * ((cubePar n U).M + (cubePar n U).Y) + Q + 3) A' (cubeRun partsT (cubePar n U) (cubePar_one n U) Q (cubePre partsT (cubePar n U) (cubePar_one n U) Q ω a).val adv t).val.1 :=
  textRun_kept hA (by omega) (by omega) _ _ hadv (initT_kept (hS := cubePar_one n U) hA ha h0 (le_max_left _ _) (by omega) (by omega) _) t

/-- The theorem with any larger bound `B`. -/
theorem state_le {B n U Q : ℕ} (hn : 2 ≤ n) (hB : (n + U + Q + 2) ^ 16 ≤ B) {A : Arr} (hA : Small n U A) {a : Array (Option ℤ)} (ha : Cells (cubePar n U) A a) (h0 : ∀ v, a[0]! = some v → |v| ≤ U) {adv : List ℕ → ℕ × ℤ} (hadv : IsAdv n U adv)
    (ω : Coins (cubePar n U).M Q) (t : ℕ) :
    state B (cubePar n U) (cubePar_one n U) Q ((cubePre partsT (cubePar n U) (cubePar_one n U) Q ω a).val.1, (cubeRun partsT (cubePar n U) (cubePar_one n U) Q (cubePre partsT (cubePar n U) (cubePar_one n U) Q ω a).val adv t).val.1) := by
  obtain ⟨A', g1, g2⟩ := run_kept hA ha h0 hadv ω t
  exact state_of hn hB g1 ω g2

/-! ### Single events -/

/-- **The whole states inside assignment `t+1` of a run**: after its deletion, if there is one, and after its insertion. `T` is the state after preprocessing. -/
noncomputable def cubeEvents (c : Par) (hS : 1 ≤ c.S) (Q : ℕ) (T : CubeState partsT c hS Q) (adv : List ℕ → ℕ × ℤ) (t : ℕ) : List (TSt c Q (cubeScores partsT c hS) (cubeDict partsT c)) :=
  eventStates (rndOf Q T.1) (4 * c.S * Q + c.S + 2) (adv (cubeRun partsT c hS Q T adv t).val.2) (cubeRun partsT c hS Q T adv t).val.1

/-- The last of them is the state after `t+1` assignments: so these are the states through which the run goes. -/
theorem cubeEvents_last (c : Par) (hS : 1 ≤ c.S) (Q : ℕ) (T : CubeState partsT c hS Q) (adv : List ℕ → ℕ × ℤ) (t : ℕ) : (cubeEvents c hS Q T adv t).getLast? = some (cubeRun partsT c hS Q T adv (t+1)).val.1 := by
  unfold cubeEvents
  rw [eventStates_last]
  conv_rhs => unfold cubeRun
  simp only [textRun, val_bind, val_pure]
  unfold cubeRun
  rfl

end Cube.Whole.Sizes

open RangeLIS.PaperText.Cube Steps

/-- **All numbers that `Whole.cubePre partsT` and `Whole.cubeRun partsT` store are small** (the text: a word has `O(log(n+U))` bits), for **every** outcome `ω` of the random bits, every array with values up to `U`, every legal adversary and every number `t` of assignments: they are at most `(n+U+Q+2)^16`
(integers: between that and its negative).  Here `Q` is the number of the random numbers, `Q = O(log n)` in `thm_cube_amortised_text`; `cubeT_stored_bits` puts this in.  `t = 0` is the state after preprocessing.

**"All numbers" is the definition `Whole.Sizes.state`** (`MSizeWords.lean`): it takes every type of the state apart by its constructor, with a condition for each field: random numbers, array, trees of the tails, and for each block the copy (scales, windows, trees with rows, first columns, switches
and companions, the structures `scoresT` for the scores with their insides, bands and intervals `H_p`), the search tree of the keys and the age.

**No condition on good random bits.**  With bad bits a probe can be wrong, and then switches, intervals and tails have wrong values.  But all of them come out of searches in fixed ranges, and an age is bounded by the test in the program, so they stay small.

**The hypothesis on `a[0]`**: cell `0` of the array is part of the input and of the state, but the program never reads it: inputs that differ only there have the same steps, reports, trees and blocks (`Whole.Sizes.cell0`, `MSizeCell.lean`). So nothing else bounds what the input has there (`Sizes.cell0_needed`).

**Inside of an assignment**: `cubeT_stored_events` has the state after each of its events. **Not in the statement**, as in the library: numbers that exist only inside of one event or inside of preprocessing.

**Lengths** of lists and arrays are not in it either, although a machine stores the length of an array. For this program a bound for them is **open**: no theorem bounds its memory. By reading: each cell of a list or an array is made by a step that is paid, so a length is at most the number of
steps so far, but for the array of the input with its `n+1` cells. -/
theorem cubeT_stored_small (n U Q : ℕ) (hn : 2 ≤ n) :
    let c := cubePar n U; let hS : 1 ≤ c.S := cubePar_one n U
    ∀ A, Small n U A → ∀ a, Cells c A a → (∀ v, a[0]! = some v → |v| ≤ U) → ∀ adv, IsAdv n U adv → ∀ (ω : Coins c.M Q) (t : ℕ),
      let pre := (Whole.cubePre partsT c hS Q ω a).val
      let run := (Whole.cubeRun partsT c hS Q pre adv t).val
      Whole.Sizes.state ((n + U + Q + 2) ^ 16) c hS Q (pre.1, run.1) :=
  fun _ hA _ ha h0 _ hadv ω t => Whole.Sizes.state_le hn le_rfl hA ha h0 hadv ω t

/-- **The numbers after every single event**: `cubeT_stored_small` speaks of the state after `t` assignments; here is the whole state after each event of the next assignment (`Whole.Sizes.cubeEvents`: after the deletion, if the cell was not empty, and after the insertion), with the same bound, for every outcome
of the random bits. By `Whole.Sizes.cubeEvents_last` the last of these states is the one after `t+1` assignments, so with `t = 0, 1, …` and the state after preprocessing (`cubeT_stored_small`, `t = 0`) these are all whole states of the run.

**What is left** are the numbers inside of one event (`eventT`), and inside of preprocessing: the numbers of a search or a probe that is running, the lists of a build, and a state of which only a part is written. -/
theorem cubeT_stored_events (n U Q : ℕ) (hn : 2 ≤ n) :
    let c := cubePar n U; let hS : 1 ≤ c.S := cubePar_one n U
    ∀ A, Small n U A → ∀ a, Cells c A a → (∀ v, a[0]! = some v → |v| ≤ U) → ∀ adv, IsAdv n U adv → ∀ (ω : Coins c.M Q) (t : ℕ),
      let pre := (Whole.cubePre partsT c hS Q ω a).val
      ∀ T ∈ Whole.Sizes.cubeEvents c hS Q pre adv t, Whole.Sizes.state ((n + U + Q + 2) ^ 16) c hS Q (pre.1, T) := by
  intro c hS A hA a ha h0 adv hadv ω t pre T hT
  obtain ⟨A', g1, g2⟩ := Whole.Sizes.run_kept hA ha h0 hadv ω t
  obtain ⟨p1, p2, p3⟩ := hadv (Whole.cubeRun partsT c hS Q pre adv t).val.2
  obtain ⟨A2, k1, k2⟩ := Whole.Sizes.events_kept (c := c) g1 (by change 2 * (c.M + c.Y) + 3 ≤ 2 * (c.M + c.Y) + Q + 3; omega) (by change Q ≤ 2 * (c.M + c.Y) + Q + 3; omega) _ _ p1 p2 p3 g2 T hT
  exact Whole.Sizes.state_of hn le_rfl k1 ω k2

/-- **Every stored number has `O(log(n+U))` bits**: `cubeT_stored_small` for the number `Q` of random numbers in `thm_cube_amortised_text`.  That theorem gives for each `B₀` a constant `K` and for all `n`, `U` a number `Q ≤ K log n`; for this `K` there is **one exponent `c'`** such that for all
`n ≥ 2`, `U` and this `Q` all numbers in the state are at most `(n+U+2)^c'`, for every outcome of the random bits.  (`c' = 16(⌈|K|⌉+1)`, so it depends on `B₀` only.) -/
theorem cubeT_stored_bits (K : ℝ) : ∃ c' : ℕ, ∀ n U Q : ℕ, 2 ≤ n → (Q : ℝ) ≤ K * Real.log n →
    let c := cubePar n U; let hS : 1 ≤ c.S := cubePar_one n U
    ∀ A, Small n U A → ∀ a, Cells c A a → (∀ v, a[0]! = some v → |v| ≤ U) → ∀ adv, IsAdv n U adv → ∀ (ω : Coins c.M Q) (t : ℕ),
      let pre := (Whole.cubePre partsT c hS Q ω a).val
      let run := (Whole.cubeRun partsT c hS Q pre adv t).val
      Whole.Sizes.state ((n + U + 2) ^ c') c hS Q (pre.1, run.1) := by
  refine ⟨(⌈|K|⌉₊ + 1) * 16, fun n U Q hn hQ => fun _ hA _ ha h0 _ hadv ω t => Whole.Sizes.state_le hn ?_ hA ha h0 hadv ω t⟩
  generalize hk : ⌈|K|⌉₊ = k
  have h1 : Q ≤ k * n := by
    have l1 : Real.log n ≤ n := Real.log_le_self (Nat.cast_nonneg n)
    have l2 : |K| ≤ k := hk ▸ Nat.le_ceil _
    have l3 : (Q : ℝ) ≤ k * n := hQ.trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (Real.log_natCast_nonneg n)).trans (mul_le_mul l2 l1 (Real.log_natCast_nonneg n) (Nat.cast_nonneg k)))
    exact_mod_cast l3
  have h2 : k + 1 ≤ (n + U + 2) ^ k := (Nat.lt_two_pow_self (n := k)).trans_le (Nat.pow_le_pow_left (by omega) k)
  have h3 : n + U + Q + 2 ≤ (n + U + 2) ^ (k + 1) :=
    calc n + U + Q + 2 ≤ (k + 1) * (n + U + 2) := by have : k * n ≤ k * (n + U + 2) := Nat.mul_le_mul_left _ (by omega); rw [add_mul]; omega
      _ ≤ (n + U + 2) ^ k * (n + U + 2) := Nat.mul_le_mul_right _ h2
      _ = _ := (pow_succ _ _).symm
  exact (Nat.pow_le_pow_left h3 16).trans (le_of_eq (pow_mul _ _ _).symm)

end RangeLIS.PaperText
