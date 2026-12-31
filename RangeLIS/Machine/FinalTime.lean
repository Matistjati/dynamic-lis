import RangeLIS.Machine.FinalCore

/-!
# `IntervalLIS` without a bound for memory: a theorem about TIME only

`IntervalLISTime` is the first theorem of `Statement.lean` word for word, with **one** change: at most `(s + 1) N` pairs may be in use where the statement has `N` (`s`: the number of operations,
`N = ⌊n^(1 + ε) b⌋`). In the proof `(s + 1) N` is a bound for **all** pairs of the whole run together, those of the input and of the programs included, also when they are no longer in use. **So it says nothing about memory**, and the
theorem must not be quoted for near-linear space. What it does say: there are two programs that have these bounds for all `a` and `ε > 0`, on words of `(1000 + 2 a) · bits` bits, so they cannot know `ε`; every `α`, array, adaptive
policy and `s ≤ n ^ a` operations; all answers right; the time of every single operation and of preprocessing, with one factor `bits`; no number is ever too large for a word.

* `time_of_parts`: from the three statements about word size of `FinalParts.lean`. They are put in in `FinalMainTime.lean`.
* `time_of_full`: `IntervalLIS` (proved in `SpaceFinal.lean`) implies `IntervalLISTime`. So the change makes the statement weaker, and nothing else is different.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Top

open V RangeLIS.Corridor
open Final (Op Each Correct answer Play bits Heap)
open Final.Word

/-- **Time only.** `Final.IntervalLIS` with `(s + 1) * N` in place of `N` as the bound for the pairs in use: this is no bound for memory (see the header). -/
def IntervalLISTime : Prop :=
  ∃ init prog : Final.Tree, ∀ (a : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℕ, ∀ (α : ℝ) (n B : ℕ) (A : List (Option ℤ)) (policy : List ℤ → Op) (s : ℕ),
    0 ≤ α → α ≤ 1 → A.length = n → 1 ≤ n → (∀ y, some y ∈ A → |y| ≤ B) → (∀ seen, (policy seen).Ok n B) → s ≤ n ^ a →
    let b := C * bits n B
    let N := ⌊(n : ℝ) ^ (1 + ε) * b⌋₊
    ∃ es, Play ((1000 + 2 * a) * bits n B) [] [] init prog (.pair (.num B) (.num ⌈((n : ℝ) + 1) ^ α⌉₊)) A policy N ((s + 1) * N) s es ∧
      Each ⌊(n : ℝ) ^ (1 - α + ε) * b⌋₊ ⌊(n : ℝ) ^ (α + ε) * b⌋₊ es ∧ Correct answer A es

/-! ### A run may be given more time -/

theorem steps_done (M : Final.Machine) (h : Heap) (c v : Final.Word) (z : ℤ) : ∀ t, Final.steps M t ⟨h, false, c, v, num z⟩ = some ⟨h, false, c, v, num z⟩
  | 0 => rfl
  | t + 1 => steps_done M h c v z t

theorem steps_add (M : Final.Machine) : ∀ (m n : ℕ) (s : Final.State), Final.steps M (m + n) s = (Final.steps M m s).bind (Final.steps M n)
  | 0, n, s => by rw [Nat.zero_add]; rfl
  | m + 1, n, s => by
    rw [Nat.add_right_comm]
    change (Final.step M s).bind (Final.steps M (m + n)) = ((Final.step M s).bind (Final.steps M m)).bind (Final.steps M n)
    rw [Option.bind_assoc]
    exact congrArg _ (funext fun s' => steps_add M m n s')

theorem runs_mono {M : Final.Machine} {S t t' : ℕ} {h h' : Heap} {p x v : Final.Word} (r : Final.Runs M S t h p x h' v) (ht : t ≤ t') : Final.Runs M S t' h p x h' v := by
  obtain ⟨⟨c, z, e⟩, w⟩ := r
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  refine ⟨⟨c, z, by rw [steps_add, e, Option.bind_some, steps_done]⟩, fun i hi s hs => ?_⟩
  rcases le_total i t with le | le
  · exact w i le s hs
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [steps_add, e, Option.bind_some, steps_done] at hs
    exact w t le_rfl s (e.trans hs)

theorem play_mono {L : ℕ} {tape₀ tape : List ℕ} {init prog i : Final.Tree} {A : List (Option ℤ)} {policy : List ℤ → Op} {t₀ t₁ S s : ℕ} {es : List Final.Event}
    (h : Play L tape₀ tape init prog i A policy t₀ S s es) (le : t₀ ≤ t₁) : Play L tape₀ tape init prog i A policy t₁ S s es := by
  obtain ⟨f1, f2, f3, h', d, r, r'⟩ := h
  exact ⟨f1, f2, f3, h', d, runs_mono r le, r'⟩

/-- More space may be allowed. -/
theorem run_more {M : Final.Machine} {p : Final.Word} {policy : List ℤ → Op} {S S' : ℕ} (le : S ≤ S') : ∀ (s : ℕ) {h : Heap} {d : Final.Word} {seen : List ℤ}
    {es : List Final.Event}, Final.Run M p policy S s h d seen es → Final.Run M p policy S' s h d seen es
  | 0, _, _, _, _, e => e
  | s + 1, _, _, _, _, ⟨t, h', v, d', z, es', r, h1, h2, h3⟩ =>
    ⟨t, h', v, d', z, es', ⟨r.1, fun i hi s e => (r.2 i hi s e).mono (fun _ => id) le⟩, h1, h2, run_more le s h3⟩

/-- The statement about time is weaker than the one with memory. -/
theorem time_of_full (h : Final.IntervalLIS) : IntervalLISTime := by
  obtain ⟨I, P, h⟩ := h
  refine ⟨I, P, fun a ε hε => ?_⟩
  obtain ⟨C, h⟩ := h a ε hε
  refine ⟨C, fun α n B A policy s h0 h1 hlen hn hB hpol hs => ?_⟩
  intro b N
  obtain ⟨es, ⟨f1, f2, f3, h', d, r, r'⟩, each, right⟩ := h α n B A policy s h0 h1 hlen hn hB hpol hs
  have le : N ≤ (s + 1) * N := Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
  exact ⟨es, ⟨f1, f2, f3, h', d, ⟨r.1, fun i hi s e => (r.2 i hi s e).mono (fun _ => id) le⟩, run_more le s r'⟩, each, right⟩

/-- **The theorem about time, from the three statements about word size.** -/
theorem time_of_parts (hS : BuildSafeStmt) (hA : AssignSafeStmt) (hQ : QuerySafeStmt) : IntervalLISTime := by
  refine ⟨init, prog, fun a ε hε => ?_⟩
  obtain ⟨W, eW⟩ : ∃ W, W = 1000 + 2 * a := ⟨_, rfl⟩
  rw [← eW]
  obtain ⟨D₀, hc⟩ := core hS hA hQ (Q := 0) (by norm_num) eW hε
  obtain ⟨D, eD⟩ : ∃ D, D = 3 * D₀ + (init.pairs + prog.pairs) + 4 := ⟨_, rfl⟩
  refine ⟨W * D, fun α n B A policy s h0 h1 hlen hn hB hpol hs => ?_⟩
  obtain ⟨C, eC⟩ : ∃ C, C = W * D := ⟨_, rfl⟩
  rw [← eC]
  intro b N
  obtain ⟨σ, es, m, -, -, play, each, right⟩ := hc α n B A policy s h0 h1 hlen hn hB hpol hs
  have hβ := two_le_bits (B := B) hn
  have hL : 1 ≤ W * bits n B := Nat.mul_pos (by omega) (by omega)
  have time : ∀ e : ℝ, machT (W * bits n B) D₀ n e ≤ ⌊(n : ℝ) ^ e * b⌋₊ := fun e => machT_le eC.ge (by omega)
  have X0 : 0 ≤ (n : ℝ) ^ (1 + ε) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  -- the pairs of one operation
  have one : 3 * machT (W * bits n B) D₀ n (1 + ε) + 4 ≤ N := by
    refine absorb eC.ge ?_
    have h := ops_pairs (D₀ := D₀) hL hn (by linarith : 0 ≤ 1 + ε)
    have h' : (3 * D₀ + 4 : ℝ) ≤ D := by rw [eD]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) init.pairs, Nat.cast_nonneg (α := ℝ) prog.pairs]
    exact_mod_cast h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h' X0) (Nat.cast_nonneg _))
  have small : ∀ e ∈ es, 3 * e.time + 4 ≤ N := fun e he => by
    have h := each e he
    have m1 := machT_mono (W * bits n B) D₀ hn (by linarith : 1 - α + ε ≤ 1 + ε)
    have m2 := machT_mono (W * bits n B) D₀ hn (by linarith : α + ε ≤ 1 + ε)
    split at h <;> omega
  have total : (es.map fun e => 3 * e.time + 4).sum ≤ s * N := by
    have := List.sum_le_length_nsmul (es.map fun e => 3 * e.time + 4) N (by simpa using small)
    rwa [List.length_map, evRun_length play.2.2.2.choose_spec.2, smul_eq_mul] at this
  have start : startP A B ⌈((n : ℝ) + 1) ^ α⌉₊ + 3 * machT (W * bits n B) D₀ n (1 + ε) ≤ N := by
    refine absorb eC.ge ?_
    have h := start_pairs (L := W * bits n B) (D₀ := D₀) (B := B) (E := ⌈((n : ℝ) + 1) ^ α⌉₊) hL hn hlen hε
    rw [eD]; push_cast at h ⊢; linarith
  refine ⟨es, play_mono (play.play m m ?_) (time (1 + ε)), fun e he => ?_, right⟩
  · rw [Nat.add_mul, Nat.one_mul]; unfold startP at start; omega
  · have h := each e he
    cases c : e.op.isAssign
    · simp only [c, Bool.false_eq_true, ite_false] at h ⊢; exact h.trans (time _)
    · simp only [c, ite_true] at h ⊢; exact h.trans (time _)

end RangeLIS.Machine.Top
