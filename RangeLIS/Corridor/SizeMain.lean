module

public import RangeLIS.Corridor.SizePut
public import RangeLIS.Corridor.Good
public import RangeLIS.Corridor.WorstRate

/-!
# The size of the numbers in the deterministic range-LIS program

**`stored_small`**: for every initial array of `n` cells, every period `E ≥ 1` (also a computed one), every sequence of assignments and every moment between two operations, for the state of
`Worst.build/assign/query corridor`:

| Numbers | Bound |
|---|---|
| everything in the serving snapshot and in the next one; the cells in the lists `old` and `new` | `2 n + 2` |
| positions in the list of the last assignments | `X`, if no assignment had a position above `X` |
| the period, and the assignments since the last order | `E` |
| the number of the period, and the stamps | `s / E + 2` after `s` assignments; the first of them is exactly this (`run_gen`) |
| what every assignment pays for the job, and the unpaid steps | `(n + 1) (Φ + 2) + 2 E + 5`, `Φ = Phi 149 n`; the first is exactly `(n + 1) (Φ + 2) / E + 5` (`run_budget`) |

What "all numbers" means is `Words.state` (`SizeWords.lean`). In closed form, with logarithms, and for the period `⌊√n⌋ + 1`: `SizeClosed.lean`.

**The next snapshot.** The theorem bounds the value that the job will have. `run_job` says what the job is: the program `renew corridor a log`, started and paid with `budget` steps at each assignment since,
where `a` is the array of the serving snapshot and `log` the assignments from its order to the next one (before the second order it is a finished computation). So it was given only values and positions.

**What this does not say.** (1) What is stored for a job that is not finished: the structures that `renew` has made so far. A real program holds these **between two operations**. By reading they are arrays of values; structures of
`AlgDefsBuild.lean`, for each of which there is a lemma (`SizeKer.lean`, `SizeBuild.lean`) with the same bound `2 n + 2`; the lists inside `sKernel`, `msort` and `lowS`, without a lemma; the inputs of the job, values
and up to `E` positions of assignments (at most `X`, not `2 n + 2`); the fan-out `K` and `m + K - 1` in `heightS`, which can be above `2 n + 2` for small `n`; and the stack of the program. (2) Numbers that exist only during an operation, except those with a lemma (also
`SizePut.lean`, `SizeResult.lean`, `SizeSelect.lean`, `SizeLane.lean`). (3) The lengths of lists and arrays. (4) Values of the array can be any integers; they are compared and copied. (5) The positions in `log` can be outside
the array. The program stores them as they come.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.Corridor.Worst

open Steps Wrap

variable {S : SnapAlg} {Φ : ℕ → ℕ} {E k : ℕ} {a₀ : Arr} {per top : ℕ → Steps ℕ} {W : State S} {ops : List (ℕ × Option ℤ)}

/-! ### The number of the period and the job -/

/-- What one assignment does with the counter and with the job. -/
theorem assign_parts (hE : 1 ≤ E) (hk : jobCost a₀.length E (Φ a₀.length) ≤ E * k) (h : Inv Φ E k a₀ ops W) (x : ℕ) (v : Option ℤ) :
    ((ops.length + 1) / E = ops.length / E ∧ (assign S W x v).val.lists.gen = W.lists.gen ∧ (assign S W x v).val.job = (W.job.work k).val ∧ (assign S W x v).val.age = W.age + 1) ∨
    ((ops.length + 1) / E = ops.length / E + 1 ∧ (assign S W x v).val.lists.gen = W.lists.gen + 1 ∧
      (assign S W x v).val.job = .defer (renew S (opsApply a₀ (ops.take (snapAt E ops))) ((x, v) :: W.log)) ∧ (assign S W x v).val.age = 0) := by
  have hg : (W.lists.touch x).val.gen = W.lists.gen := by
    simp only [Lists.touch, val_ite, val_bind, val_pure]; split_ifs <;> rfl
  have hJ := h.job.work k
  rw [← hg]
  unfold assign
  simp only [val_bind, val_writeA, h.period, h.budget, h.age]
  rcases period_step hE ops.length with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left
    simp only [h1, ite_true, val_pure]
    exact ⟨h2, trivial, trivial, trivial⟩
  · right
    have hd : jobCost a₀.length E (Φ a₀.length) - ops.length % E * k - k = 0 := by
      have h4 := Nat.mod_lt ops.length hE
      have h5 : ops.length % E * k + k = E * k := by rw [← Nat.succ_mul]; congr 1; omega
      omega
    simp only [h1, ite_false, hJ.take hd, val_pure]
    exact ⟨h2, rfl, trivial, trivial⟩

/-- **The number of the period**, exactly. -/
theorem run_gen (hS : S.Good Φ) (a₀ : Arr) (hE : 1 ≤ E) (hp : (per a₀.length).val = E) (ht : (top a₀.length).val = Φ a₀.length) (ops : List (ℕ × Option ℤ)) :
    (run S per top a₀ ops).lists.gen = ops.length / E + 2 := by
  induction ops using List.reverseRecOn with
  | nil => simp [run, build]
  | append_singleton ops o ih =>
    rw [run_snoc, List.length_append, List.length_singleton]
    rcases assign_parts hE (jobCost_le hE _ _) (run_inv hS a₀ hE hp ht ops) o.1 o.2 with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · rw [h1, h2, ih]
    · rw [h1, h2, ih, Nat.add_right_comm]

/-- **What every assignment pays**, exactly. -/
theorem run_budget (hS : S.Good Φ) (a₀ : Arr) (hE : 1 ≤ E) (hp : (per a₀.length).val = E) (ht : (top a₀.length).val = Φ a₀.length) (ops : List (ℕ × Option ℤ)) :
    (run S per top a₀ ops).budget = share a₀.length E (Φ a₀.length) := (run_inv hS a₀ hE hp ht ops).budget

/-- **What the job is.** It was started at the last multiple of `E` (`snapAt`), with the array of the serving snapshot (`served`) and the assignments between the two, and every assignment since then has paid its
share. In the first period it is the first snapshot. -/
theorem run_job (hS : S.Good Φ) (a₀ : Arr) (hE : 1 ≤ E) (hp : (per a₀.length).val = E) (ht : (top a₀.length).val = Φ a₀.length) (ops : List (ℕ × Option ℤ)) :
    let W := run S per top a₀ ops
    ∃ m : Steps (S.St × Arr), W.job = (fun d => (d.work W.budget).val)^[W.age] (.defer m) ∧
      (ops.length < E ∧ m = pure ((S.build a₀).val, a₀) ∨
        ∃ log, m = renew S (opsApply a₀ (ops.take (served E ops))) log ∧ log.reverse = (ops.take (snapAt E ops)).drop (served E ops)) := by
  induction ops using List.reverseRecOn with
  | nil =>
    refine ⟨pure ((S.build a₀).val, a₀), ?_, Or.inl ⟨hE, rfl⟩⟩
    simp [run, build]
  | append_singleton ops o ih =>
    have I := run_inv hS a₀ hE hp ht ops
    have I' := run_inv hS a₀ hE hp ht (ops ++ [o])
    have hu := snapAt_le E ops
    have hs := (served_le E ops).trans hu
    have hb : (run S per top a₀ (ops ++ [o])).budget = (run S per top a₀ ops).budget := I'.budget.trans I.budget.symm
    rw [run_snoc] at hb ⊢
    have hm : (ops ++ [o]).length = ops.length + 1 := by simp
    rcases assign_parts hE (jobCost_le hE _ _) I o.1 o.2 with ⟨h1, -, h3, h4⟩ | ⟨h1, -, h3, h4⟩
    · obtain ⟨m, e, h⟩ := ih
      have e1 : snapAt E (ops ++ [o]) = snapAt E ops := by simp [snapAt, h1]
      have e2 : served E (ops ++ [o]) = served E ops := by simp [served, h1]
      refine ⟨m, ?_, ?_⟩
      · simp only [h3, h4, hb]
        rw [Function.iterate_succ_apply', ← e, I.budget]
      · rw [e1, e2, List.take_append_of_le_length hs, List.take_append_of_le_length hu]
        rcases h with ⟨h5, h6⟩ | h
        · left
          refine ⟨?_, h6⟩
          rw [Nat.div_eq_of_lt h5] at h1
          rw [hm]; exact (Nat.div_eq_zero_iff_lt hE).1 h1
        · exact Or.inr h
    · have e1 : served E (ops ++ [o]) = snapAt E ops := by simp [served, snapAt, h1]
      have e2 : snapAt E (ops ++ [o]) = (ops ++ [o]).length := by
        rcases period_step hE ops.length with ⟨-, h5, -⟩ | ⟨-, -, h5⟩
        · omega
        · have h6 := Nat.div_add_mod (ops ++ [o]).length E
          rw [hm, h5, Nat.mul_comm] at h6
          rw [snapAt, hm]; exact h6
      refine ⟨renew S (opsApply a₀ (ops.take (snapAt E ops))) ((o.1, o.2) :: (run S per top a₀ ops).log), by simp only [h3, h4, Function.iterate_zero, id],
        Or.inr ⟨_, by rw [e1, List.take_append_of_le_length hu], ?_⟩⟩
      rw [e1, e2, List.take_length, List.drop_append_of_le_length hu, List.reverse_cons, I.log]

/-! ### The theorem -/

theorem lists_small {n G : ℕ} {ro rn : List (ℕ × Option ℤ)} {L : Lists} (h : L.Inv n ro rn) (hG : L.gen = G) {B : ℕ} (hB : n ≤ B) : Words.lists B G L := by
  have t : ∀ {rs : List (ℕ × Option ℤ)} {i : ℕ}, i ∈ touched n rs → i ≤ B := fun hi => by
    have := (mem_touched.1 hi).1; omega
  refine ⟨fun x hx => t ((h.memOld x).1 hx), fun x hx => t ((h.memNew x).1 hx), fun s hs => ?_, hG.le⟩
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hs
  have h1 := h.le i (by rw [← h.size]; exact hi)
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi] at h1
  rw [← hG]; exact h1

/-- The same with any larger bounds: `B` for the snapshots, `C` for the steps, `P` for the period. `per`: how the period is chosen. -/
theorem stored_in (a₀ : Arr) {n E X B C P : ℕ} (hn : a₀.length = n) (hE : 1 ≤ E) {per : ℕ → Steps ℕ} (hp : (per n).val = E) (hB : 2 * n + 2 ≤ B) (hP : E ≤ P)
    (hC : (n + 1) * (Phi 149 n + 2) + 2 * E + 5 ≤ C) (ops : List (ℕ × Option ℤ)) (hX : ∀ o ∈ ops, o.1 ≤ X) :
    Words.state B X P (ops.length / E + 2) C (run corridor per (phiS 149) a₀ ops) := by
  subst hn
  have I := run_inv corridor_good a₀ hE hp (phiS_val 149 _) ops
  have G := run_gen corridor_good a₀ hE hp (phiS_val 149 _) ops
  have snap : ∀ m, Words.snap B (Alg.build (opsApply a₀ (ops.take m))).val := fun m => Alg.build_small _ (by rw [length_ops]; exact hB)
  generalize run corridor per (phiS 149) a₀ ops = W at I G ⊢
  refine ⟨by rw [I.inst]; exact snap _, lists_small I.lists G (by omega), fun o ho => ?_, ⟨?_, ?_⟩, I.period.le.trans hP, ?_, ?_⟩
  · have : o ∈ ops.drop (snapAt E ops) := by rw [← I.log]; exact List.mem_reverse.2 ho
    exact hX o (List.mem_of_mem_drop this)
  · have e : W.job.result.1 = (Alg.build (opsApply a₀ (ops.take (snapAt E ops)))).val := by rw [I.job.1]; rfl
    exact (congrArg (Words.snap B) e).mpr (snap _)
  · have := I.job.2
    unfold jobCost at this
    change W.job.unpaid ≤ _
    omega
  · rw [I.budget]; unfold share
    have := Nat.div_le_self ((a₀.length + 1) * (Phi 149 a₀.length + 2)) E
    omega
  · rw [I.age]; exact (Nat.mod_lt _ hE).le.trans hP

/-- **All numbers in the state between two operations**, where a job that is not finished counts by its result (header, "What this does not say"). `per`: how the period is chosen. -/
theorem stored_small (a₀ : Arr) {n E X : ℕ} (hn : a₀.length = n) (hE : 1 ≤ E) {per : ℕ → Steps ℕ} (hp : (per n).val = E) (ops : List (ℕ × Option ℤ)) (hX : ∀ o ∈ ops, o.1 ≤ X) :
    Words.state (2 * n + 2) X E (ops.length / E + 2) ((n + 1) * (Phi 149 n + 2) + 2 * E + 5) (run corridor per (phiS 149) a₀ ops) :=
  stored_in a₀ hn hE hp le_rfl le_rfl le_rfl ops hX

end RangeLIS.Corridor.Worst
