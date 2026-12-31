module

public import RangeLIS.Corridor.WorstLists

/-!
# The worst-case variant: what the state is after any assignments

`run_inv`: with the period `E`, after the assignments `ops`, the serving snapshot is the array after the first `served E ops` of them, and the job for
the array after the first `Wrap.snapAt E ops` (the last multiple of `E`) is paid as far as the assignments since then can pay it. At the next
multiple of `E` it is finished: `E` shares are enough (`jobCost_le`).
-/

@[expose] public section

namespace RangeLIS.Corridor.Worst

open Steps Wrap

/-! ### The job -/

theorem replay_spec (a : Arr) : ∀ log : List (ℕ × Option ℤ),
    (replay log a.toArray).val = (opsApply a log.reverse).toArray ∧ (replay log a.toArray).cost = 2 * log.length + 1
  | [] => ⟨rfl, rfl⟩
  | (x, v) :: log => by
    obtain ⟨h1, h2⟩ := replay_spec a log
    simp only [replay, val_bind, cost_bind, cost_tick, val_writeA, cost_writeA, h1, h2, List.reverse_cons, ops_snoc, List.length_cons]
    exact ⟨by simp, by omega⟩

variable {S : SnapAlg} {Φ : ℕ → ℕ}

theorem renew_val (a : Arr) (log : List (ℕ × Option ℤ)) :
    (renew S a log).val = ((S.build (opsApply a log.reverse)).val, opsApply a log.reverse) := by
  simp only [renew, val_bind, val_toArrayL, (replay_spec a log).1, Renew.cells_all, val_pure]

/-- A bound for the steps of a job, for `n` cells, the period `E` and `S` made in `(n + 1) f` steps. -/
def jobCost (n E f : ℕ) : ℕ := (n + 1) * (f + 2) + 2 * E + 2

theorem renew_cost (hS : S.Good Φ) (a : Arr) (log : List (ℕ × Option ℤ)) :
    (renew S a log).cost ≤ jobCost a.length log.length (Φ a.length) := by
  have h1 := (hS (opsApply a log.reverse)).1
  have h2 := Renew.cells_all (opsApply a log.reverse)
  rw [length_ops] at h1
  rw [List.size_toArray, length_ops] at h2
  simp only [renew, cost_bind, cost_tick, cost_toArrayL, val_toArrayL, (replay_spec a log).1, (replay_spec a log).2, cost_pure,
    List.size_toArray, length_ops, h2, (Renew.cells_spec _ _ _).2, jobCost]
  rw [Nat.mul_add]; omega

/-- **`E` shares pay for a job.** -/
theorem jobCost_le {E : ℕ} (hE : 1 ≤ E) (n f : ℕ) : jobCost n E f ≤ E * share n E f := by
  have h1 := Nat.lt_div_mul_add hE (a := (n + 1) * (f + 2))
  unfold jobCost share
  generalize (n + 1) * (f + 2) = X at *
  rw [Nat.mul_add, Nat.mul_comm E]; omega

/-! ### The state -/

/-- What holds after the assignments `ops` to `a₀`, if every assignment pays `k` steps. -/
structure Inv (Φ : ℕ → ℕ) (E k : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (W : State S) : Prop where
  inst : W.inst = (S.build (opsApply a₀ (ops.take (served E ops)))).val
  arr : W.arr = (opsApply a₀ ops).toArray
  lists : W.lists.Inv a₀.length (ops.drop (served E ops)) (ops.drop (snapAt E ops))
  log : W.log.reverse = ops.drop (snapAt E ops)
  job : W.job.Within ((S.build (opsApply a₀ (ops.take (snapAt E ops)))).val, opsApply a₀ (ops.take (snapAt E ops)))
    (jobCost a₀.length E (Φ a₀.length) - ops.length % E * k)
  period : W.period = E
  budget : W.budget = k
  age : W.age = ops.length % E

variable {E k : ℕ} {a₀ : Arr} {per top : ℕ → Steps ℕ}

theorem inv_build (Φ : ℕ → ℕ) (a₀ : Arr) (hp : (per a₀.length).val = E) (ht : (top a₀.length).val = Φ a₀.length) :
    Inv Φ E (share a₀.length E (Φ a₀.length)) a₀ [] (build S per top a₀).val := by
  have hs : (build S per top a₀).val = ⟨(S.build a₀).val, a₀.toArray, ⟨[], [], (List.replicate a₀.length 0).toArray, 2⟩, [],
      .defer (pure ((S.build a₀).val, a₀)), E, share a₀.length E (Φ a₀.length), 0⟩ := by
    simp [build, hp, ht]
  rw [hs]
  refine ⟨by simp [opsApply], rfl, by simpa using Lists.inv_fresh a₀.length, by simp, ?_, rfl, rfl, by simp⟩
  simpa [opsApply] using Later.within_defer (pure ((S.build a₀).val, a₀)) (Nat.zero_le (jobCost a₀.length E (Φ a₀.length)))

theorem served_le (E : ℕ) (ops : List (ℕ × Option ℤ)) : served E ops ≤ snapAt E ops := Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem snapAt_le (E : ℕ) (ops : List (ℕ × Option ℤ)) : snapAt E ops ≤ ops.length := Nat.div_mul_le_self _ _

/-- One assignment. -/
theorem inv_assign (hS : S.Good Φ) (hE : 1 ≤ E) (hk : jobCost a₀.length E (Φ a₀.length) ≤ E * k) {ops : List (ℕ × Option ℤ)} {W : State S}
    (h : Inv Φ E k a₀ ops W) (x : ℕ) (v : Option ℤ) : Inv Φ E k a₀ (ops ++ [(x, v)]) (assign S W x v).val := by
  have hA : W.arr.setIfInBounds x v = (opsApply a₀ (ops ++ [(x, v)])).toArray := by rw [h.arr, ops_snoc]; simp
  have hu := snapAt_le E ops
  have ht := (served_le E ops).trans hu
  have hL := h.lists.touch x v
  have hJ := h.job.work k
  have hm : (ops ++ [(x, v)]).length = ops.length + 1 := by simp
  have hlog : ((x, v) :: W.log).reverse = ops.drop (snapAt E ops) ++ [(x, v)] := by rw [List.reverse_cons, h.log]
  unfold assign
  simp only [val_bind, val_writeA, hA, h.period, h.budget, h.age]
  rcases period_step hE ops.length with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · -- within the period
    have e1 : snapAt E (ops ++ [(x, v)]) = snapAt E ops := by simp [snapAt, h2]
    have e2 : served E (ops ++ [(x, v)]) = served E ops := by simp [served, h2]
    simp only [h1, ite_true, val_pure]
    refine ⟨?_, rfl, ?_, ?_, ?_, rfl, rfl, by rw [hm, h3]⟩
    · rw [e2, List.take_append_of_le_length ht]; exact h.inst
    · rw [e1, e2, List.drop_append_of_le_length ht, List.drop_append_of_le_length hu]; exact hL
    · rw [e1, List.drop_append_of_le_length hu]; exact hlog
    · rw [e1, List.take_append_of_le_length hu, hm, h3, Nat.add_mul, Nat.one_mul, ← Nat.sub_sub]; exact hJ
  · -- the job is finished
    have h4 := Nat.mod_lt ops.length hE
    have hd : jobCost a₀.length E (Φ a₀.length) - ops.length % E * k - k = 0 := by
      have h5 : ops.length % E * k + k = E * k := by rw [← Nat.succ_mul]; congr 1; omega
      omega
    have e1 : snapAt E (ops ++ [(x, v)]) = (ops ++ [(x, v)]).length := by
      have h6 := Nat.div_add_mod (ops ++ [(x, v)]).length E
      rw [hm, h3, Nat.mul_comm] at h6
      rw [snapAt, hm]; exact h6
    have e2 : served E (ops ++ [(x, v)]) = snapAt E ops := by simp [served, snapAt, h2]
    have hll : ((x, v) :: W.log).length = E := by
      have h6 := congrArg List.length h.log
      rw [List.length_reverse, length_drop_snapAt] at h6
      rw [List.length_cons, h6]; omega
    have hv := renew_val (S := S) (opsApply a₀ (ops.take (snapAt E ops))) ((x, v) :: W.log)
    have hc := renew_cost hS (opsApply a₀ (ops.take (snapAt E ops))) ((x, v) :: W.log)
    rw [hlog, ← ops_append, ← List.append_assoc, List.take_append_drop] at hv
    rw [hll, length_ops] at hc
    simp only [h1, ite_false, hJ.take hd, val_pure]
    refine ⟨?_, rfl, ?_, ?_, ?_, rfl, rfl, by rw [hm, h3]⟩
    · rw [e2, List.take_append_of_le_length hu]
    · rw [e1, e2, List.drop_append_of_le_length hu, List.drop_length]; exact hL.turn
    · rw [e1, List.drop_length]; rfl
    · rw [e1, List.take_length, hm, h3, Nat.zero_mul, Nat.sub_zero, ← hv]; exact Later.within_defer _ hc

theorem run_snoc (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (o : ℕ × Option ℤ) :
    run S per top a₀ (ops ++ [o]) = (assign S (run S per top a₀ ops) o.1 o.2).val := by simp [run, List.foldl_append]

/-- **The state after `ops`.** -/
theorem run_inv (hS : S.Good Φ) (a₀ : Arr) (hE : 1 ≤ E) (hp : (per a₀.length).val = E) (ht : (top a₀.length).val = Φ a₀.length)
    (ops : List (ℕ × Option ℤ)) : Inv Φ E (share a₀.length E (Φ a₀.length)) a₀ ops (run S per top a₀ ops) := by
  induction ops using List.reverseRecOn with
  | nil => exact inv_build Φ a₀ hp ht
  | append_singleton ops o ih => rw [run_snoc]; exact inv_assign hS hE (jobCost_le hE _ _) ih o.1 o.2

end RangeLIS.Corridor.Worst
