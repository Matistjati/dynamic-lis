import RangeLIS.Machine.SafeBuild

/-!
# Word-size conditions (7): preprocessing, the background job, the assignment

The final theorems of this part, about the programs `buildT`, `renewT`, `assignT` (`RecWorst.lean`), which are `Worst.build`, `Worst.renew`, `Worst.assign` for the
instance `corridor`. `n`: the number of cells, `E`: the period, `Φ = Phi 149 n`, `L`: the word length, `lim`: the largest number of steps that is counted.

| Theorem | Conditions |
|---|---|
| `buildT_safe` | `(n + 1) (Φ + 2) + 5 ≤ 2 ^ (L - 1)`; if the period is computed also `(n + 1)² ≤ 2 ^ (L - 1)` |
| `renewT_safe` | `(n + 1) (Φ + 2) ≤ 2 ^ (L - 1)`, for any list of assignments |
| `orderT_safe` | the job is ordered, for an array of `n` cells and at most `E` assignments: `(n + 1) (Φ + 2) + 2 E + 5 ≤ lim`; this contains `cost of the job ≤ lim` |
| `assignT_safe` | the state after **any** list `ops` of assignments to any array of `n` cells: `(n + 1) (Φ + 2) + 2 E + 5 ≤ lim`, and `|ops| / E + 3 ≤ 2 ^ (L - 1)` |

`lim ≤ 2 ^ (L - 1)` is a part of every `Setting`, so the first condition of `assignT_safe` bounds a number of steps and the numbers at once. The last condition is needed: the
structure counts its periods. There is no condition on the values and the positions: that they fit is asked where they are encoded, not here.

NOT said here: that the cost of the operation itself is at most `lim` (it is a separate hypothesis of the theorems about programs); anything about queries.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps RangeLIS.Corridor RangeLIS.Corridor.Worst C.RangeLIS C.RangeLIS.Steps C.RangeLIS.Corridor C.RangeLIS.Corridor.Worst

variable {σ : Setting}

/-- **Preprocessing.** -/
theorem buildT_safe {o : Option ℕ} {a : _root_.RangeLIS.Arr} (h : (a.length + 1) * (Phi 149 a.length + 2) + 5 ≤ 2 ^ (σ.L - 1))
    (h' : o = none → (a.length + 1) * (a.length + 1) ≤ 2 ^ (σ.L - 1)) : C.RangeLIS.Machine.buildT.Safe σ o a := by
  have hz := size_toArrayL a
  have h1 : a.length + Phi 149 a.length + 2 ≤ (a.length + 1) * (Phi 149 a.length + 2) := by nlinarith
  refine ⟨?_, ?_, build_safe (by omega), ?_, ?_⟩
  · rintro _ rfl; rw [hz]; exact perOf_safe h'
  · rintro _ rfl; rw [hz]; exact phiS_safe (by omega) (by omega)
  · rintro _ _; exact Nat.zero_le _
  · rintro _ rfl E _ _ rfl; rw [hz, phiS_val]; exact share_safe h

theorem cells_safe {A : Array (Option ℤ)} {i k : ℕ} (h : i + k ≤ 2 ^ (σ.L - 1)) : C.RangeLIS.Renew.cells.Safe σ A i k := by
  refine ⟨fun _ i k => i + k ≤ 2 ^ (σ.L - 1), h, fun _ i k h => ⟨?_, ?_⟩⟩
  · rintro q rfl; omega
  · rintro q rfl; exact Setting.nat (by omega)

/-- **The background job.** -/
theorem renewT_safe {a : _root_.RangeLIS.Arr} (log : List (ℕ × Option ℤ)) (h : (a.length + 1) * (Phi 149 a.length + 2) ≤ 2 ^ (σ.L - 1)) :
    C.RangeLIS.Machine.renewT.Safe σ a log := by
  have e : (Worst.replay log (toArrayL a).val).val = (opsApply a log.reverse).toArray := (Worst.replay_spec a log).1
  have hl : (opsApply a log.reverse).length = a.length := Wrap.length_ops _ _
  have h1 : a.length ≤ (a.length + 1) * (Phi 149 a.length + 2) := by nlinarith
  refine ⟨?_, ?_⟩
  · rintro _ rfl _ rfl
    exact cells_safe (by rw [e, List.size_toArray, hl]; omega)
  · rintro _ rfl _ rfl _ rfl
    rw [e, _root_.RangeLIS.Renew.cells_all]
    exact build_safe (by rw [hl]; exact h)

/-- **The job is ordered**: its numbers fit, and its cost is below the limit. `log`: the at most `E` assignments of the last period. -/
theorem orderT_safe {a : _root_.RangeLIS.Arr} {n E : ℕ} {log : List (ℕ × Option ℤ)} (ha : a.length = n) (hl : log.length ≤ E)
    (h : (n + 1) * (Phi 149 n + 2) + 2 * E + 5 ≤ σ.lim) : C.RangeLIS.Machine.orderT.Safe σ a log := by
  subst ha
  have lim := σ.lim_le
  have h3 := renew_cost corridor_good a log
  rw [jobCost, renew_eq] at h3
  exact ⟨renewT_safe log (by omega), by omega⟩

/-- An assignment in a state that satisfies the invariant of `Corridor/WorstInv.lean`. -/
theorem assignT_safe_of {a₀ : _root_.RangeLIS.Arr} {n E : ℕ} {ops : List (ℕ × Option ℤ)} {W : WState} (hn : a₀.length = n) (hE : 1 ≤ E)
    (I : Inv (Phi 149) E (share n E (Phi 149 n)) a₀ ops W.to) (G : W.lists.gen = ops.length / E + 2)
    (h : (n + 1) * (Phi 149 n + 2) + 2 * E + 5 ≤ σ.lim) (hs : ops.length / E + 3 ≤ 2 ^ (σ.L - 1)) (x : ℕ) (v : Option ℤ) :
    C.RangeLIS.Machine.assignT.Safe σ W x v := by
  subst hn
  have lim := σ.lim_le
  have h1 := Nat.div_le_self ((a₀.length + 1) * (Phi 149 a₀.length + 2)) E
  have h2 : ops.length % E < E := Nat.mod_lt _ hE
  have ha : W.age = ops.length % E := I.age
  have hb : W.budget = share a₀.length E (Phi 149 a₀.length) := I.budget
  have hj : W.job.result.2.length = a₀.length := by
    have e : W.job.result = _ := I.job.1
    rw [e]; exact Wrap.length_ops _ _
  have hl : W.log.length = ops.length % E := by
    have e : W.log.reverse = _ := I.log
    rw [← List.length_reverse, e, Wrap.length_drop_snapAt]
  have hg : (W.lists.touch x).val.gen = W.lists.gen := by
    simp only [Worst.Lists.touch, val_ite, val_bind, val_pure]; split_ifs <;> rfl
  -- what the job returns, if it returns something
  have hy : ∀ y, (if W.age + 1 < W.period then none else (Later.work W.budget W.job).val.take?) = some y → y.2.length = a₀.length := by
    intro y e
    split_ifs at e
    unfold Later.take? at e
    split_ifs at e
    rw [← Option.some.inj e]; exact hj
  refine ⟨?_, ?_, Setting.nat (by omega), fun _ _ _ => Setting.nat (by omega), ?_, ?_⟩
  · -- a stamp is at most the number of the period
    rintro _ rfl _
    have h3 : W.lists.stamp.getD x W.lists.gen ≤ W.lists.gen := by
      by_cases hx : x < a₀.length
      · exact I.lists.le x hx
      · have hs : W.lists.stamp.size = a₀.length := I.lists.size
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; exact le_rfl
    exact Setting.nat (by omega)
  · rw [hb, share]; omega
  · rintro _ rfl _ _ _ _ _ _ _
    exact Setting.nat (by rw [hg]; omega)
  · rintro _ rfl _ rfl _ e s y rfl
    exact orderT_safe (hy _ e) (by rw [List.length_cons, hl]; omega) h

/-- **An assignment after any sequence of assignments.** `o`: the period is given (`some E`) or computed (`none`). -/
theorem assignT_safe {a₀ : _root_.RangeLIS.Arr} {n E : ℕ} {o : Option ℕ} (hn : a₀.length = n) (hE : 1 ≤ E) (ho : (perOf o n).val = E)
    (ops : List (ℕ × Option ℤ)) (h : (n + 1) * (Phi 149 n + 2) + 2 * E + 5 ≤ σ.lim) (hs : ops.length / E + 3 ≤ 2 ^ (σ.L - 1)) (x : ℕ) (v : Option ℤ) :
    C.RangeLIS.Machine.assignT.Safe σ (WState.of (Worst.run corridor (perOf o) (Worst.phiS 149) a₀ ops)) x v := by
  subst hn
  exact assignT_safe_of rfl hE (run_inv corridor_good a₀ hE ho (phiS_val 149 _) ops) (run_gen corridor_good a₀ hE ho (phiS_val 149 _) ops) h hs x v

end RangeLIS.Machine
