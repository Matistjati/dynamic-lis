module

public import RangeLIS.Corridor.WrapInv

/-!
# The wrapper: exact answers, steps and memory

`Wrap.good`: for a structure `S` for one snapshot that costs `(n + 1) Φ n` to make and `(1 + e) Φ n` for a query with `e` changed cells
(`SnapAlg.Good`), the dynamic structure of `Corridor/WrapDefs.lean` with the period `E`. No hypothesis on `Φ`, no logarithm: the list of the changed
cells is kept with an array of marks instead of a search tree.
-/

@[expose] public section

namespace RangeLIS.Corridor.Wrap

open Steps

variable {S : SnapAlg} {per : ℕ → Steps ℕ} {n E : ℕ} {Φ : ℕ → ℕ}

/-! ### One operation -/

/-- The list has as many cells as were touched. -/
theorem Inv.length {s : Arr} {rs : List (ℕ × Option ℤ)} {W : State S} (h : Inv E s rs W) :
    W.dirty.length = (touched s.length rs).card := by
  rw [← List.toFinset_card_of_nodup h.nodup]
  congr 1
  ext i
  rw [List.mem_toFinset, h.mem]

theorem query_good (hS : S.Good Φ) {s : Arr} {rs : List (ℕ × Option ℤ)} {W : State S} (h : Inv E s rs W) (l r : ℕ) :
    (query S W l r).val = rangeLis (opsApply s rs) l r ∧
    (query S W l r).cost ≤ (1 + (touched s.length rs).card) * (Φ s.length + 2) := by
  have hm : (W.dirty.map fun x => (x, W.arr.getD x none)).map Prod.fst = W.dirty := by
    rw [List.map_map]; exact List.map_id _
  have hin : ∀ i ∈ W.dirty, i < s.length := fun i hi => (mem_touched.1 ((h.mem i).1 hi)).1
  obtain ⟨h1, h2⟩ := (hS s).2 (W.dirty.map fun x => (x, W.arr.getD x none)) (by rw [hm]; exact h.nodup)
    (fun c hc => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc; exact hin i hi) l r
  have hp : opsApply s (W.dirty.map fun x => (x, W.arr.getD x none)) = opsApply s rs := by
    rw [h.arr]
    refine patch _ _ (length_ops _ _) _ fun i hi hD => (ops_other i rs s fun h3 => hD ?_).symm
    exact (h.mem i).2 (mem_touched.2 ⟨hi, h3⟩)
  rw [List.length_map, h.length] at h2
  constructor
  · simp only [query, val_bind, val_mapL, h.inst]; rw [h1, hp]
  · simp only [query, cost_bind, cost_tick, cost_mapL, val_mapL, h.inst, h.length]
    rw [Nat.mul_add]; omega

theorem build_cost (hS : S.Good Φ) (a : Arr) :
    (build S per a).cost ≤ (a.length + 1) * (Φ a.length + 3) + 1 + (per a.length).cost := by
  have := (hS a).1
  simp only [build, cost_bind, cost_tick, cost_toArrayL, val_toArrayL, List.size_toArray, noMarks_cost, cost_pure]
  rw [Nat.mul_add _ (Φ a.length)]; omega

/-- Three steps, unless a new snapshot is taken. -/
theorem assign_cost (hS : S.Good Φ) {s : Arr} {rs : List (ℕ × Option ℤ)} {W : State S} (h : Inv E s rs W) (x : ℕ) (v : Option ℤ) :
    (assign S W x v).cost ≤ if rs.length + 1 < E then 3 else (s.length + 1) * (Φ s.length + 3) + 2 := by
  have hA : W.arr.setIfInBounds x v = (opsApply s (rs ++ [(x, v)])).toArray := by rw [h.arr, ops_snoc]; simp
  have hc : (W.age + 1 < W.period) = (rs.length + 1 < E) := by rw [h.age, h.period]
  unfold assign
  simp only [hc]
  by_cases h1 : rs.length + 1 < E
  · by_cases h2 : W.mark.getD x true = true <;> simp [h1, h2]
  · have h3 := (hS (opsApply s (rs ++ [(x, v)]))).1
    rw [length_ops] at h3
    simp only [h1, ite_false, cost_bind, cost_pure, cost_tick, cost_writeA, val_writeA, hA, Renew.cells_all, noMarks_cost]
    rw [(Renew.cells_spec _ _ _).2, List.size_toArray, length_ops, Nat.mul_add _ (Φ s.length)]
    omega

/-- The assignment after `ops`: a new snapshot at every multiple of the period only. -/
theorem run_assign_cost (hS : S.Good Φ) (a₀ : Arr) (hE : 1 ≤ E) (hp : (per a₀.length).val = E) (ops : List (ℕ × Option ℤ)) (x : ℕ)
    (v : Option ℤ) : (assign S (run S per a₀ ops) x v).cost ≤
      if ops.length % E + 1 < E then 3 else (a₀.length + 1) * (Φ a₀.length + 3) + 2 := by
  have := assign_cost hS (run_inv (S := S) a₀ hE hp ops) x v
  rwa [length_drop_snapAt, length_ops] at this

/-! ### The book -/

theorem booked_snoc (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (o : ℕ × Option ℤ) :
    booked S per a₀ (ops ++ [o]) = book S (booked S per a₀ ops) o := by simp [booked, List.foldl_append]

/-- The book is about the structure itself. -/
theorem booked_fst (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : (booked S per a₀ ops).1 = run S per a₀ ops := by
  induction ops using List.reverseRecOn with
  | nil => rfl
  | append_singleton ops o ih => rw [booked_snoc, run_snoc, ← ih]; rfl

theorem total_snoc (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (o : ℕ × Option ℤ) :
    total S per a₀ (ops ++ [o]) = total S per a₀ ops + (assign S (run S per a₀ ops) o.1 o.2).cost := by
  rw [← booked_fst, total, booked_snoc]; rfl

theorem memory_snoc (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (o : ℕ × Option ℤ) :
    memory S per a₀ (ops ++ [o]) = if (assign S (run S per a₀ ops) o.1 o.2).val.age = 0
      then (assign S (run S per a₀ ops) o.1 o.2).cost
      else memory S per a₀ ops + (assign S (run S per a₀ ops) o.1 o.2).cost := by
  rw [← booked_fst, memory, booked_snoc]; rfl

/-- **All assignments**: three steps each and one build for every `E` of them. -/
theorem total_le (hS : S.Good Φ) (a₀ : Arr) (hE : 1 ≤ E) (hp : (per a₀.length).val = E) (ops : List (ℕ × Option ℤ)) :
    total S per a₀ ops ≤ 3 * ops.length + ops.length / E * ((a₀.length + 1) * (Φ a₀.length + 3)) := by
  induction ops using List.reverseRecOn with
  | nil => exact Nat.zero_le _
  | append_singleton ops o ih =>
    have h1 := run_assign_cost hS a₀ hE hp ops o.1 o.2
    rw [total_snoc, List.length_append, List.length_singleton]
    rcases period_step hE ops.length with ⟨h2, h3, -⟩ | ⟨h2, h3, -⟩
    · rw [ite_eq_left h2] at h1; rw [h3]; omega
    · rw [ite_eq_right h2] at h1; rw [h3, Nat.add_mul, Nat.one_mul]; omega

/-- **Memory**: one build and three steps for every assignment since. -/
theorem memory_le (hS : S.Good Φ) (a₀ : Arr) (hE : 1 ≤ E) (hp : (per a₀.length).val = E) (ops : List (ℕ × Option ℤ)) :
    memory S per a₀ ops ≤
      (a₀.length + 1) * (Φ a₀.length + 3) + 2 + (per a₀.length).cost + 3 * (ops.length % E) := by
  induction ops using List.reverseRecOn with
  | nil =>
    have := build_cost (per := per) hS a₀
    change (build S per a₀).cost ≤ _
    omega
  | append_singleton ops o ih =>
    have h1 := run_assign_cost hS a₀ hE hp ops o.1 o.2
    have h4 := (run_inv (S := S) a₀ hE hp (ops ++ [o])).age
    rw [length_drop_snapAt, run_snoc] at h4
    rw [memory_snoc, h4]
    have h5 : (ops ++ [o]).length = ops.length + 1 := by simp
    rw [h5]
    rcases period_step hE ops.length with ⟨h2, -, h3⟩ | ⟨h2, -, h3⟩
    · rw [ite_eq_left h2] at h1; rw [h3, ite_eq_right (Nat.succ_ne_zero _)]; omega
    · rw [ite_eq_right h2] at h1; rw [h3, ite_eq_left rfl]; omega

/-! ### Together -/

theorem changed_lt (hE : 1 ≤ E) (n : ℕ) (ops : List (ℕ × Option ℤ)) : changed E n ops < E :=
  (card_touched_le _ _).trans_lt (by rw [length_drop_snapAt]; exact Nat.mod_lt _ hE)

/-- `m / E` builds, spread over `m` assignments. -/
theorem spread (hE : 1 ≤ E) (m n f : ℕ) : 3 * m + m / E * ((n + 1) * (f + 3)) ≤ m * ((n / E + 1) * (f + 6)) := by
  have h1 : n + 1 ≤ E * (n / E + 1) := by
    have := Nat.lt_div_mul_add hE (a := n)
    rw [Nat.mul_add, Nat.mul_comm]; omega
  have h2 : m / E * E ≤ m := Nat.div_mul_le_self _ _
  calc 3 * m + m / E * ((n + 1) * (f + 3)) ≤ 3 * m + m / E * ((E * (n / E + 1)) * (f + 3)) := by gcongr
    _ = 3 * m + m / E * E * ((n / E + 1) * (f + 3)) := by ring
    _ ≤ 3 * m + m * ((n / E + 1) * (f + 3)) := by gcongr
    _ = m * (3 + (n / E + 1) * (f + 3)) := by ring
    _ ≤ m * ((n / E + 1) * (f + 6)) := by
      refine Nat.mul_le_mul_left _ ?_
      have h3 : (n / E + 1) * (f + 6) = (n / E + 1) * (f + 3) + (n / E + 1) * 3 := by ring
      have h4 : 1 ≤ n / E + 1 := Nat.le_add_left 1 _
      generalize n / E + 1 = q at *
      omega

/-- **The dynamic structure**, for every period `E ≥ 1` (`per` computes it from the number of cells), every initial array of `n` cells and any
assignments `ops`: exact answers; steps for a query, for preprocessing, for all assignments together, for one more; memory. -/
theorem good (hS : S.Good Φ) (a₀ : Arr) {n : ℕ} (hn : a₀.length = n) (hE : 1 ≤ E) (hp : (per n).val = E) (hp' : (per n).cost ≤ 3 * (n + 1))
    (ops : List (ℕ × Option ℤ)) :
    (∀ l r, (query S (run S per a₀ ops) l r).val = rangeLis (opsApply a₀ ops) l r ∧
      (query S (run S per a₀ ops) l r).cost ≤ (1 + changed E n ops) * (Φ n + 2)) ∧
    changed E n ops < E ∧
    (build S per a₀).cost ≤ (n + 1) * (Φ n + 7) ∧
    total S per a₀ ops ≤ ops.length * ((n / E + 1) * (Φ n + 6)) ∧
    (∀ x v, (assign S (run S per a₀ ops) x v).cost ≤
      if (ops.length + 1) % E = 0 then (n + 1) * (Φ n + 5) else 3) ∧
    memory S per a₀ ops ≤ (n + 1) * (Φ n + 8) + 3 * E := by
  subst hn
  have hI := run_inv (S := S) a₀ hE hp ops
  refine ⟨fun l r => ?_, changed_lt hE _ _, ?_, (total_le hS a₀ hE hp ops).trans (spread hE _ _ _), fun x v => ?_, ?_⟩
  · have := query_good hS hI l r
    rw [← ops_append, List.take_append_drop, length_ops] at this
    exact this
  · refine (build_cost hS a₀).trans ?_
    simp only [Nat.mul_add] at *; omega
  · refine (run_assign_cost hS a₀ hE hp ops x v).trans ?_
    rcases period_step hE ops.length with ⟨h2, -, h3⟩ | ⟨h2, -, h3⟩
    · rw [ite_eq_left h2, h3, ite_eq_right (Nat.succ_ne_zero _)]
    · rw [ite_eq_right h2, h3, ite_eq_left rfl]; simp only [Nat.mul_add]; omega
  · refine (memory_le hS a₀ hE hp ops).trans ?_
    have := Nat.mod_lt ops.length hE
    simp only [Nat.mul_add] at *; omega

/-! ### The two periods -/

theorem fixed_val (E n : ℕ) : (fixed E n).val = E := rfl

theorem fixed_cost (E n : ℕ) : (fixed E n).cost ≤ 3 * (n + 1) := Nat.zero_le _

theorem rootPer_val (n : ℕ) : (rootPer n).val = Nat.sqrt n + 1 := by simp [rootPer, SqrtAlg.rootS_val]

theorem rootPer_cost (n : ℕ) : (rootPer n).cost ≤ 3 * (n + 1) := by
  have h1 := SqrtAlg.rootS_cost n
  have h2 : Nat.log 2 (n + 1) < n + 1 := Nat.log_lt_self 2 (by omega)
  simp only [rootPer, cost_bind, cost_tick, cost_pure]
  omega

end RangeLIS.Corridor.Wrap
