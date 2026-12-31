module

public import RangeLIS.Corridor.WorstInv

/-!
# The worst-case variant: exact answers, steps and memory

`Worst.good`: for a structure `S` for one snapshot that costs `(n + 1) Φ n` to make and `(1 + e) Φ n` for a query with `e` changed cells
(`SnapAlg.Good`), the dynamic structure of `Corridor/WorstDefs.lean` with the period `E`. Every assignment takes at most `(⌊n/E⌋ + 1)(Φ n + 11)`
steps. No hypothesis on `Φ`, except that the structure can compute `Φ n` (`top`).
-/

@[expose] public section

namespace RangeLIS.Corridor.Worst

open Steps Wrap

variable {S : SnapAlg} {per top : ℕ → Steps ℕ} {n E k : ℕ} {Φ : ℕ → ℕ} {a₀ : Arr} {ops : List (ℕ × Option ℤ)} {W : State S}

/-! ### One operation -/

theorem Inv.length_old (h : Inv Φ E k a₀ ops W) : W.lists.old.length = changed E a₀.length ops := by
  rw [← List.toFinset_card_of_nodup h.lists.nodupOld]
  congr 1
  ext i
  rw [List.mem_toFinset, h.lists.memOld]

theorem query_good (hS : S.Good Φ) (h : Inv Φ E k a₀ ops W) (l r : ℕ) :
    (query S W l r).val = rangeLis (opsApply a₀ ops) l r ∧
    (query S W l r).cost ≤ (1 + changed E a₀.length ops) * (Φ a₀.length + 2) := by
  set s := opsApply a₀ (ops.take (served E ops)) with hs
  have hn : s.length = a₀.length := length_ops _ _
  have hi : W.inst = (S.build s).val := h.inst
  have hm : (W.lists.old.map fun x => (x, W.arr.getD x none)).map Prod.fst = W.lists.old := by
    rw [List.map_map]; exact List.map_id _
  have hin : ∀ i ∈ W.lists.old, i < s.length := fun i hi => by rw [hn]; exact (mem_touched.1 ((h.lists.memOld i).1 hi)).1
  obtain ⟨h1, h2⟩ := (hS s).2 (W.lists.old.map fun x => (x, W.arr.getD x none)) (by rw [hm]; exact h.lists.nodupOld)
    (fun c hc => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc; exact hin i hi) l r
  have hp : opsApply s (W.lists.old.map fun x => (x, W.arr.getD x none)) = opsApply a₀ ops := by
    have e : opsApply a₀ ops = opsApply s (ops.drop (served E ops)) := by rw [hs, ← ops_append, List.take_append_drop]
    rw [h.arr, e]
    refine patch _ _ (length_ops _ _) _ fun i hi hD => (ops_other i _ s fun h3 => hD ?_).symm
    exact (h.lists.memOld i).2 (mem_touched.2 ⟨hn ▸ hi, h3⟩)
  rw [List.length_map, h.length_old, hn] at h2
  constructor
  · simp only [query, val_bind, val_mapL, hi]; rw [h1, hp]
  · simp only [query, cost_bind, cost_tick, cost_mapL, val_mapL, hi, h.length_old]
    rw [Nat.mul_add]; omega

/-- The budget and four steps, whatever the state is. -/
theorem assign_cost (W : State S) (x : ℕ) (v : Option ℤ) : (assign S W x v).cost ≤ W.budget + 4 := by
  have h1 := Lists.touch_cost W.lists x
  have h2 := Later.work_cost W.budget W.job
  unfold assign
  simp only [cost_bind, cost_tick, cost_writeA]
  split <;> simp only [cost_pure] <;> omega

theorem share_le (hE : 1 ≤ E) (n f : ℕ) : share n E f + 4 ≤ (n / E + 1) * (f + 11) := by
  have h1 : n + 1 ≤ E * (n / E + 1) := by
    have := Nat.lt_div_mul_add hE (a := n)
    rw [Nat.mul_add, Nat.mul_comm]; omega
  have h2 : (n + 1) * (f + 2) / E ≤ (n / E + 1) * (f + 2) := by
    refine Nat.div_le_of_le_mul ?_
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h1
  have h3 : (n / E + 1) * (f + 11) = (n / E + 1) * (f + 2) + (n / E + 1) * 9 := by ring
  have h4 : 1 ≤ n / E + 1 := Nat.le_add_left 1 _
  unfold share
  generalize n / E + 1 = q at *
  omega

theorem build_cost (hS : S.Good Φ) (a : Arr) :
    (build S per top a).cost ≤ (a.length + 1) * (Φ a.length + 3) + 1 + (per a.length).cost + (top a.length).cost := by
  have := (hS a).1
  simp only [build, cost_bind, cost_tick, cost_toArrayL, val_toArrayL, List.size_toArray, cost_replicateL, val_replicateL,
    List.length_replicate, cost_pure]
  rw [Nat.mul_add _ (Φ a.length)]; omega

/-! ### Together -/

theorem age_lt (hE : 1 ≤ E) (ops : List (ℕ × Option ℤ)) : ops.length < served E ops + 2 * E := by
  have h1 := Nat.div_add_mod ops.length E
  have h2 := Nat.mod_lt ops.length hE
  unfold served
  rw [Nat.mul_comm] at h1
  rcases Nat.eq_zero_or_pos (ops.length / E) with h3 | h3
  · rw [h3] at h1 ⊢; omega
  · have h4 : ops.length / E * E = (ops.length / E - 1) * E + E := by
      rw [← Nat.succ_mul]; congr 1; omega
    omega

theorem changed_lt (hE : 1 ≤ E) (n : ℕ) (ops : List (ℕ × Option ℤ)) : changed E n ops < 2 * E :=
  (card_touched_le _ _).trans_lt (by have := age_lt hE ops; rw [List.length_drop]; omega)

theorem changed_le (E n : ℕ) (ops : List (ℕ × Option ℤ)) : changed E n ops ≤ n := card_touched_le' _ _

/-- **The dynamic structure**, for every period `E ≥ 1` (`per` computes it from the number of cells, `top` computes `Φ n`), every initial array of `n`
cells and any assignments `ops`: exact answers; steps for a query, for preprocessing, for one more assignment, each in the worst case; memory. -/
theorem good (hS : S.Good Φ) (a₀ : Arr) {n : ℕ} (hn : a₀.length = n) (hE : 1 ≤ E) (hp : (per n).val = E) (hp' : (per n).cost ≤ 3 * (n + 1))
    (ht : (top n).val = Φ n) (ht' : (top n).cost ≤ (n + 1) * (2 * Φ n + 10)) (ops : List (ℕ × Option ℤ)) :
    (∀ l r, (query S (run S per top a₀ ops) l r).val = rangeLis (opsApply a₀ ops) l r ∧
      (query S (run S per top a₀ ops) l r).cost ≤ (1 + changed E n ops) * (Φ n + 2)) ∧
    changed E n ops < 2 * E ∧
    (build S per top a₀).cost ≤ (n + 1) * (3 * Φ n + 17) ∧
    (∀ x v, (assign S (run S per top a₀ ops) x v).cost ≤ (n / E + 1) * (Φ n + 11)) ∧
    memory S per top a₀ ops ≤ (n + E + 1) * (5 * Φ n + 39) := by
  subst hn
  have hI := fun ops => run_inv (S := S) hS a₀ hE hp ht ops
  have hA : ∀ ops x v, (assign S (run S per top a₀ ops) x v).cost ≤ (a₀.length / E + 1) * (Φ a₀.length + 11) := fun ops x v =>
    (assign_cost _ x v).trans (by rw [(hI ops).budget]; exact share_le hE _ _)
  have hB : (build S per top a₀).cost ≤ (a₀.length + 1) * (3 * Φ a₀.length + 17) := by
    refine (build_cost hS a₀).trans ?_
    have e1 : (a₀.length + 1) * (3 * Φ a₀.length + 17) =
      (a₀.length + 1) * (Φ a₀.length + 3) + (a₀.length + 1) * (2 * Φ a₀.length + 10) + 4 * (a₀.length + 1) := by ring
    omega
  refine ⟨query_good hS (hI ops), changed_lt hE _ _, hB, hA ops, ?_⟩
  have hM : ∑ i ∈ Finset.Ico (served E ops) ops.length, stepsOf S per top a₀ ops i ≤
      2 * E * ((a₀.length / E + 1) * (Φ a₀.length + 11)) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hA _ _ _).trans ?_
    rw [Nat.card_Ico, smul_eq_mul]
    have := age_lt hE ops
    exact Nat.mul_le_mul_right _ (by omega)
  have h1 : E * (a₀.length / E + 1) ≤ a₀.length + E + 1 := by
    have := Nat.div_mul_le_self a₀.length E
    rw [Nat.mul_add, Nat.mul_comm]; omega
  calc memory S per top a₀ ops ≤ (a₀.length + 1) * (3 * Φ a₀.length + 17) + 2 * E * ((a₀.length / E + 1) * (Φ a₀.length + 11)) := by
        unfold memory; rw [hp]; exact Nat.add_le_add hB hM
    _ = (a₀.length + 1) * (3 * Φ a₀.length + 17) + E * (a₀.length / E + 1) * (2 * Φ a₀.length + 22) := by ring
    _ ≤ (a₀.length + E + 1) * (3 * Φ a₀.length + 17) + (a₀.length + E + 1) * (2 * Φ a₀.length + 22) := by gcongr; omega
    _ = _ := by ring

end RangeLIS.Corridor.Worst
