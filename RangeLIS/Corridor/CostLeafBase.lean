module

public import RangeLIS.Corridor.CostSpec
public import RangeLIS.Corridor.ValLeaf
public import RangeLIS.Corridor.ValFacts
public import RangeLIS.Corridor.ValConvRuns

/-!
# The steps at a leaf (1): reads, boxes, runs, and where the difference changes

* `leafDiff_cost`, `leafBox_cost`: one read is two static reads.
* `monoRuns_cost`, `choose_cost`: steps per run, for any function and any selector.
* `leafIs_word`: present minus snapshot changes between `z` and `z + 1` only if `z + 1` is one of at most `d` heights, the word that came or
  went. So the breaks over disjoint rows are at most `d` together (`sum_breaks_le`), whatever the starts are.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.W2

open Steps

/-! ### Sizes -/

theorem length_le_of_onGrid {n : ℕ} {w : Word} (h : OnGrid n w) : w.length ≤ n := by
  rw [← List.toFinset_card_of_nodup h.1]
  have h1 : w.toFinset ⊆ Finset.Icc 1 n := fun a ha => Finset.mem_Icc.2 (h.2 a (List.mem_toFinset.1 ha))
  simpa using Finset.card_le_card h1

theorem two_reads_le_sig (n : ℕ) : cF * lg n + cF * lg n ≤ sig n := by
  have h := lg_ge_two n
  have h1 : cF * (2 * lg n) ≤ cF * (lg n * lg n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
  calc cF * lg n + cF * lg n = cF * (2 * lg n) := by ring
    _ ≤ cF * (lg n * lg n) := h1
    _ = sig n := by rw [sig, pow_two]

theorem big_sig (n : ℕ) : 1200 ≤ sig n := by
  have h := lg_ge_two n
  have h1 := two_reads_le_sig n
  have h2 : 300 * 2 ≤ cF * lg n := Nat.mul_le_mul (by simp [cF]) h
  omega

variable {n : ℕ} {b : Leaf} {v : View}

/-! ### Reads and boxes -/

theorem leafDiff_cost (h : LeafIs n b v) (rev : Bool) (x z : ℕ) : (leafDiff b rev x z).cost ≤ sig n + 1 := by
  have g : OnGrid n v.old := V0.onGrid_sublist h.1.grid ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
  have l1 := length_le_of_onGrid (V0.onGrid_dirW h.1.gridNew rev)
  have l2 := length_le_of_onGrid (V0.onGrid_dirW g rev)
  have c1 := (kerAt_cost (dirW n rev v.new) x z).trans (Nat.mul_le_mul_left cF (lg_le_lg l1))
  have c2 := (kerAt_cost (dirW n rev v.old) x z).trans (Nat.mul_le_mul_left cF (lg_le_lg l2))
  have c3 := two_reads_le_sig n
  simp only [leafDiff, cost_bind, cost_tick, cost_pure]
  rw [h.2.2 rev, h.1.ker rev]
  omega

theorem leafBox_cost (h : LeafIs n b v) (rev : Bool) (q : Box) : (leafBox b rev q).cost ≤ 2 * sig n + 3 := by
  have h1 := leafDiff_cost h rev q.x0 q.z1
  have h2 := leafDiff_cost h rev q.x1 q.z0
  simp only [leafBox, cost_bind, cost_tick, cost_ite, cost_pure]
  split_ifs <;> omega

/-! ### Runs -/

/-- `monoRuns` pays one value and one search for every run that it returns. -/
theorem monoRuns_cost (f : ℕ → Steps ℤ) {c k hi : ℕ} (hf : ∀ x, (f x).cost ≤ c) (hk : hi < 2 ^ k) : ∀ fuel lo,
    (monoRuns f fuel lo hi).cost ≤ (c + 2 + k * (c + 1)) * (monoRuns f fuel lo hi).val.length + 1
  | 0, lo => by simp [monoRuns]
  | fuel + 1, lo => by
    by_cases h : hi ≤ lo
    · simp [monoRuns, h]
    · have h1 := (TreeAlg.Store.searchS_aux (fun t => do let u ← f t; return decide (u ≠ (f lo).val)) c k (lo + 1) hi
        (fun i _ _ => by simpa using hf i) (by omega)).2
      have h2 := hf lo
      have h3 := monoRuns_cost f hf hk fuel
        (TreeAlg.searchS (fun t => do let u ← f t; return decide (u ≠ (f lo).val)) (lo + 1) hi).val
      have h4 : c + 2 + k * (c + 1) = c + 1 + (k * (c + 1) + 1) := by omega
      generalize k * (c + 1) = s at h1 h3 h4 ⊢
      simp only [monoRuns, cost_bind, cost_tick, val_bind, val_pure, cost_pure, h, ite_false, List.length_cons]
      rw [Nat.mul_succ]
      omega

/-- `choose` asks the selector once for every run. -/
theorem choose_cost (S : Split) (a : Ask) {c : ℕ} (h : ∀ lo hi, (a.job.best S a.x lo hi).cost ≤ c) : ∀ rs : List Run,
    (choose S a rs).cost ≤ (c + 1) * rs.length + 1
  | [] => by simp [choose]
  | r :: rs => by
    have h1 := h r.lo r.hi
    have h2 := choose_cost S a h rs
    simp only [choose, cost_bind, cost_tick, cost_pure, List.length_cons, Nat.mul_succ]
    omega

/-! ### Where the difference changes -/

theorem T_succ_of_not_mem {w : Word} {z : ℕ} (h : z + 1 ∉ w) (x : ℕ) : T w x (z + 1) = T w x z := by
  unfold T
  rw [List.filter_congr fun a ha => ?_]
  have : a ≠ z + 1 := fun e => h (e ▸ ha)
  rw [decide_eq_decide]
  omega

/-- The word that came or went: the difference changes only at its heights. -/
theorem leafIs_word (h : LeafIs n b v) (rev : Bool) : ∃ W : Word, W.length ≤ v.d ∧
    ∀ x z, v.C n rev x z - v.C₀ n rev x z ≠ v.C n rev x (z + 1) - v.C₀ n rev x (z + 1) → z + 1 ∈ W := by
  obtain ⟨hf, ⟨w, w', hk, h1⟩, _⟩ := h
  have e : v.old = w := by simp [View.old, hk]
  have e' : v.new = w' := by simp [View.new, hk]
  have hd := hf.diff
  simp only [View.C, View.C₀]
  rw [e, e'] at hd ⊢
  obtain ⟨m, m1, m2, m3⟩ := hd
  rcases h1 with rfl | rfl | ⟨_, rfl⟩
  · refine ⟨dirW n rev w', ?_, fun x z hne => ?_⟩
    · rw [List.sublist_nil.1 m1] at m3
      rw [V0.length_dirW]; simpa using m3
    · by_contra hc
      exact hne (by simp [V2.dirW_nil, T_nil, T_succ_of_not_mem hc])
  · refine ⟨dirW n rev w, ?_, fun x z hne => ?_⟩
    · rw [List.sublist_nil.1 m2] at m3
      rw [V0.length_dirW]; simpa using m3
    · by_contra hc
      exact hne (by simp [V2.dirW_nil, T_nil, T_succ_of_not_mem hc])
  · exact ⟨[], Nat.zero_le _, fun x z hne => absurd (by simp) hne⟩

/-- The breaks of a function that changes only at the heights of `W`. -/
theorem breaks_le_countP {f : ℕ → ℤ} {W : Word} (h : ∀ z, f z ≠ f (z + 1) → z + 1 ∈ W) (lo hi : ℕ) :
    breaks f lo hi ≤ W.countP fun a => decide (lo < a ∧ a ≤ hi) := by
  unfold breaks
  rw [List.countP_eq_length_filter]
  refine le_trans ?_ (List.toFinset_card_le _)
  refine Finset.card_le_card_of_injOn (· + 1) (fun z hz => ?_) fun a _ b _ hab => Nat.succ_injective hab
  simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hz
  simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq]
  exact ⟨h z hz.2, by omega, by omega⟩

/-- Disjoint intervals share the heights. -/
theorem sum_countP_le (W : Word) : ∀ (is : List (ℕ × ℕ)) (c : ℕ), (∀ i ∈ is, c ≤ i.1 ∧ i.1 ≤ i.2) → (is.Pairwise fun i j => i.2 ≤ j.1) →
    (is.map fun i => W.countP fun a => decide (i.1 < a ∧ a ≤ i.2)).sum ≤ W.countP fun a => decide (c < a)
  | [], _, _, _ => by simp
  | i :: is, c, h1, h2 => by
    have h3 := sum_countP_le W is i.2
      (fun j hj => ⟨(List.pairwise_cons.1 h2).1 j hj, (h1 j (List.mem_cons_of_mem _ hj)).2⟩) (List.pairwise_cons.1 h2).2
    have h4 := h1 i (by simp)
    have h5 : (W.countP fun a => decide (i.1 < a ∧ a ≤ i.2)) + (W.countP fun a => decide (i.2 < a)) ≤
        W.countP fun a => decide (c < a) := by
      clear h3
      induction W with
      | nil => simp
      | cons a W ih =>
        simp only [List.countP_cons, decide_eq_true_eq]
        split_ifs <;> omega
    simp only [List.map_cons, List.sum_cons]
    omega

end RangeLIS.Corridor.Alg.W2
