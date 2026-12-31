module

public import RangeLIS.Corridor.CostSpec
public import RangeLIS.Corridor.TransferJoin

/-!
# The steps of the helpers

Passes over lists, lists of runs, binary searches on the grid, and the static questions to the structures of a block. `mapL` and
`traverseL` are in `CostModel.lean` (`cost_mapL`, `cost_traverseL`, `cost_traverseL_le`).
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.W1

open Steps

variable {α β B C : Type}

/-! ### Passes over lists -/

theorem zipL_cost : ∀ (l : List α) (l' : List β), (zipL l l').cost = min l.length l'.length + 1
  | [], _ => by simp [zipL]
  | _ :: _, [] => by simp [zipL]
  | x :: l, y :: l' => by simp only [zipL, cost_bind, cost_tick, cost_pure, zipL_cost l l', List.length_cons]; omega

theorem zipL_val : ∀ (l : List α) (l' : List β), (zipL l l').val = l.zip l'
  | [], _ => by simp [zipL]
  | _ :: _, [] => by simp [zipL]
  | x :: l, y :: l' => by simp [zipL, zipL_val l l']

theorem revGo_val : ∀ (l acc : List α), (revGo l acc).val = l.reverse ++ acc
  | [], _ => rfl
  | x :: l, acc => by simp [revGo, revGo_val l]

theorem revGo_cost : ∀ (l acc : List α), (revGo l acc).cost = l.length + 1
  | [], _ => rfl
  | x :: l, acc => by simp only [revGo, cost_bind, cost_tick, revGo_cost l, List.length_cons]; omega

theorem revL_val (l : List α) : (revL l).val = l.reverse := by simp [revL, revGo_val]

theorem revL_cost (l : List α) : (revL l).cost = l.length + 1 := revGo_cost l []

theorem kidsD_cost (b : Node B) (rev : Bool) : (kidsD b rev).cost ≤ b.body.length + 1 := by
  cases rev
  · exact Nat.zero_le _
  · exact (revL_cost _).le

theorem lastL_cost : ∀ (x : α) (l : List α), (lastL x l).cost = l.length + 1
  | _, [] => rfl
  | _, y :: l => by simp only [lastL, cost_bind, cost_tick, lastL_cost y l, List.length_cons]; omega

theorem fill_cost (x : α) : ∀ (l : List (Option α)) (s : List α), (fill x l s).cost = l.length + 1
  | [], _ => rfl
  | some a :: l, s => by simp only [fill, cost_bind, cost_tick, cost_pure, fill_cost x l s, List.length_cons]; omega
  | none :: l, a :: s => by simp only [fill, cost_bind, cost_tick, cost_pure, fill_cost x l s, List.length_cons]; omega
  | none :: l, [] => by simp only [fill, cost_bind, cost_tick, cost_pure, fill_cost x l [], List.length_cons]; omega

/-- A pass whose calls have different bounds. -/
theorem traverseL_cost_sum (f : α → Steps β) (w : α → ℕ) (l : List α) (h : ∀ x ∈ l, (f x).cost ≤ w x) :
    (traverseL f l).cost ≤ (l.map w).sum + l.length + 1 := by
  rw [cost_traverseL]
  have := List.sum_le_sum h
  omega

/-! ### Binary search -/

private theorem searchS_le (P : ℕ → Steps Bool) (hi : ℕ) : ∀ k lo hi' : ℕ, hi' ≤ hi → hi' - lo ≤ k →
    (TreeAlg.searchS P lo hi').val ≤ hi := by
  intro k
  induction k with
  | zero =>
    intro lo hi' h1 h2
    rw [TreeAlg.searchS]
    simpa [show ¬ lo < hi' by omega] using h1
  | succ k ih =>
    intro lo hi' h1 h2
    rw [TreeAlg.searchS]
    by_cases h : lo < hi'
    · simp only [h, dite_true, val_bind, val_ite]
      split_ifs
      · exact ih _ _ (by omega) (by omega)
      · exact ih _ _ h1 (by omega)
    · simpa [h] using h1

/-- The search ends inside. -/
theorem searchS_val_le (P : ℕ → Steps Bool) (lo hi : ℕ) : (TreeAlg.searchS P lo hi).val ≤ hi :=
  searchS_le P hi _ lo hi le_rfl le_rfl

/-- A search on the grid `0, …, n`: `lg n` tests. -/
theorem searchS_cost {P : ℕ → Steps Bool} {lo hi n c : ℕ} (hn : hi ≤ lo + (n + 2)) (hc : ∀ i, lo ≤ i → i < hi → (P i).cost ≤ c) :
    (TreeAlg.searchS P lo hi).cost ≤ lg n * (c + 1) + 1 := by
  have h := (TreeAlg.searchS_spec P lo hi c (n + 2) hc (by omega)).2
  exact h

/-! ### Lists of runs -/

theorem joinRuns_cost : ∀ l : List Run, (joinRuns l).cost = l.length + 1
  | [] => rfl
  | r :: l => by simp only [joinRuns, cost_bind, cost_tick, cost_pure, joinRuns_cost l, List.length_cons]; omega

theorem plusRuns_bound : ∀ (N : ℕ) (as bs : List Run), as.length + bs.length ≤ N →
    (plusRuns as bs).cost = (plusRuns as bs).val.length + 1 ∧ (plusRuns as bs).val.length ≤ as.length + bs.length := by
  intro N
  induction N with
  | zero =>
    intro as bs hN
    obtain rfl : as = [] := List.length_eq_zero_iff.1 (by omega)
    rw [plusRuns]
    · exact ⟨rfl, Nat.zero_le _⟩
    · intros; simp_all
  | succ N ih =>
    intro as bs hN
    cases as with
    | nil =>
      rw [plusRuns]
      · exact ⟨rfl, Nat.zero_le _⟩
      · intros; simp_all
    | cons a as =>
      cases bs with
      | nil =>
        rw [plusRuns]
        · exact ⟨rfl, Nat.zero_le _⟩
        · intros; simp_all
      | cons b bs =>
        simp only [List.length_cons] at hN
        have h1 := ih as (b :: bs) (by simp only [List.length_cons]; omega)
        have h2 := ih (a :: as) bs (by simp only [List.length_cons]; omega)
        have h3 := ih as bs (by omega)
        simp only [List.length_cons] at h1 h2
        rw [plusRuns]
        simp only [val_bind, val_ite, val_pure, cost_bind, cost_ite, cost_tick, cost_pure]
        split_ifs <;> simp only [List.length_cons] <;> omega

theorem plusRuns_length (as bs : List Run) : (plusRuns as bs).val.length ≤ as.length + bs.length := (plusRuns_bound _ as bs le_rfl).2

theorem plusRuns_cost (as bs : List Run) : (plusRuns as bs).cost ≤ as.length + bs.length + 1 := by
  have := plusRuns_bound _ as bs le_rfl
  omega

/-- One search for every run of the answer. -/
theorem monoRuns_cost {f : ℕ → Steps ℤ} {c n hi : ℕ} (hc : ∀ i, (f i).cost ≤ c) (hn : hi ≤ n + 2) : ∀ fuel lo : ℕ,
    (monoRuns f fuel lo hi).cost ≤ (monoRuns f fuel lo hi).val.length * ((lg n + 1) * (c + 1) + 1) + 1
  | 0, _ => by simp [monoRuns]
  | fuel + 1, lo => by
    rw [monoRuns]
    by_cases h : hi ≤ lo
    · simp [h]
    · simp only [h, ite_false, cost_bind, cost_tick, cost_pure, val_bind, val_pure, List.length_cons]
      have h1 := hc lo
      have h2 : (TreeAlg.searchS (fun t => do let u ← f t; return decide (u ≠ (f lo).val)) (lo + 1) hi).cost ≤ lg n * (c + 1) + 1 :=
        searchS_cost (by omega) fun i _ _ => by simpa using hc i
      have h3 := monoRuns_cost hc hn fuel (TreeAlg.searchS (fun t => do let u ← f t; return decide (u ≠ (f lo).val)) (lo + 1) hi).val
      rw [Nat.add_mul _ 1, Nat.one_mul, Nat.add_mul (lg n) 1, Nat.one_mul]
      rw [Nat.add_mul (lg n) 1, Nat.one_mul] at h3
      omega

/-! ### Questions to the static structures -/

theorem onGrid_length {n : ℕ} {w : Word} (h : OnGrid n w) : w.length ≤ n := by
  rw [← List.toFinset_card_of_nodup h.1]
  refine (Finset.card_le_card (t := Finset.Icc 1 n) fun x hx => Finset.mem_Icc.2 (h.2 x (List.mem_toFinset.1 hx))).trans ?_
  simp

/-- A question is much more than a descent. -/
theorem sig_ge (n : ℕ) : 600 * lg n ≤ sig n ∧ 1200 ≤ sig n := by
  have h := lg_ge_two n
  have h1 : 2 * lg n ≤ lg n * lg n := Nat.mul_le_mul_right _ h
  unfold sig cF
  rw [pow_two]
  omega

theorem split_cost {n : ℕ} {u w : Word} (h : OnGrid n (u ++ w)) (x y lo hi : ℕ) :
    (splitBest (splitBuild u w).val x y lo hi).cost ≤ sig n := by
  refine (splitBest_cost u w x y lo hi).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (lg_le_lg ?_) 2))
  have := onGrid_length h
  rwa [List.length_append] at this

theorem ker_cost {n : ℕ} {w : Word} (h : w.length ≤ n) (x z : ℕ) : (kerAt (kerBuild w).val x z).cost ≤ sig n := by
  refine (kerAt_cost w x z).trans (Nat.mul_le_mul_left _ ((lg_le_lg h).trans ?_))
  exact Nat.le_self_pow (by omega) _

/-! ### The structures of a block -/

theorem onGrid_sublist {n : ℕ} {w w' : Word} (h : OnGrid n w) (hs : w'.Sublist w) : OnGrid n w' :=
  ⟨h.1.sublist hs, fun x hx => h.2 x (hs.subset hx)⟩

theorem onGrid_flip {n : ℕ} {w : Word} (h : OnGrid n w) : OnGrid n (flip n w) := by
  constructor
  · exact nodup_flip h.2 h.1
  · intro x hx
    simp only [flip, List.mem_reverse, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have := h.2 y hy
    omega

theorem onGrid_dirW {n : ℕ} {w : Word} (h : OnGrid n w) (rev : Bool) : OnGrid n (dirW n rev w) := by
  cases rev
  · exact h
  · exact onGrid_flip h

variable {n : ℕ} {b : Block C} {v : View}

/-- In every direction the snapshot word of a block and the word that follows are on the grid together. -/
theorem frame_grid (h : Frame n b v) (rev : Bool) : OnGrid n (dirW n rev v.old ++ v.next n rev) := by
  have hg := h.grid
  cases rev
  · exact onGrid_sublist hg (by rw [List.append_assoc]; exact List.sublist_append_right _ _)
  · have h1 := onGrid_flip (onGrid_sublist hg (List.sublist_append_left (v.pre ++ v.old) v.post))
    simpa [dirW, View.next, flip] using h1

theorem frame_split_cost (h : Frame n b v) (rev : Bool) (x y lo hi : ℕ) : (splitBest (b.selD rev) x y lo hi).cost ≤ sig n := by
  rw [h.sel rev]
  exact split_cost (frame_grid h rev) x y lo hi

theorem frame_ker_cost (h : Frame n b v) (rev : Bool) (x z : ℕ) : (kerAt (b.kerD rev) x z).cost ≤ sig n := by
  rw [h.ker rev]
  exact ker_cost (onGrid_length (onGrid_sublist (frame_grid h rev) (List.sublist_append_left _ _))) x z

end RangeLIS.Corridor.Alg.W1
