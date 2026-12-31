module

public import RangeLIS.Corridor.CostAnswerBase
public import RangeLIS.Corridor.ValAnswerProf
public import RangeLIS.Corridor.ValCertsCount
public import RangeLIS.Corridor.ValConvRuns
public import RangeLIS.Corridor.EditsGain

/-!
# How many intervals of starts stay open

* `breaks_pos`, `breaks_le_length`: two different values make a break; every break of the function shown separates two runs.
* `gain_breaks`: over all boxes of a batch the change of the weighted optimum has at most `4 d` breaks (`gainStmt`).
* `pot`: the breaks inside the intervals of a round. Halving does not increase it (`pot_next`).
* `open_le`: a round leaves at most `2 a d + 4 d` intervals open, so the next one has at most `(4 a + 8) d` (`next_le`).
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.W6

open Steps V6

/-! ### Breaks -/

theorem breaks_pos {f : ℕ → ℤ} {lo hi : ℕ} (h : lo ≤ hi) (hne : f hi ≠ f lo) : 1 ≤ breaks f lo hi := by
  induction h with
  | refl => exact absurd rfl hne
  | @step m hm ih =>
    by_cases e : f m = f lo
    · have h1 := V9.one_le_breaks (f := f) (x := m) (by rw [e]; exact hne.symm)
      have h2 := V9.breaks_add_le f (a := lo) (b := m) (c := m) (d := m + 1) hm le_rfl (Nat.le_succ _)
      exact h1.trans ((Nat.le_add_left _ _).trans h2)
    · have h2 := V9.breaks_add_le f (a := lo) (b := m) (c := m) (d := m + 1) hm le_rfl (Nat.le_succ _)
      exact (ih e).trans ((Nat.le_add_right _ _).trans h2)

theorem breaks_split (f : ℕ → ℤ) (a b c : ℕ) : breaks f a c ≤ breaks f a b + 1 + breaks f (b + 1) c := by
  unfold breaks
  have h : (Finset.Ico a c).filter (fun x => f x ≠ f (x + 1)) ⊆ ((Finset.Ico a b).filter (fun x => f x ≠ f (x + 1)) ∪ {b}) ∪
      (Finset.Ico (b + 1) c).filter (fun x => f x ≠ f (x + 1)) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton] at hx ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    rcases lt_trichotomy x b with h4 | h4 | h4
    · exact .inl (.inl ⟨⟨h1, h4⟩, h3⟩)
    · exact .inl (.inr h4)
    · exact .inr ⟨⟨h4, h2⟩, h3⟩
  refine (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
  exact (Finset.card_union_le _ _).trans (by simp)

theorem breaks_le_length : ∀ {rs : List Run} {f : ℕ → ℤ} {lo hi : ℕ}, Shows rs f lo hi → breaks f lo hi ≤ rs.length
  | [], _, _, _, h => h.1.elim
  | r :: l, f, lo, hi, ⟨h1, h2⟩ => by
    obtain ⟨a1, a2, a3, a4⟩ := V9.covers_cons h1
    have hc : breaks f lo r.hi = 0 := EditsAux.breaks_const (c := r.val) fun x b1 b2 => by
      rw [← h2 x b1 (b2.trans a3), V9.runAt_le b2]
    rcases a4 with ⟨rfl, rfl⟩ | ⟨-, a4⟩
    · rw [hc]; exact Nat.zero_le _
    · have ih := breaks_le_length (rs := l) (f := f) (lo := r.hi + 1) (hi := hi)
        ⟨a4, fun x b1 b2 => (V9.runAt_gt (by omega)).symm.trans (h2 x (by omega) b2)⟩
      have := breaks_split f lo r.hi hi
      rw [List.length_cons]; omega

/-! ### The change of the weighted optimum -/

variable {C : Type} {n : ℕ} {b : Block C} {v : View}

theorem gain_breaks (hf : Frame n b v) (rev : Bool) {qs : List Req} (h : ∀ q ∈ qs, ReqOK n q)
    (hs : (qs.map Req.box).Pairwise Box.Before) :
    (qs.map fun q => breaks (dg n v rev q) q.box.x0 q.box.x1).sum ≤ 4 * v.d := by
  obtain ⟨-, -, -, -, -, -, -, d, hd, he⟩ := factsStmt C n b v hf rev
  have g := gainStmt transferStmt concatStmt d _ _ he (qs.map fun q => (q.box, wt (v.next n rev) q)) (fun j hj => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
    exact (h q hq).1) (by rw [List.map_map]; exact hs)
  rw [List.map_map] at g
  exact (show _ ≤ 4 * d from g).trans (Nat.mul_le_mul_left 4 hd)

/-- The breaks inside the intervals of a round. -/
def pot (n : ℕ) (v : View) (rev : Bool) (qs : List Part) : ℕ :=
  (qs.map fun p => breaks (dg n v rev p.job.toReq) p.lo p.hi).sum

variable {rev : Bool}

/-- Halving loses the breaks between the halves and those of the closed intervals. -/
theorem pot_next {α : Type} (l : List (Part × α)) (h : ∀ t ∈ l, t.1.lo ≤ t.1.hi) :
    pot n v rev (l.flatMap fun t => [halfL t.1, halfR t.1]) ≤ (l.map fun t => breaks (dg n v rev t.1.job.toReq) t.1.lo t.1.hi).sum := by
  induction l with
  | nil => simp [pot]
  | cons t l ih =>
    have h1 := ih fun t ht => h t (by simp [ht])
    have h2 := h t (by simp)
    have h3 := V9.breaks_add_le (dg n v rev t.1.job.toReq) (a := t.1.lo) (b := (t.1.lo + t.1.hi) / 2) (c := (t.1.lo + t.1.hi) / 2 + 1)
      (d := t.1.hi) (by omega) (Nat.le_succ _) (by omega)
    simp only [pot, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      halfL, halfR] at h1 ⊢
    omega

/-- The next round of an interval list `qs` with answers `pv`. -/
def nextOf (l : List (Part × (Pane × Option ℤ))) : List Part :=
  (l.filter fun t => (partVal t).isNone).flatMap fun t => [halfL t.1, halfR t.1]

theorem length_flatMap_two {α β : Type} (f g : α → β) (l : List α) : (l.flatMap fun t => [f t, g t]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]; omega

theorem pot_nextOf {qs : List Part} {pv : List (Pane × Option ℤ)} (h : ∀ p ∈ qs, p.lo ≤ p.hi) (hl : qs.length = pv.length) :
    pot n v rev (nextOf (qs.zip pv)) ≤ pot n v rev qs := by
  refine (pot_next _ fun t ht => h _ (List.of_mem_zip (List.mem_filter.1 ht).1).1).trans ((sum_filter_le _ _ _).trans ?_)
  have e : (qs.zip pv).map (fun t => breaks (dg n v rev t.1.job.toReq) t.1.lo t.1.hi) =
      ((qs.zip pv).map Prod.fst).map fun p => breaks (dg n v rev p.job.toReq) p.lo p.hi := by rw [List.map_map]; rfl
  rw [e, List.map_fst_zip hl.le]; exact le_rfl

theorem nextOf_length (qs : List Part) (ps : List Pane) (os : List (Option ℤ)) :
    (nextOf (qs.zip (ps.zip os))).length ≤ 2 * os.count none := by
  rw [nextOf, length_flatMap_two]
  refine Nat.mul_le_mul_left 2 ?_
  have h1 : ((qs.zip (ps.zip os)).filter fun t => (partVal t).isNone).length ≤
      ((qs.zip (ps.zip os)).filter fun t => t.2.2.isNone).length := by
    refine (List.monotone_filter_right _ fun t ht => ?_).length_le
    rw [partVal] at ht
    split_ifs at ht with he
    · cases ht
    · simpa using ht
  have h2 := open_zip_le (fun t : Pane × Option ℤ => t.2.isNone) qs (ps.zip os)
  have h3 := open_zip_le (fun o : Option ℤ => o.isNone) ps os
  rw [← List.countP_eq_length_filter] at h3
  have h4 : os.countP Option.isNone = os.count none := by
    rw [List.count]; exact List.countP_congr fun o _ => by cases o <;> simp
  exact h1.trans (h2.trans (h3.trans h4.le))

/-- The panes with two different changes of the score have a break between their starts. -/
theorem splits_le {qs : List Part} {ps : List Pane} (h : ∀ p ∈ qs, p.lo ≤ p.hi)
    (hp : List.Forall₂ (V5.PaneOf n v rev) (qs.map ends) ps) : ps.countP V5.splits ≤ pot n v rev qs := by
  refine countP_forall₂_le (R := fun q p => q.lo ≤ q.hi ∧ V5.PaneOf n v rev (ends q) p) ?_ fun q p hqp hs => ?_
  · have := List.forall₂_map_left_iff.1 hp
    clear hp
    induction this with
    | nil => exact .nil
    | cons h0 _ ih => exact .cons ⟨h _ (by simp), h0⟩ (ih fun p hp => h p (by simp [hp]))
  · obtain ⟨h1, n0, n1, o0, o1⟩ := hqp
    refine breaks_pos h1 fun he => ?_
    simp only [V5.splits, Bool.not_eq_true', decide_eq_false_iff_not] at hs
    apply hs
    rw [n0.2.2, n1.2.2, o0.2.2, o1.2.2]
    exact he

end RangeLIS.Corridor.Alg.W6
