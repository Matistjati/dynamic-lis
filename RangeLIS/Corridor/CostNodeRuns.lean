module

public import RangeLIS.Corridor.CostJobBase
public import RangeLIS.Corridor.ValSweep
public import RangeLIS.Corridor.EditsRuns

/-!
# The runs of all lanes at one boundary

`lanes_runs`: at every boundary the lanes of a depth hold together at most one run for every lane and two for every edit. Every run gives the
pair (start of the lane, height of the run); the pairs of all lanes increase in both coordinates, neighbouring runs of a lane have
different values, and the values are changes of one transfer (`RunsStmt`). `prefix_edits` counts the edits of the first children; it needs
that the words of every child differ by its number of edits (`KidDiff`), which `NodeIs` does not say.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.W3

open Steps V4

/-! ### Changes along a list -/

/-- The number of neighbours with different values. -/
def chg : List ℤ → ℕ
  | a :: b :: l => (if a ≠ b then 1 else 0) + chg (b :: l)
  | _ => 0

theorem length_le_chg : ∀ {l : List ℤ}, l.IsChain (· ≠ ·) → l.length ≤ chg l + 1
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    have := length_le_chg h.2
    simp only [chg, List.length_cons, h.1, ne_eq, not_false_eq_true, ite_true] at this ⊢
    omega

theorem chg_append : ∀ l l' : List ℤ, chg l + chg l' ≤ chg (l ++ l')
  | [], l' => by simp [chg]
  | [a], l' => by
    cases l' with
    | nil => simp [chg]
    | cons b l' => simp [chg]
  | a :: b :: l, l' => by
    have := chg_append (b :: l) l'
    simp only [chg, List.cons_append] at this ⊢
    omega

theorem breaks_sum (f : ℕ → ℤ) (N : ℕ) : breaks f 0 N = ∑ i ∈ Finset.range N, if f i ≠ f (i + 1) then 1 else 0 := by
  rw [breaks, Finset.card_filter, Finset.range_eq_Ico]

theorem breaks_refl (f : ℕ → ℤ) (N : ℕ) : breaks (fun i => f (N - i)) 0 N = breaks f 0 N := by
  rw [breaks_sum, breaks_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  have e1 : N - (N - 1 - i) = i + 1 := by omega
  have e2 : N - (N - 1 - i + 1) = i := by omega
  simp only [e1, e2, ne_comm]

theorem chg_eq : ∀ l : List ℤ, chg l = breaks (fun i => l.getD i 0) 0 (l.length - 1)
  | [] => by simp [chg, breaks]
  | [_] => by simp [chg, breaks]
  | a :: b :: l => by
    have h := chg_eq (b :: l)
    rw [breaks_sum] at h ⊢
    have e : (a :: b :: l).length - 1 = (b :: l).length - 1 + 1 := by simp
    rw [e, Finset.sum_range_succ', chg, h, Nat.add_comm]
    simp

/-- Along pairs that decrease in both coordinates the difference changes at most twice per edit. -/
theorem chg_edits {d : ℕ} {w w' : Word} (E : Edits d w w') {l : List (ℕ × ℕ)} (hl : l.Pairwise fun p q => q.1 ≤ p.1 ∧ q.2 ≤ p.2) :
    chg (l.map fun p => T w' p.1 p.2 - T w p.1 p.2) ≤ 2 * d := by
  rcases Nat.eq_zero_or_pos l.length with h0 | h0
  · rw [List.length_eq_zero_iff.1 h0]; exact Nat.zero_le _
  have h := runsStmt transferStmt concatStmt d w w' E (l.length - 1) (fun i => (l.getD (l.length - 1 - i) (0, 0)).1)
    (fun i => (l.getD (l.length - 1 - i) (0, 0)).2) fun i hi => by
      have h1 : l.length - 1 - (i + 1) < l.length := by omega
      have h2 : l.length - 1 - i < l.length := by omega
      simp only [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
      exact List.pairwise_iff_getElem.1 hl _ _ h1 h2 (by omega)
  rw [breaks_refl (fun i => T w' (l.getD i (0, 0)).1 (l.getD i (0, 0)).2 - T w (l.getD i (0, 0)).1 (l.getD i (0, 0)).2)] at h
  rw [chg_eq, List.length_map]
  refine le_of_eq_of_le ?_ h
  rw [breaks_sum, breaks_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  have h1 : i < l.length := by omega
  have h2 : i + 1 < l.length := by omega
  simp [List.getD, h1, h2]

/-! ### The edits of the first children -/

/-- The words of every child differ by its number of edits. -/
def KidDiff {B : Type} (S : B → View → Prop) : Prop := ∀ c u, S c u → Diff u.d u.old u.new

theorem diff_mono {d d' : ℕ} {w w' : Word} (h : Diff d w w') (hd : d ≤ d') : Diff d' w w' := by
  obtain ⟨m, h1, h2, h3⟩ := h
  exact ⟨m, h1, h2, h3.trans hd⟩

theorem diff_append {d d' : ℕ} {u u' w w' : Word} (h : Diff d u u') (h' : Diff d' w w') : Diff (d + d') (u ++ w) (u' ++ w') := by
  obtain ⟨m, h1, h2, h3⟩ := h
  obtain ⟨m', h1', h2', h3'⟩ := h'
  refine ⟨m ++ m', h1.append h1', h2.append h2', ?_⟩
  have := h1.length_le; have := h2.length_le; have := h1'.length_le; have := h2'.length_le
  simp only [List.length_append]
  omega

theorem diff_flatMap (f g : View → Word) : ∀ us : List View, (∀ u ∈ us, Diff u.d (f u) (g u)) →
    Diff (us.map View.d).sum (us.flatMap f) (us.flatMap g)
  | [], _ => ⟨[], by simp, by simp, by simp⟩
  | u :: us, h => by
    have h1 := diff_append (h u (by simp)) (diff_flatMap f g us fun x hx => h x (by simp [hx]))
    simpa using h1

section
variable {B : Type} {n : ℕ} {S : B → View → Prop} {b : Node B} {v : View}

/-- The children in a direction with what they stand for, in both descriptions, and the sum of their edits. -/
theorem kids_all (N : NodeIs n S b v) (rev : Bool) : ∃ us : List View, List.Forall₂ S (kidsD b rev).val us ∧
    (us.map View.d).sum = v.d ∧ us.length = v.k ∧ (∀ t (h : t < us.length), KidOK n v rev t us[t]) ∧
    v.dirKids n rev = us.map fun u => (dirW n rev u.old, dirW n rev u.new) := by
  obtain ⟨F, us, h1, h2, h3, h4⟩ := N
  -- the same node over the views themselves
  let b' : Node View := ⟨b.cnt, b.d, b.ker, b.kerR, b.sel, b.selR, us⟩
  have N' : NodeIs n (fun u u' : View => u = u') b' v :=
    ⟨⟨F.ker, F.sel, F.d, F.grid, F.gridNew, F.diff, F.kids⟩, us, List.forall₂_same.2 fun _ _ => rfl, h2, h3, h4⟩
  obtain ⟨k1, k2⟩ := kidsStmt View n _ b' v N' rev
  refine ⟨(kidsD b' rev).val, ?_, ?_, k1, fun t h => ?_, ?_⟩
  · rw [V0.val_kidsD, V0.val_kidsD]
    cases rev
    · exact h1
    · exact List.rel_reverse h1
  · rw [V0.val_kidsD]
    cases rev
    · exact h3
    · simp only [ite_true, List.map_reverse, List.sum_reverse]; exact h3
  · obtain ⟨u, e, -, -, h5⟩ := k2 t h
    rw [e]; exact h5
  · rw [V0.val_kidsD]
    cases rev
    · simp only [View.dirKids, h2, dirW]; rfl
    · simp only [View.dirKids, h2, dirW, ite_true, List.map_map, List.map_reverse]; rfl

/-- At most `v.d` edits make the first `t` present words from the first `t` snapshot words. -/
theorem prefix_edits (hS : KidDiff S) (N : NodeIs n S b v) (rev : Bool) (t : ℕ) :
    ∃ e ≤ v.d, Edits e (((v.dirKids n rev).take t).flatMap Prod.fst) (((v.dirKids n rev).take t).flatMap Prod.snd) := by
  have F : Frame n b v := N.1
  obtain ⟨us, h1, h2, -, -, h3⟩ := kids_all N rev
  have hold : OnGrid n v.old := W1.onGrid_sublist F.grid ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
  have hd : ∀ f : Word × Word → Word, (((v.dirKids n rev).take t).flatMap f).Sublist ((v.dirKids n rev).flatMap f) := fun f => by
    rw [List.flatMap_def, List.flatMap_def]
    exact ((List.take_sublist t _).map f).flatten
  have g := diff_flatMap (fun u => dirW n rev u.old) (fun u => dirW n rev u.new) (us.take t) fun u hu => by
    obtain ⟨c, -, hc⟩ := F₂.mem h1 u (List.mem_of_mem_take hu)
    exact V0.diff_dirW (hS c u hc) n rev
  have hsum : ((us.take t).map View.d).sum ≤ v.d := by
    rw [← h2]
    exact ((List.take_sublist t us).map View.d).sum_le_sum fun _ _ => Nat.zero_le _
  refine V0.edits_of_diff (diff_mono ?_ hsum) ?_ ?_
  · rw [h3, ← List.map_take, List.flatMap_map, List.flatMap_map]; exact g
  · exact (V0.dirKids_fst v n rev ▸ (W1.onGrid_dirW hold rev).1 : ((v.dirKids n rev).flatMap Prod.fst).Nodup).sublist (hd _)
  · exact (V0.dirKids_snd v n rev ▸ (W1.onGrid_dirW F.gridNew rev).1 : ((v.dirKids n rev).flatMap Prod.snd).Nodup).sublist (hd _)

end

/-! ### The lanes -/

theorem covers_sorted : ∀ {rs : List Run} {lo hi : ℕ}, Covers rs lo hi → rs.Pairwise fun r s => r.lo ≤ s.lo
  | [_], _, _, _ => List.pairwise_singleton _ _
  | r :: s :: l, lo, hi, h => by
    obtain ⟨h1, h2, h3⟩ := h
    refine List.pairwise_cons.2 ⟨fun q hq => ?_, covers_sorted h3⟩
    have := ((covers_mem h3).1 q hq).1
    omega

variable {n : ℕ} {v : View} {rev : Bool} {t : ℕ}

/-- The pairs of a lane. -/
def lanePts (n : ℕ) (L : Lane) : List (ℕ × ℕ) := L.runs.map fun r => (L.ask.x, n - r.lo)

theorem lanes_length (f : ℕ × ℕ → ℤ) : ∀ ls : List Lane, (∀ L ∈ ls, L.runs.IsChain fun r s => r.val ≠ s.val) →
    (∀ L ∈ ls, ∀ r ∈ L.runs, f (L.ask.x, n - r.lo) = r.val) →
    (ls.map fun L => L.runs.length).sum ≤ ls.length + chg ((ls.flatMap (lanePts n)).map f)
  | [], _, _ => by simp
  | L :: ls, h1, h2 => by
    have h3 := lanes_length f ls (fun L hL => h1 L (by simp [hL])) fun L hL => h2 L (by simp [hL])
    have e : (lanePts n L).map f = L.runs.map Run.val := by
      rw [lanePts, List.map_map]
      exact List.map_congr_left fun r hr => h2 L (by simp) r hr
    have h4 : L.runs.length ≤ chg ((lanePts n L).map f) + 1 := by
      rw [e, ← List.length_map (f := Run.val)]
      exact length_le_chg ((List.isChain_map _).2 (h1 L (by simp)))
    have h5 := chg_append ((lanePts n L).map f) ((ls.flatMap (lanePts n)).map f)
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatMap_cons, List.map_append]
    omega

/-- **All lanes together** hold at most one run for each and two for every edit. -/
theorem lanes_runs {md : List Mid} (hd : md.Pairwise fun m m' => ∀ t ≤ v.k, m'.hi n t ≤ m.lo v t) {ls : List Lane} (ht : t ≤ v.k)
    (hl : List.Forall₂ (fun m L => RowOK n v rev m ∧ LaneAt n v rev t m L) md ls)
    (hc : ∀ L ∈ ls, L.runs.IsChain fun r s => r.val ≠ s.val) {e : ℕ}
    (E : Edits e (((v.dirKids n rev).take t).flatMap Prod.fst) (((v.dirKids n rev).take t).flatMap Prod.snd)) :
    (ls.map fun L => L.runs.length).sum ≤ md.length + 2 * e := by
  rw [hl.length_eq]
  refine (lanes_length (n := n) (fun p => v.P n rev t p.1 p.2 - v.P₀ n rev t p.1 p.2) ls hc fun L hL r hr => ?_).trans
    (Nat.add_le_add_left (chg_edits E ?_) _)
  · obtain ⟨m, -, -, h⟩ := F₂.mem hl L hL
    obtain ⟨h1, h2, h3, h4⟩ := (covers_mem h.runs.1).1 r hr
    rw [← h4 r.lo le_rfl h2, h.runs.2 _ h1 (h2.trans h3), h.ask]; rfl
  · refine List.pairwise_flatMap.2 ⟨fun L hL => ?_, F₂.pairwise hl hd fun m m' L L' h h' hm p hp p' hp' => ?_⟩
    · obtain ⟨m, -, -, h⟩ := F₂.mem hl L hL
      refine List.pairwise_map.2 ((covers_sorted h.runs.1).imp fun h => ⟨le_rfl, ?_⟩)
      simp only; omega
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
      obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hp'
      obtain ⟨a1, a2, a3, -⟩ := (covers_mem h.2.runs.1).1 r hr
      obtain ⟨b1, b2, b3, -⟩ := (covers_mem h'.2.runs.1).1 r' hr'
      have c1 := hm 0 (Nat.zero_le _)
      have c2 := hm t ht
      rw [h.1.first.1, h'.1.first.2] at c1
      have c3 := h.1.top t ht
      have c4 := h.1.ne t ht
      have c5 := h'.1.top t ht
      simp only [h.2.ask, h'.2.ask]
      exact ⟨c1, by omega⟩

end RangeLIS.Corridor.Alg.W3
