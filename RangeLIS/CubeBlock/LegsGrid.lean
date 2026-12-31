module

public import RangeLIS.CubeBlock.LegsCut

/-!
# One point more or less: strips, heights, and how many cells there are

`Step lo hi z`: `hi` is a grid with the point `z`, and `lo` is `hi` without it.

* A strip changes in the same way if it has `z`, and not at all otherwise (`between_step`, `between_same`); its height changes by at most one.
* `cells_length`: at most two cells per point of the strip (`UnitStmt`: one cell for each row edge; different row edges have different labels).
* `moves_length`, `box_length`: at most `2h + 4` moves and cells at the box, `h` the height with the point. A row edge whose cell moved has an
  entry that changed next to it, so its old cell is at the box, and `ToggleStmt` counts such rows. A deletion is an insertion read backwards.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K8

open WaveLIS CubeOuter RangeLIS Steps K3
open DirectLIS (Grid)

variable {X Y : ℤ} {P Q : ℤ → ℤ} {Z lo hi : Grid} {z : Point}

structure Step (X Y : ℤ) (lo hi : Grid) (z : Point) : Prop where
  grid : InGrid X Y hi
  mem : z ∈ hi
  eq : lo = hi.erase z

theorem sorted_nodup (h : Sorted Z) : Z.Nodup := h.imp fun h e => absurd (congrArg Prod.fst e) (ne_of_lt h)

theorem inGrid_sub {Z' : Grid} (h : InGrid X Y Z) (s : Z'.Sublist Z) : InGrid X Y Z' :=
  ⟨h.sorted.sublist s, h.keys.sublist (s.map _), fun z hz => h.box z (s.subset hz)⟩

theorem inGrid_between (h : InGrid X Y Z) (P Q : ℤ → ℤ) : InGrid X Y (between P Q Z) := inGrid_sub h List.filter_sublist

theorem between_between (P Q : ℤ → ℤ) (Z : Grid) : between P Q (between P Q Z) = between P Q Z := by
  unfold between; rw [List.filter_filter]; simp

theorem mat_between (P Q : ℤ → ℤ) (Z : Grid) : mat P Q (between P Q Z) = mat P Q Z := by
  funext s t; unfold mat; rw [between_between]

theorem Step.lo_grid (h : Step X Y lo hi z) : InGrid X Y lo := h.eq ▸ inGrid_sub h.grid List.erase_sublist

theorem Step.lo_not (h : Step X Y lo hi z) : z ∉ lo := h.eq ▸ (sorted_nodup h.grid.sorted).not_mem_erase

theorem between_erase (h : Sorted hi) (P Q : ℤ → ℤ) : between P Q (hi.erase z) = (between P Q hi).erase z := by
  have nd := sorted_nodup h
  unfold between
  rw [nd.erase_eq_filter, (nd.filter _).erase_eq_filter, List.filter_filter, List.filter_filter]
  exact List.filter_congr fun a _ => Bool.and_comm _ _

/-- The strip that has the point. -/
theorem between_step (h : Step X Y lo hi z) (hP : Past P z) (hQ : ¬ Past Q z) : Step X Y (between P Q lo) (between P Q hi) z :=
  ⟨inGrid_between h.grid P Q, K2.mem_between.2 ⟨h.mem, hP, hQ⟩, h.eq ▸ between_erase h.grid.sorted P Q⟩

/-- The other strips. -/
theorem between_same (h : Step X Y lo hi z) (hz : ¬ (Past P z ∧ ¬ Past Q z)) : between P Q lo = between P Q hi := by
  rw [h.eq, between_erase h.grid.sorted]
  exact List.erase_of_not_mem fun m => hz (K2.mem_between.1 m).2

theorem score_all (h : InGrid X Y Z) : score Z (0, 0) (X, Y) = lis (Z.map Prod.snd) := by
  unfold score
  rw [List.filter_eq_self.2 fun z hz => by have := h.box z hz; simp only [WaveLIS.interior, decide_eq_true_eq]; omega]

theorem Step.height (h : Step X Y lo hi z) : lis (lo.map Prod.snd) ≤ lis (hi.map Prod.snd) ∧ lis (hi.map Prod.snd) ≤ lis (lo.map Prod.snd) + 1 := by
  have a := score_erase_le h.grid.sorted z (0, 0) (X, Y)
  have b := score_erase_unit h.grid.sorted z (0, 0) (X, Y)
  rw [← h.eq, score_all h.grid, score_all h.lo_grid] at a b
  omega

/-! ### Counting -/

theorem label_inj (hP : IsCut X Y P) {e e' : ℤ} (he : IsE X Y e) (he' : IsE X Y e') (h : label P e = label P e') : e = e' := by
  have key : ∀ a b, IsE X Y a → IsE X Y b → a < b → label P a ≠ label P b := fun a b ha hb ab h => by
    have m := K2.cut_mono hP (s := a + 1) (t := b) (by have := ha.1; omega) (by omega) (by have := hb.2; omega)
    have s1 := hP.step a ha.1 ha.2
    have s2 := hP.step b hb.1 hb.2
    unfold label at h
    split_ifs at h with h1 h2 h2 <;> simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and] at h <;> omega
  rcases lt_trichotomy e e' with l | l | l
  · exact absurd h (key e e' he he' l)
  · exact l
  · exact absurd h.symm (key e' e he' he l)

/-- One cell for each row edge. -/
theorem cell_unique (U : UnitStmt) (hZ : InGrid X Y Z) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (hu : Under X Y P Q) {e c c' : ℤ} (he : IsE X Y e)
    (hc : IsE X Y c) (hc' : IsE X Y c') (h : raw (mat P Q Z) e c = 1) (h' : raw (mat P Q Z) e c' = 1) : c = c' :=
  ((U X Y P Q Z hZ hP hQ hu).2.1 e he).unique ⟨hc, h⟩ ⟨hc', h'⟩

theorem cells_length (U : UnitStmt) (hZ : InGrid X Y Z) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (hu : Under X Y P Q) {cs : Cells}
    (h : IsCells X Y P Q Z cs) : cs.length ≤ 2 * Z.length := by
  have nd : (cs.map fun m => label P m.1).Nodup := h.1.map_on fun a ha b hb e => by
    have h1 := (h.2 a.1 a.2).1 ha
    have h2 := (h.2 b.1 b.2).1 hb
    have e1 := label_inj hP h1.1 h2.1 e
    refine Prod.ext e1 (cell_unique U hZ hP hQ hu h1.1 h1.2.1 h2.2.1 h1.2.2.2 ?_)
    rw [e1]; exact h2.2.2.2
  have sub : (cs.map fun m => label P m.1).toFinset ⊆ labels Z := fun x hx => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    exact ((h.2 m.1 m.2).1 hm).2.2.1
  have c1 := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd, List.length_map] at c1
  have c2 : (labels Z).card ≤ (Z.map fun z => ((false, z.1) : Bool × ℤ)).toFinset.card + (Z.map fun z => ((true, z.2) : Bool × ℤ)).toFinset.card :=
    Finset.card_union_le _ _
  have c3 := List.toFinset_card_le (Z.map fun z => ((false, z.1) : Bool × ℤ))
  have c4 := List.toFinset_card_le (Z.map fun z => ((true, z.2) : Bool × ℤ))
  rw [List.length_map] at c3 c4
  omega

theorem moves_swap {Z Z' : Grid} {mv : List (ℤ × ℤ × ℤ)} (h : IsMoves X Y P Q Z Z' mv) : IsMoves X Y P Q Z' Z (mv.map swap) := by
  refine ⟨h.1.map fun a b e => ?_, fun e c c' => ?_⟩
  · simp only [swap, Prod.mk.injEq] at e; exact Prod.ext e.1 (Prod.ext e.2.2 e.2.1)
  · have : (e, c, c') ∈ mv.map swap ↔ (e, c', c) ∈ mv := by
      simp only [List.mem_map, swap, Prod.mk.injEq, Prod.exists]
      exact ⟨fun ⟨a, b, d, m, h1, h2, h3⟩ => h1 ▸ h2 ▸ h3 ▸ m, fun m => ⟨e, c', c, m, rfl, rfl, rfl⟩⟩
    rw [this, h.2]; tauto

section

variable (U : UnitStmt) (G : ToggleStmt) (h : Step X Y lo hi z) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (hu : Under X Y P Q) (pP : Past P z)
  (pQ : ¬ Past Q z)

include U G h hP hQ hu pP pQ

omit U in
/-- A list of cells of `hi`, one for each of its rows at the box. -/
theorem rows_length {α : Type} {l : List α} (f : α → ℤ) (nd : (l.map f).Nodup) (hl : ∀ a ∈ l, IsE X Y (f a) ∧ RowAt P z (f a) ∧
    ((∃ c, IsE X Y c ∧ ColAt Q z c ∧ raw (mat P Q lo) (f a) c = 1) ∨ ∃ c, IsE X Y c ∧ ColAt Q z c ∧ raw (mat P Q hi) (f a) c = 1)) :
    l.length ≤ 2 * lis ((between P Q hi).map Prod.snd) + 4 := by
  obtain ⟨_, rows, _, count⟩ := G X Y P Q lo hi z h.grid h.mem h.eq hP hQ hu pP pQ
  have := count (l.map f).toFinset fun e he => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
    obtain ⟨h1, h2, h3⟩ := hl a ha
    exact ⟨h1, h2, h3.elim (rows _ h1 h2).1 id⟩
  rwa [List.toFinset_card_of_nodup nd, List.length_map] at this

omit G h pP pQ in
/-- One move for each row. -/
theorem moves_rows {Z Z' : Grid} {mv : List (ℤ × ℤ × ℤ)} (hZ : InGrid X Y Z) (hZ' : InGrid X Y Z') (hm : IsMoves X Y P Q Z Z' mv) :
    (mv.map Prod.fst).Nodup := hm.1.map_on fun a ha b hb e => by
  obtain ⟨a1, a2, a3, _, a5, a6⟩ := (hm.2 a.1 a.2.1 a.2.2).1 ha
  obtain ⟨b1, b2, b3, _, b5, b6⟩ := (hm.2 b.1 b.2.1 b.2.2).1 hb
  rw [e] at a5 a6
  exact Prod.ext e (Prod.ext (cell_unique U hZ hP hQ hu b1 a2 b2 a5 b5) (cell_unique U hZ' hP hQ hu b1 a3 b3 a6 b6))

theorem moves_length {mv : List (ℤ × ℤ × ℤ)} (hm : IsMoves X Y P Q lo hi mv) : mv.length ≤ 2 * lis ((between P Q hi).map Prod.snd) + 4 := by
  refine rows_length G h hP hQ hu pP pQ Prod.fst (moves_rows U hP hQ hu h.lo_grid h.grid hm) fun a ha => ?_
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := (hm.2 a.1 a.2.1 a.2.2).1 ha
    have ne : raw (mat P Q hi) a.1 a.2.1 ≠ 1 := fun e => a4 (cell_unique U h.grid hP hQ hu a1 a2 a3 e a6)
    have box := (G X Y P Q lo hi z h.grid h.mem h.eq hP hQ hu pP pQ).1
    have v1 : IsV X Y a.1 := ⟨a1.1, a1.2.le⟩
    have v2 : IsV X Y (a.1 + 1) := ⟨by have := a1.1; omega, a1.2⟩
    have v3 : IsV X Y a.2.1 := ⟨a2.1, a2.2.le⟩
    have v4 : IsV X Y (a.2.1 + 1) := ⟨by have := a2.1; omega, a2.2⟩
    have near : RowAt P z a.1 ∧ ColAt Q z a.2.1 := by
      by_contra far
      apply ne
      have e1 := not_imp_comm.1 (box _ _ v1 v3).2 fun d => far ⟨Or.inl d.1, Or.inl d.2⟩
      have e2 := not_imp_comm.1 (box _ _ v1 v4).2 fun d => far ⟨Or.inl d.1, Or.inr d.2⟩
      have e3 := not_imp_comm.1 (box _ _ v2 v3).2 fun d => far ⟨Or.inr d.1, Or.inl d.2⟩
      have e4 := not_imp_comm.1 (box _ _ v2 v4).2 fun d => far ⟨Or.inr d.1, Or.inr d.2⟩
      unfold raw at a5 ⊢
      rw [e1, e2, e3, e4]; exact a5
    exact ⟨a1, near.1, Or.inl ⟨_, a2, near.2, a5⟩⟩

theorem box_length {box : Cells} {Z : Grid} (hZ : Z = lo ∨ Z = hi) (hb : IsBox X Y P Q Z z box) :
    box.length ≤ 2 * lis ((between P Q hi).map Prod.snd) + 4 := by
  have gZ : InGrid X Y Z := by rcases hZ with rfl | rfl; exacts [h.lo_grid, h.grid]
  refine rows_length G h hP hQ hu pP pQ Prod.fst (hb.1.map_on fun a ha b hb' e => ?_) fun a ha => ?_
  · obtain ⟨a1, a2, _, _, a5⟩ := (hb.2 a.1 a.2).1 ha
    obtain ⟨b1, b2, _, _, b5⟩ := (hb.2 b.1 b.2).1 hb'
    rw [e] at a5
    exact Prod.ext e (cell_unique U gZ hP hQ hu b1 a2 b2 a5 b5)
  · obtain ⟨a1, a2, a3, a4, a5⟩ := (hb.2 a.1 a.2).1 ha
    rcases hZ with rfl | rfl
    exacts [⟨a1, a3, Or.inl ⟨_, a2, a4, a5⟩⟩, ⟨a1, a3, Or.inr ⟨_, a2, a4, a5⟩⟩]

end

end DynLIS.CubeBlock.K8
