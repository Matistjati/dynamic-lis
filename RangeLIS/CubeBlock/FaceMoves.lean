module

public import RangeLIS.CubeBlock.FaceBands
public import RangeLIS.CubeBlock.FaceBase
public import RangeLIS.ProductIndex

/-!
# What one point changes in a strip, column by column

For a grid `hi` with the point `z`, `lo = hi` without it, and two cuts: `D s t` is the difference of the two transfer matrices.
* `gain_of` (from `ToggleStmt`, `point_box`): the hypotheses `Gain` of the sweep.
* `Cells`: the cells of a strip are a permutation (`UnitStmt`). `Moved`: a list of the cells that moved. `column_step`: if the cell of column `c`
  moves from row `e` to row `e'`, the column `c + 1` of `D` is column `c` plus one after `e'`, minus one after `e`.
* `turns_of`: the program sorts the moves by new and by old column and reads both lists together; the result is `Turns`.
* `moved_length`: at most `2h + 4` cells move, `h` the height with the point.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS CubeOuter
open DirectLIS (Grid)

namespace K9

open RangeLIS Steps K3

variable {X Y : ℤ} {P Q : ℤ → ℤ} {lo hi : Grid} {z : Point}

/-- The gain of an entry. -/
def gain (P Q : ℤ → ℤ) (lo hi : Grid) (s t : ℤ) : ℤ := mat P Q hi s t - mat P Q lo s t

/-- The setting: a strip with the point, whose points are those between the cuts. -/
structure Scene (X Y : ℤ) (P Q : ℤ → ℤ) (lo hi : Grid) (z : Point) : Prop where
  grid : InGrid X Y hi
  mem : z ∈ hi
  eq : lo = hi.erase z
  cutP : IsCut X Y P
  cutQ : IsCut X Y Q
  under : Under X Y P Q
  past : Past P z
  before : ¬ Past Q z
  all : between P Q hi = hi

theorem Scene.lo_grid (S : Scene X Y P Q lo hi z) : InGrid X Y lo := by
  have s : lo.Sublist hi := S.eq ▸ List.erase_sublist
  exact ⟨S.grid.sorted.sublist s, S.grid.keys.sublist (s.map _), fun z hz => S.grid.box z (s.subset hz)⟩

theorem Scene.lo_all (S : Scene X Y P Q lo hi z) : between P Q lo = lo := by
  have s : lo.Sublist hi := S.eq ▸ List.erase_sublist
  refine List.filter_eq_self.2 fun y hy => ?_
  have := s.subset hy
  rw [← S.all] at this
  exact (List.mem_filter.1 this).2

theorem Scene.toggle (S : Scene X Y P Q lo hi z) (G : ToggleStmt) {s t : ℤ} (hs : IsV X Y s) (ht : IsV X Y t) :
    (gain P Q lo hi s t = 0 ∨ gain P Q lo hi s t = 1) ∧ (gain P Q lo hi s t ≠ 0 → Dom (vertex P s) z ∧ z ≤ vertex Q t) := by
  have := (G X Y P Q lo hi z S.grid S.mem S.eq S.cutP S.cutQ S.under S.past S.before).1 s t hs ht
  unfold gain
  exact ⟨by have := this.1; omega, fun h => this.2 fun e => h (by rw [e]; ring)⟩

theorem Scene.gain_eq (S : Scene X Y P Q lo hi z) {s t : ℤ} (h : vertex P s ≤ vertex Q t) :
    gain P Q lo hi s t = score hi (vertex P s) (vertex Q t) - score (hi.erase z) (vertex P s) (vertex Q t) := by
  unfold gain; rw [K2.mat_of_le h, K2.mat_of_le h, S.all, S.lo_all, S.eq]

theorem gain_of (S : Scene X Y P Q lo hi z) (G : ToggleStmt) : Gain X Y (gain P Q lo hi) := by
  refine ⟨fun s t hs ht => (S.toggle G hs ht).1, fun a s b t ha hb ht as sb h1 h2 => ?_, fun s hs => ?_⟩
  · have hs : IsV X Y s := ⟨ha.1.trans as, sb.trans hb.2⟩
    obtain ⟨a1, a2⟩ := (S.toggle G ha ht).2 (by omega)
    obtain ⟨b1, b2⟩ := (S.toggle G hb ht).2 (by omega)
    have la : vertex P a ≤ vertex Q t := ⟨a1.1.le.trans a2.1, a1.2.le.trans a2.2⟩
    have lb : vertex P b ≤ vertex Q t := ⟨b1.1.le.trans b2.1, b1.2.le.trans b2.2⟩
    have n1 := K2.vertex_nw S.cutP ha.1 as (sb.trans hb.2)
    have n2 := K2.vertex_nw S.cutP hs.1 sb hb.2
    have ls : vertex P s ≤ vertex Q t := ⟨n1.1.trans la.1, n2.2.trans lb.2⟩
    rw [S.gain_eq la] at h1; rw [S.gain_eq lb] at h2; rw [S.gain_eq ls]
    have := point_box S.grid.sorted (a := vertex P a) (b := vertex Q t) (c := vertex P b) (d := vertex Q t)
      (p := vertex P s) (q := vertex Q t) (z := z)
      (by unfold Changed; omega) (by unfold Changed; omega) n1 n2 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    unfold Changed at this
    have := score_erase_unit S.grid.sorted z (vertex P s) (vertex Q t)
    omega
  · have bz := S.grid.box z S.mem
    by_contra h
    have := ((S.toggle G hs (t := Y) ⟨by have := S.cutP; have := hs.1; have := hs.2; omega, le_rfl⟩).2 h).2.1
    simp only [vertex, S.cutQ.last] at this; omega

/-! ### Cells and moves -/

/-- One cell in each row and in each column. -/
def Cells (X Y : ℤ) (r : ℤ → ℤ → ℤ) : Prop := (∀ e c, IsE X Y e → IsE X Y c → r e c = 0 ∨ r e c = 1) ∧
  (∀ e, IsE X Y e → ∃! c, IsE X Y c ∧ r e c = 1) ∧ ∀ c, IsE X Y c → ∃! e, IsE X Y e ∧ r e c = 1

/-- The cells that moved, `r` before and `r'` after. -/
def Moved (X Y : ℤ) (r r' : ℤ → ℤ → ℤ) (mv : List (ℤ × ℤ × ℤ)) : Prop := mv.Nodup ∧ ∀ e c c', (e, c, c') ∈ mv ↔
  IsE X Y e ∧ IsE X Y c ∧ IsE X Y c' ∧ c ≠ c' ∧ r e c = 1 ∧ r' e c' = 1

variable {r r' : ℤ → ℤ → ℤ} {mv : List (ℤ × ℤ × ℤ)} {e e' c c' : ℤ}

theorem Cells.row (h : Cells X Y r) (he : IsE X Y e) (hc : IsE X Y c) (hc' : IsE X Y c') (h1 : r e c = 1) (h2 : r e c' = 1) : c = c' :=
  (h.2.1 e he).unique ⟨hc, h1⟩ ⟨hc', h2⟩

theorem Cells.col (h : Cells X Y r) (hc : IsE X Y c) (he : IsE X Y e) (he' : IsE X Y e') (h1 : r e c = 1) (h2 : r e' c = 1) : e = e' :=
  (h.2.2 c hc).unique ⟨he, h1⟩ ⟨he', h2⟩

theorem Moved.swap (h : Moved X Y r r' mv) : Moved X Y r' r (mv.map fun m => (m.1, m.2.2, m.2.1)) := by
  refine ⟨h.1.map fun a b e => ?_, fun e c c' => ?_⟩
  · simp only [Prod.mk.injEq] at e; exact Prod.ext e.1 (Prod.ext e.2.2 e.2.1)
  · have : (e, c, c') ∈ mv.map (fun m : ℤ × ℤ × ℤ => (m.1, m.2.2, m.2.1)) ↔ (e, c', c) ∈ mv := by
      simp only [List.mem_map, Prod.mk.injEq, Prod.exists]
      exact ⟨fun ⟨a, b, d, m, h1, h2, h3⟩ => h1 ▸ h2 ▸ h3 ▸ m, fun m => ⟨e, c', c, m, rfl, rfl, rfl⟩⟩
    rw [this, h.2]; tauto

theorem Moved.rows (h : Moved X Y r r' mv) (C : Cells X Y r) (C' : Cells X Y r') : (mv.map Prod.fst).Nodup :=
  h.1.map_on fun a ha b hb e => by
    obtain ⟨a1, a2, a3, _, a5, a6⟩ := (h.2 a.1 a.2.1 a.2.2).1 ha
    obtain ⟨b1, b2, b3, _, b5, b6⟩ := (h.2 b.1 b.2.1 b.2.2).1 hb
    rw [e] at a5 a6
    exact Prod.ext e (Prod.ext (C.row b1 a2 b2 a5 b5) (C'.row b1 a3 b3 a6 b6))

theorem Moved.targets (h : Moved X Y r r' mv) (C : Cells X Y r) (C' : Cells X Y r') : (mv.map fun m => m.2.2).Nodup :=
  h.1.map_on fun a ha b hb e => by
    obtain ⟨a1, a2, a3, _, a5, a6⟩ := (h.2 a.1 a.2.1 a.2.2).1 ha
    obtain ⟨b1, b2, b3, _, b5, b6⟩ := (h.2 b.1 b.2.1 b.2.2).1 hb
    rw [e] at a6
    have e1 := C'.col b3 a1 b1 a6 b6
    rw [e1] at a5
    exact Prod.ext e1 (Prod.ext (C.row b1 a2 b2 a5 b5) e)

/-- Every column that gets a cell from elsewhere loses one, and the other way round. -/
theorem Moved.same (h : Moved X Y r r' mv) (C : Cells X Y r) (C' : Cells X Y r') {c : ℤ} (hc : c ∈ mv.map fun m => m.2.2) :
    c ∈ mv.map fun m => m.2.1 := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := (h.2 a.1 a.2.1 a.2.2).1 ha
  obtain ⟨e, ⟨e1, e2⟩, _⟩ := C.2.2 a.2.2 a3
  obtain ⟨c', ⟨c1, c2⟩, _⟩ := C'.2.1 e e1
  refine List.mem_map.2 ⟨(e, a.2.2, c'), (h.2 e a.2.2 c').2 ⟨e1, a3, c1, fun q => ?_, e2, c2⟩, rfl⟩
  rw [← q] at c2
  have := C'.col a3 e1 a1 c2 a6
  rw [this] at e2
  exact a4 (C.row a1 a2 a3 a5 e2)

/-- A list sorted by a key without repetitions is determined by its set of keys. -/
theorem sorted_eq {A B : List (ℤ × ℤ × ℤ)} {f g : ℤ × ℤ × ℤ → ℤ} (hA : A.Pairwise fun a b => f a ≤ f b) (hB : B.Pairwise fun a b => g a ≤ g b)
    (nA : (A.map f).Nodup) (nB : (B.map g).Nodup) (h : ∀ c, c ∈ A.map f ↔ c ∈ B.map g) : A.map f = B.map g :=
  ((List.perm_ext_iff_of_nodup nA nB).2 h).eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ a b => le_antisymm a b)
    (List.pairwise_map.2 hA) (List.pairwise_map.2 hB)

theorem pairS_cost (A B : List (ℤ × ℤ × ℤ)) : (pairS A B).cost ≤ A.length + 1 := by
  induction A generalizing B with
  | nil => simp [pairS]
  | cons a A ih =>
    cases B with
    | nil => simp [pairS]
    | cons b B => have := ih B; simp only [pairS, cost_bind, cost_tick, cost_pure, List.length_cons]; omega

theorem pairS_spec (A B : List (ℤ × ℤ × ℤ)) (h : (A.map fun m => m.2.2) = B.map fun m => m.2.1) :
    ((pairS A B).val.map Prod.fst) = (A.map fun m => m.2.2) ∧
      ∀ x ∈ (pairS A B).val, (∃ c, (x.2.1, c, x.1) ∈ A) ∧ ∃ c', (x.2.2, x.1, c') ∈ B := by
  induction A generalizing B with
  | nil => simp [pairS]
  | cons a A ih =>
    cases B with
    | nil => simp at h
    | cons b B =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := ih B h.2
      simp only [pairS, val_bind, val_pure, List.map_cons, h1, true_and]
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨⟨a.2.1, List.mem_cons_self⟩, b.2.2, by simp [h.1]⟩
      · obtain ⟨⟨c, hc⟩, c', hc'⟩ := h2 x hx
        exact ⟨⟨c, List.mem_cons_of_mem _ hc⟩, c', List.mem_cons_of_mem _ hc'⟩

/-! ### From moves to `Turns` -/

theorem Scene.cells (S : Scene X Y P Q lo hi z) (U : UnitStmt) : Cells X Y (raw (mat P Q lo)) ∧ Cells X Y (raw (mat P Q hi)) :=
  ⟨U X Y P Q lo S.lo_grid S.cutP S.cutQ S.under, U X Y P Q hi S.grid S.cutP S.cutQ S.under⟩

theorem column_step (S : Scene X Y P Q lo hi z) (U : UnitStmt) (G : ToggleStmt) (hc : IsE X Y c) (he' : IsE X Y e') (he : IsE X Y e)
    (h' : raw (mat P Q hi) e' c = 1) (h : raw (mat P Q lo) e c = 1) {s : ℤ} (hs : IsV X Y s) :
    gain P Q lo hi s (c + 1) = gain P Q lo hi s c + one e' s - one e s := by
  obtain ⟨C, C'⟩ := S.cells U
  obtain ⟨s1, s2⟩ := hs
  have vc : IsV X Y c := ⟨hc.1, hc.2.le⟩
  have vc' : IsV X Y (c + 1) := ⟨by have := hc.1; omega, hc.2⟩
  induction s, s1 using Int.leInduction with
  | base =>
    have zero : ∀ t, IsV X Y t → gain P Q lo hi (-X) t = 0 := fun t ht => by
      by_contra n
      have := ((S.toggle G ⟨le_rfl, s2⟩ ht).2 n).1.1
      have := S.grid.box z S.mem
      simp only [vertex, S.cutP.first] at *; omega
    rw [zero _ vc, zero _ vc']
    have := he'.1; have := he.1
    unfold one; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  | succ s hs ih =>
    have ih := ih (by omega)
    have ie : IsE X Y s := ⟨hs, by omega⟩
    have d : gain P Q lo hi (s + 1) (c + 1) - gain P Q lo hi s (c + 1) =
        gain P Q lo hi (s + 1) c - gain P Q lo hi s c + raw (mat P Q hi) s c - raw (mat P Q lo) s c := by unfold gain raw; ring
    have a1 : raw (mat P Q hi) s c = if e' = s then 1 else 0 := by
      split_ifs with q
      · exact q ▸ h'
      · exact (C'.1 s c ie hc).resolve_right fun k => q (C'.col hc he' ie h' k)
    have a2 : raw (mat P Q lo) s c = if e = s then 1 else 0 := by
      split_ifs with q
      · exact q ▸ h
      · exact (C.1 s c ie hc).resolve_right fun k => q (C.col hc he ie h k)
    rw [a1, a2] at d
    rw [one_up, one_up]; omega

theorem turns_of (S : Scene X Y P Q lo hi z) (U : UnitStmt) (G : ToggleStmt) (hm : Moved X Y (raw (mat P Q lo)) (raw (mat P Q hi)) mv)
    {A B : List (ℤ × ℤ × ℤ)} (pA : A.Perm mv) (pB : B.Perm mv) (sA : A.Pairwise fun a b => a.2.2 ≤ b.2.2) (sB : B.Pairwise fun a b => a.2.1 ≤ b.2.1) :
    Turns X Y (gain P Q lo hi) (-X) (pairS A B).val := by
  obtain ⟨C, C'⟩ := S.cells U
  have nA : (A.map fun m => m.2.2).Nodup := (pA.map _).nodup_iff.2 (hm.targets C C')
  have nB : (B.map fun m => m.2.1).Nodup := (pB.map _).nodup_iff.2 (by simpa [List.map_map, Function.comp_def] using hm.swap.targets C' C)
  have eq := sorted_eq (f := fun m => m.2.2) (g := fun m => m.2.1) sA sB nA nB fun c => by
    rw [(pA.map _).mem_iff, (pB.map _).mem_iff]
    exact ⟨hm.same C C', fun h => by
      have := hm.swap.same C' C (c := c) (by simpa [List.map_map, Function.comp_def] using h)
      simpa [List.map_map, Function.comp_def] using this⟩
  obtain ⟨h1, h2⟩ := pairS_spec A B eq
  refine ⟨?_, fun x hx => ?_, fun c a b free s hs => ?_⟩
  · have lt : ((pairS A B).val.map Prod.fst).Pairwise (· < ·) := by
      rw [h1]; exact (List.pairwise_map.2 sA).imp₂ (fun _ _ a b => lt_of_le_of_ne a b) nA
    exact List.pairwise_map.1 lt
  · obtain ⟨⟨c, hc⟩, c', hc'⟩ := h2 x hx
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := (hm.2 _ _ _).1 (pA.mem_iff.1 hc)
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := (hm.2 _ _ _).1 (pB.mem_iff.1 hc')
    refine ⟨a3, a1, b1, fun q => ?_, fun s hs => column_step S U G a3 a1 b1 a6 b5 hs⟩
    rw [← q] at b5
    exact a4 (C.row a1 a2 a3 a5 b5)
  · have hc : IsE X Y c := ⟨a, b⟩
    obtain ⟨e', ⟨n1, n2⟩, _⟩ := C'.2.2 c hc
    obtain ⟨e, ⟨o1, o2⟩, _⟩ := C.2.2 c hc
    have st := column_step S U G hc n1 o1 n2 o2 hs
    by_cases q : e' = e
    · rw [st, q]; ring
    · exfalso
      obtain ⟨c₀, ⟨c1, c2⟩, _⟩ := C.2.1 e' n1
      have m := (hm.2 e' c₀ c).2 ⟨n1, c1, hc, fun k => q (C.col hc n1 o1 (k ▸ c2) o2), c2, n2⟩
      have : c ∈ (pairS A B).val.map Prod.fst := h1 ▸ List.mem_map.2 ⟨_, pA.mem_iff.2 m, rfl⟩
      obtain ⟨x, hx, k⟩ := List.mem_map.1 this
      exact free x hx k

theorem moved_length (S : Scene X Y P Q lo hi z) (U : UnitStmt) (G : ToggleStmt) (hm : Moved X Y (raw (mat P Q lo)) (raw (mat P Q hi)) mv) :
    mv.length ≤ 2 * lis (hi.map Prod.snd) + 4 := by
  obtain ⟨C, C'⟩ := S.cells U
  have count := (G X Y P Q lo hi z S.grid S.mem S.eq S.cutP S.cutQ S.under S.past S.before).2.2.2 (mv.map Prod.fst).toFinset fun e he => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := (hm.2 a.1 a.2.1 a.2.2).1 ha
    have ne : raw (mat P Q lo) a.1 a.2.2 ≠ 1 := fun e => a4 (C.row a1 a2 a3 a5 e)
    have v1 : IsV X Y a.1 := ⟨a1.1, a1.2.le⟩
    have v2 : IsV X Y (a.1 + 1) := ⟨by have := a1.1; omega, a1.2⟩
    have v3 : IsV X Y a.2.2 := ⟨a3.1, a3.2.le⟩
    have v4 : IsV X Y (a.2.2 + 1) := ⟨by have := a3.1; omega, a3.2⟩
    have near : RowAt P z a.1 ∧ ColAt Q z a.2.2 := by
      by_contra far
      have e1 := not_imp_comm.1 (S.toggle G v1 v3).2 fun d => far ⟨Or.inl d.1, Or.inl d.2⟩
      have e2 := not_imp_comm.1 (S.toggle G v1 v4).2 fun d => far ⟨Or.inl d.1, Or.inr d.2⟩
      have e3 := not_imp_comm.1 (S.toggle G v2 v3).2 fun d => far ⟨Or.inr d.1, Or.inl d.2⟩
      have e4 := not_imp_comm.1 (S.toggle G v2 v4).2 fun d => far ⟨Or.inr d.1, Or.inr d.2⟩
      unfold gain at e1 e2 e3 e4
      unfold raw at a6 ne; omega
    exact ⟨a1, near.1, _, a3, near.2, a6⟩
  rwa [List.toFinset_card_of_nodup (hm.rows C C'), List.length_map, S.all] at count

end K9

end DynLIS.CubeBlock
