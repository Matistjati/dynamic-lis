module

public import RangeLIS.CubeBlock.WaveScene

/-!
# The changed rows of a strip with a new point

`Ch w t`: the score from vertex `w` of `P` to vertex `t` of `Q` uses the new point `z`. `First e t`: row `e + 1` is the first changed row of column
`t`; `Last e t`: row `e` is the last one (`e` is a row edge).

**Proved here:**
* `shape`: the first and the last row never change, and everything between two aligned changes changes (`point_box`);
* so the changed rows of a column are an interval (`band_iff`), and its ends fall from column to column (`first_anti`, `last_anti`);
* `first_iff`, `last_iff`: `First e t` holds exactly if the cell of row edge `e` moved from a column `c ≥ t` to a column `c' < t`,
  `Last e t` exactly if it moved the other way. *How.* The entries of two neighbouring rows differ by the number of cells of their edge before
  the column (`row_sum`, from `UnitStmt`), without and with the point.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS DirectLIS CubeOuter

namespace K7

variable {X Y : ℤ} {P Q : ℤ → ℤ} {hi Z : Grid} {z : Point} {e f t u w : ℤ}

/-! ### Sets of rows, column by column -/

structure Shape (X Y : ℤ) (Ch : ℤ → ℤ → Prop) : Prop where
  bot : ∀ t, IsV X Y t → ¬ Ch (-X) t
  top : ∀ t, IsV X Y t → ¬ Ch Y t
  box : ∀ a b c d w t, IsV X Y a → IsV X Y b → IsV X Y c → IsV X Y d → Ch a b → Ch c d → a ≤ w → w ≤ c → b ≤ t → t ≤ d → Ch w t

def First (X Y : ℤ) (Ch : ℤ → ℤ → Prop) (e t : ℤ) : Prop := IsE X Y e ∧ ¬ Ch e t ∧ Ch (e + 1) t
def Last (X Y : ℤ) (Ch : ℤ → ℤ → Prop) (e t : ℤ) : Prop := IsE X Y e ∧ Ch e t ∧ ¬ Ch (e + 1) t

variable {Ch : ℤ → ℤ → Prop}

theorem edge_left (h : IsE X Y e) : IsV X Y e := ⟨h.1, h.2.le⟩
theorem edge_right (h : IsE X Y e) : IsV X Y (e + 1) := ⟨by have := h.1; omega, h.2⟩

theorem first_exists (s : Shape X Y Ch) (ht : IsV X Y t) (hw : IsV X Y w) (c : Ch w t) : ∃ e, First X Y Ch e t := by
  obtain ⟨h1, h2⟩ := hw
  induction w, h1 using Int.leInduction with
  | base => exact absurd c (s.bot t ht)
  | succ w h1 ih =>
    by_cases c' : Ch w t
    · exact ih c' (by omega)
    · exact ⟨w, ⟨h1, h2⟩, c', c⟩

theorem last_exists (s : Shape X Y Ch) (ht : IsV X Y t) (hw : IsV X Y w) (c : Ch w t) : ∃ e, Last X Y Ch e t := by
  obtain ⟨h1, h2⟩ := hw
  by_contra no
  push Not at no
  have all : ∀ v, w ≤ v → v ≤ Y → Ch v t := by
    intro v hv
    induction v, hv using Int.leInduction with
    | base => exact fun _ => c
    | succ v hv ih =>
      intro hy
      by_contra c'
      exact no v ⟨⟨h1.trans hv, hy⟩, ih (by omega), c'⟩
  exact s.top t ht (all Y h2 le_rfl)

theorem first_anti (s : Shape X Y Ch) (ht : IsV X Y t) (hu : IsV X Y u) (tu : t ≤ u) (h : First X Y Ch e t) (h' : First X Y Ch f u) : f ≤ e := by
  by_contra lt
  exact h'.2.1 (s.box _ _ _ _ f u (edge_right h.1) ht (edge_right h'.1) hu h.2.2 h'.2.2 (by omega) (by omega) tu le_rfl)

theorem last_anti (s : Shape X Y Ch) (ht : IsV X Y t) (hu : IsV X Y u) (tu : t ≤ u) (h : Last X Y Ch e t) (h' : Last X Y Ch f u) : f ≤ e := by
  by_contra lt
  exact h.2.2 (s.box _ _ _ _ (e + 1) t (edge_left h.1) ht (edge_left h'.1) hu h.2.1 h'.2.1 (by omega) (by omega) le_rfl tu)

theorem band_iff (s : Shape X Y Ch) (ht : IsV X Y t) (hw : IsV X Y w) (h : First X Y Ch e t) (h' : Last X Y Ch f t) :
    Ch w t ↔ e + 1 ≤ w ∧ w ≤ f := by
  constructor
  · intro c
    constructor
    · by_contra lt
      exact h.2.1 (s.box _ _ _ _ e t hw ht (edge_right h.1) ht c h.2.2 (by omega) (by omega) le_rfl le_rfl)
    · by_contra lt
      exact h'.2.2 (s.box _ _ _ _ (f + 1) t (edge_left h'.1) ht hw ht h'.2.1 c (by omega) (by omega) le_rfl le_rfl)
  · rintro ⟨a, b⟩
    exact s.box _ _ _ _ w t (edge_right h.1) ht (edge_left h'.1) ht h.2.2 h'.2.1 a b le_rfl le_rfl

/-! ### The rows that see the new point -/

/-- The score from row `w` to column `t` uses `z`. -/
def Uses (P Q : ℤ → ℤ) (hi : Grid) (z : Point) (w t : ℤ) : Prop := Changed hi z (vertex P w) (vertex Q t)

theorem uses_dom (hh : InGrid X Y hi) (c : Uses P Q hi z w t) : Dom (vertex P w) z ∧ z ≤ vertex Q t := changed_dom hh.sorted c

theorem shape (hP : IsCut X Y P) (hQ : IsCut X Y Q) (hh : InGrid X Y hi) (hz : z ∈ hi) : Shape X Y (Uses P Q hi z) := by
  obtain ⟨z1, z2, z3, z4⟩ := hh.box z hz
  refine ⟨fun t _ c => ?_, fun t _ c => ?_, ?_⟩
  · have := (uses_dom hh c).1.1
    simp only [vertex, hP.first] at this
    omega
  · have := (uses_dom hh c).1.2
    simp only [vertex, hP.last] at this
    omega
  · intro a b c d w t ha hb hc hd h h' aw wc bt td
    exact point_box hh.sorted h h' (cut_mono hP ha.1 aw (wc.trans hc.2)) (cut_mono hP (ha.1.trans aw) wc hc.2)
      (cut_mono hQ hb.1 bt (td.trans hd.2)) (cut_mono hQ (hb.1.trans bt) td hd.2)

open Classical in
/-- One new point: an entry grows by 1 if it uses the point. -/
theorem mat_diff (h₁ : StripStmt) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (hh : InGrid X Y hi) (hw : IsV X Y w) (ht : IsV X Y t) :
    mat P Q hi w t = mat P Q (hi.erase z) w t + if Uses P Q hi z w t then 1 else 0 := by
  by_cases le : vertex P w ≤ vertex Q t
  · rw [mat, mat, ext, ext, ite_eq_left le, ite_eq_left le, ← h₁ X Y P Q hi w t hh hP hQ hw ht le,
      ← h₁ X Y P Q (hi.erase z) w t (erase_grid hh z) hP hQ hw ht le]
    have a := score_erase_le hh.sorted z (vertex P w) (vertex Q t)
    have b := score_erase_unit hh.sorted z (vertex P w) (vertex Q t)
    unfold Uses Changed
    split_ifs <;> omega
  · have no : ¬ Uses P Q hi z w t := fun c => by
      obtain ⟨a, b⟩ := uses_dom hh c
      exact le (le_trans (show vertex P w ≤ z from ⟨a.1.le, a.2.le⟩) b)
    rw [mat, mat, ext, ext, ite_eq_right le, ite_eq_right le, ite_eq_right no, add_zero]

/-- Neighbouring rows differ by the number of cells before the column. -/
theorem row_sum (h₂ : UnitStmt) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (un : Under X Y P Q) (hZ : InGrid X Y Z) (he : IsE X Y e) {c : ℤ}
    (hc : IsE X Y c) (r : raw (mat P Q Z) e c = 1) (ht : IsV X Y t) :
    mat P Q Z (e + 1) t - mat P Q Z e t = mat P Q Z (e + 1) (-X) - mat P Q Z e (-X) + if c < t then 1 else 0 := by
  obtain ⟨vals, rows, _⟩ := h₂ X Y P Q Z hZ hP hQ un
  obtain ⟨h1, h2⟩ := ht
  induction t, h1 using Int.leInduction with
  | base => rw [ite_eq_right (not_lt.mpr hc.1), add_zero]
  | succ t h1 ih =>
    have := ih (by omega)
    have et : IsE X Y t := ⟨h1, h2⟩
    have cell : raw (mat P Q Z) e t = if t = c then 1 else 0 := by
      split_ifs with eq
      · rw [eq, r]
      · refine (vals e t he et).resolve_right fun r' => eq ?_
        obtain ⟨_, _, uq⟩ := rows e he
        exact (uq t ⟨et, r'⟩).trans (uq c ⟨hc, r⟩).symm
    unfold raw at cell
    split_ifs at this cell ⊢ <;> omega

/-! ### The moved cells -/

/-- What a list of moves says, with the cells of the whole grid. -/
def Moved (X Y : ℤ) (P Q : ℤ → ℤ) (hi : Grid) (z : Point) (e c c' : ℤ) : Prop :=
  IsE X Y e ∧ IsE X Y c ∧ IsE X Y c' ∧ c ≠ c' ∧ raw (mat P Q (hi.erase z)) e c = 1 ∧ raw (mat P Q hi) e c' = 1

/-- A row has one cell. -/
theorem cell_unique (h₂ : UnitStmt) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (un : Under X Y P Q) (hZ : InGrid X Y Z) (he : IsE X Y e) {c d : ℤ}
    (hc : IsE X Y c) (r : raw (mat P Q Z) e c = 1) (hd : IsE X Y d) (s : raw (mat P Q Z) e d = 1) : c = d := by
  obtain ⟨_, _, u⟩ := (h₂ X Y P Q Z hZ hP hQ un).2.1 e he
  exact (u c ⟨hc, r⟩).trans (u d ⟨hd, s⟩).symm

theorem moved_unique (h₂ : UnitStmt) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (un : Under X Y P Q) (hh : InGrid X Y hi) {c c' d d' : ℤ}
    (h : Moved X Y P Q hi z e c c') (h' : Moved X Y P Q hi z e d d') : c = d ∧ c' = d' :=
  ⟨cell_unique h₂ hP hQ un (erase_grid hh z) h.1 h.2.1 h.2.2.2.2.1 h'.2.1 h'.2.2.2.2.1,
    cell_unique h₂ hP hQ un hh h.1 h.2.2.1 h.2.2.2.2.2 h'.2.2.1 h'.2.2.2.2.2⟩

theorem moves_mat {mv : List (ℤ × ℤ × ℤ)} (h : IsMoves X Y P Q (between P Q (hi.erase z)) (between P Q hi) mv) {c c' : ℤ} :
    (e, c, c') ∈ mv ↔ Moved X Y P Q hi z e c c' := by
  rw [h.2 e c c', Moved, show mat P Q (between P Q (hi.erase z)) = mat P Q (hi.erase z) by unfold mat; rw [between_twice],
    show mat P Q (between P Q hi) = mat P Q hi by unfold mat; rw [between_twice]]

set_option linter.unusedSimpArgs false in
/-- The cells of one row edge, without and with the point, tell which of its two rows uses the point. -/
theorem edge_cells (h₁ : StripStmt) (h₂ : UnitStmt) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (un : Under X Y P Q) (hh : InGrid X Y hi) (hz : z ∈ hi)
    (he : IsE X Y e) : ∃ c c', IsE X Y c ∧ IsE X Y c' ∧ raw (mat P Q (hi.erase z)) e c = 1 ∧ raw (mat P Q hi) e c' = 1 ∧
      ∀ t, IsV X Y t → (First X Y (Uses P Q hi z) e t ↔ c' < t ∧ t ≤ c) ∧ (Last X Y (Uses P Q hi z) e t ↔ c < t ∧ t ≤ c') := by
  classical
  obtain ⟨c, ⟨hc, r⟩, _⟩ := (h₂ X Y P Q _ (erase_grid hh z) hP hQ un).2.1 e he
  obtain ⟨c', ⟨hc', r'⟩, _⟩ := (h₂ X Y P Q _ hh hP hQ un).2.1 e he
  refine ⟨c, c', hc, hc', r, r', fun t ht => ?_⟩
  have v0 : IsV X Y (-X) := ⟨le_rfl, ht.1.trans ht.2⟩
  have none : ∀ w, ¬ Uses P Q hi z w (-X) := fun w c => by
    have a := (uses_dom hh c).2.2
    have b := (hh.box z hz).2.2.1
    simp only [vertex, hQ.first] at a
    omega
  have a1 := row_sum h₂ hP hQ un (erase_grid hh z) he hc r ht
  have a2 := row_sum h₂ hP hQ un hh he hc' r' ht
  have b1 := mat_diff (z := z) h₁ hP hQ hh (edge_left he) ht
  have b2 := mat_diff (z := z) h₁ hP hQ hh (edge_right he) ht
  have b3 := mat_diff (z := z) h₁ hP hQ hh (edge_left he) v0
  have b4 := mat_diff (z := z) h₁ hP hQ hh (edge_right he) v0
  rw [ite_eq_right (none _)] at b3 b4
  unfold First Last
  simp only [he, true_and]
  by_cases u1 : Uses P Q hi z e t <;> by_cases u2 : Uses P Q hi z (e + 1) t <;> simp only [u1, u2, ite_true, ite_false] at b1 b2 <;>
    simp only [u1, u2, not_true_eq_false, not_false_eq_true, true_and, false_and, and_false, and_true, false_iff, true_iff] <;>
    split_ifs at a1 a2 <;> omega

theorem first_iff (h₁ : StripStmt) (h₂ : UnitStmt) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (un : Under X Y P Q) (hh : InGrid X Y hi) (hz : z ∈ hi)
    (ht : IsV X Y t) : First X Y (Uses P Q hi z) e t ↔ ∃ c c', Moved X Y P Q hi z e c c' ∧ c' < t ∧ t ≤ c := by
  constructor
  · intro h
    obtain ⟨c, c', hc, hc', r, r', all⟩ := edge_cells h₁ h₂ hP hQ un hh hz h.1
    have k := (all t ht).1.mp h
    exact ⟨c, c', ⟨h.1, hc, hc', by omega, r, r'⟩, k⟩
  · rintro ⟨c, c', m, k⟩
    obtain ⟨d, d', hd, hd', r, r', all⟩ := edge_cells h₁ h₂ hP hQ un hh hz m.1
    obtain rfl := cell_unique h₂ hP hQ un (erase_grid hh z) m.1 m.2.1 m.2.2.2.2.1 hd r
    obtain rfl := cell_unique h₂ hP hQ un hh m.1 m.2.2.1 m.2.2.2.2.2 hd' r'
    exact (all t ht).1.mpr k

theorem last_iff (h₁ : StripStmt) (h₂ : UnitStmt) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (un : Under X Y P Q) (hh : InGrid X Y hi) (hz : z ∈ hi)
    (ht : IsV X Y t) : Last X Y (Uses P Q hi z) e t ↔ ∃ c c', Moved X Y P Q hi z e c c' ∧ c < t ∧ t ≤ c' := by
  constructor
  · intro h
    obtain ⟨c, c', hc, hc', r, r', all⟩ := edge_cells h₁ h₂ hP hQ un hh hz h.1
    have k := (all t ht).2.mp h
    exact ⟨c, c', ⟨h.1, hc, hc', by omega, r, r'⟩, k⟩
  · rintro ⟨c, c', m, k⟩
    obtain ⟨d, d', hd, hd', r, r', all⟩ := edge_cells h₁ h₂ hP hQ un hh hz m.1
    obtain rfl := cell_unique h₂ hP hQ un (erase_grid hh z) m.1 m.2.1 m.2.2.2.2.1 hd r
    obtain rfl := cell_unique h₂ hP hQ un hh m.1 m.2.2.1 m.2.2.2.2.2 hd' r'
    exact (all t ht).2.mpr k

end K7

end DynLIS.CubeBlock
