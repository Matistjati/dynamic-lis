module

public import RangeLIS.CubeBlock.GridSplit

/-!
# Strips compose on the labels that matter (`productStmt`)

**Rank compression** (`dom_eq`): the number `dom` of cells with row label in `L` is a difference of keys minus a weighted score, where only the
labels in `L` have weight (`cX`, `cY` count them). So `productStmt` is `split_wmat` with these weights.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS DirectLIS CubeOuter

namespace K1

variable {X Y : ℤ} {P C Q : ℤ → ℤ} {L : Finset (Bool × ℤ)} {Z : Grid}

/-- The number of positions up to `x`, and of keys up to `y`, with labels in `L`. -/
def cX (L : Finset (Bool × ℤ)) (x : ℤ) : ℤ := (L.filter fun l => l.1 = false ∧ l.2 ≤ x).card
def cY (L : Finset (Bool × ℤ)) (y : ℤ) : ℤ := (L.filter fun l => l.1 = true ∧ l.2 ≤ y).card

private theorem count_in (b : Bool) {x : ℤ} (h : (b, x) ∈ L) :
    ((L.filter fun l => l.1 = b ∧ l.2 ≤ x).card : ℤ) = (L.filter fun l => l.1 = b ∧ l.2 ≤ x - 1).card + 1 := by
  have e : L.filter (fun l => l.1 = b ∧ l.2 ≤ x) = insert (b, x) (L.filter fun l => l.1 = b ∧ l.2 ≤ x - 1) := by
    ext ⟨a, y⟩
    simp only [Finset.mem_filter, Finset.mem_insert, Prod.mk.injEq]
    constructor
    · rintro ⟨m, rfl, k⟩
      rcases eq_or_lt_of_le k with rfl | k
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨m, rfl, by omega⟩
    · rintro (⟨rfl, rfl⟩ | ⟨m, rfl, k⟩)
      · exact ⟨h, rfl, le_rfl⟩
      · exact ⟨m, rfl, by omega⟩
  rw [e, Finset.card_insert_of_notMem (by simp)]
  push_cast
  ring

private theorem count_out (b : Bool) {x : ℤ} (h : (b, x) ∉ L) :
    ((L.filter fun l => l.1 = b ∧ l.2 ≤ x).card : ℤ) = (L.filter fun l => l.1 = b ∧ l.2 ≤ x - 1).card := by
  have e : L.filter (fun l => l.1 = b ∧ l.2 ≤ x) = L.filter fun l => l.1 = b ∧ l.2 ≤ x - 1 := by
    ext ⟨a, y⟩
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨m, rfl, k⟩
      rcases eq_or_lt_of_le k with rfl | k
      · exact (h m).elim
      · exact ⟨m, rfl, by omega⟩
    · rintro ⟨m, rfl, k⟩
      exact ⟨m, rfl, by omega⟩
  rw [e]

theorem wt_count (L : Finset (Bool × ℤ)) : Wt (L : Set (Bool × ℤ)) (cX L) (cY L) :=
  ⟨fun _ h => count_in false (Finset.mem_coe.mp h), fun _ h => count_out false (fun k => h (Finset.mem_coe.mpr k)),
    fun _ h => count_in true (Finset.mem_coe.mp h), fun _ h => count_out true (fun k => h (Finset.mem_coe.mpr k))⟩

theorem inside_of_labels (h : labels Z ⊆ L) : Inside (L : Set (Bool × ℤ)) Z := fun z hz =>
  ⟨Finset.mem_coe.mpr (h (mem_labels.mpr ⟨z, hz, Or.inl rfl⟩)), Finset.mem_coe.mpr (h (mem_labels.mpr ⟨z, hz, Or.inr rfl⟩))⟩

/-- In a row with a label in `L`, weights outside `L` do not matter. In the other rows the weighted density vanishes. -/
theorem raw_weighted (hP : IsCut X Y P) (hQ : IsCut X Y Q) (hL : labels Z ⊆ L) {e c : ℤ} (he : IsE X Y e) (hc : IsE X Y c) :
    raw (wmat (cX L) (cY L) P Q Z) e c = if label P e ∈ L then raw (wmat id id P Q Z) e c else 0 := by
  classical
  split_ifs with h
  · rw [wmat_split, wmat_split, raw_excess (wt_count L) hP hQ he hc, raw_excess wt_id hP hQ he hc]
    simp [h]
  · rw [raw_label (wt_count L) hP hQ he hc (Or.inl fun k => h (hL k))]
    simp [h]

/-- **Rank compression.** Cells with row label in `L` are counted by the scores in which only labels in `L` have weight. -/
theorem dom_eq (hP : IsCut X Y P) (hQ : IsCut X Y Q) (hL : labels (between P Q Z) ⊆ L) {s t : ℤ} (hs : IsV X Y s) (ht : IsV X Y t) :
    dom X Y L P Q Z s t = cY L (Q t + t) - cY L (P s + s) - wmat (cX L) (cY L) P Q (between P Q Z) s t := by
  have v : IsV X Y (-X) := ⟨le_rfl, hs.1.trans hs.2⟩
  have sum : dom X Y L P Q Z s t = ∑ e ∈ Finset.Ico s Y, ∑ c ∈ Finset.Ico (-X) t, raw (wmat (cX L) (cY L) P Q (between P Q Z)) e c := by
    unfold dom
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e he => ?_
    have a := Finset.mem_Ico.mp he
    have he' : IsE X Y e := ⟨hs.1.trans a.1, a.2⟩
    have row : ∀ c ∈ Finset.Ico (-X) t, raw (wmat (cX L) (cY L) P Q (between P Q Z)) e c = if label P e ∈ L then raw (mat P Q Z) e c else 0 := by
      intro c hc
      have b := Finset.mem_Ico.mp hc
      rw [raw_weighted hP hQ hL he' ⟨b.1, b.2.trans_le ht.2⟩, mat_eq]
    rw [Finset.sum_congr rfl row]
    split_ifs with h
    · rfl
    · simp
  rw [sum, sum_raw _ hs.2 ht.1, side_top hP hQ ht, side_top hP hQ v, side_left hP hQ hs, hQ.first]
  have bs := IsCut.box hP hs
  have bt := IsCut.box hQ ht
  have w := wt_count L
  have a₁ := w.monoX bs.1
  have a₂ := w.monoX bs.2.1
  have a₃ := w.monoY bs.2.2.1
  have a₄ := w.monoY bs.2.2.2
  have b₁ := w.monoX bt.1
  have b₂ := w.monoX bt.2.1
  have b₃ := w.monoY bt.2.2.1
  have b₄ := w.monoY bt.2.2.2
  have z : X + -X = 0 := by ring
  rw [z]
  omega

theorem labels_between_mono {P' Q' : ℤ → ℤ} (hZ : InGrid X Y Z) (PP : Under X Y P' P) (QQ : Under X Y Q Q') :
    labels (between P Q Z) ⊆ labels (between P' Q' Z) := by
  intro l hl
  obtain ⟨z, hz, e⟩ := mem_labels.mp hl
  obtain ⟨m, a, b⟩ := mem_between.mp hz
  have d := InGrid.diag hZ m
  have i := PP _ ⟨d.1.le, d.2.le⟩
  have j := QQ _ ⟨d.1.le, d.2.le⟩
  unfold Past at a b
  exact mem_labels.mpr ⟨z, mem_between.mpr ⟨m, by unfold Past; omega, by unfold Past; omega⟩, e⟩

end K1

open K1

theorem productStmt : ProductStmt := by
  intro X Y L P C Q Z s t hZ hP hC hQ PC CQ hL hs ht
  have g := InGrid.between hZ P Q
  have r : Under X Y P P := fun _ _ => le_rfl
  have r' : Under X Y Q Q := fun _ _ => le_rfl
  obtain ⟨h, k, hk, e⟩ := split_wmat g (wt_count L) (inside_of_labels hL) hP hC PC CQ hs ht
  have a : ∀ w, IsV X Y w → dom X Y L P C Z s w = cY L (C w + w) - cY L (P s + s) - wmat (cX L) (cY L) P C (between P Q Z) s w := fun w hw => by
    rw [dom_eq hP hC ((labels_between_mono hZ r CQ).trans hL) hs hw, mat_eq_of_between hZ hP hC r CQ hs hw]
  have b : ∀ w, IsV X Y w → dom X Y L C Q Z w t = cY L (Q t + t) - cY L (C w + w) - wmat (cX L) (cY L) C Q (between P Q Z) w t := fun w hw => by
    rw [dom_eq hC hQ ((labels_between_mono hZ PC r').trans hL) hw ht, mat_eq_of_between hZ hC hQ PC r' hw ht]
  have c := dom_eq hP hQ hL hs ht
  refine ⟨fun w hw => ?_, k, hk, ?_⟩
  · have := h w
    rw [a w hw, b w hw, c]
    omega
  · rw [a k hk, b k hk, c]
    omega

end DynLIS.CubeBlock
