import RangeLIS.Short.ShortSizeKitCell
import RangeLIS.Short.ShortSizeKitRow
import RangeLIS.Short.SweepTime

/-!
# Short proof, sizes of the numbers in the desks, 6: the items of a group

**Paper:** `sec:sweep`, line 1; `sec:formal`, "The size of the numbers".

| here | says |
|---|---|
| `items_in` | the versions of an item start with small numbers and stay so (`TermIn`): the ends of a term are heights, a layer has at most `n + 1` pivots |
| `arr_in` | all items of a group; the numbers of the items are at most the length of the array |
| `block_in` | `BlockIn` for the block of line 1 |
| `boxes_in` | the rectangles in the dictionary of the terms |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Term Place
open RangeLIS.Curve.Low (Ver Block TermOps)
open RangeLIS.Curve.Size (TermIn VerIn BlockIn plain_in layered_in one_start sized_nil lg_small)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open DynLIS.CubeOuter (lg)
open Pass (Term)

variable {b : ℕ} {W : Truth} {I : Place} {u D ω κ cφ cρ : ℕ} {fin : Prop} {H : ℤ}

theorem blank_in (h : 0 ≤ H) (t : Term) : TermIn H (blankOps t) := by
  obtain ⟨b1, b2⟩ := one_start (H := H) (x₀ := 0) (x₁ := 0) (by simpa) (by simpa)
  exact ⟨⟨b1, b2, sized_nil⟩, fun m s x hs => hs.mono (Nat.le_succ m)⟩

/-- **The items of a term.** -/
theorem items_in {τ : TermView} (hW : W.Ok b) (hI : I.Ok W) (h : τ.Good W I u D ω κ cφ cρ fin) (hω : 1 ≤ ω) (hH : (W.n : ℤ) + 2 ≤ H) : ∀ O ∈ τ.items (lg W.n), TermIn H O := by
  obtain ⟨-, r2, r3⟩ := place_range hI
  obtain ⟨⟨x0, x, x1, c0, c1⟩, c⟩ := h.box
  have x01 : τ.box.X₀ ≤ W.n := by omega
  have lz : τ.box.X₀ ≤ τ.box.C₀ := (term_fine hI h le_rfl).ends.1
  have lg' : ((lg W.n : ℕ) : ℤ) ≤ H := by have := lg_small W.n; omega
  have a : ∀ y : ℤ, 0 ≤ y → y ≤ W.n + 2 → |y| ≤ H := fun y h1 h2 => by rw [abs_of_nonneg h1]; omega
  intro O hO
  unfold TermView.items at hO
  cases e : τ.body with
  | ord s =>
    simp only [e, List.mem_singleton] at hO
    subst hO
    exact plain_in ⟨⟨a _ (by omega) (by omega), a _ (by omega) (by omega)⟩, ⟨a _ (by omega) (by omega), a _ (by omega) (by omega)⟩, lg'⟩
  | high ls =>
    simp only [e, List.mem_map] at hO
    obtain ⟨l, hl, rfl⟩ := hO
    unfold LayerView.ops
    split_ifs with h0
    · exact blank_in (by omega) _
    · have f := (layer_rec hW hI h hω le_rfl e hl h0).slab.pivots.2
      have f : l.W - 1 ≤ (W.n : ℤ) := f
      have w0 : 0 ≤ l.W := Int.natCast_nonneg _
      exact layered_in ⟨⟨a _ (by omega) (by omega), a _ (by omega) (by omega)⟩, ⟨a _ (by omega) (by omega), a _ (by omega) (by omega), by show τ.box.C₁ + 1 - τ.box.C₀ ≤ H; omega⟩,
        ⟨a 1 (by omega) (by omega), a (l.W + 1) (by omega) (by omega)⟩, lg'⟩

section
variable {n m d : ℕ} {V : GView}

/-- **All items of a group**, and their numbers. -/
theorem arr_in {P : TermOps Ver → Prop} (hP : ∀ j τ, (V.term j).val = some τ → ∀ O ∈ τ.items d, P O) : ∀ (L : List ℕ) (A : Items), (∀ O ∈ A.arr, P O) → A.at_.All (fun p => p.1 + p.2 ≤ A.arr.size) →
    (∀ O ∈ (itemsT n m d V L A).val.arr, P O) ∧ (itemsT n m d V L A).val.at_.All fun p => p.1 + p.2 ≤ (itemsT n m d V L A).val.arr.size
  | [], A, h1, h2 => ⟨h1, h2⟩
  | j :: L, A, h1, h2 => by
    simp only [itemsT, val_bind]
    rcases e : (V.term j).val with _ | τ
    · exact arr_in hP L A h1 h2
    · simp only [val_bind, val_mapL, val_appendL, List.map_id, List.append_nil]
      refine arr_in hP L _ (fun O hO => ?_) (Dic.All.put ?_ _ _ _ (h2.imp fun p hp => ?_))
      · rcases Array.mem_append.1 hO with hO | hO
        · exact h1 O hO
        · exact hP j τ e O (by simpa using hO)
      · simp
      · simp only [Array.size_append]; omega

/-- **The rectangles of the terms.** -/
theorem boxes_in {P : Term → Prop} (hP : ∀ j τ, (V.term j).val = some τ → P τ.box) : ∀ (L : List ℕ) (T : Dic (TermView × List Cols)), T.All (fun r => P r.1.box) → (termsT n m V L T).val.All fun r => P r.1.box
  | [], _, h => h
  | j :: L, T, h => by
    simp only [termsT, val_bind]
    rcases e : (V.term j).val with _ | τ
    · exact boxes_in hP L T h
    · simp only [val_bind]
      exact boxes_in hP L _ (Dic.All.put (P := fun r : TermView × List Cols => P r.1.box) (hP j τ e) _ _ _ h)
end

/-- **Line 1 of the sweep.** -/
theorem block_in {V : GView} {A : Items} {n m : ℕ} (hH : 0 ≤ H) (h : ∀ O ∈ A.arr, TermIn H O) : BlockIn H (blockOf n m V A) := fun k => by
  show TermIn H (A.arr.getD k (blankOps ⟨0, 0, 0, 0⟩))
  by_cases q : k < A.arr.size
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem q]; exact h _ (Array.getElem_mem q)
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; exact blank_in hH _

end RangeLIS.Short
