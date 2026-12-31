import RangeLIS.Curve.GTerm
import RangeLIS.Curve.HNode

/-!
# One group: the layers of the visited cells, as one list with numbers

**Paper:** `lem:group-points`.

`layersOf e k H`: the layers of the cells on the list `H`, the cells numbered from `k`; it is the value of `seenT` (`seenT_spec`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open Steps
open RangeLIS.Curve.High (sumL sumL_nil sumL_cons sumL_le sumL_const sumL_add sumL_append)
open RangeLIS.Curve.Pass (Probe)
open DynLIS.CubeOuter (Price lg)

variable {σ τ α : Type}

/-- The layers of the cells of `H`, the cells numbered from `k`; `e D`: the end of the requests of a cell. -/
def layersOf (e : CellS σ τ → ℤ) : ℕ → List (CellS σ τ × ℤ) → List (Seen σ τ)
  | _, [] => []
  | k, x :: H => x.1.layers.map (fun Y => ⟨k, x.2, e x.1, x.1.box, Y⟩) ++ layersOf e (k + 1) H

variable {e : CellS σ τ → ℤ}

theorem layersOf_eq : ∀ (H : List (CellS σ τ × ℤ)) (k : ℕ),
    (((H.zipIdx k).map Prod.swap).map fun x : ℕ × CellS σ τ × ℤ => x.2.1.layers.map fun Y => (⟨x.1, x.2.2, e x.2.1, x.2.1.box, Y⟩ : Seen σ τ)).flatten = layersOf e k H
  | [], _ => rfl
  | x :: H, k => by
    rw [List.zipIdx_cons, List.map_cons, List.map_cons, List.flatten_cons, layersOf_eq H (k + 1)]; rfl

theorem layersOf_lay : ∀ (H : List (CellS σ τ × ℤ)) (k : ℕ), (layersOf e k H).map Seen.lay = (H.map Prod.fst).flatMap CellS.layers
  | [], _ => rfl
  | x :: H, k => by
    rw [layersOf, List.map_append, layersOf_lay H, List.map_map, List.map_cons, List.flatMap_cons]
    congr 1; exact List.map_id _

/-- Every layer knows its cell. -/
theorem layersOf_mem : ∀ {H : List (CellS σ τ × ℤ)} {k : ℕ} {Y : Seen σ τ}, Y ∈ layersOf e k H →
    ∃ x ∈ H, k ≤ Y.cell ∧ H[Y.cell - k]? = some x ∧ Y.a = x.2 ∧ Y.e = e x.1 ∧ Y.box = x.1.box ∧ Y.lay ∈ x.1.layers
  | x :: H, k, Y, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      exact ⟨x, List.mem_cons_self, le_rfl, by simp, rfl, rfl, rfl, hy⟩
    · obtain ⟨z, z1, z2, z3, z4⟩ := layersOf_mem h
      refine ⟨z, List.mem_cons_of_mem _ z1, by omega, ?_, z4⟩
      rw [show Y.cell - k = (Y.cell - (k + 1)) + 1 by omega, List.getElem?_cons_succ]; exact z3

/-- The layers with one number are the layers of this cell. -/
theorem layersOf_cell : ∀ {H : List (CellS σ τ × ℤ)} {k v : ℕ} {x : CellS σ τ × ℤ}, H[v]? = some x → ((layersOf e k H).filter fun Y => decide (Y.cell = k + v)).map Seen.lay = x.1.layers
  | x :: H, k, 0, y, h => by
    obtain rfl : x = y := by simpa using h
    rw [layersOf, List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil, List.map_map]
    · exact List.map_id _
    · intro Y hY
      obtain ⟨-, -, h1, -⟩ := layersOf_mem hY
      simp only [decide_eq_true_eq]; omega
    · intro Y hY
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hY
      simp
  | x :: H, k, v + 1, y, h => by
    rw [layersOf, List.filter_append, List.filter_eq_nil_iff.2, List.nil_append]
    · have := layersOf_cell (H := H) (k := k + 1) (v := v) (x := y) (by simpa using h)
      rw [show k + (v + 1) = k + 1 + v by omega]; exact this
    · intro Y hY
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hY
      simp only [decide_eq_true_eq]; omega

/-- Counting layers by a property of their cells. -/
theorem layersOf_count (p : Box → Bool) : ∀ (H : List (CellS σ τ × ℤ)) (k : ℕ), (layersOf e k H).countP (fun Y => p Y.box) = sumL ((H.map Prod.fst).filter fun D => p D.box) fun D => D.layers.length
  | [], _ => rfl
  | x :: H, k => by
    rw [layersOf, List.countP_append, layersOf_count p H, List.countP_map, List.map_cons, List.filter_cons]
    cases h : p x.1.box
    · rw [if_neg (by simp), List.countP_eq_zero.2 (by simp [h]), Nat.zero_add]
    · rw [if_pos rfl, sumL_cons, List.countP_eq_length.2 (by simp [h])]

/-- Positions with a property, counted on the list. -/
theorem range_count (P : α → Prop) [DecidablePred P] (Q : ℕ → Prop) [DecidablePred Q] : ∀ {L : List α}, (∀ c x, L[c]? = some x → (Q c ↔ P x)) → ((List.range L.length).filter fun c => decide (Q c)).length = L.countP fun x => decide (P x) := by
  intro L h
  have e : (List.range L.length).filter (fun c => decide (Q c)) = ((L.zipIdx 0).filter fun x => decide (P x.1)).map Prod.snd := by
    have : List.range L.length = (L.zipIdx 0).map Prod.snd := by rw [List.zipIdx_map_snd, List.range_eq_range']
    rw [this, List.filter_map]
    congr 1
    refine List.filter_congr fun x hx => ?_
    have := (List.mk_mem_zipIdx_iff_le_and_getElem?_sub.1 (show (x.1, x.2) ∈ L.zipIdx 0 from hx)).2
    exact decide_eq_decide.2 (h x.2 x.1 (by simpa using this))
  rw [e, List.length_map, ← List.countP_eq_length_filter]
  conv_rhs => rw [← List.zipIdx_map_fst 0 L, List.countP_map]
  rfl

/-- A sum over a sub-multiset is smaller. -/
theorem sumL_subperm {L L' : List α} (h : L.Subperm L') (f : α → ℕ) : sumL L f ≤ sumL L' f := by
  obtain ⟨M, h1, h2⟩ := h
  calc sumL L f = sumL M f := ((h1.map f).sum_eq).symm
    _ ≤ sumL L' f := High.sumL_sublist h2

theorem subperm_filter {L L' : List α} (h : L.Subperm L') (p : α → Bool) : (L.filter p).Subperm (L'.filter p) := by
  obtain ⟨M, h1, h2⟩ := h
  exact ⟨M.filter p, h1.filter p, h2.filter p⟩

theorem subperm_flatMap {β : Type} {L L' : List α} (h : L.Subperm L') (g : α → List β) : (L.flatMap g).Subperm (L'.flatMap g) := by
  obtain ⟨M, h1, h2⟩ := h
  refine ⟨M.flatMap g, h1.flatMap_right g, ?_⟩
  clear h1
  induction h2 with
  | slnil => exact .slnil
  | cons a _ ih => rw [List.flatMap_cons]; exact ih.trans (List.sublist_append_right _ _)
  | cons_cons a _ ih => rw [List.flatMap_cons, List.flatMap_cons]; exact (List.Sublist.refl _).append ih

theorem subperm_nodup {L L' : List α} (h : L.Subperm L') (hd : L'.Nodup) : L.Nodup := by
  obtain ⟨M, h1, h2⟩ := h
  exact h1.nodup_iff.1 (hd.sublist h2)

end RangeLIS.Curve.One
