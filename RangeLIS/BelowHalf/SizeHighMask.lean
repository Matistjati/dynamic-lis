module

public import RangeLIS.BelowHalf.PieceEditDefs
public import RangeLIS.BelowHalf.SizeCells
public import RangeLIS.BelowHalf.SizePart

/-!
# The size of the numbers in the masks of a ticket

**`Mask.In V D`**: all values in the eight stores of `D` are between `-V` and `V`. `build_in`: a mask of rectangles with corners at most `V`. `rects` keeps only rectangles that are not empty, and
each side is cut to the term at one end; so **`short_mask`** and **`leg_mask`** bound the masks of an edit by the coordinates of the term, the bound `n` of the store, and the number of the reports,
whatever the imported indices report.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Store

open Steps DynLIS.CubeBlock

/-- All values. -/
def Seg.In (V : ℤ) : K3.Seg → Prop
  | .leaf v => |v| ≤ V
  | .node l r => Seg.In V l ∧ Seg.In V r

/-- All values, and the range for `n`. -/
def Map.In (n : ℕ) (V : ℤ) (m : SegMap) : Prop := Seg.In V m.t ∧ m.k = (K3.wide n).val.1 ∧ m.w = (K3.wide n).val.2

variable {n : ℕ} {V : ℤ}

theorem const_in {v : ℤ} (h : |v| ≤ V) : Map.In n V (SegMap.const n v).val := ⟨h, rfl, rfl⟩

theorem set_in {m : SegMap} (h : Map.In n V m) (a b : ℤ) {v : ℤ} (hv : |v| ≤ V) : Map.In n V (m.set a b v).val :=
  ⟨K3.paint_size a b v hv (Seg.In V) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) _ _ _ _ h.1, h.2⟩

theorem cut_in {m : SegMap} (h : Map.In n V m) (p : ℤ) {w : ℤ} (hw : |w| ≤ V) : Map.In n V (cut n m p w).val := by
  simp only [cut, val_bind, val_ite]
  split_ifs
  · exact set_in h _ _ hw
  · exact h

def Dir.In (n : ℕ) (V : ℤ) (D : Dir) : Prop := Map.In n V D.lo ∧ Map.In n V D.up ∧ Map.In n V D.past ∧ Map.In n V D.next

/-- Corners of a rectangle. -/
def Rect.Small (V : ℤ) (r : Rect) : Prop := |r.a| ≤ V ∧ |r.b| ≤ V ∧ |r.u| ≤ V ∧ |r.v| ≤ V

theorem empty_in {L U : ℤ} (hn : (n : ℤ) + 1 ≤ V) (hL : |L| ≤ V) (hU : |U| ≤ V) : (Dir.empty n L U).val.In n V := by
  simp only [Dir.empty, val_bind, val_pure]
  exact ⟨const_in hU, const_in (by rwa [abs_neg]), const_in (by rw [abs_le]; omega), const_in (by rw [abs_le]; omega)⟩

theorem putAll_in : ∀ (rs : List Rect) (D : Dir), (∀ r ∈ rs, r.Small V) → D.In n V → (D.putAll n rs).val.In n V
  | [], D, _, h => h
  | r :: rs, D, hr, h => by
    obtain ⟨a, b, u, v⟩ := hr r List.mem_cons_self
    simp only [Dir.putAll, val_bind]
    refine putAll_in rs _ (fun r h => hr r (List.mem_cons_of_mem _ h)) ?_
    simp only [Dir.put, val_ite, val_bind, val_pure]
    split_ifs
    · exact ⟨cut_in h.1 _ u, cut_in h.2.1 _ (by rwa [abs_neg]), cut_in h.2.2.1 _ (by rwa [abs_neg]), cut_in h.2.2.2 _ a⟩
    · exact h

/-- Both directories. -/
def Mask.In (n : ℕ) (V : ℤ) (D : Mask) : Prop := D.rows.In n V ∧ D.cols.In n V

theorem build_in {R R' L L' : ℤ} (hn : (n : ℤ) + 1 ≤ V) (h1 : |R| ≤ V) (h2 : |R' + 1| ≤ V) (h3 : |L| ≤ V) (h4 : |L' + 1| ≤ V) {rs : List Rect} (hr : ∀ r ∈ rs, r.Small V) :
    (Mask.build n R R' L L' rs).val.In n V := by
  simp only [Mask.build, val_bind, val_pure, val_mapL]
  refine ⟨putAll_in _ _ hr (empty_in hn h3 h4), putAll_in _ _ (fun r h => ?_) (empty_in hn h1 h2)⟩
  obtain ⟨r', h', rfl⟩ := List.mem_map.1 h
  obtain ⟨a, b, u, v⟩ := hr r' h'
  exact ⟨u, v, a, b⟩

end RangeLIS.BelowHalf.Store

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store
open DynLIS.CubeOuter (Band Jump)

variable {σs σl : Type} {K : Inner σs σl} {q : Spot} {t : Term} {Y V : ℤ} {n : ℕ}

/-- The rectangles that `rects` keeps are not empty, and come from the reports. -/
theorem rects_mem {α : Type} (f : ℕ → α → Steps (Option Rect)) : ∀ (xs : List α) (k : ℕ), ∀ r ∈ (rects f k xs).val, (r.a < r.b ∧ r.u < r.v) ∧ ∃ i x, i < k + xs.length ∧ k ≤ i ∧ (f i x).val = some r
  | [], k, r, h => by simp [rects] at h
  | x :: xs, k, r, h => by
    have ih := rects_mem f xs (k + 1) r
    have up : r ∈ (rects f (k + 1) xs).val → (r.a < r.b ∧ r.u < r.v) ∧ ∃ i x, i < k + (x :: xs).length ∧ k ≤ i ∧ (f i x).val = some r := fun h => by
      obtain ⟨a, i, y, b, c, d⟩ := ih h
      exact ⟨a, i, y, by simp only [List.length_cons]; omega, by omega, d⟩
    simp only [rects, val_bind] at h
    split at h
    · exact up h
    · rename_i R hR
      simp only [val_pure] at h
      split_ifs at h with hab
      · rcases List.mem_cons.1 h with rfl | h
        · exact ⟨hab, k, x, by simp only [List.length_cons]; omega, le_rfl, hR⟩
        · exact up h
      · exact up h

theorem rectOf_in (ht : t.In Y) (hV : Y + 1 ≤ V) (y : ℤ) (xs : List Band) (k : ℕ) : ∀ r ∈ (rects (fun k b => return rectOf t y k b) k xs).val, r.Small V := by
  intro r hr
  obtain ⟨⟨a, b⟩, i, x, -, -, h⟩ := rects_mem _ _ _ r hr
  obtain ⟨t1, t2, t3, t4⟩ := ht
  simp only [val_pure, rectOf, Option.some.injEq] at h
  subst h
  simp only [Rect.Small, abs_le] at *; omega

theorem rectOne_in (ht : t.In Y) (hV : Y + 1 ≤ V) (ps : Array Point) (xs : List (Option Band × Option Jump)) (hx : (xs.length : ℤ) ≤ V) : ∀ r ∈ (rects (fun k o => return rectOne t ps k o) 0 xs).val, r.Small V := by
  intro r hr
  obtain ⟨⟨a, b⟩, i, x, hi, -, h⟩ := rects_mem _ _ _ r hr
  obtain ⟨t1, t2, t3, t4⟩ := ht
  simp only [val_pure, rectOne, Option.map_eq_some_iff] at h
  obtain ⟨B, -, rfl⟩ := h
  simp only [Rect.Small, abs_le] at *; omega

theorem rectTwo_in (ht : t.In Y) (hV : Y + 1 ≤ V) (ps : Array Point) (xs : List (Option Band × Option Jump)) (hx : (xs.length : ℤ) ≤ V) : ∀ r ∈ (rects (fun k o => return rectTwo t ps k o) 0 xs).val, r.Small V := by
  intro r hr
  obtain ⟨⟨a, b⟩, i, x, hi, -, h⟩ := rects_mem _ _ _ r hr
  obtain ⟨t1, t2, t3, t4⟩ := ht
  simp only [val_pure, rectTwo, Option.map_eq_some_iff] at h
  obtain ⟨B, -, rfl⟩ := h
  simp only [Rect.Small, abs_le] at *; omega

/-- **The mask of a short term.** -/
theorem short_mask (ht : t.In Y) (hV : Y + 1 ≤ V) (hn : (n : ℤ) + 1 ≤ V) (y : ℤ) (xs : List Band) (k : ℕ) :
    (Mask.build n t.l t.h t.v t.w (rects (fun k b => return rectOf t y k b) k xs).val).val.In n V := by
  have r := rectOf_in ht hV y xs k
  obtain ⟨t1, t2, t3, t4⟩ := ht
  exact build_in hn (t1.trans (by omega)) (by rw [abs_le] at *; omega) (t3.trans (by omega)) (by rw [abs_le] at *; omega) r

def LegEdit.In (n : ℕ) (V : ℤ) : LegEdit → Prop
  | .one D => D.In n V
  | .two D => D.In n V

/-- **The mask of a layer**, for at most `V` reports. -/
theorem leg_mask (ht : t.In Y) (hY : 1 ≤ Y) (hV : Y + 1 ≤ V) (hn : (n : ℤ) + 1 ≤ V) {ps : Array Point} (hp : (ps.size : ℤ) ≤ Y) (xs : List (Option Band × Option Jump)) (hx : (xs.length : ℤ) ≤ V) :
    (legEdit n t ps xs).val.In n V := by
  have r1 := rectOne_in ht hV ps xs hx
  have r2 := rectTwo_in ht hV ps xs hx
  obtain ⟨t1, t2, t3, t4⟩ := ht
  have z0 : |(0 : ℤ)| ≤ V := by simp; omega
  have s : |(ps.size : ℤ) - 1 + 1| ≤ V := by rw [abs_le]; omega
  simp only [legEdit, val_bind]
  split
  · simp only [val_bind, val_pure]
    exact build_in hn z0 s (t3.trans (by omega)) (by rw [abs_le] at *; omega) r2
  · rename_i R Rs e
    simp only [val_bind, val_pure]
    rw [e] at r1
    exact build_in hn (t1.trans (by omega)) (by rw [abs_le] at *; omega) z0 s r1

end RangeLIS.BelowHalf.Piece
