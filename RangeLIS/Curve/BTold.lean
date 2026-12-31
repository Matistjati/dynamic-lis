import RangeLIS.Curve.BStory
import RangeLIS.BelowHalf.PieceAEdit

/-!
# B4, a high cell: the lists of the changes of one event

**Paper:** `lem:small`, `lem:small-lists`.

* `Told r V m`: the list `V` of a version has the changes `m p y` of the pivots `p = 0 … r - 1`, in this order, one interval for each pivot.
* **`told_one`**, **`told_two`**: true for the lists `VA`, `VC` that `layEventT` makes, with the masks `maskA`, `maskB` of paper 2.

Both proofs are in `ERightMarks.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open RangeLIS.BelowHalf.Piece
open DynLIS.CubeOuter (Band Jump)

/-- **The list of the changes of one leg**: `m p y` says that the entry `y` of the pivot `p` changes. -/
structure Told (r : ℕ) (V : List Shift) (m : ℤ → ℤ → Prop) : Prop where
  sorted : V.Pairwise fun v w => v.1 < w.1
  inside : ∀ v ∈ V, 0 ≤ v.1 ∧ v.1 < r
  mem : ∀ p y, m p y ↔ ∃ v ∈ V, v.1 = p ∧ v.2.1 ≤ y ∧ y ≤ v.2.2.1

/-! ### The reports -/

/-- The rectangles come in the order of the marks. -/
theorem rects_order {α : Type} (f : ℕ → α → Option BelowHalf.Store.Rect) (key : BelowHalf.Store.Rect → ℤ) (hf : ∀ j x R, f j x = some R → key R = j) : ∀ (xs : List α) (t : ℕ),
    (rects (fun k x => return f k x) t xs).val.Pairwise (fun R Q => key R < key Q) ∧ ∀ R ∈ (rects (fun k x => return f k x) t xs).val, (t : ℤ) ≤ key R ∧ key R < t + xs.length
  | [], t => by simp [rects]
  | x :: xs, t => by
    obtain ⟨a, b⟩ := rects_order f key hf xs (t + 1)
    have b' : ∀ R ∈ (rects (fun k x => return f k x) (t + 1) xs).val, (t : ℤ) + 1 ≤ key R ∧ key R < t + (xs.length + 1) := fun R hR => by
      have := b R hR; push_cast at this; omega
    simp only [rects, val_bind, val_pure, List.length_cons]
    cases e : f t x with
    | none => exact ⟨a, fun R hR => by have := b' R hR; push_cast; omega⟩
    | some Q =>
      have k := hf t x Q e
      simp only [val_pure]
      split_ifs
      · refine ⟨List.pairwise_cons.2 ⟨fun R hR => by have := b' R hR; omega, a⟩, fun R hR => ?_⟩
        rcases List.mem_cons.1 hR with rfl | hR
        · push_cast; omega
        · have := b' R hR; push_cast; omega
      · exact ⟨a, fun R hR => by have := b' R hR; push_cast; omega⟩

variable {q : Spot} {t : BelowHalf.Term} {ps : Array Point} {W : List Point} {z : Point} {os : List (Option Band × Option Jump)}

/-- **The list `VA`.** -/
theorem told_one (hW : Sorted W) (ho : Heard q t ps W z os) (e : ℤ) :
    Told ps.size ((rects (fun k o => return rectOne t ps k o) 0 os).val.map fun R => ((R.u, R.a, R.b - 1, e) : Shift)) fun p x => maskA q t ps W z x p := by
  have key : ∀ (j : ℕ) (x : Option Band × Option Jump) R, rectOne t ps j x = some R → R.u = j ∧ R.v = R.u + 1 := fun j x R h => by
    obtain ⟨b, J⟩ := x
    cases b with
    | none => cases h
    | some b => cases h; exact ⟨rfl, rfl⟩
  obtain ⟨o1, o2⟩ := rects_order (rectOne t ps) (fun R => R.u) (fun j x R h => (key j x R h).1) os 0
  obtain ⟨rs, -, -⟩ := rects_spec (rectOne t ps) os 0
  refine ⟨List.pairwise_map.2 o1, fun v hv => ?_, fun p x => ?_⟩
  · obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hv
    have := o2 R hR; rw [ho.1] at this; push_cast at this; exact ⟨by omega, by omega⟩
  · rw [← one_cover hW ho x p]
    constructor
    · rintro ⟨R, hR, h1, h2⟩
      obtain ⟨⟨j, y, -, h3⟩, -⟩ := (rs R).1 hR
      have k := (key _ _ _ h3).2
      exact ⟨_, List.mem_map.2 ⟨R, hR, rfl⟩, by simp only; omega, h1.1, by simp only; omega⟩
    · rintro ⟨v, hv, h1, h2, h3⟩
      obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hv
      obtain ⟨⟨j, y, -, h4⟩, -⟩ := (rs R).1 hR
      have k := (key _ _ _ h4).2
      simp only at h1 h2 h3
      exact ⟨R, hR, ⟨h2, by omega⟩, by omega, by omega⟩

/-- **The list `VC`.** -/
theorem told_two (hW : Sorted W) (ho : Heard q t ps W z os) (e : ℤ) :
    Told ps.size ((rects (fun k o => return rectTwo t ps k o) 0 os).val.map fun R => ((R.a, R.u, R.v - 1, e) : Shift)) fun p j => maskB q t ps W z p j := by
  have key : ∀ (j : ℕ) (x : Option Band × Option Jump) R, rectTwo t ps j x = some R → R.a = j ∧ R.b = R.a + 1 := fun j x R h => by
    obtain ⟨b, J⟩ := x
    cases J with
    | none => cases h
    | some J => cases h; exact ⟨rfl, rfl⟩
  obtain ⟨o1, o2⟩ := rects_order (rectTwo t ps) (fun R => R.a) (fun j x R h => (key j x R h).1) os 0
  obtain ⟨rs, -, -⟩ := rects_spec (rectTwo t ps) os 0
  refine ⟨List.pairwise_map.2 o1, fun v hv => ?_, fun p j => ?_⟩
  · obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hv
    have := o2 R hR; rw [ho.1] at this; push_cast at this; exact ⟨by omega, by omega⟩
  · rw [← two_cover hW ho p j]
    constructor
    · rintro ⟨R, hR, h1, h2⟩
      obtain ⟨⟨i, y, -, h3⟩, -⟩ := (rs R).1 hR
      have k := (key _ _ _ h3).2
      exact ⟨_, List.mem_map.2 ⟨R, hR, rfl⟩, by simp only; omega, h2.1, by simp only; omega⟩
    · rintro ⟨v, hv, h1, h2, h3⟩
      obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hv
      obtain ⟨⟨i, y, -, h4⟩, -⟩ := (rs R).1 hR
      have k := (key _ _ _ h4).2
      simp only at h1 h2 h3
      exact ⟨R, hR, ⟨by omega, by omega⟩, h2, by omega⟩

end RangeLIS.Curve.Little
