import RangeLIS.Curve.DoorSizeSmall

/-!
# The size of the stored numbers, searches 1: the tree of choice switches

**Paper:** `sec:formal`, "The size of the numbers".

`Sw` has two stores of thresholds at each node.  The program changes them only by `set`, never by `add`, and the initial function is a threshold.
So **all sums of tags are zero, and every stored number is a threshold itself**, not only a difference of two: at most `V`, if the pivots `p₀ … p₁ + 1` and the pivots of the changes are (`Vec.Fits 0 V`).

| here | says |
|---|---|
| `swN` | all numbers of the tree: ranges, depths, tags, values, minima |
| `SwIn H V` | the ranges are at most `H`, sums of tags are `0`, values at most `V` |
| `jointSet_in` | a repair keeps `SwIn`, **for all readers, matrices, names and intervals**; only the pivots of the changes must be small |

Nothing is asked of the meaning of the tree (`Sw.Is`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps
open RangeLIS.BelowHalf.Store (Vec Cold)
open DynLIS.CubeBlock.K3 (first)

def swN : Sw → List ℤ
  | .nil => []
  | .node lo hi l r => vecN lo ++ (vecN hi ++ (swN l ++ swN r))

/-- A store of thresholds: nothing was ever added. -/
structure ThIn (H V : ℤ) (v : Vec) : Prop where
  rng : v.In H
  fits : v.Fits 0 V

def SwIn (H V : ℤ) : Sw → Prop
  | .nil => True
  | .node lo hi l r => ThIn H V lo ∧ ThIn H V hi ∧ SwIn H V l ∧ SwIn H V r

variable {H V : ℤ} {X : Slab} {C : Pick} {C₀ : Cold} {t : ℤ → ℤ → Steps Bool} {f a : Entry}

theorem ThIn.sized {v : Vec} (h : ThIn H V v) (hH : 0 ≤ H) (hV : 0 ≤ V) : Sized (2 * H + V + 3) (vecN v) := (vec_sized h.rng h.fits hV hH).mono (by omega)

/-- **All numbers of the tree.** -/
theorem SwIn.sized (hH : 0 ≤ H) (hV : 0 ≤ V) : ∀ {T : Sw}, SwIn H V T → Sized (2 * H + V + 3) (swN T)
  | .nil, _ => sized_nil
  | .node .., h => sized_append.2 ⟨h.1.sized hH hV, sized_append.2 ⟨h.2.1.sized hH hV, sized_append.2 ⟨h.2.2.1.sized hH hV, h.2.2.2.sized hH hV⟩⟩⟩

/-- What the program has to know of a slab: its names and its pivots are small. -/
structure SlabIn (H V : ℤ) (X : Slab) : Prop where
  names : |X.i₀| ≤ H ∧ |X.i₁| ≤ H
  pivots : |X.p₀| ≤ V ∧ |X.p₁ + 1| ≤ V

theorem SlabIn.pos (h : SlabIn H V X) : 0 ≤ H ∧ 0 ≤ V := ⟨(abs_nonneg _).trans h.names.1, (abs_nonneg _).trans h.pivots.1⟩

/-- A threshold found by bisection, whatever the tests say. -/
theorem first_in (h : SlabIn H V X) (q : ℤ → Steps Bool) : |(first X.p₀ X.p₁ q).val| ≤ V := by
  have := RangeLIS.BelowHalf.Dual.first_near q X.p₀ X.p₁
  have a := h.pivots
  simp only [abs_le] at *; omega

theorem coldTh_small (h : SlabIn H V X) (tie : Bool) (x y : ℤ) : (coldTh C X tie x y).Small V :=
  ⟨fun _ => first_in h _, fun _ _ => by simpa [coldTh] using h.pos.2⟩

/-! ### The changes of one store -/

theorem ThIn.set {v : Vec} (h : ThIn H V v) (hC : C₀.Small V) (l r : ℤ) {c : ℤ} (hc : |c| ≤ V) : ThIn H V (v.set C₀ l r c).val :=
  ⟨h.rng, Vec.set_size hC (by omega) h.fits l r hc⟩

theorem th_start (h : SlabIn H V X) : ThIn H V (Vec.start X.i₀ X.i₁).val := ⟨RangeLIS.BelowHalf.Piece.vec_in h.names.1 h.names.2, Vec.start_size _ _ le_rfl⟩

/-- The pivots of a list of changes are small. -/
def PivIn (V : ℤ) (L : List Shift) : Prop := ∀ u ∈ L, |u.1| ≤ V ∧ |u.1 + 1| ≤ V

theorem clamp_in {F : Vec} (h : ThIn H V F) (hC : C₀.Small V) {p : ℤ} (hp : |p| ≤ V ∧ |p + 1| ≤ V) : ThIn H V (clampT C₀ X t F p).val := by
  simp only [clampT, val_bind]
  exact (h.set hC _ _ hp.2).set hC _ _ hp.1

theorem clamps_in (hC : C₀.Small V) : ∀ (L : List Shift) (F : Vec), ThIn H V F → PivIn V L → ThIn H V (clampsT C₀ X t F L).val
  | [], _, h, _ => h
  | u :: L, F, h, hp => by
    simp only [clampsT, val_bind]
    exact clamps_in hC L _ (clamp_in h hC (hp u List.mem_cons_self)) fun w hw => hp w (List.mem_cons_of_mem _ hw)

theorem rows_in (hX : SlabIn H V X) (hC : C₀.Small V) : ∀ (L : List Shift) (F : Vec), ThIn H V F → ThIn H V (rowsOverT C₀ X t F L).val
  | [], _, h => h
  | u :: L, F, h => by
    simp only [rowsOverT, rowT, val_bind]
    exact rows_in hX hC L _ (h.set hC _ _ (first_in hX _))

/-! ### The repair -/

theorem open_in (hX : SlabIn H V X) {T : Sw} (h : SwIn H V T) : let n := (openT X T).val; ThIn H V n.1 ∧ ThIn H V n.2.1 ∧ SwIn H V n.2.2.1 ∧ SwIn H V n.2.2.2 := by
  cases T with
  | nil => exact ⟨th_start hX, th_start hX, trivial, trivial⟩
  | node lo hi l r => exact h

theorem repair_in (hX : SlabIn H V X) : ∀ (d : ℕ) (x y : ℤ) (T : Sw) (U L : List Shift), SwIn H V T → PivIn V L → SwIn H V (repairT C X f a d x y T U L).val
  | 0, _, _, _, _, _, h, _ => h
  | d + 1, x, y, T, U, L, h, hp => by
    have hp' : PivIn V (filterL (cuts x y) L).val := fun u hu => hp u (List.mem_of_mem_filter hu)
    have n := open_in hX h
    simp only [repairT, val_bind, val_ite, val_pure]
    split_ifs
    · exact h
    · exact ⟨rows_in hX (coldTh_small hX _ _ _) _ _ (clamps_in (coldTh_small hX _ _ _) _ _ n.1 hp'), rows_in hX (coldTh_small hX _ _ _) _ _ (clamps_in (coldTh_small hX _ _ _) _ _ n.2.1 hp'),
        repair_in hX d _ _ _ _ _ n.2.2.1 hp', repair_in hX d _ _ _ _ _ n.2.2.2 hp'⟩

/-- **A repair keeps the bound**, with the same `V`: it does not grow with the number of changes. -/
theorem jointSet_in (hX : SlabIn H V X) {J : Sw} (h : SwIn H V J) (U : List Shift) {L : List Shift} (hp : PivIn V L) : SwIn H V (jointSetT C X f a J U L).val := repair_in hX _ _ _ _ _ _ h hp

end RangeLIS.Curve.Size
