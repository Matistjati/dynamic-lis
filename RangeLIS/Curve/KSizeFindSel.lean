import RangeLIS.Curve.DoorSizeSmallMain
import RangeLIS.PaperText.LSizeInside
import RangeLIS.BelowHalf.SizeThin

/-!
# The size of the stored numbers, the versions of the small terms (1): what is said of one version

**Paper:** `sec:formal`, "The size of the numbers".

`DoorSizeSmall.lean` leaves three gaps, each named `_ver`: the versions in the logs of an ordinary term, of a high term, and of the selectors of a high term.  Here is the predicate for each of them, with one bound `V`:

| log | predicate | what is stored |
|---|---|---|
| `Ordi.log` | `ordVerIn` | the state of the short index (`S`), the mask of the event |
| `High.log` | `layVerIn` | the state of the legs (`G`), the changes of both legs, their two R1 indices, the four trees of T2: places and numbers of breakpoints |
| `Fast.log` | `selIn` | the number of the last pivot below the divider, two trees, the pending maps and their number |

`KitIn`: what is asked of the inner structures of paper 2, for any points and events, right or wrong.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps WaveLIS
open RangeLIS.BelowHalf.Piece (winOf rects rectOne rectTwo rects_mem rectOne_in rectTwo_in)
open RangeLIS.BelowHalf.Sel (build_in build_thin upto upto_in)
open RangeLIS.Curve.Little

variable {σs σl : Type} {V Y : ℤ}

/-- **What is asked of the inner structures**: `S k`, `G k` hold for a state after at most `k` events, `m` bounds the number of points and pivots at the build, `C` their coordinates. -/
structure KitIn (K : Kit σs σl) (q : Site) (C : ℤ) (m : ℕ) (S : ℕ → σs → Prop) (G : ℕ → σl → Prop) : Prop where
  short_new : ∀ (t : BelowHalf.Term) (Z : List Point), |t.l| ≤ C → Z.length ≤ m → S 0 ((K.shorts q.spot).build (winOf t 0) Z).val
  short_event : ∀ {k s} (z : Point) (up : Bool), S k s → S (k + 1) ((K.shorts q.spot).event s z up).val.2.1
  leg_new : ∀ (W : DynLIS.CubeOuter.Win) (Z ps : List Point), (∀ z ∈ Z, PtIn C z) → (∀ z ∈ ps, PtIn C z) → Z.length ≤ m → ps.length ≤ m → G 0 ((K.legs q.spot).build W Z ps).val
  leg_event : ∀ {k s} (z : Point) (up : Bool), G k s → G (k + 1) ((K.legs q.spot).event s z up).val.2.1 ∧ ((K.legs q.spot).event s z up).val.2.2.length ≤ m
  short_mono : ∀ {k k' s}, k ≤ k' → S k s → S k' s
  leg_mono : ∀ {k k' s}, k ≤ k' → G k s → G k' s

/-! ### One version -/

def ordVerIn (n : ℕ) (V : ℤ) (S : σs → Prop) (v : OrdVer σs) : Prop := S v.st ∧ ∀ D, v.cut = some D → D.In n V

/-- The changes of a leg: how many, their places, and the sign. -/
def shiftsIn (V : ℤ) (L : List Shift) : Prop := (L.length : ℤ) ≤ V ∧ ∀ x ∈ L, |x.1| ≤ V ∧ |x.2.1| ≤ V ∧ |x.2.2.1| ≤ V ∧ |x.2.2.2| ≤ 1

/-- A tree of winners: every number in it is a row or a column, and no node has more than `V` breakpoints. -/
def treeIn (V : ℤ) (T : BelowHalf.Sel.Tree) : Prop := T.In V ∧ T.Thin V

def layVerIn (V : ℤ) (G : σl → Prop) (v : LayVer σl) : Prop :=
  G v.st ∧ (shiftsIn V v.VA ∧ shiftsIn V v.VC) ∧ ((∀ I, v.A = some I → Sized V (indexN I)) ∧ ∀ I, v.C = some I → Sized V (indexN I)) ∧ treeIn V v.t₀₀ ∧ treeIn V v.t₀₁ ∧ treeIn V v.t₁₀ ∧ treeIn V v.t₁₁

/-- The map of one event: two arrays over the pivots. -/
def endsIn (V : ℤ) (e : Rates.Ends) : Prop := ((e.lo.size : ℤ) ≤ V ∧ (e.hi.size : ℤ) ≤ V) ∧ (∀ x ∈ e.lo.toList, |x| ≤ V) ∧ ∀ x ∈ e.hi.toList, |x| ≤ V

/-- **The selector of one layer**: every number is a row, a column or the number of a pivot, and there are at most `D` pending maps. -/
def selIn (V : ℤ) (D : ℕ) (s : Rates.Selector) : Prop :=
  |s.m| ≤ V ∧ ((∀ T, s.low = some T → treeIn V T) ∧ ∀ T, s.up = some T → treeIn V T) ∧ (∀ e ∈ s.log, endsIn V e.1 ∧ endsIn V e.2) ∧ s.log.length = s.k ∧ s.k ≤ D

/-! ### Trees -/

theorem tree_in_up {A B : ℤ} (h : A ≤ B) : ∀ {T : BelowHalf.Sel.Tree}, T.In A → T.In B
  | .one _ _, a => ⟨a.1.trans h, a.2.trans h⟩
  | .two _ _ _ _ _, a => ⟨a.1.trans h, a.2.1.trans h, fun x hx => ⟨(a.2.2.1 x hx).1.trans h, (a.2.2.1 x hx).2.trans h⟩, tree_in_up h a.2.2.2.1, tree_in_up h a.2.2.2.2⟩

theorem tree_thin_up {A B : ℤ} (h : A ≤ B) : ∀ {T : BelowHalf.Sel.Tree}, T.Thin A → T.Thin B
  | .one _ _, _ => trivial
  | .two _ _ _ _ _, a => ⟨a.1.trans h, tree_thin_up h a.2.1, tree_thin_up h a.2.2⟩

theorem tree_of {S : BelowHalf.Sel.Src} {B : BelowHalf.Sel.Frame} (hB : B.In Y S) (hV : 2 * Y + 3 ≤ V) {es : List ℤ} (he : ∀ y ∈ es, |y| ≤ Y) : treeIn V (BelowHalf.Sel.Tree.build S B es).val := by
  have y0 : 0 ≤ Y := (abs_nonneg _).trans hB.n0
  exact ⟨tree_in_up (by omega) (build_in hB he), tree_thin_up hV (build_thin hB he)⟩

theorem countT_in : ∀ (m : ℕ) (k : ℤ), ∀ y ∈ (countT m k).val, k ≤ y ∧ y < k + m
  | 0, k, y, h => by simp [countT] at h
  | m + 1, k, y, h => by
    simp only [countT, val_bind, val_pure, List.mem_cons] at h
    rcases h with rfl | h
    · push_cast; omega
    · have := countT_in m (k + 1) y h; push_cast; omega

theorem edge_in {r₀ r₁ c₀ c₁ : ℤ} (h : (|r₀| ≤ Y ∧ |r₁| ≤ Y) ∧ |c₀| ≤ Y ∧ |c₁| ≤ Y) (hV : 2 * Y + 3 ≤ V) (w : ℤ → Steps ℤ) (m : Entry) : treeIn V (edgeTreeT r₀ r₁ c₀ c₁ w m).val := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have y0 : 0 ≤ Y := (abs_nonneg _).trans h1
  simp only [edgeTreeT, val_bind]
  refine tree_of (Y := Y) ⟨h3, h4, h1, h2, by simpa using y0, fun z _ => by change |(0 : ℤ)| ≤ _; simp; omega⟩ hV fun y hy => ?_
  have := countT_in _ _ y hy
  rw [abs_le] at *; omega

/-! ### The changes of a leg -/

theorem rects_len {α : Type} (f : ℕ → α → Steps (Option BelowHalf.Store.Rect)) : ∀ (xs : List α) (k : ℕ), (rects f k xs).val.length ≤ xs.length
  | [], _ => by simp [rects]
  | x :: xs, k => by
    have ih := rects_len f xs (k + 1)
    simp only [rects, val_bind]
    split
    · simp only [val_pure, List.length_cons]; omega
    · simp only [val_pure]; split_ifs <;> simp only [List.length_cons] <;> omega

theorem sign_in (up : Bool) : |BelowHalf.Dual.sign up| ≤ 1 := by cases up <;> decide

theorem weight_one : ∀ (L : List Rect), (∀ x ∈ L, |x.2| ≤ 1) → weight L ≤ L.length
  | [], _ => by simp [weight]
  | x :: L, h => by
    have a := weight_one L fun y hy => h y (List.mem_cons_of_mem _ hy)
    have b := h x List.mem_cons_self
    simp only [weight, List.map_cons, List.sum_cons, List.length_cons] at *; push_cast; omega

theorem index_of {r₀ r₁ c₀ c₁ : ℤ} (h : (|r₀| ≤ Y ∧ |r₁| ≤ Y) ∧ |c₀| ≤ Y ∧ |c₁| ≤ Y) (hV : 14 * Y + 5 ≤ V) {L : List Rect} (hl : (L.length : ℤ) ≤ Y) (h1 : ∀ x ∈ L, |x.2| ≤ 1) : Sized V (indexN (rectsT r₀ r₁ c₀ c₁ L).val) :=
  (rects_in h L).mono (by have := weight_one L h1; omega)

end RangeLIS.Curve.Size
