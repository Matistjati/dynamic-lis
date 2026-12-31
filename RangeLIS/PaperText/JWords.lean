import RangeLIS.PaperText.JSize
import RangeLIS.PaperText.JState
import RangeLIS.BelowHalf.SizeWordsPiece

/-!
# All numbers of one live maximum of one input, and of the interval that a change returns

`JSize.lean` bounds the values and tags in the three stores.  Here: the numbers that no change touches (`CellT.Sites`: number of the input, first and last row, first column, ends of the stores), the returned interval `J` (`weightT_close`,
`matrixT_close`), and all together, **`cellT_words`**: after `k` changes every stored number is at most the bound `Bd` of the library for a whole program (`Words.Big`), which is polynomial in `n`.  The statements are those of the library for `Cell`
(`SizeHighCell.lean`, `SizeHighWave.lean`, `SizeWordsPiece.lean`) with one store less.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Sel RangeLIS.BelowHalf.Piece
open RangeLIS.BelowHalf.Dual (first_near last_near)

variable {B : Dual.Base} {R : LiveT} {E : Dual.Event} {M M' : ℤ → ℤ → Steps ℤ} {X : Ctx} {W M₀ Y c₀ O V C₀ : ℤ} {C : CellT} {k : ℕ}

/-! ### What no change touches -/

/-- The ends of the three stores. -/
def LiveT.In (Y : ℤ) (R : LiveT) : Prop := R.g.In Y ∧ R.e.In Y ∧ R.u.In Y

theorem changeT_in (h : R.In Y) : (changeT B M M' R E).val.1.In Y := by
  obtain ⟨h1, h2, h3⟩ := h
  have wr : ∀ {w : ℤ → Steps ℤ} {φ : ℕ → ℤ → Steps ℤ} (ks : List ℕ) {u : Vec}, u.In Y → (writeT B w φ ks u).val.In Y := by
    intro w φ ks
    induction ks with
    | nil => exact fun h => h
    | cons k ks ih =>
      intro u h
      simp only [writeT, val_bind, val_ite]
      split_ifs
      · exact ih h
      · exact ih h
  have sl : ∀ {v : Vec} {J : ℤ × ℤ} {l l' : ℤ → Steps (ℤ × ℤ)} {τ : ℤ}, v.In Y → (slackT B v E J l l' τ).val.In Y := fun h => by
    simp only [slackT, val_ite, val_bind]; split_ifs <;> exact h
  have sw : ∀ {v : Vec} {τ : ℤ}, v.In Y → (slackWT B v E τ).val.In Y := fun h => by
    unfold slackWT; split <;> exact h
  simp only [changeT, val_bind, val_pure]
  exact ⟨h1, sw (sl h2), wr _ h3⟩

/-- First and last row, first column, number of the input, and the ends of the stores. -/
structure CellT.Sites (Y : ℤ) (C : CellT) : Prop where
  lo : |C.s.lo| ≤ Y
  hi : |C.s.hi| ≤ Y
  x0 : |C.x0| ≤ Y
  num : |C.s.i| ≤ Y
  ends : C.R.In Y

theorem CellT.weightT_sites {m : ℤ → ℤ → Steps ℤ} (h : C.Sites Y) (up : Bool) (v w : ℤ) : (C.weightT X m up v w).val.1.Sites Y := ⟨h.lo, h.hi, h.x0, h.num, changeT_in h.ends⟩

theorem CellT.matrixT_sites {m m' : ℤ → ℤ → Steps ℤ} (h : C.Sites Y) (up : Bool) (D : Mask) : (C.matrixT X m m' up D).val.1.Sites Y := ⟨h.lo, h.hi, h.x0, h.num, changeT_in h.ends⟩

theorem cellT_sites {i c : ℤ} (hi : |i| ≤ Y) (h0 : |X.B.s0| ≤ Y) (h1 : |X.B.s1| ≤ Y) (hx : |X.B.x1| ≤ Y) (ha : ∀ z, X.B.s0 ≤ z → z ≤ X.B.s1 → |(X.S.adm z).val| ≤ Y) :
    ∀ C, (cellStartT X i c).val = some C → C.Sites Y := by
  intro C h
  simp only [cellStartT, Seed.make, val_bind, val_pure] at h
  split at h
  · simp at h
  · rename_i s hs
    have hl := (last_near (fun z => do let t ← X.S.adm z; return decide (t ≤ X.B.x1)) X.B.s0 X.B.s1).2
    split_ifs at hs with h2
    simp only [Option.some.injEq] at hs
    simp only [val_bind, val_pure, Option.some.injEq] at h
    subst hs h
    have a := ha _ (le_max_right (X.S.low i).val X.B.s0) (h2.trans hl)
    have l1 : |max (X.S.low i).val X.B.s0| ≤ Y := by rw [abs_le] at *; omega
    have l2 : |(DynLIS.CubeBlock.K3.last X.B.s0 X.B.s1 fun z => do let t ← X.S.adm z; return decide (t ≤ X.B.x1)).val| ≤ Y := by rw [abs_le] at *; omega
    exact ⟨l1, l2, a, hi, vec_in a hx, vec_in l1 l2, vec_in l1 l2⟩

/-! ### The returned interval -/

theorem LiveT.Fits.old (h : R.Fits O V) : R.old.Fits O V := ⟨h.g, h.g, h.u, h.e⟩

/-- **The interval `J`**, for any change of any version. -/
theorem intervalT_near (hB : B.Small C₀) (hV : C₀ + O ≤ V) (h : R.Fits O V) (h0 : |B.x0| ≤ V) (hr : ∀ s, |(E.rows s).val.1| ≤ V + 1) :
    |(changeT B M M' R E).val.2.1| ≤ V + 2 ∧ |(changeT B M M' R E).val.2.2| ≤ V + 2 := by
  have e : (changeT B M M' R E).val.2 = (Dual.changed B M R.old E).val := rfl
  rw [e]
  exact Dual.changed_near hB hV h.old h0 hr

theorem boundT_le (h : X.S.Small W M₀ Y) (hC : C.After (Seed.bound W M₀ Y c₀) c₀ k) : Y ≤ Seed.bound W M₀ Y c₀ := by
  have w0 := (abs_nonneg _).trans (h.F 0 0)
  have m0 := (abs_nonneg _).trans (h.M 0 0)
  have c0 := (abs_nonneg _).trans hC.1
  unfold Seed.bound; omega

theorem CellT.weightT_close (h : X.S.Small W M₀ Y) (hx : |X.B.x1| ≤ Y) (hC : C.After (Seed.bound W M₀ Y c₀) c₀ k) (hs : C.Sites Y) (m : ℤ → ℤ → Steps ℤ) (up : Bool) (v w : ℤ) :
    Close (Seed.bound W M₀ Y c₀ + 5 * k + 2) (C.weightT X m up v w).val.2 := by
  have y := boundT_le h hC
  simp only [CellT.weightT, val_bind, val_pure]
  refine intervalT_near (base_small h hx hC.1 C.x0) le_rfl hC.2 (hs.x0.trans (by omega)) fun z => ?_
  change |X.B.x1 + 1| ≤ _
  rw [abs_le] at *; omega

theorem CellT.matrixT_close (h : X.S.Small W M₀ Y) (hx : |X.B.x1| ≤ Y) (hC : C.After (Seed.bound W M₀ Y c₀) c₀ k) (hs : C.Sites Y) (m m' : ℤ → ℤ → Steps ℤ) (up : Bool) (D : Mask) :
    Close (Seed.bound W M₀ Y c₀ + 5 * k + 2) (C.matrixT X m m' up D).val.2 := by
  have y := boundT_le h hC
  simp only [CellT.matrixT, val_bind, val_pure]
  exact intervalT_near (base_small h hx hC.1 C.x0) le_rfl hC.2 (hs.x0.trans (by omega)) fun z => Dual.clip_near (hs.x0.trans (by omega)) (hx.trans (by omega)) _ z

/-! ### All numbers -/

/-- Every number that is stored for one input is at most `Bd`: `Words.cell` of the library for `CellT`. -/
def CellT.words (Bd : ℤ) : CellT → Prop
  | ⟨⟨i, lo, hi, c⟩, x0, ⟨g, e, u⟩⟩ => |i| ≤ Bd ∧ |lo| ≤ Bd ∧ |hi| ≤ Bd ∧ |c| ≤ Bd ∧ |x0| ≤ Bd ∧ Words.vec Bd g ∧ Words.vec Bd e ∧ Words.vec Bd u

/-- **All stored numbers of one input after `k` changes** are at most `Bd`, if `Bd` is large enough for the program (`Words.Big`: a polynomial in `n` and the number `Ev` of the events of an epoch): each has `O(log n)` bits. -/
theorem cellT_words {n Ev : ℕ} {Bd : ℤ} (b : Words.Big n Ev Bd) (hk : k ≤ 4 * Ev + Frame.highN n)
    (h : C.After (Piece.cap (Frame.highN n + Ev) (Frame.readN n) (Frame.coordN n)) (Frame.highN n + Ev) k) (s : C.Sites (Frame.coordN n)) : C.words Bd := by
  have c := b.coord; have d := Words.coord_ge n; obtain ⟨r, w⟩ := b.high; have u := b.cell
  have hk' : (k : ℤ) ≤ ((4 * Ev + Frame.highN n : ℕ) : ℤ) := by exact_mod_cast hk
  have p : 0 ≤ Piece.cap (Frame.highN n + Ev) (Frame.readN n) (Frame.coordN n) := by unfold Piece.cap Seed.bound; omega
  have m := h.stored p
  simp only [List.mem_append] at m
  obtain ⟨e1, e2, e3⟩ := s.ends
  refine ⟨s.num.trans (by omega), s.lo.trans (by omega), s.hi.trans (by omega), h.1.trans (by omega), s.x0.trans (by omega), Words.vec_of e1 (fun x hx => ?_) (by omega) (by omega),
    Words.vec_of e2 (fun x hx => ?_) (by omega) (by omega), Words.vec_of e3 (fun x hx => ?_) (by omega) (by omega)⟩
  · exact (m x (by simp [hx])).trans (by omega)
  · exact (m x (by simp [hx])).trans (by omega)
  · exact (m x (by simp [hx])).trans (by omega)

end RangeLIS.PaperText.Below
