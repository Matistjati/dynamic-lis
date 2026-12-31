module

public import RangeLIS.BelowHalf.PieceNameDefs
public import RangeLIS.BelowHalf.SizeLive

/-!
# The size of the numbers in a private copy, continued: initial functions, cells

The initial functions of a private copy (`SelSeedDefs.lean`) come from the shared selector: weights, maxima, gaps and witnesses. If the two readers of a selector never return more than `W` and
`M₀`, they are at most `W + M₀ + |c|`, or `2 (W + M₀)` for a gap (`cold_small`), **for any tree**, right or wrong.

**`Cell.After`**: a cell after at most `k` events. All its numbers are at most `C₀ + 10 k`. `Cell.make_size`, `weight_size`, `matrix_size`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Sel

open Steps Store
open Dual (first_near last_near)
open DynLIS.CubeBlock.K3 (first last)

variable {S : Src} {B : Frame} {T : Tree} {s : Seed} {W M₀ X : ℤ}

/-- Bounds for the readers of a selector, on all arguments; no row begins before `-X`. -/
structure Src.Small (S : Src) (W M₀ X : ℤ) : Prop where
  F : ∀ i z, |(S.F i z).val| ≤ W
  M : ∀ z x, |(S.M z x).val| ≤ M₀
  adm : ∀ z, -X ≤ (S.adm z).val

namespace Tree

theorem bid_size (h : S.Small W M₀ X) (i x z : ℤ) : |(bid S i x z).val| ≤ W + M₀ := by
  have h1 := h.F i z; have h2 := h.M z x
  simp only [bid, val_bind, val_pure]; rw [abs_le] at *; omega

theorem full_size (h : S.Small W M₀ X) (i x : ℤ) : ∀ T : Tree, |(T.full S i x).val| ≤ W + M₀
  | one _ r => bid_size h i x r
  | two l r sw p q => by
    simp only [full, val_bind, val_ite]
    split_ifs
    · exact full_size h i x q
    · exact full_size h i x p

theorem part_size (h : S.Small W M₀ X) (i x a b : ℤ) : ∀ T : Tree, |(T.part S i x a b).val| ≤ W + M₀
  | one _ r => bid_size h i x _
  | two l r sw p q => by
    simp only [part, val_bind, val_ite, val_pure]
    split_ifs
    · exact full_size h i x _
    · exact part_size h i x a b p
    · exact part_size h i x a b q
    · exact abs_max_le_max_abs_abs.trans (max_le (part_size h i x a b p) (part_size h i x a b q))

theorem best_size (h : S.Small W M₀ X) (T : Tree) (i x a b : ℤ) : |((T.best S B i x a b).val.getD 0)| ≤ W + M₀ := by
  have p := (abs_nonneg _).trans (bid_size h i x 0)
  simp only [best, val_bind, val_ite, val_pure]
  split_ifs
  · exact part_size h i x _ _ T
  · simpa using p

theorem read_size (h : S.Small W M₀ X) (T : Tree) (i x a b : ℤ) : |((T.read S B i x a b).val.getD (0, 0, 0)).1| ≤ W + M₀ := by
  have p := (abs_nonneg _).trans (bid_size h i x 0)
  simp only [read, val_bind, val_ite, val_pure]
  split_ifs
  · exact part_size h i x _ _ T
  · simpa using p

end Tree

/-- The second stage of a layer: its weights are maxima of the first. -/
theorem src2_small {L : Layer} {B : Frame2} {T : Tree} {A₀ : ℤ} (h : L.src1.Small W A₀ X) (hM : ∀ z x, |(L.M z x).val| ≤ M₀) (ha : ∀ z, -X ≤ (L.adm z).val) :
    (L.src2 B T).Small (W + A₀) M₀ X := by
  refine ⟨fun i z => ?_, hM, ha⟩
  simp only [Layer.src2, val_bind, val_pure]
  exact Tree.best_size h T i z _ _

namespace Seed

/-- The bound for all initial functions of a copy whose weights are reduced by at most `c₀`. -/
def bound (W M₀ X c₀ : ℤ) : ℤ := 2 * (W + M₀) + c₀ + X + 2

theorem bracket_size (h : S.Small W M₀ X) (a b x : ℤ) : |(s.bracket S B T a b x).val| ≤ 2 * (W + M₀) := by
  have h1 := Tree.best_size (B := B) h T s.i x B.s0 B.s1; have h2 := Tree.best_size (B := B) h T s.i x a b
  simp only [bracket, val_bind, val_pure]; rw [abs_le] at *; omega

theorem least_size (h : S.Small W M₀ X) (hx : |B.x1| ≤ X) (a b : ℤ) : |(s.least S B T a b).val.1| ≤ 2 * (W + M₀) ∧
    -X - 2 ≤ (s.least S B T a b).val.2 ∧ (s.least S B T a b).val.2 ≤ X + 1 := by
  have p := (abs_nonneg _).trans (bracket_size (B := B) (T := T) (s := s) h 0 0 0)
  have b1 := bracket_size (B := B) (T := T) (s := s) h a b
  have a1 := h.adm a
  simp only [least, val_bind, val_ite, val_pure]
  generalize hm : (first (S.adm a).val B.x1 _).val = m
  have r : -X - 1 ≤ m ∧ m ≤ X + 1 := by
    have := first_near (fun x => do let r ← s.ext S B T x; return decide (a ≤ r.2.1)) (S.adm a).val B.x1
    rw [hm] at this; rw [abs_le] at hx; omega
  have u0 : |(0 : ℤ)| ≤ 2 * (W + M₀) := by simpa using p
  split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> first | exact b1 _ | exact u0 | (dsimp only; omega)

/-- **The four initial functions.** -/
theorem cold_small (h : S.Small W M₀ X) (hx : |B.x1| ≤ X) {c₀ : ℤ} (hc : |s.c| ≤ c₀) : (s.coldB S).Small (bound W M₀ X c₀) ∧ (s.coldG S B T).Small (bound W M₀ X c₀) ∧
    (s.coldU S B T).Small (bound W M₀ X c₀) ∧ (s.coldGap S B T).Small (bound W M₀ X c₀) := by
  have w0 := (abs_nonneg _).trans (h.F 0 0)
  have m0 := (abs_nonneg _).trans (h.M 0 0)
  have x0 := (abs_nonneg _).trans hx
  have c0 := (abs_nonneg _).trans hc
  have zero : ∀ l r, |((Cold.points fun _ => (pure 0 : Steps ℤ)).least l r).val| ≤ bound W M₀ X c₀ := fun _ _ => by
    simp only [Cold.points, val_pure, abs_zero, bound]; omega
  refine ⟨⟨fun z => ?_, zero⟩, ⟨fun x => ?_, zero⟩, ⟨fun z => ?_, zero⟩, ⟨fun z => ?_, fun a b => ?_⟩⟩
  · have := h.F s.i z
    simp only [coldB, Cold.points, weight, val_bind, val_pure, bound]; rw [abs_le] at *; omega
  · have := Tree.read_size (B := B) h T s.i x B.s0 B.s1
    simp only [coldG, Cold.points, top, ext, val_bind, val_pure, bound]; rw [abs_le] at *; omega
  · have l := (least_size (B := B) (T := T) (s := s) h hx z z).2
    have a := h.adm z
    simp only [coldU, Cold.points, wit, val_bind, bound]
    have key : ∀ p : ℤ → Steps Bool, |(first (S.adm z).val (s.least S B T z z).val.2 p).val| ≤ 2 * (W + M₀) + c₀ + X + 2 := fun p => by
      have := first_near p (S.adm z).val (s.least S B T z z).val.2
      rw [abs_le]; omega
    exact key _
  · have := (least_size (B := B) (T := T) (s := s) h hx z z).1
    simp only [coldGap, val_bind, val_pure, bound]; omega
  · have := (least_size (B := B) (T := T) (s := s) h hx a b).1
    simp only [coldGap, val_bind, val_pure, bound]; omega

end Seed

end RangeLIS.BelowHalf.Sel

namespace RangeLIS.BelowHalf.Piece

open Steps Store Sel

variable {X : Ctx} {W M₀ Y c₀ C₀ : ℤ} {C : Cell} {k : ℕ}

/-- The four stores after `k` events, if the initial functions are at most `C₀`. -/
def Cell.After (C₀ c₀ : ℤ) (k : ℕ) (C : Cell) : Prop := |C.s.c| ≤ c₀ ∧ C.R.Fits (5 * k) (C₀ + 5 * k)

theorem Cell.After.mono (h : C.After C₀ c₀ k) {k' : ℕ} (hk : k ≤ k') : C.After C₀ c₀ k' := ⟨h.1, h.2.mono (by omega) (by omega)⟩

/-- **All numbers of a cell.** -/
theorem Cell.After.stored (h : C.After C₀ c₀ k) (h0 : 0 ≤ C₀) : ∀ x ∈ C.R.b.t.nums ++ C.R.G.t.nums ++ C.R.u.t.nums ++ C.R.z.t.nums, |x| ≤ C₀ + 10 * k := by
  obtain ⟨-, s⟩ := h
  intro x hx
  simp only [List.mem_append] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · have := s.b.stored (by omega) x hx; omega
  · have := s.G.stored (by omega) x hx; omega
  · have := s.u.stored (by omega) x hx; omega
  · have := s.z.stored (by omega) x hx; omega

theorem base_small (h : X.S.Small W M₀ Y) (hx : |X.B.x1| ≤ Y) {s : Seed} (hs : |s.c| ≤ c₀) (x0 : ℤ) : (X.base s x0).Small (Seed.bound W M₀ Y c₀) := by
  have w0 := (abs_nonneg _).trans (h.F 0 0)
  have m0 := (abs_nonneg _).trans (h.M 0 0)
  have y0 := (abs_nonneg _).trans hx
  have c0 := (abs_nonneg _).trans hs
  obtain ⟨a, b, c, d⟩ := Seed.cold_small (B := X.B) (T := X.T) h hx hs
  exact ⟨a, b, c, d, by unfold Seed.bound; omega, hx.trans (by unfold Seed.bound; omega), fun z => by have := h.adm z; change _ ≤ (X.S.adm z).val; unfold Seed.bound; omega⟩

theorem Cell.make_size {i c : ℤ} (hc : |c| ≤ c₀) : ∀ C, (Cell.make X i c).val = some C → C.After C₀ c₀ 0 := by
  intro C hC
  simp only [Cell.make, val_bind] at hC
  cases ho : (Seed.make X.S X.B i c).val with
  | none => rw [ho] at hC; simp at hC
  | some s =>
    rw [ho] at hC
    simp only [val_bind, val_pure, Option.some.injEq] at hC
    subst hC
    have e : s.c = c := by
      simp only [Seed.make, val_bind, val_pure] at ho
      split_ifs at ho
      · obtain rfl := Option.some.inj ho; rfl
    exact ⟨by rw [e]; exact hc, Dual.start_size _ (by simp)⟩

theorem Cell.weight_size (h : X.S.Small W M₀ Y) (hx : |X.B.x1| ≤ Y) (hC : C.After (Seed.bound W M₀ Y c₀) c₀ k) (m : ℤ → ℤ → Steps ℤ) (up : Bool) (v w : ℤ) :
    (C.weight X m up v w).val.1.After (Seed.bound W M₀ Y c₀) c₀ (k + 1) := by
  refine ⟨hC.1, ?_⟩
  simp only [Cell.weight, val_bind, val_pure]
  exact (Dual.edit_size (base_small h hx hC.1 C.x0) le_rfl hC.2).mono (by push_cast; omega) (by push_cast; omega)

theorem Cell.matrix_size (h : X.S.Small W M₀ Y) (hx : |X.B.x1| ≤ Y) (hC : C.After (Seed.bound W M₀ Y c₀) c₀ k) (m m' : ℤ → ℤ → Steps ℤ) (up : Bool) (D : Mask) :
    (C.matrix X m m' up D).val.1.After (Seed.bound W M₀ Y c₀) c₀ (k + 1) := by
  refine ⟨hC.1, ?_⟩
  simp only [Cell.matrix, val_bind, val_pure]
  exact (Dual.edit_size (base_small h hx hC.1 C.x0) le_rfl hC.2).mono (by push_cast; omega) (by push_cast; omega)

/-- **The answer of a cell.** -/
theorem Cell.ask_size (h : X.S.Small W M₀ Y) (hx : |X.B.x1| ≤ Y) (hC : C.After (Seed.bound W M₀ Y c₀) c₀ k) (m : ℤ → ℤ → Steps ℤ) (x : ℤ) :
    |(C.ask X m x).val.1| ≤ Seed.bound W M₀ Y c₀ + 5 * k := by
  simp only [Cell.ask, Dual.ask, val_bind, val_pure]
  exact Vec.get_size (base_small h hx hC.1 C.x0).G le_rfl hC.2.G x

end RangeLIS.BelowHalf.Piece
