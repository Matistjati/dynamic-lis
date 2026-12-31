import RangeLIS.Machine.BelowSafeDual
import RangeLIS.Machine.BelowSafeDualEvent
import RangeLIS.Machine.BlocksTest

/-!
# One maximum fits into words (6): the hypotheses hold together on a machine

A maximum over the rows `0 … 2` and the arguments `0 … 3`, on a machine with words of 1024 bits (`testMachine`), with `Y = 3` and `V = 40`. The initial functions may be asked **only where `ColdSafe` says** (`near`,
`near2`), and the matrix only in the rows with `|z| ≤ 5`.

* `state0`, `state1`: the record `Ok` for the first version, and for the version after a change of the weights `0 … 1`.
* `safe`: the first version, both changes (the weights; then the matrix in a mask with one rectangle) and a query after the first change are safe. So no hypothesis of `edit_safe` excludes another one.

It is a test of the hypotheses, not of the results. (Evaluated, not proved: the first change changes the maxima at `0 … 3`, the second those at `1 … 2`. So both do something.)
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Below.Ask.Max.Test

open RangeLIS RangeLIS.BelowHalf Steps
open C.RangeLIS.BelowHalf

/-- A constant initial function. -/
def unit (c : ℤ) : Store.Cold := ⟨fun _ => pure c, fun _ _ => pure c⟩

def base : Dual.Base := ⟨0, 2, 0, 3, fun z => pure z.toNat, unit 1, unit 2, unit 1, unit 0⟩

/-- The matrix before and after the second change. -/
def old : ℤ → ℤ → Steps ℤ := fun _ _ => pure 1
def new : ℤ → ℤ → Steps ℤ := fun z x => pure (if 0 ≤ z ∧ z < 2 ∧ 1 ≤ x ∧ x < 3 then 2 else 1)

def state0 : Dual.Roots := (Dual.start base).val
def heavy : Dual.Event := Dual.Event.weight base true 0 1
def state1 : Dual.Roots := (Dual.edit base old old state0 heavy).val.1
def mask : Store.Mask := (Store.Mask.build 3 0 2 0 3 [⟨0, 2, 1, 3⟩]).val
def clips : Store.Clip × Store.Clip := (Dual.Event.clip base mask).val
def entry : Dual.Event := Dual.Event.matrix true mask clips.1 clips.2

/-- Where a function of one row may be asked, and one of an interval of rows. -/
def near (z : ℤ) : Prop := |z| ≤ 3 + 2
def near2 (l h : ℤ) : Prop := |l| ≤ 3 + 2 ∧ |h| ≤ 3 + 2
def row (z _ : ℤ) : Prop := |z| ≤ 3 + 2
def any (_ : ℤ) : Prop := True
def any2 (_ _ : ℤ) : Prop := True

theorem space : Space testSetting 3 40 := by
  have far : (2 : ℤ) ^ 30 ≤ BlocksSafe.Far testSetting := pow_le_pow_right₀ (by norm_num) (by decide)
  exact ⟨by norm_num, by norm_num, by linarith, by linarith⟩

theorem small : base.Small 5 := by
  have u : ∀ c : ℤ, |c| ≤ 5 → (unit c).Small 5 := fun c h => ⟨fun _ => h, fun _ _ => h⟩
  exact ⟨u 1 (by norm_num), u 2 (by norm_num), u 1 (by norm_num), u 0 (by norm_num), by norm_num, by norm_num [base], fun z => by simp only [base, val_pure]; omega⟩

theorem inside : BaseIn 3 base := ⟨by norm_num [base], by norm_num [base], by norm_num [base], by norm_num [base]⟩

theorem cold : ColdSafe 3 near near any2 any any2 near any2 near near2 :=
  ⟨fun _ h => h, fun _ h => h, fun _ _ => trivial, fun _ => trivial, fun _ _ => trivial, fun _ h => h, fun _ _ => trivial, fun _ h => h, fun _ _ a b => ⟨a, b⟩⟩

theorem ok0 : Ok 3 40 5 0 base state0 near near any2 any any2 near any2 near near2 := by
  have v : ∀ hi : ℤ, |hi| ≤ 3 → (Store.Vec.start 0 hi).val.In 3 := fun hi h => by
    have w := (DynLIS.CubeBlock.K3.wide_spec (hi - 0).toNat).2.2.1
    exact ⟨by norm_num [Store.Vec.start], by simpa [Store.Vec.start] using h, w.trans (Nat.add_le_add_right (DynLIS.CubeBlock.K3.lg_mono (by have := le_abs_self hi; omega)) 1)⟩
  exact ⟨small, inside, Dual.start_size _ le_rfl, ⟨v 2 (by norm_num), v 3 (by norm_num), v 2 (by norm_num), v 2 (by norm_num)⟩, by norm_num, cold⟩

theorem ok1 : Ok 3 40 5 5 base state1 near near any2 any any2 near any2 near near2 :=
  ⟨small, inside, (Dual.edit_size small (by norm_num) ok0.fits).mono (by norm_num) (by norm_num), Piece.dual_edit_in ok0.ends, by norm_num, cold⟩

theorem mask_in : mask.In 3 40 := by
  refine Store.build_in (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun r hr => ?_
  rw [List.mem_singleton.1 hr]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem oldN (z x : ℤ) : |(old z x).val| ≤ 40 := by norm_num [old]
theorem newN (z x : ℤ) : |(new z x).val| ≤ 40 := by simp only [new, val_pure]; split_ifs <;> norm_num

/-- **All of it on a machine.** -/
theorem safe : Sim.Matches testSetting testMachine ∧
    Dual.start.Safe testSetting base near near any2 any any2 near any2 near near2 ∧
    Dual.edit.Safe testSetting base old old state0 heavy near near any2 any any2 near any2 near near2 row row (fun _ => testSetting.fits (base.x1 + 1) = true ∧ testSetting.fits (base.x1 + 1) = true)
      (fun _ => testSetting.fits (1 + 1) = true) (fun _ _ => True → testSetting.fits (base.lo + 1) = true) ∧
    (∀ x, Dual.ask.Safe testSetting base old state1 x near near any2 any any2 near any2 near near2 row) ∧
    Dual.Event.clip.Safe testSetting base mask near near any2 any any2 near any2 near near2 ∧
    Dual.edit.Safe testSetting base old new state1 entry near near any2 any any2 near any2 near near2 row row (fun x => Store.Clip.ends.Safe testSetting clips.1 mask.rows x)
      (fun x => Store.Clip.ends.Safe testSetting clips.2 mask.cols x) (fun x y => True → Store.Clip.hull.Safe testSetting clips.1 mask.rows x y) := by
  have b := inside
  have wide : ∀ {x : ℤ}, |x| ≤ 3 → |x| ≤ 3 + 2 := fun h => h.trans (by norm_num)
  have asks : ∀ z x : ℤ, |z| ≤ 3 + 2 → row z x := fun _ _ h => h
  exact ⟨test_matches, start_safe' space (wide b.lo) (wide b.hi) (wide b.x0) (wide b.x1),
    edit_safe space ok0 asks oldN asks oldN (weight_safe space b true (by norm_num) (by norm_num)), ask_safe space ok1 asks oldN,
    clip_safe space b (by norm_num) mask_in, edit_safe space ok1 asks oldN asks newN (matrix_safe space b (by norm_num) mask_in true)⟩

end RangeLIS.Machine.Below.Ask.Max.Test
