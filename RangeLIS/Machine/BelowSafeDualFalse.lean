import RangeLIS.Machine.BelowSafeDualRows
import RangeLIS.Machine.BlocksTest

/-!
# One change of a maximum: why the condition says what `hull` returns

`EventSafe₁` is `EventSafe` (`BelowAskSpace.lean`) without the field `hullN`: it bounds the slices of the rows and of the arguments, but not **what `hull` returns**. With it in place of `EventSafe`, `edit_safe` (`BelowSafeDual.lean`)
would be **false** (`claim_false`): `Dual.meets` hands the two rows that `hull` returns to `Vec.add`, and `Vec.add` computes the number after the last row.

* `edit_false`: in every setting in which some number does not fit there is a change with `hull = (0, T - 1)`, where `T` does not fit, that satisfies all these hypotheses and is not safe.
* `edit_false_real`: the same on a machine with words of 1024 bits. `claim_false`: so the statement is false for some setting.

The two kinds of changes that the program makes have the field: what their `hull` returns is at most `V + 1` (`weight_hull`, `matrix_hull` in `BelowSafeDualEvent.lean`).
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Below.Ask.NoHull

open RangeLIS RangeLIS.BelowHalf Steps
open C.RangeLIS.BelowHalf

/-- `EventSafe` without a bound for what `hull` returns. -/
structure EventSafe₁ (Y V : ℤ) (E : Dual.Event) (e0 e1 : ℤ → Prop) (e2 : ℤ → ℤ → Prop) : Prop where
  rows : ∀ z, |z| ≤ Y + 2 → e0 z
  cols : ∀ x, e1 x
  hull : ∀ l h, |l| ≤ Y + 2 → |h| ≤ Y + 2 → e2 l h
  rowsN : ∀ z, |(E.rows z).val.1| ≤ V ∧ |(E.rows z).val.2| ≤ V
  colsN : ∀ x, |(E.cols x).val.2| ≤ V
  wt : ∀ w, E.wt = some w → |w.1| ≤ V ∧ |w.2| ≤ V

/-- An initial function that is 0 everywhere. -/
def zero : Store.Cold := ⟨fun _ => pure 0, fun _ _ => pure 0⟩

/-- One row, one argument, all functions 0. -/
def base : Dual.Base := ⟨0, 0, 0, 0, fun _ => pure 0, zero, zero, zero, zero⟩

/-- A change without weights, with an empty slice in the row and the hull `0 … T - 1`. -/
def event (T : ℤ) : Dual.Event := ⟨false, fun _ => pure (0, 0), fun _ => pure (5, -5), fun _ _ => pure (0, T - 1), none⟩

def flat : ℤ → ℤ → Steps ℤ := fun _ _ => pure 0

/-- The slice of every argument is empty, so no maximum changes. -/
theorem no_change (T : ℤ) : (Dual.changed base flat (Dual.start base).val (event T)).val = (1, -1) := by
  have key : ∀ (ext : ℤ → Steps (ℤ × ℤ)), (∀ x, (ext x).val.1 ≤ 0 ∧ 0 ≤ (ext x).val.2) → (Store.gains 0 0 ext (event T).cols).val = (1, -1) := by
    intro ext h
    simp only [Store.gains, Store.both, DynLIS.CubeBlock.K3.last, event, val_bind, val_pure]
    have h1 := (h 0).1; have h2 := (h 0).2
    congr 1
    · rw [DynLIS.CubeBlock.K3.first]
      simp [show ¬ (5 : ℤ) ≤ (ext 0).val.1 by omega, DynLIS.CubeBlock.K3.first_empty]
    · rw [DynLIS.CubeBlock.K3.first]
      simp [show ¬ (ext 0).val.2 < -5 by omega, DynLIS.CubeBlock.K3.first_empty]
  refine key _ fun x => ?_
  simp only [Dual.ask, Store.Vec.firstLe, Store.Vec.lastLe, val_bind, val_pure]
  constructor
  · split_ifs with h
    · exact h.trans (Dual.last_near _ _ _).2
    · exact le_rfl
  · split_ifs with h
    · refine le_trans ?_ h
      have := (Dual.first_near (fun z => do let i ← Dual.ends base flat (Dual.start base).val z; return decide (x < i.2)) 0 0).1
      simp only [Dual.tied, Store.both, val_bind, val_pure]
      exact le_trans (by decide) this
    · exact le_rfl

theorem meets_hull (T : ℤ) (I : ℤ → Steps (ℤ × ℤ)) {k l : ℤ} (h : k ≤ l) : (Dual.meets base I (event T) k l).val = (0, T - 1) := by
  simp only [Dual.meets, val_bind, h, ↓reduceIte]; rfl

/-- **A change whose hull ends just before a number that does not fit is not safe.** -/
theorem edit_false {σ : Setting} {T : ℤ} (hT : 0 < T) (no : σ.fits T = false) : ¬ Dual.edit.Safe σ base flat flat (Dual.start base).val (event T) (fun _ => True) (fun _ => True) (fun _ _ => True) (fun _ => True)
    (fun _ _ => True) (fun _ => True) (fun _ _ => True) (fun _ => True) (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) (fun _ => True) (fun _ => True) (fun _ _ => True) := by
  intro h
  have a := h.2.2.2.2.2.2.1 _ rfl _ rfl _ rfl _ rfl _ rfl
  rw [no_change, meets_hull T _ (by decide), meets_hull T _ (by decide)] at a
  obtain ⟨-, Pre, p0, p⟩ := a.1 ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  have q := (p _ _ _ _ _ _ _ _ p0).2.1 0 (by simp [Dual.start, Store.Vec.start, base, DynLIS.CubeBlock.K3.wide]) (by
    change ¬ (max (T - 1) (T - 1) < 0 ∨ (0 : ℤ) + 1 ≤ min 0 0); omega)
  dsimp only at q
  rw [max_self, sub_add_cancel, no] at q
  exact Bool.false_ne_true q

/-- The numbers of this maximum and of this change satisfy the record `Max.Ok`, field by field, and `EventSafe₁`. -/
theorem hyps {Y V : ℤ} (hY : 0 ≤ Y) (hV : 5 ≤ V) (T : ℤ) : base.Small 0 ∧ BaseIn Y base ∧ (Dual.start base).val.Fits 0 (0 + 0) ∧ (Dual.start base).val.In Y ∧
    ColdSafe Y (fun _ => True) (fun _ => True) (fun _ _ => True) (fun _ => True) (fun _ _ => True) (fun _ => True) (fun _ _ => True) (fun _ => True) (fun _ _ => True) ∧
    (∀ z x, |(flat z x).val| ≤ V) ∧ EventSafe₁ Y V (event T) (fun _ => True) (fun _ => True) (fun _ _ => True) := by
  have z : zero.Small 0 := ⟨fun _ => by simp [zero], fun _ _ => by simp [zero]⟩
  have v : (Store.Vec.start 0 0).val.In Y := ⟨by simpa [Store.Vec.start] using hY, by simpa [Store.Vec.start] using hY, by simp [Store.Vec.start, DynLIS.CubeBlock.K3.wide, DynLIS.CubeOuter.lg]⟩
  exact ⟨⟨z, z, z, z, le_rfl, by simp [base], fun _ => by simp [base]⟩, ⟨by simpa [base] using hY, by simpa [base] using hY, by simpa [base] using hY, by simpa [base] using hY⟩, Dual.start_size _ le_rfl, ⟨v, v, v, v⟩,
    ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ => trivial⟩,
    fun _ _ => by simp [flat]; omega,
    ⟨fun _ _ => trivial, fun _ => trivial, fun _ _ _ _ => trivial, fun _ => by simp [event]; omega, fun _ => by simp [event]; omega, fun _ h => by simp [event] at h⟩⟩

/-- **On a machine** with words of 1024 bits: there is room for `Y = 1`, `V = 12`, and a number `T` that does not fit. -/
theorem edit_false_real : Sim.Matches testSetting testMachine ∧ Space testSetting 1 12 ∧ ∃ T, 0 < T ∧ testSetting.fits T = false := by
  have far : (2 : ℤ) ^ 30 ≤ BlocksSafe.Far testSetting := pow_le_pow_right₀ (by norm_num) (by decide)
  refine ⟨test_matches, ⟨le_rfl, by norm_num, by linarith, by linarith⟩, ?_⟩
  by_contra c
  refine test_top fun z => ?_
  by_contra h
  have h' : testSetting.fits z = false := by simpa using h
  have z0 : z ≠ 0 := by rintro rfl; rw [test_fits (by rw [Int.natAbs_zero]; exact Nat.zero_le _)] at h'; exact absurd h' (by simp)
  refine c ⟨|z|, abs_pos.2 z0, Bool.eq_false_iff.2 fun g => ?_⟩
  rw [testSetting.down z |z| (by rw [Int.natAbs_abs]) g] at h'; exact absurd h' (by simp)

/-- **The statement with `EventSafe₁` is false.** -/
theorem claim_false : ¬ ∀ {σ : Setting} {Y V C₀ O : ℤ} {B : Dual.Base} {R' : Dual.Roots} {M M' : ℤ → ℤ → Steps ℤ} {E : Dual.Event} {d0 d1 d3 d5 d7 e0 e1 : ℤ → Prop} {d2 d4 d6 d8 dM dM' e2 : ℤ → ℤ → Prop},
    Space σ Y V → Max.Ok Y V C₀ O B R' d0 d1 d2 d3 d4 d5 d6 d7 d8 → (∀ z x, |z| ≤ Y + 2 → dM z x) → (∀ z x, |(M z x).val| ≤ V) → (∀ z x, |z| ≤ Y + 2 → dM' z x) → (∀ z x, |(M' z x).val| ≤ V) →
      EventSafe₁ Y V E e0 e1 e2 → Dual.edit.Safe σ B M M' R' E d0 d1 d2 d3 d4 d5 d6 d7 d8 dM dM' e0 e1 e2 := fun claim => by
  obtain ⟨-, R, T, h0, h1⟩ := edit_false_real
  obtain ⟨a, b, c, d, e, f, g⟩ := hyps (Y := 1) (V := 12) (by norm_num) (by norm_num) T
  exact edit_false h0 h1 (claim R (C₀ := 0) (O := 0) ⟨a, b, c, d, by norm_num, e⟩ (fun _ _ _ => trivial) f (fun _ _ _ => trivial) f g)

end RangeLIS.Machine.Below.Ask.NoHull
