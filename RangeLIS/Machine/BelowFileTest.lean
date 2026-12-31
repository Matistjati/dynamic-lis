import RangeLIS.Machine.BelowFileBuild
import RangeLIS.Machine.BelowRoomTest

/-!
# The file on a real machine

`file_real`: with one constant `W` for the word size, the file is built safely for all lengths and bounds. `file_not`: the condition can fail.
-/

set_option autoImplicit false

open RangeLIS RangeLIS.Machine RangeLIS.Machine.BelowRoom RangeLIS.Machine.BelowJoin

/-- **On a real machine** with words of `W bits n B` bits, the file of every array of `n ≥ 1` numbers up to `B` is built safely. -/
theorem file_real (K e a c : ℕ) : ∃ W₀, ∀ W ≥ W₀, ∀ n B : ℕ, 1 ≤ n → ∃ σ, Sim.Matches σ ⟨W * RangeLIS.Final.bits n B, []⟩ ∧ (∃ y, σ.fits y = false) ∧
    ∀ A : List ℤ, A.length = n → (∀ y ∈ A, |y| ≤ B) → C.RangeLIS.BelowHalf.buildS.Safe σ A := by
  obtain ⟨W₀, h⟩ := wide_exists K e a c (2 * roomG K e a c)
  refine ⟨W₀, fun W hW n B hn => ?_⟩
  obtain ⟨σ, m, w⟩ := h W hW n B
  exact ⟨σ, m, w.real, fun A hA hy => by subst hA; exact file_build w hn hy⟩

/-- The condition is not empty: if 3 does not fit, the file of three numbers is not built safely (its positions are counted). -/
theorem file_not {σ : Setting} (h : σ.fits (3 : ℕ) = false) (x y z : ℤ) : ¬ C.RangeLIS.BelowHalf.buildS.Safe σ [x, y, z] := by
  rintro ⟨⟨Pre, p0, st⟩, -⟩
  have p1 := (st _ _ p0).1 _ _ rfl
  have p2 := (st _ _ p1).1 _ _ rfl
  have := (st _ _ p2).2 _ _ rfl
  exact absurd (this.symm.trans h) (by decide)
