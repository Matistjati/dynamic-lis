import RangeLIS.Machine.HandKer
import RangeLIS.Machine.HandProd

/-!
# Hand-counted functions, 7: small inputs give small numbers

For each condition that a rule in the files before has on the sizes: if all sizes and values in the input are at most `X`, a polynomial in `X` that fits is
enough. So the conditions hold as soon as the word is a constant times longer than the numbers in the input. The rules for `msort`, `sPts`, `sKernel` and `mtBuild` have
no such condition.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps Hand

variable {σ : Setting} {X : ℕ}

/-- `ant`: the numbers are at most `2 X + 1`. -/
theorem antOk_of {d lo : ℕ} {A B : View} (h : Tiny σ (2 * X + 1)) (h1 : lo ≤ X) (h2 : 2 ^ d ≤ X) (hA : ∀ e ∈ A, e.1 ≤ X) (hB : ∀ e ∈ B, e.1 ≤ X) :
    AntOk σ d lo A B :=
  ⟨h.mono (by omega), fun e he => h.small.mono (by have := hA e he; omega), fun e he => h.small.mono (by have := hB e he; omega)⟩

/-- `kern`: at most `X + 1`. -/
theorem kernOk_of {d : ℕ} {E : List ℕ} (h : Tiny σ (X + 1)) (h1 : 2 ^ d ≤ X) (h2 : E.length ≤ X) (hE : ∀ e ∈ E, e ≤ X) : KernOk σ d E :=
  ⟨h.mono (by omega), h.small.mono (by omega), fun e he => h.small.mono (by have := hE e he; omega)⟩

/-- `bsearch`: at most `2 X`. -/
theorem bsearchOk_of {hi : ℕ} (h : Small σ (2 * X)) (h1 : hi ≤ X) : Small σ (2 * hi) := h.mono (by omega)

/-- `mtQuery` in a tree that `mtBuild` has made: at most `2 X`. -/
theorem mtQueryOk_of {fuel : ℕ} {ps : List (ℕ × ℕ)} (h : Small σ (2 * X)) (h1 : ps.length ≤ X) : Small σ (2 * (_root_.RangeLIS.mtBuild fuel ps).1.1.room) :=
  h.mono (by have := mtBuild_room fuel ps; omega)

/-- `KP.pBuild`: at most `(X + 2) ^ 2`. -/
theorem pBuildOk_of {Ls Ds : List ℕ} (h : Small σ ((X + 2) ^ 2)) (h1 : Ls.length ≤ X) (h2 : Ds.length ≤ X) (hv : ∀ v ∈ Ls ++ Ds, v ≤ X) : PBuildOk σ Ls Ds :=
  fun v m => h.mono (by have := Nat.mul_le_mul (hv v m) (Nat.succ_le_succ h1); simp only [Nat.succ_eq_add_one] at this; nlinarith)

/-- The sizes in an index that `KP.pBuild` has made. -/
theorem pBuild_sizes (Ls Ds : List ℕ) : (_root_.RangeLIS.KP.pBuild Ls Ds).1.q = Ls.length ∧ (_root_.RangeLIS.KP.pBuild Ls Ds).1.dv.size = Ds.length ∧
    (_root_.RangeLIS.KP.pBuild Ls Ds).1.tree.room ≤ Ls.length := by
  refine ⟨rfl, by simp only [KP.pBuild, List.size_toArray, msort_length], ?_⟩
  simp only [KP.pBuild]
  refine (mtBuild_room _ _).trans ?_
  rw [List.length_map, (ant_length _ _ _ _).1, msort_length]
  simp [KP.rawL]

/-- `KP.pQuery` in an index that `KP.pBuild` has made: at most `(X + 1) ^ 2`. -/
theorem pQueryOk_of {Ls Ds : List ℕ} {a b : ℕ} (h : Small σ ((X + 1) ^ 2)) (h1 : Ls.length ≤ X) (h2 : Ds.length ≤ X) (ha : a ≤ X) (hb : b ≤ X) :
    PQueryOk σ (_root_.RangeLIS.KP.pBuild Ls Ds).1 a b := by
  obtain ⟨e1, e2, e3⟩ := pBuild_sizes Ls Ds
  have two : 2 * X ≤ (X + 1) ^ 2 := by nlinarith
  refine ⟨h.mono ?_, h.mono ?_, h.mono (by omega), h.mono (by omega)⟩ <;> rw [e1, pow_two] <;> exact Nat.mul_le_mul (by omega) (by omega)

end RangeLIS.Machine
