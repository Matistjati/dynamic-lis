import RangeLIS.Machine.BelowPlace
import RangeLIS.Machine.BelowStartOwn

/-!
# A query of the n^(4/9) structure fits into words: the parameters of the small pieces

`setup_safe`: the two numbers that every small piece of a route gets, the grid `64 (n + 2)` and `R ^ 4`, are computed in words, on a machine with `Place σ env` (`BelowPlace.lean`). Nothing is said about the pieces themselves.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Below.Ask

open RangeLIS RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame
open BlocksSafe (Far far_pos)
open BelowSafe (Place Lam)
open Odds (gridN)
open Route (four)

variable {σ : Setting} {env : Env}

/-- **The parameters of the pieces** are computed. -/
theorem setup_safe (H : Place σ env) : Own.kitSetup σ env := by
  have l := H.lin.1
  have f : (four env.R : ℤ) ≤ Lam env.n := H.words.four
  have g := (Words.coord_ge env.n).2
  have c := H.words.big.coord
  have far := far_pos (σ := σ)
  have fit : ∀ a : ℕ, (a : ℤ) ≤ Lam env.n → σ.fits a = true := fun a h => BlocksSafe.fit_far (by rw [abs_le]; omega)
  have up : ∀ a : ℕ, a ≤ a * env.R ∨ env.R = 0 := fun a => (Nat.eq_zero_or_pos env.R).symm.imp (Nat.le_mul_of_pos_right a) id
  have gn : gridN env.n = 64 * (env.n + 2) := rfl
  have fo : four env.R = env.R * env.R * env.R * env.R := rfl
  have h1 : env.R * env.R ≤ env.R * env.R * env.R := (up _).elim id fun z => by rw [z]
  have h2 : env.R * env.R * env.R ≤ four env.R := (up _).elim id fun z => by rw [fo, z]
  have big : (gridN env.n : ℤ) ≤ Lam env.n := by omega
  exact ⟨⟨fit _ (by omega), fit _ big⟩, fit _ (by omega), fit _ (by omega), fit _ f⟩

end RangeLIS.Machine.Below.Ask
