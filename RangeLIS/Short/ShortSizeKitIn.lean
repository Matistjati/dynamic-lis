import RangeLIS.Short.LowSeats

/-!
# Short proof, sizes 12: what the kits must say about the size of their numbers

**Paper:** `sec:limits`.  The interface between the sizes of the units and those of the desks.

`Num M s`: all numbers of the state `s` that stand in data are at most `M` in absolute value.  `LegKit.Sized A Num`: the kit keeps the clauses of its contract (`Laws`) with an invariant from which `Num` follows, for each `M ≥ (n + u + 2)^e`, `u` the date of the desk.  `e` stands before the exponent `a` of the views, so it does not grow with the level.
`CalcData.Named`: the names of the calculation lie in `0 … n + 1`; without it the statement is false, since the names are given from outside and are stored.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open LowT (LowLaws low_laws)

/-- The names `fst t … i₁` are small. -/
def CalcData.Named (C : CalcData) (n : ℕ) : Prop := 0 ≤ C.fst C.t ∧ C.i₁ ≤ (n : ℤ) + 1

/-- **What a kit for leg calculations keeps has small numbers.** -/
def LegKit.Sized (A : LegKit) (Num : ℕ → A.St → Prop) : Prop := ∀ b, ∃ a₀ e, ∀ a, ∃ a', a₀ ≤ a' ∧ ∃ Inv, Laws A b a₀ a a' Inv ∧
  ∀ C W u G T s M, C.toCalcData.Named W.n → Inv C W u G T s → (W.n + u + 2) ^ e ≤ M → Num M s

/-- **The same for low calculations.** -/
def LowKit.Sized (A : LowKit) (Num : ℕ → A.St → Prop) : Prop := ∀ b, ∃ a₀ e, ∀ a, ∃ a', a₀ ≤ a' ∧ ∃ Inv, LowLaws A b a₀ a a' Inv ∧
  ∀ C W u G T s M, C.toCalcData.Named W.n → Inv C W u G T s → (W.n + u + 2) ^ e ≤ M → Num M s

/-- With no statement about the numbers it is the contract itself. -/
theorem LegKit.Ok.sized {A : LegKit} (h : A.Ok) : A.Sized fun _ _ => True := fun b => by
  obtain ⟨a₀, h⟩ := laws_of A h b
  refine ⟨a₀, 0, fun a => ?_⟩
  obtain ⟨a', l, Inv, i⟩ := h a
  exact ⟨a', l, Inv, i, fun _ _ _ _ _ _ _ _ _ _ => trivial⟩

theorem LowKit.Ok.sized {A : LowKit} (h : A.Ok) : A.Sized fun _ _ => True := fun b => by
  obtain ⟨a₀, h⟩ := low_laws A h b
  refine ⟨a₀, 0, fun a => ?_⟩
  obtain ⟨a', l, Inv, i⟩ := h a
  exact ⟨a', l, Inv, i, fun _ _ _ _ _ _ _ _ _ _ => trivial⟩

end RangeLIS.Short
