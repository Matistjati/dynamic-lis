module

public import RangeLIS.SqrtAlgBal

/-!
# Periodic rebuilds: the structure of Theorem A in `Õ(N)` memory

A part of a larger file of the development: only what the theorems and tests of this project use, `cells`, `cells_spec`,
`cells_all`.
-/

@[expose] public section

namespace RangeLIS

open Steps

namespace Renew

/-- The cells `i, …, i + cnt − 1` of an array as a list. -/
def cells (A : Array (Option ℤ)) : ℕ → ℕ → Steps Arr
  | _, 0 => do tick; return []
  | i, cnt + 1 => do tick; let r ← cells A (i + 1) cnt; return A.getD i none :: r

end Renew

namespace Renew

variable (P : PrefixAlg) (per : ℕ → Steps ℕ)

/-! ### Proofs -/

variable {P per}

theorem cells_spec (A : Array (Option ℤ)) : ∀ cnt i,
    (cells A i cnt).val = (List.range' i cnt).map (fun j => A.getD j none) ∧ (cells A i cnt).cost = cnt + 1
  | 0, _ => ⟨rfl, rfl⟩
  | cnt + 1, i => by
    obtain ⟨h1, h2⟩ := cells_spec A cnt (i + 1)
    simp only [cells, val_bind, cost_bind, cost_tick, val_pure, cost_pure, h1, h2, List.range'_succ, List.map_cons]
    exact ⟨trivial, by omega⟩

theorem cells_all (a : Arr) : (cells a.toArray 0 a.toArray.size).val = a := by
  rw [(cells_spec _ _ _).1]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < a.length
  · simp [hi]
  · simp [hi]

end Renew

open Renew SqrtAlg

end RangeLIS
