import RangeLIS.PaperText.FPieceTime
import RangeLIS.PaperText.FRouteMain

/-!
# From lem:route-inputs to the inputs that a piece reads

lem:route-inputs gives the conditions (eq:inputs) as `InputsOk`; `lem_piece_time` asks for `Piece.Reads`: the same conditions for a program that reads the inputs, and a price `κ` for one reading.
-/

namespace RangeLIS.PaperText.Below
open Finset
open RangeLIS.BelowHalf.Piece (Ink)

/-- **lem:piece asks for no more than lem:route-inputs gives**, except that the inputs "can be read in `Õ(1)`" (`hl`, `hw`, price `κ`), that the starts are in the range, and that all numbers are at most `n`. In a route the
inputs of a new piece are read from the profile stores (a section of an earlier version of the text); that these stores give `hl` and `hw` is a hypothesis here. -/
theorem reads_of_inputs {pc : Piece} {n κ K : ℕ} {l : Fin K → ℤ} {ω : Fin K → ℤ → ℤ} (h : InputsOk pc.S K l ω) (I : Ink)
    (hl : ∀ i : Fin K, (I.low (i : ℕ)).val = l i ∧ (I.low (i : ℕ)).cost ≤ κ) (hw : ∀ (i : Fin K) s, l i ≤ s → s ≤ pc.xp → (I.wt (i : ℕ) s).val = ω i s ∧ (I.wt (i : ℕ) s).cost ≤ κ)
    (rng : ∀ i, pc.xm ≤ l i ∧ l i ≤ pc.xp) (h1 : pc.S ≤ n) (h2 : pc.b - pc.a ≤ n) (h3 : 0 ≤ pc.xm) (h4 : pc.xp ≤ n) : pc.Reads n K κ I := by
  have fin : ∀ i : ℤ, 0 ≤ i → i < K → ∃ j : Fin K, ((j : ℕ) : ℤ) = i := fun i a b => ⟨⟨i.toNat, by omega⟩, by simp; omega⟩
  refine ⟨h.few, h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i a b; obtain ⟨j, rfl⟩ := fin i a b; rw [(hl j).1]; exact rng j
  · intro i i' a b c
    obtain ⟨j, rfl⟩ := fin i a (by omega); obtain ⟨j', rfl⟩ := fin i' (by omega) c
    rw [(hl j).1, (hl j').1]; exact h.start j j' (by exact_mod_cast b)
  · intro i s a b c d
    obtain ⟨j, rfl⟩ := fin i a b
    rw [(hl j).1] at c
    rw [(hw j s c (by omega)).1, (hw j (s + 1) (by omega) d).1]; exact h.mono j s (s + 1) c (by omega)
  · intro i i' s s' a b c d e f
    obtain ⟨j, rfl⟩ := fin i a (by omega); obtain ⟨j', rfl⟩ := fin i' (by omega) c
    rw [(hl j').1] at d
    have lt : j < j' := by exact_mod_cast b
    have := h.start j j' lt.le
    rw [(hw j s' (by omega) f).1, (hw j' s d (by omega)).1, (hw j s (by omega) (by omega)).1, (hw j' s' (by omega) f).1]
    exact h.cross j j' lt s s' d e
  · intro i s a b c d; obtain ⟨j, rfl⟩ := fin i a b; rw [(hl j).1] at c; exact (hw j s c d).2
  · intro i a b; obtain ⟨j, rfl⟩ := fin i a b; exact (hl j).2

end RangeLIS.PaperText.Below
