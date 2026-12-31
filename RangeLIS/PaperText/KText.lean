import RangeLIS.PaperText.KTime
import RangeLIS.PaperText.KSay
import RangeLIS.PaperText.IText

/-!
# Lemma "Small piece" for the whole program of the text, with the condition in the words of the text

`pieceT innerT`: the live maxima are those of a section of an earlier version of the text (`JCell.lean`), the short transfers and the legs those of `lem:general` with the side of a layer `legsT` (`innerT`, `IText.lean`).  **`pieceT_text`**: it has the contract `PieceGood`; **`lem_piece_text`**: the lemma with its times.

`AtBirth`: the condition of the lemma on the inputs, as the text says it.  The functions `ω`, `l` are those at the birth of the piece; the programs `I` read them, and the same `I` is given to all operations of the piece, whenever they are called.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below
open Finset
open RangeLIS.BelowHalf.Piece (Ink PieceInv PieceGood)

/-- **The condition of `lem:piece`**: "Suppose that the values of all `ω_i(s)` at the birth of the piece can be read in `Õ(1)` time, then and later, that `l_i` does not decrease with `i`, that every `ω_i` does not decrease with `s`, and that (eq:inputs) holds."
"The piece has `K ≤ S` inputs. Input `i` is a function `ω_i(s)` on the heights `s ≥ l_i` of the range."  `κ` bounds the steps of one reading; `n` bounds the sizes and coordinates. -/
structure AtBirth (pc : Piece) (n K κ : ℕ) (ω : ℤ → ℤ → ℤ) (l : ℤ → ℤ) (I : Ink) : Prop where
  few : K ≤ pc.S
  grid : pc.S ≤ n ∧ pc.b - pc.a ≤ n ∧ 0 ≤ pc.xm ∧ pc.xp ≤ n
  range : ∀ i : ℤ, 0 ≤ i → i < K → pc.xm ≤ l i ∧ l i ≤ pc.xp
  /-- "can be read in `Õ(1)` time, then and later" -/
  read : ∀ i : ℤ, 0 ≤ i → i < K → ((I.low i).val = l i ∧ (I.low i).cost ≤ κ) ∧ ∀ s, l i ≤ s → s ≤ pc.xp → (I.wt i s).val = ω i s ∧ (I.wt i s).cost ≤ κ
  /-- "`l_i` does not decrease with `i`" -/
  starts : ∀ i i' : ℤ, 0 ≤ i → i ≤ i' → i' < K → l i ≤ l i'
  /-- "every `ω_i` does not decrease with `s`" -/
  mono : ∀ i s s' : ℤ, 0 ≤ i → i < K → l i ≤ s → s ≤ s' → s' ≤ pc.xp → ω i s ≤ ω i s'
  /-- (eq:inputs) -/
  cross : ∀ i i' s s' : ℤ, 0 ≤ i → i < i' → i' < K → l i' ≤ s → s < s' → s' ≤ pc.xp → ω i s' + ω i' s ≤ ω i s + ω i' s'

/-- It is the condition `Piece.Reads` of `PieceTime`. -/
theorem AtBirth.reads {pc : Piece} {n K κ : ℕ} {ω : ℤ → ℤ → ℤ} {l : ℤ → ℤ} {I : Ink} (h : AtBirth pc n K κ ω l I) : pc.Reads n K κ I := by
  have low : ∀ i : ℤ, 0 ≤ i → i < K → (I.low i).val = l i := fun i h1 h2 => (h.read i h1 h2).1.1
  have wt : ∀ i s : ℤ, 0 ≤ i → i < K → l i ≤ s → s ≤ pc.xp → (I.wt i s).val = ω i s := fun i s h1 h2 h3 h4 => ((h.read i h1 h2).2 s h3 h4).1
  exact {
    few := h.few
    size := h.grid.1
    slots := h.grid.2.1
    low := h.grid.2.2.1
    high := h.grid.2.2.2
    start := fun i h1 h2 => by rw [low i h1 h2]; exact h.range i h1 h2
    later := fun i i' h1 h2 h3 => by rw [low i h1 (by omega), low i' (by omega) h3]; exact h.starts i i' h1 h2 h3
    mono := fun i s h1 h2 h3 h4 => by
      rw [low i h1 h2] at h3
      rw [wt i s h1 h2 h3 (by omega), wt i (s + 1) h1 h2 (by omega) h4]; exact h.mono i s (s + 1) h1 h2 h3 (by omega) h4
    cross := fun i i' s s' h1 h2 h3 h4 h5 h6 => by
      rw [low i' (by omega) h3] at h4
      have := h.starts i i' h1 h2.le h3
      rw [wt i s' h1 (by omega) (by omega) h6, wt i' s (by omega) h3 h4 (by omega), wt i s h1 (by omega) (by omega) (by omega), wt i' s' (by omega) h3 (by omega) h6]
      exact h.cross i i' s s' h1 h2 h3 h4 h5 h6
    time := ⟨fun i s h1 h2 h3 h4 => by rw [low i h1 h2] at h3; exact ((h.read i h1 h2).2 s h3 h4).2, fun i h1 h2 => (h.read i h1 h2).1.2⟩ }

/-- **The small piece of the text keeps the contract**: every part of it is the program of the text.  No hypothesis. -/
def pieceT_text : {P : DynLIS.CubeOuter.Price // ∃ V, PieceGood (pieceT innerT) V P} := by
  obtain ⟨PL, PS, hin⟩ := innerT_is
  obtain ⟨P, hP⟩ := pieceAnyT cellAllT.2.2 PL PS
  refine ⟨P, ?_⟩
  obtain ⟨V, hin⟩ := hin
  exact hP innerT V hin

/-- **Lemma "Small piece" with its times, for the whole program of the text.**  (a)-(f) are written out in `PieceTime`; its condition on the inputs follows from `AtBirth`. -/
theorem lem_piece_text : ∃ c e : ℕ, ∃ V : PieceInv _ _ _ _, PieceTime (pieceT innerT) V c e := by
  obtain ⟨Pr, V, hV⟩ := pieceT_text
  exact ⟨Pr.c, Pr.e, V, pieceTime_of hV⟩

end RangeLIS.PaperText.Below
