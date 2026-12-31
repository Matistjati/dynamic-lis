import RangeLIS.PaperText.KSizeKit

/-!
# All numbers in a version of an input

`nameWords B v`: the list of all numbers that the version `v` stores, **with a name for every field**, as `Words.name` of the library and `Small` (`FSmallWords.lean`): each is between `-B` and `B`.
**`nameT_of`**: this holds after `k` changes, if `B` is large enough for the program (`Words.Big`: `2 ^ 64 (n + 2) ^ 5` is, `big_text`).  So each number has `O(log n)` bits ("Space" of a section of an earlier version of the text).
A version of a piece and a ticket are for all inputs and have the list of the library (`Small.ver`, `Small.ticket`, with `ver_of`, `ticket_of` in `FSmallClose.lean`).
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option warningAsError true

namespace RangeLIS.PaperText.Below
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame
open RangeLIS.BelowHalf.Odds (gridN)
open RangeLIS.BelowHalf.Words (Big vec table vec_of table_of getD_of coord_ge)

/-- The live maxima of an input in one term. -/
def termWords (B : ℤ) : TermVerT → Prop
  | .short C => C.words B
  | .high Cs => ∀ C, some C ∈ Cs → C.1.words B ∧ C.2.words B

/-- A version of an input: its number in the piece (twice), `l_i`, the store for `ω_i`, and the search tree over the changed terms with their live maxima. -/
def nameWords (B : ℤ) : NmP → Prop
  | ⟨i, ⟨j, lo, b, t⟩⟩ => |i| ≤ B ∧ |j| ≤ B ∧ |lo| ≤ B ∧ vec B b ∧ table B (termWords B) t

/-- **All numbers of a version after `k` changes.** -/
theorem nameT_of {n m k : ℕ} {B : ℤ} (b : Big n (lift n m) B) (hk : k ≤ 4 * lift n m + highN n) {v : NmP} (h : NameST n m k v) : nameWords B v := by
  have g := b.grid; have c := b.coord; have d := coord_ge n; have w := b.high.2
  have hk' : (k : ℤ) ≤ ((4 * lift n m + highN n : ℕ) : ℤ) := by exact_mod_cast hk
  have i : |v.i| ≤ B := by have := h.num; rw [abs_le]; omega
  refine ⟨i, by rw [h.same]; exact i, h.low.trans (by omega), vec_of h.ends (fun x hx => (h.fits.b.stored (by omega) x hx).trans (by omega)) (by omega) (by omega),
    table_of h.sites.2.1 (fun j N e => ?_) (by omega) b.slim⟩
  have a := h.fits.t j N e
  have s := h.sites.2.2 j N e
  cases N with
  | short C => exact cellT_words b hk a s
  | high Cs => exact fun C hC => by obtain ⟨j, e⟩ := getD_of hC; exact ⟨cellT_words b hk (a j C e).1 (s j C e).1, cellT_words b hk (a j C e).2 (s j C e).2⟩

end RangeLIS.PaperText.Below
