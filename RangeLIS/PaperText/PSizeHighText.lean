import RangeLIS.PaperText.PSizeHigh

/-!
# The contract for the sizes of the high rectangles

**`highText_sized : TermSized highText highWords .high 37`** (`USizeSpec.lean`): in every epoch, on every tape, every stored number of a high rectangle is between `-(n+2)^37` and `(n+2)^37`.

`highWords B s` is the list of all numbers in the state: the box with the period and the bound for the heights; for each layer both routes (`Num.pair`, `LSmallWords.lean`), and the selector (`Pick.words`, `PSize.lean`) with the two arrays of legs that it keeps (`legsWords`):
for each pivot its height and its two profiles.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.PaperText.Below.All
open RangeLIS.BelowHalf.Odds (gridN)

/-! ### The list -/

/-- A pivot with its two profiles. -/
def pivotWords (B : ℤ) : TPivot Twin → Prop
  | ⟨height, first, second⟩ => |height| ≤ B ∧ Small.twin B first ∧ Small.twin B second

/-- The legs of a layer, as the selector keeps them. -/
def legsWords (B : ℤ) (a : Array (TPivot Twin)) : Prop := ∀ t ∈ a, pivotWords B t

/-- The box of a selector. -/
def boxWords (B : ℤ) : PickBox → Prop
  | ⟨x1, x2, z1, z2, D, n⟩ => |x1| ≤ B ∧ |x2| ≤ B ∧ |z1| ≤ B ∧ |z2| ≤ B ∧ (D : ℤ) ≤ B ∧ (n : ℤ) ≤ B

/-- **All numbers of a high rectangle.** -/
def highWords (B : ℤ) : highText.State → Prop := fun ⟨box, rows⟩ => boxWords B box ∧ ∀ p ∈ rows, Num.pair B p.1 ∧ Pick.words B (legsWords B) p.2

/-! ### The numbers are small -/

variable {env : Env} {m k : ℕ} {B : ℤ}

theorem legs_ofU (r : EnoughU env m B) (hk : k ≤ m) {a : Array (TPivot Twin)} (h : LegsU env.n k a) : legsWords B a := by
  intro t ht
  obtain ⟨h1, h2, h3⟩ := h t ht
  obtain ⟨height, first, second⟩ := t
  have g := r.big.grid
  have ml : m ≤ lift env.n m := Nat.le_add_right _ _
  exact ⟨h1.trans (by omega), twin_of r.big (by omega) h2, twin_of r.big (by omega) h3⟩

/-- **From the condition to the list.** -/
theorem high_ofU (r : EnoughU env m B) (hk : k ≤ m) {s : highText.State} (h : HighU smallT env (NameST env.n m) (VerU env m) k s) : highWords B s := by
  have c := r.big.coord; have d := Words.coord_ge env.n
  obtain ⟨box, rows⟩ := s
  obtain ⟨hq, -, hr⟩ := h
  have b := hq
  obtain ⟨x1, x2, z1, z2, D, n⟩ := box
  obtain ⟨b1, b2, b3, b4, b5, -, b7⟩ := b
  dsimp only at b1 b2 b3 b4 b5 b7
  refine ⟨⟨b1.trans (by omega), b2.trans (by omega), b3.trans (by omega), b4.trans (by omega), b5.trans (by omega), by omega⟩, fun p hp => ?_⟩
  obtain ⟨⟨u, v⟩, w⟩ := hr p hp
  exact ⟨⟨route_ofU r hk u, route_ofU r hk v⟩, w.words hq (fun _ h => legs_ofU r hk h) (by omega)⟩

/-! ### The contract -/

theorem scale_of {n S m : ℕ} {ws : List ℕ} (h : Given n S m ws) : Scale (envQ n S (2 * m) ws) := by
  have h1 := h.slots; have h2 := h.fit.two
  have w := (sized h.fit).wide
  refine ⟨⟨by change 2 * m + 1 ≤ 64 * (n + 2); omega, by change 0 < S; omega⟩, h.fit.le, ?_⟩
  change ((2 * m / 2 : ℕ) : ℤ) ≤ (12 * sizeR n S : ℕ) * ((S * S : ℕ) : ℤ)
  rw [pow_two] at w
  have : m ≤ 12 * sizeR n S * (S * S) := by rw [Nat.mul_assoc]; omega
  rw [Nat.mul_div_cancel_left m (by norm_num)]
  exact_mod_cast this

/-- **The sizes of the stored numbers of a high rectangle.** -/
theorem highText_sized : TermSized highText highWords .high 37 := by
  intro n S m ws g env
  have M := countsU env env.E
  refine ⟨fun _ _ k s => HighU smallT env (NameST env.n env.E) (VerU env env.E) k s, ⟨fun e he _ => ?_, fun e Z Z' k s z up _ _ hk hz _ _ _ _ _ _ _ _ h => ?_⟩, fun e Z k s hk h B hB => ?_⟩
  · exact high_newU M (scale_of g) he.seated fun z hz => (he.tidy.even z hz).1
  · exact high_pushU M h hk hz.2 up
  · exact high_ofU (enoughU g hB) hk h

end RangeLIS.PaperText.Below.Trade
