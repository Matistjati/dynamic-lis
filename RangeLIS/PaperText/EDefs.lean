import DynLIS.Cube.WaveGrid

/-!
# The text of "both operations below √n" in Lean, `E*.lean`: points, chains, rows, columns, patches (definitions)

Sources: Section 3 of paper 1 ("Points and vertices"), a section of an earlier version of the text ("Winners"), a section of an earlier version of the text ("The grid"), a section of an earlier version of the text.
Nothing here is doubled or shifted: a point is (slot, height) with integers, as in the text. The library works on lists of points (`WaveLIS.score`);
`ch_eq_score` in `EScores.lean` is the translation.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

/-! ### Points, chains, scores -/

/-- A point or a vertex: first coordinate slot (position), second coordinate height (key). -/
abbrev Pt := ℤ × ℤ

/-- "`u < v` if it holds strictly *in both* coordinates". (`u ≤ v` is the order of `ℤ × ℤ`: `≤` in both coordinates.) -/
def SLt (u v : Pt) : Prop := u.1 < v.1 ∧ u.2 < v.2

instance : DecidableRel SLt := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- "At any time there is at most one point in a slot and at a height." -/
def OnePer (P : Finset Pt) : Prop := ∀ c ∈ P, ∀ d ∈ P, c.1 = d.1 ∨ c.2 = d.2 → c = d

/-- The points of a chain `c¹ < c² < …` as a set: any two different ones are comparable by `<`. -/
def IsCh (C : Finset Pt) : Prop := ∀ c ∈ C, ∀ d ∈ C, c ≠ d → SLt c d ∨ SLt d c

instance (C : Finset Pt) : Decidable (IsCh C) := inferInstanceAs (Decidable (∀ c ∈ C, ∀ d ∈ C, c ≠ d → SLt c d ∨ SLt d c))

/-- "The *length* of a set of points is the length of its longest chain." -/
def len (P : Finset Pt) : ℕ := (P.powerset.filter IsCh).sup Finset.card

/-- `ch(u,v)` = "the length of `{c ∈ P : u < c ≤ v}`", for vertices `u ≤ v`. -/
def ch (P : Finset Pt) (u v : Pt) : ℕ := len (P.filter fun c => SLt u c ∧ c ≤ v)

example : ch {(1, 2), (2, 1), (3, 3)} (0, 0) (3, 3) = 2 := by decide
example : ch {(1, 2), (2, 1), (3, 3)} (0, 1) (3, 3) = 2 := by decide
example : ch {(1, 2), (2, 1), (3, 3)} (0, 2) (3, 3) = 1 := by decide
example : ch {(1, 1), (2, 2), (3, 3)} (1, 0) (3, 2) = 1 := by decide

/-- An antichain `p 1, …, p r` "that is listed by increasing heights". -/
structure Anti (r : ℤ) (p : ℤ → Pt) : Prop where
  up : ∀ i j, 1 ≤ i → i < j → j ≤ r → (p i).2 < (p j).2
  anti : ∀ i j, 1 ≤ i → i ≤ r → 1 ≤ j → j ≤ r → ¬ SLt (p i) (p j)

/-- Two points that are not comparable: the higher one is not further east. -/
theorem Anti.west {r : ℤ} {p : ℤ → Pt} (h : Anti r p) {i j : ℤ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r) : (p j).1 ≤ (p i).1 := by
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  · by_contra hc
    exact h.anti i j hi (by omega) (by omega) hj ⟨not_le.1 hc, h.up i j hi hij hj⟩

/-! ### Rows, columns, weights, maxima -/

/-- Rows `r₀ … r₁` and columns `c₀ … c₁`, "numbered by consecutive integers"; "row `s` is feasible exactly at the columns `z ≥ a(s)`". -/
structure Frame where
  r₀ : ℤ
  r₁ : ℤ
  c₀ : ℤ
  c₁ : ℤ
  a : ℤ → ℤ

namespace Frame

variable (F : Frame)

def Row (s : ℤ) : Prop := F.r₀ ≤ s ∧ s ≤ F.r₁

def Col (z : ℤ) : Prop := F.c₀ ≤ z ∧ z ≤ F.c₁

/-- Row `s` is feasible at column `z`. -/
def Feas (s z : ℤ) : Prop := F.Row s ∧ F.Col z ∧ F.a s ≤ z

/-- "… where `a` does not decrease." -/
def Mono : Prop := ∀ s s', F.Row s → F.Row s' → s ≤ s' → F.a s ≤ F.a s'

/-- a section of an earlier version of the text: "every row is feasible at some column and every column has a feasible row". -/
def Full : Prop := (∀ s, F.Row s → ∃ z, F.Feas s z) ∧ ∀ z, F.Col z → ∃ s, F.Feas s z

/-- `eq:crossing`: "if `(i,j')` and `(i',j)` are feasible, then so are `(i,j)` and `(i',j')`, and then `σ(i,j) + σ(i',j') ≥ σ(i,j') + σ(i',j)`". -/
def Crossing (σ : ℤ → ℤ → ℤ) : Prop :=
  ∀ i i' j j', i < i' → j < j' → F.Feas i j' → F.Feas i' j → F.Feas i j ∧ F.Feas i' j' ∧ σ i j' + σ i' j ≤ σ i j + σ i' j'

/-- `g(z) = max_s (ω(s) + σ(s,z))` over the feasible rows. (`g_greatest`: it is the maximum if there is a feasible row.) -/
noncomputable def g (ω : ℤ → ℤ) (σ : ℤ → ℤ → ℤ) (z : ℤ) : ℤ := sSup {v | ∃ s, F.Feas s z ∧ v = ω s + σ s z}

/-- "A row where the maximum is attained is a *best row* at `z`." -/
def Best (ω : ℤ → ℤ) (σ : ℤ → ℤ → ℤ) (s z : ℤ) : Prop := F.Feas s z ∧ ∀ r, F.Feas r z → ω r + σ r z ≤ ω s + σ s z

/-- The least best row at `z` (`lo_least`). -/
noncomputable def lo (ω : ℤ → ℤ) (σ : ℤ → ℤ → ℤ) (z : ℤ) : ℤ := sInf {s | F.Best ω σ s z}

/-- The greatest best row at `z` (`hi_greatest`). -/
noncomputable def hi (ω : ℤ → ℤ) (σ : ℤ → ℤ → ℤ) (z : ℤ) : ℤ := sSup {s | F.Best ω σ s z}

/-! ### Patches -/

/-- "The *patch* is the set `A` of the pairs with `σ↑(s,z) > σ↓(s,z)`." -/
def patch (up dn : ℤ → ℤ → ℤ) (s z : ℤ) : Prop := F.Feas s z ∧ dn s z < up s z

/-- `eq:mask`: "if `(s,z), (s',z') ∈ A` with `s ≤ s'` and `z ≤ z'`, then `[s,s'] × [z,z'] ⊆ A`". -/
def Mask (A : ℤ → ℤ → Prop) : Prop :=
  ∀ s z s' z', A s z → A s' z' → s ≤ s' → z ≤ z' → ∀ x y, s ≤ x → x ≤ s' → z ≤ y → y ≤ z' → A x y

/-- **"The scores change by a patch"**: "Let `σ↑` and `σ↓` be scores with the same feasible pairs and with `σ↑ - σ↓ ∈ {0,1}`. … We demand that `eq:crossing` holds for
`σ↑` and for `σ↓`, and that" `eq:mask` holds. -/
structure ByPatch (up dn : ℤ → ℤ → ℤ) : Prop where
  diff : ∀ s z, F.Feas s z → up s z - dn s z = 0 ∨ up s z - dn s z = 1
  crossUp : F.Crossing up
  crossDn : F.Crossing dn
  mask : Mask (F.patch up dn)

end Frame

/-! ### The three cases of `eq:cases`: the slab `(a,b]`, the heights `0 … n`, the pivots `p 1, …, p r` -/

/-- *transfer*: `σ(s,z) = ch((a,s),(b,z))`, feasible if `s ≤ z` -/
def fTransfer (n : ℤ) : Frame := ⟨0, n, 0, n, fun s => s⟩
def sTransfer (P : Finset Pt) (a b : ℤ) (s z : ℤ) : ℤ := ch P (a, s) (b, z)

/-- *first legs*: `σ(s,i) = ch((a,s), p_i)`, feasible if `s ≤ (p_i)₂` (`feas_first`). The first feasible column of row `s` is the first pivot with this property, or `r + 1`. -/
noncomputable def fFirst (n r : ℤ) (p : ℤ → Pt) : Frame := ⟨0, n, 1, r, fun s => sInf ({i | 1 ≤ i ∧ i ≤ r ∧ s ≤ (p i).2} ∪ {r + 1})⟩
def sFirst (P : Finset Pt) (a : ℤ) (p : ℤ → Pt) (s i : ℤ) : ℤ := ch P (a, s) (p i)

/-- *second legs*: `σ(i,z) = ch(p_i,(b,z))`, feasible if `(p_i)₂ ≤ z` -/
def fSecond (n r : ℤ) (p : ℤ → Pt) : Frame := ⟨1, r, 0, n, fun i => (p i).2⟩
def sSecond (P : Finset Pt) (b : ℤ) (p : ℤ → Pt) (i z : ℤ) : ℤ := ch P (p i) (b, z)

/-! ### Ends -/

/-- `r₀(z) = min {s : (s,z') ∈ A, z' ≤ z}` of `eq:ends`, "where the first minimum is the number behind the last row if there is no such pair": `R₁` is the last row. -/
noncomputable def endLo (A : ℤ → ℤ → Prop) (R₁ z : ℤ) : ℤ := sInf ({s | ∃ z', A s z' ∧ z' ≤ z} ∪ {R₁ + 1})

/-- `r₁(z) = max ({r₀(z) - 1} ∪ {s : (s,z') ∈ A, z' ≥ z})` of `eq:ends`. -/
noncomputable def endHi (A : ℤ → ℤ → Prop) (R₁ z : ℤ) : ℤ := sSup ({endLo A R₁ z - 1} ∪ {s | ∃ z', A s z' ∧ z ≤ z'})

/-- `A` with rows and columns exchanged. So `c₀(s) = endLo (swap A) C₁ s` and `c₁(s) = endHi (swap A) C₁ s`, with the last column `C₁`. -/
def swap (A : ℤ → ℤ → Prop) : ℤ → ℤ → Prop := fun z s => A s z

end E
end RangeLIS.PaperText
