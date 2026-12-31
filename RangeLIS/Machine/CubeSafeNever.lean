import RangeLIS.Machine.BlocksTest
import RangeLIS.Machine.CubeSafeRows

/-!
# Why the entries of the row trees are asked at ALL columns of at most half a word

`O5.search` gives the finder a function that asks the block at a column `j`. In the condition of an assignment (`slowStep`) the domain of this function is `σ.Half`: it must be right at ALL numbers of at
most half a word, also at the least one, `-2 ^ (L / 2)`. The function asks the short windows near `j`, and these ask their row trees at `j`. Suppose the domain of an entry were
`σ.AtBoth` below: row and column both of at most half a word after one step down. Then on a machine the condition is false as soon as a short window near the least column has a tree with a row.

`ask_never`: for one tree. `search_never`: for `O5.search`, with the domains of `slowStep` (that they are the same was compared by printing them), and any blocks. `ask_all`: the domain of `CubeTree.lean` is right. Columns need no step down: an entry computes
`v - 1`, never `j - 1`. With `σ.At v j := σ.Inner v ∧ σ.Half j` a tree can be asked at all columns of at most half a word, if its rows are in `σ.Inner`.

NOT said here: that a state with such a window is reached. (By reading: the first window of a block has no lower end, so it is near every small column; its tree is built from its values.) And not that
the entries themselves are right on the new domain; that is a condition of the layers.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open DynLIS.CubeOuter WaveLIS DirectLIS
open C.DynLIS.CubeOuter

variable {σ : Setting}

/-- A domain that is too small: one step down is allowed for the row and for the column. -/
def Setting.AtBoth (σ : Setting) (v j : ℤ) : Prop := σ.Inner v ∧ σ.Inner j

/-- Every path of the tree ends in a row. -/
def FullTree : RowTree → Prop
  | .nil => False
  | .leaf _ => True
  | .node _ _ _ _ l r => FullTree l ∧ FullTree r

/-- A question to such a tree at the column `j` asks an entry in the column `j`. -/
theorem ask_dom {e : ℤ → ℤ → Steps (Option ℤ)} {tie : Bool} {j : ℤ} {D : ℤ → ℤ → Prop} {t : RowTree} (ht : FullTree t) (h : O1.ask.Safe σ e tie t j D) : ∃ v, D v j := by
  obtain ⟨Pre, h0, H⟩ := h
  induction t with
  | nil => exact ht.elim
  | leaf v => exact ⟨v, (H tie _ j h0).1 v rfl⟩
  | node a b s w l r hl hr =>
    obtain ⟨-, -, h1, h2⟩ := H tie _ j h0
    by_cases c : DynLIS.CubeOuter.O1.reached (if tie = true then w else s) j = true
    · exact hr ht.2 (h1 _ _ _ _ _ _ rfl c)
    · exact hl ht.1 (h2 _ _ _ _ _ _ rfl c)

theorem least_half (σ : Setting) : σ.Half (-((2 ^ (σ.L / 2) : ℕ) : ℤ)) := Or.inl (by rw [Int.natAbs_neg, Int.natAbs_natCast])

/-- **On a machine a tree with rows cannot be asked at all columns of at most half a word.** -/
theorem ask_never {M : Final.Machine} (m : Sim.Matches σ M) {e : ℤ → ℤ → Steps (Option ℤ)} {tie : Bool} {t : RowTree} (ht : FullTree t) :
    ¬ O1.ask.Safe σ e tie t (-((2 ^ (σ.L / 2) : ℕ) : ℤ)) σ.AtBoth := fun h => by
  obtain ⟨v, -, -, h⟩ := ask_dom ht h
  have := m.half_iff.1 h
  omega

/-- With `σ.Half` for the column it can. -/
theorem ask_all {e : ℤ → ℤ → Steps (Option ℤ)} {tie : Bool} {t : RowTree} (ht : ∀ v ∈ t.rows, σ.Inner v) {j : ℤ} (hj : σ.Half j) : O1.ask.Safe σ e tie t j σ.At :=
  CubeSafe.ask_safe fun v hv => And.intro (ht v hv) hj

/-- **So the search for a changed column has a false condition**, if a short window near the least column has a tree with rows. -/
theorem search_never {Mc : Final.Machine} (m : Sim.Matches σ Mc) {β π ς : Type} {M R : ℕ} {K : DynLIS.CubeOuter.Kit β π (ShortPart ς RowTree) M R} {O : ShortOps ς} {E : TreeOps RowTree} {s : β} {find : Finder}
    {d : ℤ → Steps ℤ} {I : Jump} {r : DynLIS.CubeOuter.Room π (ShortPart ς RowTree)} {p : ShortPart ς RowTree} (hr : r ∈ (K.table.near s (-((2 ^ (σ.L / 2) : ℕ) : ℤ))).val) (hk : r.win.k = 0) (hp : r.short = some p)
    (ht : FullTree p.t) {D₀ D₁ D₂ D₃ D₄ D₅ D₆ D₇ D₈ D₉ D₁₀ D₁₁ D₁₂ D₁₃ D₁₄ D₁₅ D₁₆ D₁₇ D₁₈ D₁₉ D₂₀ D₂₁ D₂₂ D₂₃ D₂₄ D₂₅ D₂₆ D₂₇ F₁ G A₀ A₁ A₂ E₀ E₁ E₂ E₄ E₅ G'}
    (hD : ∀ d p j, D₁₇ d p j → O4.probe.Safe σ ς RowTree O E d p j A₀ A₁ A₂ E₀ E₁ E₂ (fun e tie t j => O1.ask.Safe σ e tie t j σ.AtBoth) E₄ E₅ G') :
    ¬ O5.search.Safe σ β π (ShortPart ς RowTree) M R K s find d I D₀ D₁ D₂ D₃ D₄ D₅ D₆ D₇ D₈ D₉ D₁₀ D₁₁ D₁₂ D₁₃ D₁₄ D₁₅ D₁₆ D₁₇ D₁₈ D₁₉ D₂₀ D₂₁ D₂₂ D₂₃ D₂₄ D₂₅ D₂₆ D₂₇ (fun a => σ.Half a) F₁ G := fun h => by
  have h1 := h.1 0 0 le_rfl _ (least_half σ)
  obtain ⟨Pre, h0, H⟩ := h1.2.2 _ rfl _ rfl
  generalize (K.table.near s (-((2 ^ (σ.L / 2) : ℕ) : ℤ))).val = rs at hr h0
  generalize (({ value := (d (-((2 ^ (σ.L / 2) : ℕ) : ℤ))).val, lo := (-((2 ^ (σ.L / 2) : ℕ) : ℤ)), hi := (-((2 ^ (σ.L / 2) : ℕ) : ℤ)) } : Found), (none : Option Tip)) = b at h0
  induction rs generalizing b with
  | nil => exact absurd hr (List.not_mem_nil)
  | cons x xs ih =>
    obtain ⟨h1, -, h3⟩ := H _ _ _ h0
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ask_never m ht (hD _ _ _ ((h1 _ _ rfl).2 hk p hp)).2.2.1
    · exact ih hr _ (h3 x xs rfl _ rfl _ rfl)

end RangeLIS.Machine
