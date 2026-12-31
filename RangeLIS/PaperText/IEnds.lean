import RangeLIS.PaperText.EEnds
import RangeLIS.BelowHalf.StoreMaskRead

/-!
# `lem:ends`, last claim, for the program `Mask.build` (the text follows the library)

New text: the four functions are kept in stores.  At first there is no product.  A product `[a,b) × [u,v)` that is not empty can lower `c₀` to `u` at the rows `≥ a`, and raise `c₁` to `v-1` at the rows `< b`.
`c₀` does not increase, so the rows where it changes are an interval that begins at `a`; its end is found by binary search, and one constant is written there (`cut`).
Nothing is sorted.  `ends_exact`: what is read afterwards are the numbers of `eq:ends`, in every row, also in an empty one, and for every list of products.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.PaperText.E
open RangeLIS.BelowHalf.Store DynLIS.CubeBlock RangeLIS.Steps
open DynLIS.CubeOuter (Price)

variable {n : ℕ} {R R' L L' : ℤ} {rs : List Rect}

/-- The union of the products. -/
def Union (rs : List Rect) (s z : ℤ) : Prop := ∃ r ∈ rs, r.Has s z

theorem union_box (hr : ∀ r ∈ rs, r.In R R' L L') : InBox (Union rs) R R' L L' := fun s z ⟨r, h, ⟨h1, h2⟩, h3, h4⟩ => by
  obtain ⟨⟨a, b⟩, c, d⟩ := hr r h
  exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩

/-- **The directory of one axis answers `eq:ends`**: `ends z = [c₀(z), c₁(z) + 1)`. -/
theorem dir_exact {P : Price} (hP : MapGood mapOps mapInv P) {T : Dir} (hLL : L ≤ L' + 1) (hr : ∀ r ∈ rs, r.In R R' L L')
    (H : T.Holds n L (L' + 1) fun r => r ∈ rs ∧ r.Pos) {z : ℤ} (hz : Fit n z) :
    (T.ends z).val = (endLo (swap (Union rs)) L' z, endHi (swap (Union rs)) L' z + 1) ∧ (T.ends z).cost ≤ 2 * P.unit n 0 := by
  have box := (union_box hr).swap
  obtain ⟨⟨A1, a1, b1⟩, ⟨A2, a2, b2⟩, -, -⟩ := H
  have hz' : Fit n (-z) := ⟨by have := hz.2; omega, by have := hz.1; omega⟩
  obtain ⟨u1, u2⟩ := ((hP n).2 _ _ a1).2 z hz
  obtain ⟨v1, v2⟩ := ((hP n).2 _ _ a2).2 (-z) hz'
  simp only [mapOps] at u1 u2 v1 v2
  have e1 : A1 z = endLo (swap (Union rs)) L' z := by
    obtain ⟨c1, c2, c3⟩ := b1 z hz
    refine le_antisymm ?_ ?_
    · rcases (endLo_least box z).1 with ⟨w, ⟨r, h, ⟨d1, d2⟩, d3, d4⟩, hw⟩ | e
      · exact (c3 _ _ ⟨r, ⟨h, by unfold Rect.Pos; omega⟩, rfl, rfl⟩ (by omega)).trans d3
      · rw [Set.mem_singleton_iff.1 e]; exact c2
    · refine (endLo_least box z).2 ?_
      rcases c1 with e | ⟨p, hp, r, ⟨h, q1, q2⟩, rfl, e⟩
      · exact Or.inr e
      · exact Or.inl ⟨r.a, ⟨r, h, ⟨le_rfl, q1⟩, e.le, e ▸ q2⟩, hp⟩
  have e2 : max (A1 z) (-A2 (-z)) = endHi (swap (Union rs)) L' z + 1 := by
    obtain ⟨c1, c2, c3⟩ := b2 (-z) hz'
    have low : L ≤ A1 z := by
      rcases (b1 z hz).1 with e | ⟨p, hp, r, ⟨h, -⟩, rfl, e⟩
      · omega
      · have := (hr r h).2.1; omega
    have g := endHi_greatest box z
    rw [← e1] at g
    refine le_antisymm (max_le ?_ ?_) ?_
    · have := g.2 (Or.inl rfl); omega
    · rcases c1 with e | ⟨p, hp, r, ⟨h, q1, q2⟩, rfl, e⟩
      · have := g.2 (Or.inl rfl); omega
      · beta_reduce at hp e
        have := g.2 (Or.inr ⟨r.b - 1, ⟨r, h, ⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩ : r.v - 1 ∈ _)
        omega
    · rcases g.1 with e | ⟨w, ⟨r, h, ⟨d1, d2⟩, d3, d4⟩, hw⟩
      · have := Set.mem_singleton_iff.1 e; omega
      · have := c3 _ _ ⟨r, ⟨h, by unfold Rect.Pos; omega⟩, rfl, rfl⟩ (show 1 - r.b ≤ -z by omega)
        beta_reduce at this
        omega
  simp only [Dir.ends, val_bind, val_pure, cost_bind, cost_pure, u1, v1, e2]
  exact ⟨by rw [e1], by omega⟩

/-- **`lem:ends`**, last claim, new text: "If `A` is given as a union of `q` products of intervals, then in `Õ(q+1)` time one can build stores for these four functions, from which `r₀(z)`, `r₁(z)`, `c₀(s)`, `c₁(s)`
and, for every row and every column, the nearest one before it and behind it that is not empty, are read in `Õ(1)` time."
`Mask.build` is the program; the products are `rs`; `ends z = (c₀, c₁ + 1)`.  For the ends nothing is assumed about the union; that it is a patch (`Box`, `eq:mask`) is used by `maskGood` for the rest of its contract.
`succ z`: the first row `≥ z` that is not empty, or a number `> n`; `pred z`: the last one `≤ z`, or a number `< -n`. -/
theorem lem_ends_program : ∃ P : Price, ∀ (n : ℕ) (R R' L L' : ℤ) (rs : List Rect), -n ≤ R → R ≤ R' → R' ≤ n → -n ≤ L → L ≤ L' → L' ≤ n → (∀ r ∈ rs, r.In R R' L L') →
    E.Frame.Mask (Union rs) → let M := Mask.build n R R' L L' rs
    M.cost ≤ P.unit n 0 * (rs.length + 1) ∧
    (∀ s, Fit n s → ((M.val.rows.ends s).val = (endLo (swap (Union rs)) L' s, endHi (swap (Union rs)) L' s + 1) ∧ (M.val.rows.ends s).cost ≤ P.unit n 0) ∧
      ((s ≤ (M.val.rows.succ s).val ∧ ((M.val.rows.succ s).val ≤ n → ∃ z, Union rs (M.val.rows.succ s).val z) ∧ ∀ w z, s ≤ w → Union rs w z → (M.val.rows.succ s).val ≤ w) ∧
        (M.val.rows.succ s).cost ≤ P.unit n 0) ∧
      ((M.val.rows.pred s).val ≤ s ∧ (-n ≤ (M.val.rows.pred s).val → ∃ z, Union rs (M.val.rows.pred s).val z) ∧ ∀ w z, w ≤ s → Union rs w z → w ≤ (M.val.rows.pred s).val) ∧
        (M.val.rows.pred s).cost ≤ P.unit n 0) ∧
    ∀ z, Fit n z → ((M.val.cols.ends z).val = (endLo (Union rs) R' z, endHi (Union rs) R' z + 1) ∧ (M.val.cols.ends z).cost ≤ P.unit n 0) := by
  obtain ⟨P₁, good⟩ := maskGood
  obtain ⟨P₀, h₀⟩ := mapGood
  obtain ⟨P, hP⟩ : K3.Cheap fun n κ => P₁.unit n κ + 2 * P₀.unit n κ := by cheap
  refine ⟨P, fun n R R' L L' rs h1 h2 h3 h4 h5 h6 hr hm => ?_⟩
  have le := hP n 0
  beta_reduce at le
  have box : BelowHalf.Ord.Box fun z x => ∃ r ∈ rs, r.Has z x := fun z x w y z' x' a b c d e f => hm z x w y a b (c.trans d) (e.trans f) z' x' c d e f
  obtain ⟨⟨a, b, q⟩, -, c⟩ := good n R R' L L' rs h1 h2 h3 h4 h5 h6 hr box
  let ts := rs.map fun r : Rect => (⟨r.u, r.v, r.a, r.b⟩ : Rect)
  have it : ∀ r ∈ ts, r.In L L' R R' := fun r h => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    exact (hr x hx).symm
  have ok1 : ∀ r ∈ rs, r.Ok n L (L' + 1) := fun r h => by obtain ⟨⟨a, b⟩, c, d⟩ := hr r h; exact ⟨by omega, by omega, c, d⟩
  have ok2 : ∀ r ∈ ts, r.Ok n R (R' + 1) := fun r h => by obtain ⟨⟨a, b⟩, c, d⟩ := it r h; exact ⟨by omega, by omega, c, d⟩
  have p1 := (putAll_holds h₀ rs _ _ (empty_holds h₀ n L (L' + 1)).1 ok1).1
  have p2 := (putAll_holds h₀ ts _ _ (empty_holds h₀ n R (R' + 1)).1 ok2).1
  simp only [false_or] at p1 p2
  have flip : swap (Union ts) = Union rs := by
    funext s z
    refine propext ⟨fun ⟨r, h, h'⟩ => ?_, fun ⟨r, h, h'⟩ => ⟨_, List.mem_map.2 ⟨r, h, rfl⟩, h'.symm⟩⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    exact ⟨x, hx, h'.symm⟩
  refine ⟨c.trans (Nat.mul_le_mul_right _ (by omega)), fun s hs => ⟨?_, ?_, ?_⟩, fun z hz => ?_⟩
  · have := dir_exact h₀ (by omega) hr p1 hs
    exact ⟨this.1, this.2.trans (by omega)⟩
  · exact ⟨(q.succ s hs).1, (q.succ s hs).2.trans (by omega)⟩
  · exact ⟨(q.pred s hs).1, (q.pred s hs).2.trans (by omega)⟩
  · have := dir_exact h₀ (by omega) it p2 hz
    rw [flip] at this
    exact ⟨this.1, this.2.trans (by omega)⟩

end RangeLIS.PaperText.Below
