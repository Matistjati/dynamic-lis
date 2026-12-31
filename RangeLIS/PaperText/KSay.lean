import RangeLIS.PaperText.KPiece

/-!
# The new sentences of a section of an earlier version of the text for the counted program

The text was changed at three places so that it says what the program does.  Here each new sentence is a theorem about the counted program.

| Sentence | Theorem |
|---|---|
| "for the first and the last element of each interval that is not empty we count the intervals that contain it, and `J_η` goes from the least to the greatest of these elements that is in more than `Q/2` intervals. This takes `O(Q²+1)` time" | `vote_endsT` |
| "If it is not empty, its first element is the first element of one of the `Q` intervals …" (so the rule gives `J_η`) | `vote_rightT` |
| "At birth the tree is empty." "If a term is not in the tree, its live maxima are started when we need them … with the weights and scores at birth, which can still be read." | `first_treeT`, `start_when_neededT` |
| "This is right, since in such a term no difference `ω_i(s) - ω_i(s∘)` and no score has changed." | `late_start_rightT` |
| "`[z₁,z₂] := J_η` …" `Ties(η)` returns `J_η ∩ E_η` | `seek_doesT` (`KTieRun.lean`) |
| "The time for one input" | `ticket_timeT` |
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Piece
open RangeLIS.Steps WaveLIS RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Sel
open DynLIS.CubeOuter (Price lg)

variable {σs σl : Type}

/-! ### The vote -/

/-- **The vote**, for any `Q` intervals `Js`, also if the rectangle is not good: `most` returns the interval from the least to the greatest end that is in more than half of them, or an empty one if there is no such end.  `votes x Js`: how many of the intervals contain `x`. -/
theorem vote_endsT (Js : List (ℤ × ℤ)) : let J := (most Js).val; let S := fun x => EndOf Js x ∧ Js.length < 2 * votes x Js
    ((J = (1, 0) ∧ ∀ x, ¬ S x) ∨ ((S J.1 ∧ S J.2) ∧ ∀ x, S x → J.1 ≤ x ∧ x ≤ J.2)) ∧ (most Js).cost ≤ 2 * Js.length ^ 2 + 4 * Js.length + 2 := by
  obtain ⟨h1, h2⟩ := mostOf_does Js.length Js Js
  have e : 2 * Js.length ^ 2 + 4 * Js.length = Js.length * (2 * Js.length + 3) + Js.length := by ring
  simp only [most, val_bind, cost_bind, val_lenL, cost_lenL, val_pure, cost_pure]
  refine ⟨?_, by omega⟩
  generalize (mostOf Js.length Js Js).val = r at h1
  rcases r with _ | r
  · exact Or.inl ⟨rfl, h1⟩
  · exact Or.inr h1

/-- "If it is not empty, its first element is the first element of one of the `Q` intervals, since the column before it is in fewer of them, and in the same way its last element is the last element of one of them."  So if the columns in more than half of the intervals are an interval, the vote returns it. -/
theorem vote_rightT (Js : List (ℤ × ℤ)) (conv : ∀ x y z, x ≤ y → y ≤ z → Js.length < 2 * votes x Js → Js.length < 2 * votes z Js → Js.length < 2 * votes y Js) (x : ℤ) :
    ((most Js).val.1 ≤ x ∧ x ≤ (most Js).val.2) ↔ Js.length < 2 * votes x Js := (most_does Js conv).1 x

/-! ### The search tree of an input -/

/-- "At birth the tree is empty." -/
theorem first_treeT (q : Spot) (I : Ink) (s : Inst σs σl) (i : ℤ) : (nameT q I s i).val.t = (Table.start s.birth.lo s.birth.hi).val ∧ ∀ k, ((nameT q I s i).val.t.get k).val = none := by
  refine ⟨by simp only [nameT, val_bind, val_pure], fun k => ?_⟩
  simp [nameT, Table.start, Table.get, Arr.look]

/-- "If a term is not in the tree, its live maxima are started when we need them … with the weights and scores at birth, which can still be read": `termOfT` then runs `makeTermT` with the readers `I` of the inputs at birth and the structures `B` of the term at birth, and
`ω_i(s∘)` is also the value at birth.  It writes nothing and carries out no changes. -/
theorem start_when_neededT (K : Piece.Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (g : Geo σs σl) (v : NameT) (e : Entry) {B : Birth σs σl} {G : TermGeo σs σl} (h : max v.lo e.term.l ≤ e.term.h)
    (hB : (s.birth.get e.id).val = some B) (hG : (geoAt s g e.id).val = some G) (hv : (v.t.get e.id).val = none) :
    (termOfT K q I s g v e).val = (makeTermT K q I e.term B v.i (I.wt v.i (max v.lo e.term.l)).val).val.map fun N => ⟨B, G, N⟩ := by
  simp only [termOfT, val_bind, if_neg (not_lt.2 h), hB, hG, hv, val_pure]

/-- **"This is right, since in such a term no difference `ω_i(s) - ω_i(s∘)` and no score has changed."**  `β`, `Z`: the present input and points; `A.W.F i`, `A.Z₀`: those at the birth; `A.from i t`: the row `s∘`; `Still`: the scores of the term are the same for both sets of
points, also the first and second legs of each layer. -/
theorem late_start_rightT {K : Piece.Inner σs σl} {Q : Price} {A : Setup} {κ : ℕ} {s : Inst σs σl} {i : ℤ} (H : Scene K A κ s i) {β : ℤ → ℤ} {Z : List Point} {v : NameT} (hv : NameAtT K Q A κ s i β Z v) {e : Entry}
    (he : e ∈ s.p.entries) (hl : A.W.lo i ≤ e.term.h) (hn : (v.t.get e.id).val = none) :
    (∀ z, A.from i e.term ≤ z → z ≤ e.term.h → β z - β (A.from i e.term) = A.W.F i z - A.W.F i (A.from i e.term)) ∧ Still A.q e.term (A.layers e) A.Z₀ Z := by
  obtain ⟨F, t1, t2⟩ := hv.tab
  obtain ⟨r1, r2⟩ := H.laid.range e he
  have a := ((tableGood.2 TermVerT (tabN A.q) s.birth.lo s.birth.hi H.table.1 H.table.2).2 v.t F t1 e.id r1 r2).1.1
  have k := t2 e he hl
  rw [← a, hn] at k
  exact k

/-! ### The time for one input -/

/-- **"The time for one input"**, written out.  `a = 3κ + τ + w + 1`: find or start the live maxima of the input in a term (`κ`: read a structure of the piece or the input at birth, `τ`: the search tree, `w`: the operation in a term, with the vote).  There are at most `N = nearC n` changed terms
and at most `N` terms with the end `z`.  A test of `Ties` costs `t = o + ((o+5)N + 2)` with `o = a + w + ρ + 1` for one term (`ρ`: the store of `ω_i`): `V_η(z)`, and `g_i(z)` over all its terms.  For each changed term there are the change (`a + κ + w + τ + 1`) and three binary searches with at
most `lg n` tests each.  `N` and `lg n` are powers of `log n`, and `w = P.unit n κ · (Q+1)²`. -/
theorem ticket_timeT (P Pt Pv : Price) (q : Spot) (κ : ℕ) : let τ := Pt.unit (tabN q) 0; let w := P.unit q.n κ * (q.ws.length + 1) ^ 2; let ρ := Pv.unit q.n κ; let N := (400 * (lg q.n + 1)) ^ 2 * lg q.n + lg q.n + 1
    let a := 3 * κ + τ + w + 1; let o := a + w + ρ + 1; let t := o + ((o + 5) * N + 2)
    applyC P Pt Pv q κ = ((a + κ + w + τ + 1) * N + 1) + (((t + 1) * lg q.n + 1 + 2 * (lg q.n * (t + 1) + 1) + 1) * N + 1) := rfl

end RangeLIS.PaperText.Below
