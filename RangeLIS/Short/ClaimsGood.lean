import RangeLIS.Short.ClaimsDefs
import RangeLIS.Short.ContactsCharge

/-!
# Short proof, contract 3: what a right life is, and what a view must say

**Paper:** `sec:calculation`, `sec:sizes`, `sec:periods`.

Everything is said by the points of the place at a date (`ptsOf`), with the extended scores of `Steep.lean` and the slope `Om n`.  Two dates: `u`, the last save, and `D`, the present.

| words of the text | here |
|---|---|
| "`k` events concern its object": they are in the slab and have a height in `(h₋, h₊]` | `seen` |
| `T_f` of a group; the starting legs of its sources | `transAt`; `legsAt`, `legShape` |
| "the pairs `x ≤ z` of the range are divided into terms …"; the leaf also contains its pairs `x > z` | `TermView.Good`, `GView.Good.part` |
| "Each term belongs to a node of a binary tree … `≲ 1` depths, … `≲ 1` terms" | `GView.Good.tree`, with `Pass.Tree` |
| "it is dense at all dates in question"; `η = L^(-3)` | `Dense` |
| `W Λ ≤ M m_*` (eq:pivots) | `TermView.Good.thin` |
| the parent uses the part rightly | `Life.Right` |
| "It is used only until its age is `u x`" | `Life.Quota` |
| "The unit was the supplier of some terms there.  We replace all of them by one ordinary term, for the old and for the present date" | a new term in the middle of a period: `Fresh` is about the last save `u`, and `Stays` about all other terms |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.PaperText.Below (Ev Pt)
open RangeLIS.BelowHalf.Sel (Marks)
open RangeLIS.Curve (Entry full legFirst legSecond)
open RangeLIS.Curve.Ind (Truth Place)
open Pass (Term Placed Tree Layer)

/-! ### Scores at a date -/

/-- How many events of the place in `(u, D]` have a height in `(x, y]`. -/
def seen (W : Truth) (I : Place) (u D : ℕ) (x y : ℤ) : ℕ := ((I.own W u D).filter fun v => decide (x < v.c.2 ∧ v.c.2 ≤ y)).length

/-- The extended transfer of the place. -/
noncomputable def transAt (W : Truth) (I : Place) (D : ℕ) : Mat := transfer (ptsOf W I D) I.a I.b (Om W.n)

/-- The source with the name `i`, if the first one is `i₀`. -/
def source' (src : List PaperText.Below.Pt) (i₀ i : ℤ) : PaperText.Below.Pt := src.getD (i - i₀).toNat (0, 0)

/-- The extended legs from the sources to the eastern border. -/
noncomputable def legsAt (W : Truth) (I : Place) (src : List PaperText.Below.Pt) (i₀ : ℤ) (D : ℕ) : Mat := legSecond (ptsOf W I D) I.b (source' src i₀) (Om W.n)

def legShape (I : Place) (src : List PaperText.Below.Pt) (i₀ : ℤ) : Shape := full i₀ (i₀ + src.length - 1) I.d I.e

/-- The layer at a date, in the words of `ContactsDefs.lean`. -/
noncomputable def LayerView.at_ (l : LayerView) (W : Truth) (I : Place) (D : ℕ) : Layer := ⟨l.W, legFirst (ptsOf W I D) I.a l.mk' (Om W.n), legSecond (ptsOf W I D) I.b l.mk' (Om W.n)⟩

/-! ### A right view -/

section
variable (W : Truth) (I : Place) (u D ω κ cφ cρ : ℕ) (fin : Prop)

open Classical in
/-- **Dense at the date `D`**: fewer than the part `L^(-3)` of the layers miss a pair. -/
def Dense (ls : List LayerView) (t : Term) (D : ℕ) : Prop := ∀ x z, t.Site x → t.End z →
  Curve.Text.L W.n ^ 3 * (ls.countP fun l => decide (¬ (l.at_ W I D).Hits (transAt W I D) x z)) ≤ ls.length

/-- One layer of a term that `k` events concern. -/
structure LayerView.Good (l : LayerView) (t : Term) (k : ℕ) : Prop where
  marks : Marks I.a I.b 1 l.W l.mk'
  up : ∀ p q, 1 ≤ p → p < q → q ≤ l.W → (l.mk' p).2 < (l.mk' q).2
  inside : ∀ p, 1 ≤ p → p ≤ l.W → t.X₀ < (l.mk' p).2 ∧ (l.mk' p).2 ≤ t.C₁
  fst : l.fst.Good (full t.X₀ t.X₁ 1 l.W) (l.at_ W I u).fl (l.at_ W I D).fl k ω κ (cφ * k) (cρ * k) fin
  snd : l.snd.Good (full 1 l.W t.C₀ t.C₁) (l.at_ W I u).sl (l.at_ W I D).sl k ω κ (cφ * k) (cρ * k) fin

/-- The number of pivots of a term, with one for the term. -/
def TermView.count (τ : TermView) : ℕ := match τ.body with
  | .ord _ => 1
  | .high ls => 1 + (ls.map fun l => l.ps.size).sum

/-- **One term**; its helpers have `cφ k` flags and the price `cρ k`, for the `k` events that concern it. -/
structure TermView.Good (τ : TermView) : Prop where
  box : τ.box.In I.d I.e ∧ τ.box.C₀ ≤ τ.box.C₁
  kind : if τ.leaf then τ.box.X₀ = τ.box.C₀ ∧ τ.box.X₁ = τ.box.C₁ else τ.box.X₁ < τ.box.C₀
  ord : ∀ s, τ.body = .ord s → let k := seen W I u D τ.box.X₀ τ.box.C₁
    s.Good (full τ.box.X₀ τ.box.X₁ τ.box.C₀ τ.box.C₁) (transAt W I u) (transAt W I D) k ω κ (cφ * k) (cρ * k) fin
  high : ∀ ls, τ.body = .high ls → τ.leaf = false ∧ 1 ≤ ls.length ∧ ls.length ≤ ω ∧ (∀ l ∈ ls, l.Good W I u D ω κ cφ cρ fin τ.box (seen W I u D τ.box.X₀ τ.box.C₁)) ∧
    Dense W I ls τ.box u ∧ Dense W I ls τ.box D
  /-- eq:pivots: with a bound `Λ` of all scores of the term at both dates, `W Λ ≲ m_*` -/
  thin : ∀ ls, τ.body = .high ls → ∃ Λ : ℕ, (transAt W I u τ.box.X₀ τ.box.C₁ ≤ Λ ∧ transAt W I D τ.box.X₀ τ.box.C₁ ≤ Λ) ∧ ∀ l ∈ ls, l.ps.size * Λ ≤ ω * τ.points
  size : τ.count ≤ τ.size ∧ τ.points ≤ 2 * W.n

/-- **A view**: `Dom` are the pairs that belong to it, `src`, `i₀` its sources. -/
structure GView.Good (V : GView) (Dom : ℤ → ℤ → Prop) (src : List PaperText.Below.Pt) (i₀ : ℤ) : Prop where
  all : V.all.val.Nodup ∧ V.all.cost ≤ ω * (1 + V.all.val.length)
  term : ∀ j, (V.term j).cost ≤ ω ∧ (j ∈ V.all.val ↔ (V.term j).val ≠ none) ∧ ∀ τ, (V.term j).val = some τ → τ.Good W I u D ω κ cφ cρ fin
  part : ∀ x z, Dom x z → ∃! j, ∃ τ, (V.term j).val = some τ ∧ τ.box.Site x ∧ τ.box.End z
  only : ∀ j τ, (V.term j).val = some τ → ∀ x z, τ.box.Site x → τ.box.End z → x ≤ z → Dom x z
  tree : ∃ P : {j // j ∈ V.all.val} → Placed, Tree P ω ω ∧ ∀ j τ, (V.term j.1).val = some τ → (P j).toTerm = τ.box
  ends : ∀ z, I.d ≤ z → z ≤ I.e → (V.ends z).cost ≤ ω ∧ (V.ends z).val.Nodup ∧ ∀ j, j ∈ (V.ends z).val ↔ ∃ τ, (V.term j).val = some τ ∧ τ.box.End z
  sites : ∀ x, I.d ≤ x → x ≤ I.e → (V.sites x).cost ≤ ω ∧ (V.sites x).val.Nodup ∧ ∀ j, j ∈ (V.sites x).val ↔ ∃ τ, (V.term j).val = some τ ∧ τ.box.Site x
  marked : V.marked.cost ≤ ω * (1 + (I.own W u D).length) ∧ V.marked.val.Nodup ∧ ∀ j, j ∈ V.marked.val ↔ ∃ τ, (V.term j).val = some τ ∧ 0 < seen W I u D τ.box.X₀ τ.box.C₁
  legs : V.legs.Good (legShape I src i₀) (legsAt W I src i₀ u) (legsAt W I src i₀ D) (I.own W u D).length ω κ (cφ * (I.own W u D).length) (cρ * (I.own W u D).length) fin

/-- A term that is new: what the cold start needs, at the date `u` of the last save. -/
structure Fresh (τ : TermView) : Prop where
  rows : τ.rows.Pairwise (· < ·) ∧ ∀ x, x ∈ τ.rows ↔ τ.box.Site x ∧ (x = τ.box.X₁ ∨ ∃ c ∈ I.pop W u, c.2 = x + 1)
  points : ((I.pop W u).filter fun c => τ.box.X₀ < c.2 ∧ c.2 ≤ τ.box.C₁).card ≤ τ.points
end

/-- The term stays: same rectangle, same pivots; only the scores and helpers may be others. -/
def Stays (τ τ' : TermView) : Prop := τ'.box = τ.box ∧ τ'.leaf = τ.leaf ∧ τ'.size = τ.size ∧ τ'.points = τ.points ∧
  match τ.body, τ'.body with
  | .ord _, .ord _ => True
  | .high ls, .high ls' => ls'.map LayerView.ps = ls.map LayerView.ps
  | _, _ => False

/-! ### A right life -/

/-- **The parent uses the part rightly**: true points and events of the place; `finish` only after an event since the last save; after `finish` comes `renew`, at the same date. -/
structure Life.Right (r : Life) (W : Truth) : Prop where
  seed : r.G.sd = W.seed
  place : r.G.I.Ok W
  list : r.G.Z = ptsOf W r.G.I r.G.I.D₀
  /-- the sources: vertices of the closed slab, by increasing heights and not increasing slots -/
  srcs : (∀ v ∈ r.G.src, (r.G.I.a ≤ v.1 ∧ v.1 ≤ r.G.I.b) ∧ r.G.I.d ≤ v.2 ∧ v.2 ≤ r.G.I.e) ∧ r.G.src.Pairwise fun v v' => v.2 < v'.2 ∧ v'.1 ≤ v.1
  few : 2 * r.G.N.g * r.G.src.length ≤ r.G.N.S
  span : r.G.I.D₀ ≤ r.now ∧ r.now ≤ W.es.length
  inside : ∀ c ∈ r.cs, r.G.I.D₀ ≤ c.1 ∧ c.1 ≤ r.now
  order : r.cs.Pairwise fun c c' => c.1 ≤ c'.1 ∧ (c'.2.event?.isSome → c.1 < c'.1)
  events : (r.cs.filterMap fun c => c.2.event?.map fun v => (c.1, v)) = r.G.I.dated W r.G.I.D₀ r.now
  finish : ∀ k D, r.cs[k]? = some (D, .finish) → 0 < (r.G.I.own W (r.saved k) D).length ∧ (k + 1 < r.cs.length → r.cs[k + 1]? = some (D, .renew))
  renew : ∀ k D, r.cs[k]? = some (D, .renew) → 1 ≤ k ∧ r.cs[k - 1]? = some (D, .finish)

/-- `x = max(1, ⌈m/S²⌉)` (eq:size). -/
def sizeOf (S m : ℕ) : ℕ := max 1 ((m + S ^ 2 - 1) / S ^ 2)

/-- The lifetime `u x`, with `u = ⌊S/M⌋`. -/
def lifetime (n S x : ℕ) : ℕ := S / Curve.Sample.bins n * x

/-- "It is used only until its age is `u x`." -/
def Life.Quota (r : Life) (W : Truth) : Prop := (r.G.I.own W r.G.I.D₀ r.now).length ≤ lifetime W.n r.G.N.S r.G.x

/-- **At most `S (g/2)^h + S` points** (lem:units (a)), without fractions. -/
def Cap (g S h m : ℕ) : Prop := m * 2 ^ h ≤ S * (g ^ h + 2 ^ h)

/-- The pairs `x ≤ z` of a place, and the pairs of a crossing. -/
def Pairs (I : Place) (x z : ℤ) : Prop := I.d ≤ x ∧ x ≤ z ∧ z ≤ I.e
def Crosses (I : Place) (μ x z : ℤ) : Prop := (I.d ≤ x ∧ x < μ) ∧ μ ≤ z ∧ z ≤ I.e

end RangeLIS.Short
