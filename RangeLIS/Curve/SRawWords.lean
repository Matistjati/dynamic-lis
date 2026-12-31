import RangeLIS.Curve.SRawDefs

/-!
# S4, the tests at one raw factor: what is assumed of the services (definitions only)

**Paper:** `lem:flags`, `lem:term-tests`.

The prices are additive: a call on `m` boxes costs `κ (m + 1)` plus the allowance of the term, `P z` or `P' h`.

* "Use feasible pairs, or stronger tests on their finite extensions": the screens are for the differences extended by zero (`onF`) on the whole square of a term, or on sites × pivots and pivots × terminals of a layer.
* `RawS.Good.rest`: "List all terms whose scores might differ between dates."  Nothing is asked of the other terms, and the program does not look at them.
* `NoteOk`: **the form of the contacts.**  A list of pairs (name of a layer, pivot).  Every entry of a layer of the listed cell that contains the edge is its **first** contact, and at most a twentieth of the layers of this cell have no entry.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat)

variable {ι : Type}

/-- All pairs of a box. -/
def boxS (z : Box) : Shape := full z.r₁ z.r₂ z.c₁ z.c₂

open Classical in
/-- `D` on the feasible pairs, and zero elsewhere. -/
noncomputable def onF (F : ℤ → ℤ → Prop) (D : Mat) : Mat := fun x j => if F x j then D x j else 0

/-- The listed cell as in `SDefs`; `lay` gives the legs of a name. -/
def HighS.cell (lay : ι → Layer) (h : HighS ι) : Cell := ⟨h.box, h.layers.length, fun γ => lay (h.layers.get γ).name⟩

/-- **The services are right.**  `φ z`: the most flags of one call for the ordinary term `z`; `ψ h`: of one call for a leg in the cell `h`; `e h`: the events on the span of `h`; `P z`, `P' h`: the allowances; `q`: the most layers of a cell. -/
structure RawS.Good (R : RawS ι) (f : Factor) (lay : ι → Layer) (κ q : ℕ) (φ P : UsualS → ℕ) (ψ e P' : HighS ι → ℕ) : Prop where
  rest : ∀ x j, f.F x j → (∀ z ∈ R.usual, ¬ z.box.Has x j) → (∀ h ∈ R.high, ¬ h.box.Has x j) → f.gain x j = 0
  /-- the terms are a part of a partition of the feasible pairs -/
  apart : (R.usual.map UsualS.box ++ R.high.map HighS.box).Pairwise fun z z' => ∀ x j, f.F x j → z.Has x j → ¬ z'.Has x j
  /-- "Inside a listed ordinary term use its own screen." -/
  usual : ∀ z ∈ R.usual, z.screen.Good (boxS z.box) (onF f.F f.gain) κ (φ z) (P z)
  cells : ∀ h ∈ R.high, (h.cell lay).Good f
  few : ∀ h ∈ R.high, h.layers.length ≤ q
  pivots : ∀ h ∈ R.high, ∀ l ∈ h.layers, ∀ x p, (lay l.name).FA x p → l.p₀ ≤ p ∧ p ≤ l.p₁
  /-- the screens for (6) -/
  legs : ∀ h ∈ R.high, ∀ l ∈ h.layers, l.first.Good (full h.box.r₁ h.box.r₂ l.p₀ l.p₁) (onF (lay l.name).FA (lay l.name).first.gain) κ (ψ h) (P' h) ∧
    l.last.Good (full l.p₀ l.p₁ h.box.c₁ h.box.c₂) (onF (lay l.name).FC (lay l.name).last.gain) κ (ψ h) (P' h)
  /-- "Obtain these four lists of signed jumps by T2 and coalesce before testing." -/
  edges : ∀ h ∈ R.high, ∀ s : Bool, (Runs (fun x => f.gain x (if s then h.box.c₂ else h.box.c₁)) h.box.r₁ h.box.r₂ (h.edge false s).val ∧ Runs (fun j => f.gain (if s then h.box.r₂ else h.box.r₁) j) h.box.c₁ h.box.c₂ (h.edge true s).val) ∧
    ∀ a, (h.edge a s).cost ≤ P' h ∧ (h.edge a s).val.length ≤ P' h
  /-- the event-mask property on the cell -/
  lines : ∀ h ∈ R.high, Masks (boxS h.box) (e h) f.gain

/-- **A right note** for the edge `(x, j)` at the date `d`. -/
def NoteOk [DecidableEq ι] (R : RawS ι) (f : Factor) (lay : ι → Layer) (q : ℕ) (d : Bool) (x j : ℤ) (con : Notes ι) : Prop :=
  con.length ≤ q ∧ ∀ h ∈ R.high, h.box.Has x j →
    (∀ l ∈ h.layers, ∀ s, List.lookup l.name con = some s → IsLeast {p | (lay l.name).Hits f d x j p} s) ∧
      20 * Nat.card {γ : Fin h.layers.length // List.lookup (h.layers.get γ).name con = none} ≤ h.layers.length

/-- `Test` of `SDefs.lean`, where the rectangles of the high cells are known to satisfy `Z` (they are listed cells). -/
inductive TestAt (Z : Box → Prop) (f : Factor) (B : Bool → Box) : Prop
  | plain : (∀ d, FlatOn f.F f.gain (B d)) → TestAt Z f B
  | same (c : Cell) (con : Bool → Bool → Fin c.Q → Option ℤ) : Z c.box → c.Good f → (∀ d, Inside f.F (B d) c.box) → Contacts c f B con →
      (∀ γ (s : Bool → Bool → ℤ), (∀ d e, con d e γ = some (s d e)) → ∀ d, FlatOn (c.layer γ).FA (c.layer γ).first.gain ⟨(B d).r₁, (B d).r₂, s d false, s d true⟩ ∧
        FlatOn (c.layer γ).FC (c.layer γ).last.gain ⟨s d false, s d true, (B d).c₁, (B d).c₂⟩) → TestAt Z f B
  | edge (d : Bool) (z : Box) : Z z → (∀ x j, z.Has x j → f.F x j) → Inside f.F (B d) z → Misses f.F (B !d) z → Lines f.gain (B d) z →
      (FlatOn f.F f.gain (B !d) ∨ ∃ z' : Box, Z z' ∧ (∀ x j, z'.Has x j → f.F x j) ∧ Inside f.F (B !d) z' ∧ Misses f.F (B d) z' ∧ Lines f.gain (B !d) z') → TestAt Z f B

theorem TestAt.test {Z : Box → Prop} {f : Factor} {B : Bool → Box} (h : TestAt Z f B) : Test f B := by
  cases h with
  | plain h => exact .plain h
  | same c con _ h1 h2 h3 h4 => exact .same c con h1 h2 h3 h4
  | edge d z _ h1 h2 h3 h4 h5 => exact .edge d z h1 h2 h3 h4 (h5.imp_right fun ⟨z', _, h⟩ => ⟨z', h⟩)

/-- A rectangle of a listed high cell. -/
def RawS.Lists (R : RawS ι) (z : Box) : Prop := ∃ h ∈ R.high, h.box = z

/-- The number of listed terms. -/
def RawS.terms (R : RawS ι) : ℕ := R.usual.length + R.high.length

/-- The sum of the allowances of the listed terms. -/
def RawS.allow (R : RawS ι) (P : UsualS → ℕ) (P' : HighS ι → ℕ) : ℕ := (R.usual.map P).sum + (R.high.map P').sum

/-- The number of `raw_count`. -/
def RawS.fails (R : RawS ι) (φ : UsualS → ℕ) (ψ e : HighS ι → ℕ) : ℕ := (R.usual.map fun z => 8 + 2 * φ z).sum + (R.high.map fun h => 8 + 4 * h.layers.length * ψ h + 16 * e h).sum

end RangeLIS.Curve
