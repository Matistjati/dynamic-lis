import RangeLIS.Curve.HData

/-!
# Letter H: the reads that the procedure is given, with their laws and prices

**Paper:** `thm:ordered-maxima`.

`σ` is the type of the versions of the old persistent optimizers.  Everything about the matrices that the program learns comes through this structure.  How the reads are made is R1–R5, not here.

* single reads, each for at most `pr` steps: the old maxima `W_i(p)` with a winning site, the restricted old maxima `R_i(p)`, and the old optimizer of `W_i + C⁰` on **all** pivots: a `Solver` as in R3 (`ask`: maximum, least and greatest winner at a terminal; `shift`: one more or one less on an interval of pivots, a new version);
* reads for the whole list of one depth, for `pr · (1 + length + F)` steps: the runs of `Y = C*_i - R_i + E_i` on ordered boxes (H1, "to list the runs of a leg difference", H3, steps 1–3), the least site at given pivots (H3, step 3), and the candidates of the other terms.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.BelowHalf.Store (Splits)

structure Reads (ι σ : Type) where
  /-- the old optimizer of the layer, and its version with the weights `W_i` -/
  old : ι → Solver σ
  start : ι → ℤ → Steps σ
  /-- `W_i(p)`, and its least winning site -/
  W : ι → (i p : ℤ) → Steps ℤ
  site : ι → (i p : ℤ) → Steps ℤ
  /-- `R_i(p)` for `S = [s0,s1]` -/
  R : ι → (i s0 s1 p : ℤ) → Steps ℤ
  /-- for each box the runs of `Y` -/
  runs : List (Ask ι) → Steps (List (List Piece))
  /-- for each box, and the pivot `lo = hi`, the least `x ∈ S` with `ω_i(x) + A(x,p) = C*_i(p)` -/
  sites : List (Ask ι) → Steps (List ℤ)
  /-- for each request with `S = [s0,s1]` the best score over the sites of `S` in other terms, with the least such site -/
  other : List (ℤ × ℤ × ℤ) → Steps (List (Option (ℤ × ℤ)))

variable {ι σ : Type}

/-- What `other` has to answer. -/
def Group.Cand (G : Group ι) (q : ℤ × ℤ × ℤ) : Option (ℤ × ℤ) → Prop
  | none => ∀ x, q.2.1 ≤ x → x ≤ q.2.2 → ¬G.oth x (G.j q.1)
  | some (v, x) => (q.2.1 ≤ x ∧ x ≤ q.2.2) ∧ v = G.goal q.1 x ∧
      ∀ y, q.2.1 ≤ y → y ≤ q.2.2 → G.oth y (G.j q.1) → G.goal q.1 y ≤ v ∧ (G.goal q.1 y = v → x ≤ y)

/-- A question to `other`: a part of the supplied site interval of the request. -/
def Group.Slot (G : Group ι) (q : ℤ × ℤ × ℤ) : Prop := (0 ≤ q.1 ∧ q.1 < G.b) ∧ (G.d ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ G.e) ∧ G.dl q.1 ≤ q.2.1 ∧ q.2.2 ≤ G.dh q.1

/-- The questions of one depth are ordered: "The batches at each subdivision depth are ordered by the site and terminal lists". -/
def InOrder (qs : List (ℤ × ℤ × ℤ)) : Prop := qs.Pairwise fun q q' => q.1 ≤ q'.1 ∧ q.2.2 ≤ q'.2.1

/-- **The laws and the prices.**  `I c s w`: in the layer `c` the version `s` has the weights `w`.  `F` is the allowance of one depth, for all layers and all other terms together: the runs of a depth are at most one per box and `F` more.  The single reads are only made for a request with its terminal in the cell. -/
structure Reads.Good (E : Reads ι σ) (G : Group ι) (I : ι → σ → (ℤ → ℤ) → Prop) (F : ℕ) (pr : ℕ) : Prop where
  old : ∀ c ∈ G.vis, (E.old c).Good (G.box c).ends (G.leg c).C0 pr (I c)
  start : ∀ c ∈ G.vis, ∀ i, (G.box c).a ≤ i → i < (G.box c).e → I c (E.start c i).val (G.W c i) ∧ (E.start c i).cost ≤ pr
  W : ∀ c ∈ G.vis, ∀ i, (G.box c).a ≤ i → i < (G.box c).e → ∀ p, (G.box c).p0 ≤ p → p ≤ (G.box c).p1 → (E.W c i p).val = G.W c i p ∧ (E.W c i p).cost ≤ pr
  site : ∀ c ∈ G.vis, ∀ i, (G.box c).a ≤ i → i < (G.box c).e → ∀ p, (G.box c).p0 ≤ p → p ≤ (G.box c).p1 →
    First (G.box c).x0 (G.box c).x1 (fun x => G.fh i x + (G.leg c).A0 x p) (E.site c i p).val ∧ (E.site c i p).cost ≤ pr
  R : ∀ c ∈ G.vis, ∀ i, (G.box c).a ≤ i → i < (G.box c).e → ∀ s0 s1, (G.box c).x0 ≤ s0 → s0 ≤ s1 → s1 ≤ (G.box c).x1 → ∀ p, (G.box c).p0 ≤ p → p ≤ (G.box c).p1 →
    (E.R c i s0 s1 p).val = G.R c i s0 s1 p ∧ (E.R c i s0 s1 p).cost ≤ pr
  runs : ∀ qs, G.Asks qs → List.Forall₂ (fun q rs => Splits (G.Y q.c q.i q.s0 q.s1) q.hi q.lo rs) qs (E.runs qs).val ∧
    sumL (E.runs qs).val List.length ≤ qs.length + F ∧ (E.runs qs).cost ≤ pr * (1 + qs.length + F)
  sites : ∀ qs, G.Asks qs → (∀ q ∈ qs, q.lo = q.hi) → List.Forall₂ (fun q x => First q.s0 q.s1 (fun x => G.f q.i x + (G.leg q.c).A x q.lo) x) qs (E.sites qs).val ∧
    (E.sites qs).cost ≤ pr * (1 + qs.length + F)
  other : ∀ qs, (∀ q ∈ qs, G.Slot q) → InOrder qs → List.Forall₂ G.Cand qs (E.other qs).val ∧ (E.other qs).cost ≤ pr * (1 + qs.length + F)

end RangeLIS.Curve.High
