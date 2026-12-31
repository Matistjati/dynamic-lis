import RangeLIS.Curve.BSpec

/-!
# B4 "Immediate small triangles": the statements (contracts)

**Paper:** `lem:small`, `lem:small-lists`.

Source: B4.  `m` is the number of points at the birth, `u = q.unit P k` is `≲ 1`.

| text | here |
|---|---|
| "Its static and immediate geometric work is `≲ 1+m` to build, `≲ S` per event." | `BuildGood`, `EventGood` (every single event, so also every prefix) |
| "The number of terms and the total pivot occurrences, including repeats, are `≲ 1+m/S`." | `WeightGood`, multiplied by `S` |
| "Direct reads of ordinary scores and every high leg remain available at all dates." | `OrdGood.read`; `HighGood`: `Adopted.Good.now_` in `Standing.legs` |
| "For an ordered list of length `b'` and `c` events between the requested dates on a particular ordinary term or high layer, one gets ordered raw screens of the ordinary term or the two legs and point values for `≲ 1+b'+c`, with `≲ c` flags." | `OrdGood.screen`; `HighGood`: `Standing`, then `AcrossGood` of T2 with `φ = 2`, `Pa = H = 1` |
| "At every such event it gives the signed interval changes for each pivot on both legs.  Form the R1 indices of R5 for that one event, and install the edge solvers of T2 at that date.  Here the leg adoption is immediate.  T2 with `H=P_C=1` …  Ages of zero are free." | `HighGood`: the cell is `Standing` in the sense of T2 for the adoption dates birth and after every event on the span; so `EdgesGood` of T2 applies |
| "the T3 raw endpoint selectors at birth fit the stated setup charge.  At retirement an additional T3 selector and T1 index cost `≲ 1+m+Q_s`, by (11)." | `HighGood`, `fix`; `EndGood`: the index of the whole life, the solvers at the last date, the price |
| "Term searches, group lists and direct entries include empty gaps and the zero diagonal of a triangle." | `FindGood`: every feasible pair, `x = j` too, has exactly one term |

**Proved**: `little` in `BLittle.lean`, from `Quick` (the programs of paper 2) only.  The sample is the hypothesis `Dense` in `Given`.

**Differences.**  (1) The threshold is `M ⌊S/M⌋`.  (2) A renewed triangle may start with `S² + Q_s` points.  (3) `m` counts the points at the birth and not all records; the points are at most the records.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (Term Part)
open RangeLIS.BelowHalf.Piece (Keep)
open RangeLIS.BelowHalf.Meet (Mat)

variable {σs σl : Type}

/-- **The build**, `≲ 1 + m`. -/
def BuildGood (K : Kit σs σl) (P : Price) (k : ℕ) : Prop := ∀ (q : Site) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ now : ℕ), Given q Z act s₀ now →
  (triBuildT K q s₀ (Z s₀)).cost ≤ q.unit P k * ((Z s₀).length + 1)

/-- **One event**, `≲ S`. -/
def EventGood (K : Kit σs σl) (P : Price) (k : ℕ) : Prop := ∀ (q : Site) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ now : ℕ), Given q Z act s₀ now → ∀ i a, s₀ + i < now → act (s₀ + i) = some a →
  (triEventT K q (s₀ + i + 1) a.1 a.2 (triAt K q s₀ (Z s₀) act i)).cost ≤ q.unit P k * q.S

/-- **The number of terms and of all pivots**, `≲ 1 + m / S`; it never changes. -/
def WeightGood (K : Kit σs σl) (P : Price) (k : ℕ) : Prop := ∀ (q : Site) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ now : ℕ), Given q Z act s₀ now → ∀ i, s₀ + i ≤ now →
  (triAt K q s₀ (Z s₀) act i).weight * q.S ≤ q.unit P k * (q.S + (Z s₀).length)

/-- **Every feasible pair has one term**, found in `≲ 1`. -/
def FindGood (K : Kit σs σl) (P : Price) (k : ℕ) : Prop := ∀ (q : Site) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ now : ℕ), Given q Z act s₀ now → ∀ i, s₀ + i ≤ now → let D := triAt K q s₀ (Z s₀) act i
  (D.s₀ = s₀ ∧ D.part = partOf q (Z s₀)) ∧ (∀ e ∈ D.part.entries, (e.term.kind = .high → ∃ c, D.cell e = some (.high c) ∧ c.t = e.term) ∧ (e.term.kind ≠ .high → ∃ o, D.cell e = some (.ord o) ∧ o.t = e.term)) ∧
  ∀ x j, q.d ≤ x → x ≤ j → j ≤ q.e → ∃ e ∈ D.part.entries, e.term.Has x j ∧ (∀ e' ∈ D.part.entries, e'.term.Has x j → e' = e) ∧
    (BelowHalf.findS x j D.part).val = some e ∧ (BelowHalf.findS x j D.part).cost ≤ q.unit P k

/-- **An ordinary term at the present date `now`**: the direct reads at all dates, and the raw screen between any two dates. -/
structure Ordi.Good (K : Kit σs σl) (q : Site) (o : Ordi σs) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ now u : ℕ) : Prop where
  read : ∀ s, s₀ ≤ s → s ≤ now → ∀ x j, o.t.Has x j → (o.readT K q s x j).val = score (Z s) (q.a, x) (q.b, j) ∧ (o.readT K q s x j).cost ≤ u
  screen : ∀ v s, s₀ ≤ v → v ≤ now → s₀ ≤ s → s ≤ now → let c := evs (evT o.t act) (min v s) (max v s)
    (o.screen v s).Good (boxS (boxOf o.t)) (onF (fun x j => x ≤ j) fun x j => Story.T q Z s x j - Story.T q Z v x j) u (2 * c) (u * c)

def OrdGood (K : Kit σs σl) (P : Price) (k : ℕ) : Prop := ∀ (q : Site) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ now : ℕ), Given q Z act s₀ now → ∀ i, s₀ + i ≤ now → let D := triAt K q s₀ (Z s₀) act i
  ∀ e ∈ D.part.entries, ∀ o, D.cell e = some (.ord o) → o.Good K q Z act s₀ (s₀ + i) (q.unit P k)

/-- **A high cell at the present date `now`**: it is standing in the sense of T2 for every slope `Λ` of the inputs that is not less than the slope of the legs, with the extended legs of R5 (`legFirst`, `legSecond`) for the points of its span (`Lay.one`, `Lay.two`), with every event on the span an adoption; at most two flags for one event; and the solvers of T3 are right for the birth. -/
structure High.Good (K : Kit σs σl) (q : Site) (c : High σl) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ now u : ℕ) : Prop where
  stand : ∃ (A C : StandLayer → ℕ → Mat) (ht : StandLayer → ℤ → ℤ) (at_ : StandLayer → ℕ → ℕ), (∀ Λ, q.L ≤ Λ → Standing (boxOf c.t) (c.stands K q) (Story.T q Z) A C ht (evT c.t act) at_ s₀ now (q.e - q.d).toNat u 2 1 1 q.η Λ) ∧
    ∀ L ∈ c.stands K q, ∃ γ l, c.lays[γ]? = some l ∧ L = c.stand K q γ l ∧ (∀ s, A L s = l.one q c.t (Z s) ∧ C L s = l.two q c.t (Z s)) ∧ ht L = l.ht
  /-- the pivots are birth points of the span, on a strict antichain: (23), "Points of equal rank are an antichain" -/
  pivots : ∀ l ∈ c.lays, l.ps.toList ≠ [] ∧ (∀ p ∈ l.ps.toList, p ∈ Z s₀ ∧ c.t.Sees p.2) ∧ l.ps.toList.Pairwise fun p r => r.1 < p.1 ∧ p.2 < r.2
  /-- one layer for each draw, and few pivots in each: (23) with `Λ ≥ V` -/
  few : c.lays.length = q.ws.length
  thin : ∀ l ∈ c.lays, l.ps.size * q.S ≤ u * (Z s₀).length
  fix : ∀ l ∈ c.lays, l.fix.p₀ = 0 ∧ l.fix.p₁ = l.last ∧
    l.fix.Good l.ht c.t.l c.t.h c.t.v c.t.w (l.one q c.t (Z s₀)) (l.two q c.t (Z s₀)) u q.n

def HighGood (K : Kit σs σl) (P : Price) (k : ℕ) : Prop := ∀ (q : Site) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ now : ℕ), Given q Z act s₀ now → ∀ i, s₀ + i ≤ now → let D := triAt K q s₀ (Z s₀) act i
  ∀ e ∈ D.part.entries, ∀ c, D.cell e = some (.high c) → c.Good K q Z act s₀ (s₀ + i) (q.unit P k)

/-- **The retirement** at the date `s₀ + i`, `≲ 1 + m + Q_s`. -/
def EndGood (K : Kit σs σl) (P : Price) (k : ℕ) : Prop := ∀ (q : Site) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ now : ℕ), Given q Z act s₀ now → ∀ i, s₀ + i ≤ now → let D := triAt K q s₀ (Z s₀) act i; let R := triEndT q D
  /- "T1 index": the exact test for the whole life, on every box of the triangle, all pairs included -/
  Exact R.val.index.testT (full q.d q.e q.d q.e) (fun x j => Story.T q Z (s₀ + i) x j - Story.T q Z s₀ x j) (q.unit P k) ∧
  /- "T3 selector": for each layer of each high cell, at the last date -/
  (∀ e ∈ D.part.entries, ∀ c, D.cell e = some (.high c) → ∃ F, (R.val.fix.get e.id).val = some F ∧ List.Forall₂ (fun (l : Lay) (f : Fixed) => f.p₀ = 0 ∧ f.p₁ = l.last ∧
    f.Good l.ht c.t.l c.t.h c.t.v c.t.w (l.one q c.t (Z (s₀ + i))) (l.two q c.t (Z (s₀ + i))) (q.unit P k) q.n) c.lays F) ∧
  R.cost ≤ q.unit P k * ((Z s₀).length + q.quota + 1)

/-- **All of B4** for one kit of imported programs. -/
structure Little (K : Kit σs σl) (P : Price) (k : ℕ) : Prop where
  build : BuildGood K P k
  event : EventGood K P k
  weight : WeightGood K P k
  find : FindGood K P k
  ord : OrdGood K P k
  high : HighGood K P k
  end_ : EndGood K P k

end RangeLIS.Curve.Little
