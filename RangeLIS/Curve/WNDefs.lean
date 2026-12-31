import RangeLIS.Curve.IStep

/-!
# What the searches with names cost: one call each, `NameCalls`

**Paper:** `lem:layer-solvers`.

The border between the programs of the searches (`start`, `move`, `set`) and the sums (`WN*.lean`).  `NameCalls`: the accounts `names`, `fed` of the bill are sums of calls, and each call has the price of the text.  `NameDues` follows with (24), the disjoint intervals between two references, and "polylogarithmic incidence" (`WNPart.lean`).

| text | here |
|---|---|
| R2 (5): "the two initial restricted oracles in H therefore cost `≲ 1 + m + r + N`"; B5, "For each high layer install R2 and R5 at birth" | `startP`, high cell: for each layer points + pivots + names + 1 |
| O4: "`≲ 1 + m + r` per layer"; "There is no loop over names" | `Fam.count = 0` for artificial names |
| B5, "On a leaf use the current occupied heights … On a low crossing use T1 with length at most …" | `needP`: the points in the span, or the longest chain of the crossing |
| R5: "The total cost beyond the leg adoption itself is `≲ (1 + N + r) c`" | `moveP`, high cell: `c`, the events in its span since the adoption before (`refOf`) |
| B5, "All other terms retain their old versions" | `moveP`: nothing but `1` for a term, unless it sees the event and has adopted, or has a later reference than all before (`topOf`) |
| R5, "For an update of `u` intervals this costs `≲ 1 + u` over affected names"; "no pass over all cells is needed at an input adoption" | `NameCalls.exposed`: the changes that cut the rows of a term (`touch`), nothing for the others |
| O4, "The old searches installed at an opening are kept"; an opening is only noted | `NameCalls.opened` |
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind

/-- The names that a search has to visit at its birth: none if they are artificial. -/
def Fam.count (φ : Fam) : ℕ := if φ.real then (φ.n₁ + 1 - φ.n₀).toNat else 0

/-- The last adoption until the date `v`. -/
noncomputable def refOf (at_ : ℕ → ℕ) (v : ℕ) : ℕ := by
  classical exact Nat.findGreatest (fun d => ∃ i, at_ i = d) v

/-- The latest reference that a term which is not a high cell has had until the date `v`, read at its birth `b` and after each event in its span; `ev`: the events in the span after each date. -/
def topOf (ev last : ℕ → ℕ) (b v : ℕ) : ℕ := ((Finset.Icc b v).filter fun t => t = b ∨ 1 ≤ ev (t - 1)).sup last

variable (W : Truth) (I : Place) (Y : Depth) (T : TermKit) (q : ℕ)

/-- A new selector of a flat term, for its entries at the date `v`; `Renews` has the same number. -/
def needP (C : Term) (v : ℕ) : ℕ := (if C.dom.r₂ ≤ C.dom.c₁ then (I.score W v C.dom.r₁ C.dom.c₂).toNat else (T.pts C v).val.length) + 1

/-- The searches of one term, set up at the date `D` for `q` names. -/
def startP (D : ℕ) (C : Term) : ℕ :=
  if T.high C then ((T.stand C).map fun l => (T.pts C D).val.length + (l.p₁ + 1 - l.p₀).toNat + q + 1).sum else needP W I T C (T.last C D).val

open Classical in
/-- One term after an event in its span, at the date `v + 1`; `b`: the birth of its generation. -/
noncomputable def moveP (b v : ℕ) (C : Term) : ℕ :=
  if T.high C then (if (T.turned C).isSome then ((T.stand C).map fun l => (1 + q + (l.p₁ + 1 - l.p₀).toNat) * ∑ u ∈ Finset.Ico (refOf (Y.at_ C l) v) (v + 1), I.seen W C.dom u).sum else 0)
  else if topOf (I.seen W C.dom) (fun t => (T.last C t).val) b v < (T.last C (v + 1)).val then needP W I T C (T.last C (v + 1)).val else 0

variable {Φ : Step} (Ψ : Sense Φ) (N : Num) (K : ℕ) {A A' : Maker} (Z : Spec A) (Z' : Spec A') (r : Script (Φ.make N A A'))

/-- **The prices of the calls.**  `mv m`: the command `m`, an event that `g` sees and survives.  All prices are read in the state after the command. -/
structure NameCalls : Prop where
  /-- no family yet, no searches -/
  none_ : ∀ k g, r.starts k = [] → (Ψ.bill N Z Z' W r).names k g = 0
  names : let M := Ψ.m N Z Z' W r; ∀ k D, r.Upto k D → ∀ g ∈ M.G.made (r.I.loc W D), ∃ (st : ℕ) (mv : ℕ → ℕ), (Ψ.bill N Z Z' W r).names k g ≤ st + ∑ m ∈ Finset.range k, mv m ∧
    (st = 0 ∨ ∃ k' ≤ k, r.Upto k' (r.I.date W g.birth) ∧ st ≤ K * (1 + g.terms.length + (g.terms.map (startP W r.I (r.kit W k') r.φ.count (r.I.date W g.birth))).sum)) ∧
    ∀ m < k, mv m = 0 ∨ ∃ v e, r.cs[m]? = some (v + 1, .event e) ∧ g.dom.Sees e.c.2 ∧ g ∈ M.G.V (r.I.loc W (v + 1)) ∧ r.I.date W g.birth ≤ v ∧
      mv m ≤ K * (1 + g.terms.length + ((g.terms.filter fun C => decide (C.dom.Sees e.c.2)).map (moveP W r.I (Ψ.depth N Z Z' W r (m + 1)) (r.kit W (m + 1)) r.φ.count (r.I.date W g.birth) v)).sum)
  exposed : let M := Ψ.m N Z Z' W r; ∀ k D L, r.cs[k]? = some (D, .expose L) → ∀ g ∈ M.G.V (r.I.loc W D), (Ψ.bill N Z Z' W r).fed k g ≤ K * (touch L g.dom + (g.terms.map fun C => touch L C.dom).sum) +
    if r.starts k = [] then K * (1 + g.terms.length + (g.terms.map (startP W r.I (r.kit W (k + 1)) r.φ.count D)).sum) else 0
  opened : ∀ k D C V, r.cs[k]? = some (D, .open_ C V) → ∀ g, (Ψ.bill N Z Z' W r).fed k g ≤ K

end RangeLIS.Curve.Ind
