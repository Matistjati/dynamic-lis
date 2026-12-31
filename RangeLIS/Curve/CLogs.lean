import RangeLIS.Curve.CContracts

/-!
# The composition: what the owner of the logs proves

**Paper:** `thm:levels`.

`LogOk`: the life of a `LogTool` alone (D2, T4).  The terms and the names of the new generations come from outside: `mk s` are the generations born at the clock reading `s`.  The claims for the clock `m` need `Named` only up to `m`, and the facts about the regions born at `m + 1` need it only up to `m`: so the composition can first ask for the regions, then build their terms, then go on.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev bits)
open WaveLIS (Point)

/-- **The logs after `s` events** of the group; `vs`: its events with their dates. -/
def _root_.RangeLIS.Curve.Ind.LogTool.at (T : LogTool) (fx : Fix) (Z : List Point) (vs : List (ℕ × Ev)) (mk : ℕ → List Gen) : ℕ → T.St
  | 0 => (T.put (mk 0) (T.birth fx Z).val.1).val
  | s + 1 => match vs[s]? with
    | some v => (T.put (mk (s + 1)) (T.event fx v.1 v.2 (LogTool.at T fx Z vs mk s)).val.1).val
    | none => LogTool.at T fx Z vs mk s

/-- What the event number `s + 1` gives: the generations that see it, and those that close with the regions that replace them. -/
def _root_.RangeLIS.Curve.Ind.LogTool.out (T : LogTool) (fx : Fix) (Z : List Point) (vs : List (ℕ × Ev)) (mk : ℕ → List Gen) (s : ℕ) : List Gen × List (Gen × List Plan) :=
  match vs[s]? with
  | some v => (T.event fx v.1 v.2 (T.at fx Z vs mk s)).val.2
  | none => ([], [])

/-- The regions born at the clock reading `s`. -/
def _root_.RangeLIS.Curve.Ind.LogTool.plans (T : LogTool) (fx : Fix) (Z : List Point) (vs : List (ℕ × Ev)) (mk : ℕ → List Gen) : ℕ → List Plan
  | 0 => (T.birth fx Z).val.2
  | s + 1 => (T.out fx Z vs mk s).2.flatMap Prod.snd

/-- **The records of the group** at the clock reading `s`: the heights at its birth and those of its first `s` events. -/
def _root_.RangeLIS.Curve.Ind.Place.recs (W : Truth) (I : Place) (now s : ℕ) : Finset ℤ := (I.pop W I.D₀).image Prod.snd ∪ (((I.own W I.D₀ now).take s).map fun v => v.c.2).toFinset

/-- **The history that a state of the logs tells**, stopped at the date `now`; its scores are `0` outside the labels, where other events of the file would be seen. -/
noncomputable def logG (L : LogKit) (W : Truth) (I : Place) (now : ℕ) : History where
  d := I.d
  e := I.e
  y s := if s = 0 then I.d else ((I.own W I.D₀ now)[s - 1]?.map fun v => v.c.2).getD I.d
  V s := (L.all (I.date W (min s (I.loc W now)))).val
  T s x j := if I.d ≤ x ∧ j ≤ I.e then I.score W (I.date W (min s (I.loc W now))) x j else 0

/-- **The new generations until the clock `m`**, one for each region, in order, with `≲ 1 + p / S` terms; generations and terms have the numbers `0, 1, …`. -/
structure Named (S K : ℕ) (mk : ℕ → List Gen) (plans : ℕ → List Plan) (m : ℕ) : Prop where
  fits : ∀ s ≤ m, List.Forall₂ (fun P g => (g.dom = P.dom ∧ g.birth = s) ∧ g.Cut K ∧ g.terms.length * S ≤ K * (S + P.p)) (plans s) (mk s)
  names : let L := (List.range (m + 1)).flatMap mk; L.map Gen.name = List.range L.length
  terms : let L := ((List.range (m + 1)).flatMap mk).flatMap Gen.terms; L.map Term.name = List.range L.length

/-- `l … h` is a node of the dyadic tree over `d … e`. -/
inductive Dyad (d e : ℤ) : ℤ → ℤ → Prop
  | root : Dyad d e d e
  | left {l h : ℤ} : Dyad d e l h → l < h → Dyad d e l (half l h)
  | right {l h : ℤ} : Dyad d e l h → l < h → Dyad d e (half l h + 1) h

/-- **A region at its birth** `u`, clock reading `s`: a triangle or a crossing of a dyadic node, small or large by its records, with its points by slots. -/
structure PlanOk (W : Truth) (I : Place) (N : Num) (now s u : ℕ) (P : Plan) : Prop where
  node : ∃ l h, Dyad I.d I.e l h ∧ l ≤ h ∧ (P.dom = tri l h ∨ l < h ∧ P.dom = cross l h)
  recs : P.p = held (I.recs W now s) P.dom
  size : if P.dom.Small then P.p ≤ N.S ^ 2 else N.S ^ 2 < P.p
  list : (∀ c, c ∈ P.pts ↔ c ∈ (I.sub P.dom u).pop W u) ∧ P.pts.Pairwise fun c c' => c.1 < c'.1

/-- **D2 and T4 for the logs alone.** -/
def LogOk (B : ℕ) (T : LogTool) : Prop := ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K K' : ℕ) (W : Truth) (I : Place) (now : ℕ) (Z : List Point) (mk : ℕ → List Gen),
  Big B b p st κ₀ K K' → W.Ok B → W.n = p.n → I.Ok W → I.D₀ ≤ now → now ≤ W.es.length → ((∀ c, c ∈ Z ↔ c ∈ I.pop W I.D₀) ∧ Z.Pairwise fun c c' => c.1 < c'.1) →
  let fx : Fix := ⟨st.N, W.seed, bits W.n, I⟩; let vs := I.dated W I.D₀ now; let X := T.at fx Z vs mk; let P := T.plans fx Z vs mk; let S := st.N.S
  /- the first regions -/
  ((∀ q ∈ P 0, PlanOk W I st.N now 0 I.D₀ q) ∧ (T.birth fx Z).cost ≤ K' * (Z.length + S)) ∧
  ∀ m ≤ I.loc W now, Named S K mk P m → let G := logG (T.kit (X m)) W I (I.date W m)
    /- the history so far -/
    ((G.Good K' ∧ G.levels ≤ K') ∧ (∃ Qs, Ruled G S Qs (fun s => I.recs W now (min s m)) ∧ Qs * Sample.bins W.n ≤ S ∧ S ≤ K' * Qs) ∧ (∀ g, g ∈ G.V m ∧ g.birth = m ↔ g ∈ mk m)) ∧
    /- what a state said stays true in the next ones -/
    (∀ m' ≤ m, ∀ s ≤ m', (logG (T.kit (X m')) W I (I.date W m')).V s = G.V s) ∧
    /- the programs, at every date with this clock reading -/
    (∀ D, I.D₀ ≤ D → D ≤ now → I.loc W D = m → ∀ M : Meaning, (∀ s ≤ m, M.G.V s = G.V s) → M.G.stop m = G.stop m → (T.kit (X m)).Good K' W I M D) ∧
    (∀ y, (T.sees (X m) y).val = (G.V m).filter (fun g => decide (g.dom.Sees y)) ∧ (T.sees (X m) y).cost ≤ K') ∧
    (m = 0 → (T.put (mk 0) (T.birth fx Z).val.1).cost ≤ K' * (Z.length + S)) ∧
    /- the next event, before the terms of the new generations are known -/
    ∀ v, vs[m]? = some v → let o := T.out fx Z vs mk m
      o.1 = (G.V m).filter (fun g => decide (g.dom.Sees v.2.c.2)) ∧ (o.2.map Prod.fst).Sublist o.1 ∧ (∀ q ∈ P (m + 1), PlanOk W I st.N now (m + 1) v.1 q) ∧
      ((T.event fx v.1 v.2 (X m)).cost ≤ K' * S + K' * (o.2.map fun x => S + held (I.recs W now (m + 1)) x.1.dom).sum) ∧
      (Named S K mk P (m + 1) → (T.put (mk (m + 1)) (T.event fx v.1 v.2 (X m)).val.1).cost ≤ K' * S + K' * (o.2.map fun x => S + held (I.recs W now (m + 1)) x.1.dom).sum ∧
        ∀ g ∈ o.1, g ∈ o.2.map Prod.fst ↔ g ∉ (logG (T.kit (X (m + 1))) W I v.1).V (m + 1))

end RangeLIS.Curve.Ind.Comp
