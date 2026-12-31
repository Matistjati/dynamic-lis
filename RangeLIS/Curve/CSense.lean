import RangeLIS.Curve.CLogs

/-!
# The composition: its meaning and its bill (only for statements)

**Paper:** `thm:levels`.

`sense T B`: the `Sense` of `compose T B`.  Everything is read off the final state of the life, or is a cost of a program that has run.

| field | here |
|---|---|
| history | `logG` of the logs at the end; records `Place.recs`: the heights at the birth and of the events |
| table of D1 | `highPC … lowAC` with the records of the generation; `0` in a small triangle |
| notes | `Noted` with the kit of the end |
| legs, heights, adoption dates of the high cells | `depthOf` of the kit after `k` commands |
| bill | `billOf`: `paid`, `ended` are costs of the **lives** of the cells (`HighTool.at`, …), `ended` of the closing alone; `names`, `fed` are the costs of the calls of `NameTool`; `own` is the share of a generation in the costs of the logs, and what `bearT` does itself |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {B : ℕ} {N : Num} {A A' : Maker}

/-! ### The meaning -/

/-- The generation that has the term `C`. -/
noncomputable def genOf (G : History) (C : Term) : Gen := by
  classical exact if h : ∃ g, (∃ s, g ∈ G.V s) ∧ C ∈ g.terms then h.choose else ⟨0, ⟨0, 0, 0, 0⟩, 0, []⟩

/-- The state at the end of the life. -/
def final (W : Truth) (r : Script (composeMake T B N A A')) : GroupSt T A A' := r.play W.seed r.cs.length

/-- The meaning without the notes. -/
noncomputable def meaning₀ (W : Truth) (r : Script (composeMake T B N A A')) : Meaning := by
  classical exact
  let s := final W r
  let G := logG (T.log.kit s.logs) W r.I r.now
  let R := fun t => r.I.recs W r.now (min t (r.I.loc W r.now))
  let p := fun C => held (R (genOf G C).birth) (genOf G C).dom
  let row := fun (f g : Num → ℕ → ℕ) C => if (genOf G C).dom.Small then 0 else if (s.hi C).isSome then f N (p C) else g N (p C)
  ⟨G, R, row highPC lowPC, row highAC lowAC, fun C => !(s.hi C).isSome, fun _ _ _ _ => True⟩

noncomputable def depthAt (W : Truth) (r : Script (composeMake T B N A A')) (k : ℕ) : Depth := depthOf (GroupSt.terms (r.play W.seed k)) r.I W.es.length

noncomputable def meaning (W : Truth) (r : Script (composeMake T B N A A')) : Meaning :=
  { meaning₀ W r with note := Noted W.Q W r.I (meaning₀ W r) (depthAt W r r.cs.length) (final W r).terms }

/-! ### The bill -/

/-- The region of the generation `g` and the date of its birth, as the state has kept them. -/
def born (s : GroupSt T A A') (g : Gen) : Option (Plan × ℕ) := (s.gens[g.name]?).map fun x => (x.b.P, x.b.D)

/-- The last date at which `g` hears an event, after `k` commands: `D` or its closing date. -/
noncomputable def endOf (W : Truth) (r : Script (composeMake T B N A A')) (g : Gen) (D : ℕ) : ℕ := r.I.until_ W (meaning₀ W r).G g D

/-- The date after `k` commands. -/
def dateOf {A : Maker} (r : Script A) (k : ℕ) : ℕ := (((r.cs.take k).getLast?).map Prod.fst).getD r.I.D₀

/-- The plots of the large cells of the region `P`, born at `D`: `true` for the high ones. -/
def plotsOf (T : Tools) (fx : Fix) (P : Plan) (D : ℕ) : List (Bool × Plot) := (T.cut ⟨fx, P.dom, P.p, D, P.pts⟩).val.map fun c => (c.2.1, ⟨fx, c.1, P.p, D, c.2.2⟩)

/-- What the terms of the generation `g` have cost until the date `D`, with the closing if `shut`: of a small triangle all, on the account `true`. -/
noncomputable def lifeCost (W : Truth) (r : Script (composeMake T B N A A')) (g : Gen) (b : Bool) (v : ℕ) (shut : Bool) : ℕ :=
  match born (final W r) g with
  | none => 0
  | some (P, D) => let fx := (final W r).fx
    if P.dom.Small then (if b then (T.small.at W r.I ⟨fx, P.dom, P.p, D, P.pts⟩ v shut).cost else 0)
    else ((plotsOf T fx P D).map fun c => if c.1 = b then (if b then ((T.high A).at W r.I c.2 v shut).cost else ((T.low A').at W r.I c.2 v shut).cost) else 0).sum

/-- The changes of a family that are not uniform on `g`. -/
def cutting (L : List Shift) (g : Gen) : List Shift := L.filter fun u => cuts u.2.1 g || cuts (u.2.2.1 + 1) g

/-- The searches of `g`: the cost of the call at the command `m`, with the state after the command; nothing for a generation that closes now or has closed before, and nothing if no change cuts `g`. -/
noncomputable def nameCost (W : Truth) (r : Script (composeMake T B N A A')) (m : ℕ) (g : Gen) : ℕ := by
  classical exact
  let s := r.play W.seed (m + 1); let q := s.ask (r.Q (m + 1))
  match r.cs[m]?, s.fam, s.gens[g.name]? with
  | some (D, .event v), some f, some x =>
    if x.b.D = D then (T.name.start q f.1 f.2 g D).cost
    else if g.dom.Sees v.c.2 ∧ g ∈ (meaning₀ W r).G.V (r.I.loc W D) then (((GroupSt.searches (r.play W.seed m) g.name).map fun n => (T.name.move q g D v n).cost).getD 0) else 0
  | some (D, .expose L), _, _ =>
    if r.starts m = [] then (T.name.start q true D g D).cost
    else if cutting L g = [] then 0 else ((GroupSt.searches (r.play W.seed m) g.name).map fun n => (T.name.set q g D (cutting L g) n).cost).getD 0
  | _, _, _ => 0

/-- What the logs do at the event `s + 1` of the group. -/
def logCost (W : Truth) (r : Script (composeMake T B N A A')) (m : ℕ) : ℕ :=
  match r.cs[m]? with
  | some (D, .event v) => let s := r.play W.seed m; (T.log.event s.fx D v s.logs).cost + (T.log.put (((r.play W.seed (m + 1)).gens.toList.drop s.gens.size).map fun x => x.b.g) (T.log.event s.fx D v s.logs).val.1).cost
  | _ => 0

/-- **The share of `g` in the cost of the logs at its closing**: in proportion to `S + p`, among all that close at the same event. -/
noncomputable def shareOf (W : Truth) (r : Script (composeMake T B N A A')) (g : Gen) (m : ℕ) : ℕ := by
  classical exact
  match r.cs[m]? with
  | some (D, .event v) => let s := r.play W.seed m; let X := (T.log.event s.fx D v s.logs).val.2.2.map Prod.fst
    let w := fun x : Gen => s.fx.N.S + held (r.I.recs W r.now (r.I.loc W D)) x.dom
    if g ∈ X then logCost W r m * w g / (X.map w).sum + 1 else 0
  | _ => 0

/-- **The bill of a life.**  `8 (terms + 1)`: what `bearT` does at a birth besides the programs of the terms. -/
noncomputable def billOf (W : Truth) (r : Script (composeMake T B N A A')) : Bill := by
  classical exact
  let G := (meaning₀ W r).G
  { own := fun k g => 8 * (g.terms.length + 1) + (((born (final W r) g).map fun P => if P.1.dom.Small then 0 else (T.cut ⟨(final W r).fx, P.1.dom, P.1.p, P.2, P.1.pts⟩).cost).getD 0) + ∑ m ∈ Finset.range k, shareOf W r g m
    names := fun k g => ∑ m ∈ (Finset.range k).filter (fun m => ∃ c ∈ r.cs[m]?, c.2.change = false), nameCost W r m g
    paid := fun k g b => 4 * lifeCost W r g b (r.I.until_ W G g (dateOf r k)) false
    fed := fun m g => match r.cs[m]? with
      | some (_, .expose L) => if r.starts m ≠ [] ∧ cutting L g = [] then 0 else nameCost W r m g + 8
      | _ => 0
    ended := fun g b => 4 * (lifeCost W r g b (r.I.until_ W G g r.now) true - lifeCost W r g b (r.I.until_ W G g r.now) false) }

/-- **The meaning of the composition.** -/
noncomputable def sense (T : Tools) (B : ℕ) : Sense (compose T B) where
  of _ _ _ _ _ := ⟨fun W r => meaning W r, meansT⟩
  depth _ _ _ _ _ W r k := depthAt W r k
  bill _ _ _ _ _ W r := billOf W r

end RangeLIS.Curve.Ind.Comp
