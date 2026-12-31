import RangeLIS.Curve.ITerms

/-!
# The step of the induction: its program, and the facts about one group that its parts prove

**Paper:** `thm:levels`.

`Step`: the program of a group from its numbers, the programs `A` of the groups in its high layers and `A'` of the groups in its low crossings.  `Sense`: its meaning, only for statements.
The facts: `Frame` (D2, T4), `TermsAre` with `Dues` (the terms and what they cost), `TestGoal`, `CaptureGoal`, `SearchGoal` with `NameDues`, `DeskGoal`, `DoorGoal`, `Honest`, `WorkGoal`.  `IStep.lean` says which part proves which fact from which.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open RangeLIS.PaperText.Below (bits)

/-! ### The program of the step and its meaning -/

structure Step where
  make : Num → Maker → Maker → Maker
  log : ∀ {N : Num} {A A' : Maker}, (make N A A').State → LogKit
  terms : ∀ {N : Num} {A A' : Maker}, (make N A A').State → TermKit
  slot : ∀ {N : Num} {A A' : Maker}, (make N A A').Cap → ℕ → Term × ℕ × Slot
  seat : ∀ {N : Num} {A A' : Maker}, (make N A A').Cap → Term → ℕ → Steps ℕ

/-- **The bill of a group**, one account for each generation: `own k g` for the logs, the points and the partition (T4, D2); `names`, `fed` for the searches; `paid`, `ended` for each kind of terms (`true`: its high cells, `false`: the other terms).
`own`, `names`, `paid`: the birth of `g` and all events among the first `k` commands, for `paid` with the work of the children and of the adoptions and openings; `fed k g`: the command `k`, a new family; `ended g`: the retirement.  Nothing here says that the bill is honest: this is `Honest`. -/
structure Bill where
  own : ℕ → Gen → ℕ
  names : ℕ → Gen → ℕ
  paid : ℕ → Gen → Bool → ℕ
  fed : ℕ → Gen → ℕ
  ended : Gen → Bool → ℕ

structure Sense (Φ : Step) where
  of : ∀ (N : Num) {A A' : Maker}, Spec A → Spec A' → Spec (Φ.make N A A')
  depth : ∀ (N : Num) {A A' : Maker}, Spec A → Spec A' → Truth → Script (Φ.make N A A') → ℕ → Depth
  bill : ∀ (N : Num) {A A' : Maker}, Spec A → Spec A' → Truth → Script (Φ.make N A A') → Bill

/-- The changes that begin or end between two sites of the rows of `b`: the others are uniform on `b`. -/
def touch (L : List Shift) (b : Box) : ℕ := unitsOf (L.filter fun u => decide ((b.r₁ < u.2.1 ∧ u.2.1 ≤ b.r₂) ∨ (b.r₁ ≤ u.2.2.1 ∧ u.2.2.1 < b.r₂)))

/-- The programs of the terms after `k` commands. -/
abbrev Script.kit {Φ : Step} {N : Num} {A A' : Maker} (r : Script (Φ.make N A A')) (W : Truth) (k : ℕ) : TermKit := Φ.terms (r.play W.seed k)

variable {Φ : Step} (Ψ : Sense Φ) (N : Num) (K : ℕ) {A A' : Maker} (Z : Spec A) (Z' : Spec A') (W : Truth) (r : Script (Φ.make N A A'))

/-- The meaning of the life `r`. -/
abbrev Sense.m : Meaning := (Ψ.of N Z Z').of W r

/-! ### The frame: D2 and T4 -/

/-- The kinds of terms, their names, and the dyadic tree of H.  `n`: the clock of the state `T`; it knows no terms that are born later. -/
structure Kinds (M : Meaning) (T : TermKit) (n : ℕ) : Prop where
  large : ∀ s ≤ n, ∀ g ∈ M.G.V s, ∀ C ∈ g.terms, ¬ g.dom.Small → T.high C = !M.low C
  small : ∀ s, ∀ g ∈ M.G.V s, ∀ C ∈ g.terms, g.dom.Small → M.PC C = 0 ∧ M.AC C = 0
  tags : ∀ s, ∀ g ∈ M.G.V s, ∀ C ∈ g.terms, ∀ g' ∈ M.G.V s, ∀ C' ∈ g'.terms, ∀ γ γ', T.tag C γ = T.tag C' γ' → C = C' ∧ γ = γ'
  /-- the terms of one generation have consecutive names -/
  row : ∀ s, ∀ g ∈ M.G.V s, ∃ o, g.terms.map Term.name = List.range' o g.terms.length
  /-- H, "a logarithmic depth tree of height intervals, with disjoint intervals at a depth and `X, Z` contained in the node's interval" -/
  nodes : ∃ V : High.Tree Term, ∀ s ≤ n, let L := (M.G.V s).flatMap fun g => g.terms.filter T.high
    ∀ C ∈ L, (V.dep C < K ∧ (V.lo C ≤ C.dom.r₁ ∧ C.dom.r₂ ≤ V.hi C) ∧ V.lo C ≤ C.dom.c₁ ∧ C.dom.c₂ ≤ V.hi C) ∧
      (∀ C' ∈ L, V.dep C = V.dep C' → (V.lo C = V.lo C' ∧ V.hi C = V.hi C') ∨ V.hi C < V.lo C' ∨ V.hi C' < V.lo C) ∧
      (L.filter fun C' => decide (V.dep C' = V.dep C ∧ V.lo C' = V.lo C ∧ V.hi C' = V.hi C)).length ≤ K

/-- **D2 with T4**: partitions, records, quotas, logs; the numbers of terms; what a note is. -/
structure Frame : Prop where
  shows : Shows W r.I (Ψ.m N Z Z' W r).G r.now
  good : (Ψ.m N Z Z' W r).G.Good K
  levels : (Ψ.m N Z Z' W r).G.levels ≤ K
  ruled : ∃ Qs, Ruled (Ψ.m N Z Z' W r).G N.S Qs (Ψ.m N Z Z' W r).recs ∧ Qs * Sample.bins W.n ≤ N.S ∧ N.S ≤ K * Qs
  start : (Ψ.m N Z Z' W r).recs 0 = (r.I.pop W r.I.D₀).image Prod.snd
  /-- every point is a record -/
  hold : ∀ s ≤ r.I.loc W r.now, (r.I.pop W (r.I.date W s)).image Prod.snd ⊆ (Ψ.m N Z Z' W r).recs s
  few : ∀ s, ∀ g ∈ (Ψ.m N Z Z' W r).G.V s, ¬ g.dom.Small → g.terms.length ≤ K ∧ (g.terms.filter (Ψ.m N Z Z' W r).low).length ≤ 1
  slopes : ∀ k D, r.Upto k D → let T := r.kit W k; T.b = bits W.n ∧ T.steep = (Ψ.depth N Z Z' W r k).steep ∧ T.ext = 4 * W.n + 4 ∧ T.steep = 8 * W.n + 8
  kinds : ∀ k D, r.Upto k D → Kinds K (Ψ.m N Z Z' W r) (r.kit W k) (r.I.loc W D)
  /-- what one state says of a cell stays true in all later states: the draws, and which draw is copied to an empty one, come from the birth only; the pivots, the adoption dates and the stored references never change.  So searches of an earlier state can be read later -/
  same : ∀ k k' D D', k ≤ k' → r.Upto k D → r.Upto k' D' → ∀ s ≤ r.I.loc W D, ∀ g ∈ (Ψ.m N Z Z' W r).G.V s, ∀ C ∈ g.terms, let T := r.kit W k; let T' := r.kit W k'; let Y := Ψ.depth N Z Z' W r k; let Y' := Ψ.depth N Z Z' W r k'
    (T'.high C = T.high C ∧ ∀ γ, T'.tag C γ = T.tag C γ) ∧ (T'.stand C).map (fun l => (l.p₀, l.p₁, l.id)) = ((T.stand C).map fun l => (l.p₀, l.p₁, l.id)) ∧
      (∀ (γ : ℕ) (l l' : StandLayer), (T.stand C)[γ]? = some l → (T'.stand C)[γ]? = some l' → (∀ q, l.p₀ ≤ q → q ≤ l.p₁ → (T'.mark C γ q).val = (T.mark C γ q).val) ∧ ∀ i, Y.at_ C l i ≤ D ∨ Y'.at_ C l' i ≤ D → Y'.at_ C l' i = Y.at_ C l i) ∧
      (T.high C = false → ∀ t, r.I.Serving W (Ψ.m N Z Z' W r).G g D t → (T'.last C t).val = (T.last C t).val)
  log : ∀ k D, r.Upto k D → (Φ.log (r.play W.seed k)).Good K W r.I (Ψ.m N Z Z' W r) D
  /-- T4, "Update the logs at an event", and the points of a generation at its birth -/
  own : let M := Ψ.m N Z Z' W r; ∀ k D, r.Upto k D → ∀ g ∈ M.G.made (r.I.loc W D),
    (Ψ.bill N Z Z' W r).own k g ≤ K * (N.S + held (M.recs g.birth) g.dom) + K * N.S * M.G.count g.dom g.birth (M.G.last g (r.I.loc W D))
  note : ∀ k D, r.Upto k D → ∀ t, r.I.D₀ ≤ t → t ≤ D → ∀ x j a, (Ψ.m N Z Z' W r).note t x j a ↔ Noted W.Q W r.I (Ψ.m N Z Z' W r) (Ψ.depth N Z Z' W r k) (r.kit W k) t x j a

/-! ### The terms -/

/-- The claims for the terms of one kind, at every present date. -/
def TermsAre (kind : Gen → Bool → Prop) : Prop := ∀ k D, r.Upto k D → AllTerms N K W r.I (Ψ.m N Z Z' W r) (Ψ.depth N Z Z' W r k) (r.kit W k) D kind

/-- **What the terms of one kind cost**: "Costs per real event are prefix bounds after setup"; `p` records at the birth. -/
structure Dues (kind : Gen → Bool → Prop) : Prop where
  /-- (34), B4, B5, and "amortized real event work `S`" -/
  paid : let M := Ψ.m N Z Z' W r; ∀ k D, r.Upto k D → ∀ g ∈ M.G.made (r.I.loc W D), ∀ b, kind g b →
    (Ψ.bill N Z Z' W r).paid k g b ≤ K * (N.S + held (M.recs g.birth) g.dom) + K * N.S * M.G.count g.dom g.birth (M.G.last g (r.I.loc W D))
  /-- (11), T3 at the closing date -/
  ended : let M := Ψ.m N Z Z' W r; ∀ g v, M.G.Ends g v → ∀ b, kind g b → (Ψ.bill N Z Z' W r).ended g b ≤ K * (N.S + held (M.recs v) g.dom)
  /-- "one opening for `≍ P_C` events" -/
  renew : let M := Ψ.m N Z Z' W r; ∀ k D, r.Upto k D → ∀ s ≤ r.I.loc W D, ∀ g ∈ M.G.V s, ∀ C ∈ g.terms, kind g ((r.kit W k).high C) → (r.kit W k).high C = false → Renews N K W r.I M (r.kit W k) D g C

def isSmall (g : Gen) (_ : Bool) : Prop := g.dom.Small
def isHigh (g : Gen) (b : Bool) : Prop := ¬ g.dom.Small ∧ b = true
def isLow (g : Gen) (b : Bool) : Prop := ¬ g.dom.Small ∧ b = false

/-- **B4, B5.** -/
def SmallGoal : Prop := (TermsAre Ψ N K Z Z' W r isSmall ∧ Dues Ψ N K Z Z' W r isSmall) ∧
  /- (24) for small triangles: "the number of terms and the total pivot occurrences" -/
  let M := Ψ.m N Z Z' W r; ∀ k D, r.Upto k D → let T := r.kit W k; ∀ s ≤ r.I.loc W D, ∀ g ∈ M.G.V s, g.dom.Small →
    (g.terms.map fun C => 1 + if T.high C then ((T.stand C).map fun l => (l.p₁ + 1 - l.p₀).toNat).sum else 0).sum * N.S ≤ K * (N.S + held (M.recs g.birth) g.dom)

/-- **(30), (31)** and the claims for the high cells of large generations. -/
def HighGoal : Prop := (TermsAre Ψ N K Z Z' W r isHigh ∧ Dues Ψ N K Z Z' W r isHigh) ∧ let M := Ψ.m N Z Z' W r
  ∀ s, ∀ g ∈ M.G.V s, ¬ g.dom.Small → ∀ C ∈ g.terms, M.low C = false → M.PC C * N.S ^ 2 ≤ K * N.hi * held (M.recs g.birth) g.dom ∧ M.AC C * N.S ≤ K * held (M.recs g.birth) g.dom

/-- **(32)** and the claims for the low crossing. -/
def LowGoal : Prop := (TermsAre Ψ N K Z Z' W r isLow ∧ Dues Ψ N K Z Z' W r isLow) ∧ let M := Ψ.m N Z Z' W r
  ∀ s, ∀ g ∈ M.G.V s, ¬ g.dom.Small → ∀ C ∈ g.terms, M.low C = true → M.PC C * N.S ^ 2 ≤ K * N.lo * held (M.recs g.birth) g.dom ∧ M.AC C * N.S ≤ K * N.save * held (M.recs g.birth) g.dom

/-- Everything about the terms. -/
structure Body : Prop where
  frame : Frame Ψ N K Z Z' W r
  small : SmallGoal Ψ N K Z Z' W r
  high : HighGoal Ψ N K Z Z' W r
  low : LowGoal Ψ N K Z Z' W r

/-! ### The services -/

/-- S2 with T5. -/
def TestGoal : Prop := let M := Ψ.m N Z Z' W r
  ∀ k D, r.Upto k D → ∀ s t, r.I.D₀ ≤ s → s ≤ t → t ≤ D → let c := (r.I.own W s t).length
    TestGood (fun _ => r.I.raw W s t) (fun _ b => M.note (if b then t else s)) 0 ((Φ.make N A A').test (r.play W.seed k) s t) (K * c) K (K * (c + 1) + K * (M.load W r.I s + M.load W r.I t))

/-- O3 for one group, (24), and what the captured searches can answer. -/
def CaptureGoal : Prop := let M := Ψ.m N Z Z' W r
  ∀ k D, r.Upto k D → ∀ t, r.I.D₀ ≤ t → t ≤ D → let C := (Φ.make N A A').capture (r.play W.seed k) t
    (C.cost * N.S ≤ K * (N.S + (M.recs (r.I.loc W t)).card) + K * N.S * M.save W r.I t ∧
    ∃ cand w, ((Φ.make N A A').block C.val).Good ((Ψ.of N Z Z').means C.val) cand (r.I.score W t) r.I.d r.I.e K K w (2 * W.n) ∧ ((Φ.make N A A').block C.val).N ≤ W.n ^ 4 ∧ ((Φ.make N A A').block C.val).weight w * N.S ≤ K * (N.S + (M.recs (r.I.loc W t)).card)) ∧
    Slots K W r.I M (Ψ.depth N Z Z' W r k) (r.kit W k) ((Φ.make N A A').block C.val) ((Ψ.of N Z Z').means C.val) (Φ.slot C.val) (Φ.seat C.val) t

/-- All searches for the incoming family. -/
def SearchGoal : Prop := ∀ k D, r.Upto k D → ∀ π π', r.Period k D π π' → ∀ t, π ≤ t → t ≤ π' →
  Searches K W r.I (Ψ.m N Z Z' W r) (Ψ.depth N Z Z' W r k) (r.kit W k) (r.Q k) r.φ π t

/-- **What the searches cost**: at a birth, after an event, and for a new family. -/
structure NameDues : Prop where
  /-- R2 at a birth, "and its birth for a later term", O4; at an event, R5 for the terms that have adopted -/
  names : let M := Ψ.m N Z Z' W r; ∀ k D, r.Upto k D → ∀ g ∈ M.G.made (r.I.loc W D),
    (Ψ.bill N Z Z' W r).names k g ≤ K * (N.S + held (M.recs g.birth) g.dom) + K * N.S * M.G.count g.dom g.birth (M.G.last g (r.I.loc W D))
  /-- R5, B5: "costs `≲ 1 + N₀ + u₀` over all its terms"; the first family belongs to the birth -/
  exposed : let M := Ψ.m N Z Z' W r; ∀ k D L, r.cs[k]? = some (D, .expose L) → ∀ g ∈ M.G.V (r.I.loc W D),
    (Ψ.bill N Z Z' W r).fed k g ≤ K * touch L g.dom + if r.starts k = [] then K * (N.S + held (M.recs g.birth) g.dom) else 0
  opened : let M := Ψ.m N Z Z' W r; ∀ k D C V, r.cs[k]? = some (D, .open_ C V) → ∀ g ∈ M.G.V (r.I.loc W D),
    (Ψ.bill N Z Z' W r).fed k g * N.S ≤ K * (N.S + held (M.recs g.birth) g.dom)

/-- P2 and P3. -/
def DeskGoal : Prop := let M := Ψ.m N Z Z' W r
  ∀ k D, r.Upto k D → ∀ π π', r.Period k D π π' → ∀ t, π ≤ t → t ≤ π' → ∀ R j m, Fits R j W r.I r.φ π t m →
    ((Φ.make N A A').desk (r.Q k) (r.play W.seed k) π t).Good R (M.note t) j K K m (r.I.own W π t).length (K * (M.load W r.I π + M.load W r.I t))

/-- E1. -/
def DoorGoal : Prop := let M := Ψ.m N Z Z' W r
  ∀ k D, r.Upto k D → ∀ t, r.I.D₀ ≤ t → t ≤ D → ((Φ.make N A A').door (r.play W.seed k) t).Good M.G (r.I.loc W t) N.S M.PC K N.V N.q

/-! ### The work -/

/-- **The bill is honest**: every step of a birth, of an event and of a new family is in one account.  This is about the text of the program only, with no bound for any account; so whoever composes `Φ` proves it. -/
structure Honest : Prop where
  /-- the last summand: what belongs to no generation, at the birth of the group and at an event -/
  work : let M := Ψ.m N Z Z' W r; let b := Ψ.bill N Z Z' W r; ∀ k D, r.Upto k D →
    r.work W.seed k ≤ ∑ g ∈ M.G.made (r.I.loc W D), (b.own k g + b.names k g + (b.paid k g true + b.paid k g false)) + ∑ g ∈ M.G.closed (r.I.loc W D), (b.ended g true + b.ended g false) + (K * ((r.I.pop W r.I.D₀).card + N.S) + K * N.S * r.I.loc W D)
  /-- the group's own part of a new family: "`≲ 1 + N + u₀`" to read it, the points at the first one, and `≲ 1` for each generation on the way -/
  expose : let M := Ψ.m N Z Z' W r; ∀ k D L, r.cs[k]? = some (D, .expose L) → r.price W.seed k ≤ ((M.G.V (r.I.loc W D)).map ((Ψ.bill N Z Z' W r).fed k)).sum +
    (K * (1 + (r.φ.n₁ + 1 - r.φ.n₀).toNat + unitsOf L) + if r.starts k = [] then K * ((r.I.pop W r.I.D₀).card + N.S) else 0)
  opened : let M := Ψ.m N Z Z' W r; ∀ k D C V, r.cs[k]? = some (D, .open_ C V) → r.price W.seed k ≤
    ((M.G.V (r.I.loc W D)).map fun g => (Ψ.bill N Z Z' W r).fed k g + K).sum

/-- D6: the accounts, and the prices of the commands. -/
structure WorkGoal : Prop where
  paid : ∃ a, Paid N K W r (Ψ.m N Z Z' W r) a
  expose : ∀ k D L, r.cs[k]? = some (D, .expose L) → r.price W.seed k ≤ K * (1 + (r.φ.n₁ + 1 - r.φ.n₀).toNat + unitsOf L) + if r.starts k = [] then K * ((r.I.pop W r.I.D₀).card + N.S) else 0
  opened : ∀ k D C V, r.cs[k]? = some (D, .open_ C V) → r.price W.seed k * N.S ≤ K * (N.S + ((Ψ.m N Z Z' W r).recs (r.I.loc W D)).card)

end RangeLIS.Curve.Ind
