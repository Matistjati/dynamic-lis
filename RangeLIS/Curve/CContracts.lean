import RangeLIS.Curve.CLife

/-!
# The composition: what the owners of the terms prove

**Paper:** `thm:levels`.

`CutOk`, `HighOk`, `LowOk`, `SmallOk`: closed statements about one tool, with no `Step`, `Sense` or `Script` of the parent in them.  The children of a large cell are any `Maker` with the induction hypothesis.  `N`, `Big` are those of `IStep.lean`: a constant of the children counts to a fixed power.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev bits)

/-! ### B2 at one large crossing -/

/-- What B2 gives for one cell `b` of a generation with `p` records, at its birth `u`: a high cell has long chains, all of nearly the same length (`Dense`); the low one has only short chains. -/
structure CellFacts (W : Truth) (I : Place) (N : Num) (b : Box) (p u : ℕ) (hi : Bool) : Prop where
  apart : b.r₂ < b.c₁
  high : hi = true → N.V * p ≤ N.S * (I.score W u b.r₁ b.c₂).toNat ∧ Sample.bins W.n * (I.score W u b.r₁ b.c₂).toNat ≤ Sample.bins W.n * (I.score W u b.r₂ b.c₁).toNat + 2 * (I.score W u b.r₁ b.c₂).toNat
  low : hi = false → (I.score W u b.r₁ b.c₂).toNat * N.S ≤ 4 * (N.V * p)

/-- **B2 for `Tools.cut`**: `P` is the large crossing with all its points at the date `D`.  The boxes are a `Gen.Cut`, `≲ 1` many, at most one is low; each comes with the points of its span. -/
def CutOk (B : ℕ) (cut : Plot → Steps (List (Box × Bool × List WaveLIS.Point))) : Prop := ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K K' : ℕ) (W : Truth) (I : Place) (P : Plot),
  Big B b p st κ₀ K K' → W.Ok B → W.n = p.n → I.Ok W → P.fx = ⟨st.N, W.seed, bits W.n, I⟩ → ¬ P.dom.Small → P.dom.Proper → P.dom.r₂ + 1 = P.dom.c₁ → I.d ≤ P.dom.r₁ → P.dom.c₂ ≤ I.e → P.D ≤ W.es.length →
  st.N.S ^ 2 < P.p → P.p ≤ 2 * W.n → ((∀ c, c ∈ P.pts ↔ c ∈ (I.sub P.dom P.D).pop W P.D) ∧ P.pts.Pairwise fun c c' => c.1 < c'.1) → P.pts.length ≤ P.p →
  let L := (cut P).val
  ((∀ g : Gen, g.dom = P.dom → g.terms.map Term.dom = L.map Prod.fst → g.Cut K') ∧ L.length ≤ K' ∧ (L.filter fun c => !c.2.1).length ≤ 1) ∧
  (∀ c ∈ L, CellFacts W I st.N c.1 P.p P.D c.2.1 ∧ (∀ z, z ∈ c.2.2 ↔ z ∈ (I.sub c.1 P.D).pop W P.D) ∧ c.2.2.Pairwise fun z z' => z.1 < z'.1) ∧
  (cut P).cost ≤ K' * (st.N.S + P.p)

/-! ### Large cells -/

/-- (31) for a high cell with `p = S² y` records: `P_C ≍ hi y`, `A_C ≍ S y`. -/
def highPC (N : Num) (p : ℕ) : ℕ := N.hi * p / N.S ^ 2
def highAC (N : Num) (p : ℕ) : ℕ := p / N.S
/-- (32) for the low cell: `P_C ≍ lo y`, `A_C ≍ S save y`. -/
def lowPC (N : Num) (p : ℕ) : ℕ := N.lo * p / N.S ^ 2
def lowAC (N : Num) (p : ℕ) : ℕ := N.save * p / N.S

/-- What one state says of a layer stays true later (`Frame.same`): `v` is the last date of the cell in the first state `T`. -/
def SameHigh (T T' : TermKit) (C : Term) (E v : ℕ) : Prop :=
  (T'.stand C).map (fun l => (l.p₀, l.p₁, l.id)) = (T.stand C).map (fun l => (l.p₀, l.p₁, l.id)) ∧
  ∀ (γ : ℕ) (l l' : StandLayer), (T.stand C)[γ]? = some l → (T'.stand C)[γ]? = some l' →
    (∀ q, l.p₀ ≤ q → q ≤ l.p₁ → (T'.mark C γ q).val = (T.mark C γ q).val) ∧ ∀ i, adoptAt l E i ≤ v ∨ adoptAt l' E i ≤ v → adoptAt l' E i = adoptAt l E i

/-- **The large cells of one kind** (D4, D5).  `mine`: the place of the children; `goal D v shut`: the claims for the cell at the present date `D`; `life`: its cost, with the closing for `true`; the closing alone costs `≲ S + p'` for the `p'` records at the closing. -/
def CellOk (B : ℕ) (high : Bool) (mine : Stage → Option (ℕ × ℕ)) (goal : Num → ℕ → Truth → Place → Meaning → Gen → Term → Plot → Maker → ℕ → ℕ → Bool → Prop) (life : Maker → Truth → Place → Plot → ℕ → Bool → ℕ) : Prop :=
  ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K K₁ K' : ℕ) (A : Maker) (Z : Spec A) (W : Truth) (I : Place) (M : Meaning) (g : Gen) (C : Term) (q : Plot) (D v : ℕ) (shut : Bool),
    Big B b p st κ₀ K₁ K' → K ≤ K₁ → (∀ k, mine st = some k → Holds B p (p.num k.2) k κ₀ K A Z) → W.Ok B → W.n = p.n → I.Rank W p st.top D →
    Living W I st.N M g q D v shut → ¬ g.dom.Small → C.dom = q.dom → CellFacts W I st.N q.dom q.p q.D high →
    M.PC C = (if high then highPC st.N q.p else lowPC st.N q.p) → M.AC C = (if high then highAC st.N q.p else lowAC st.N q.p) →
    goal st.N K' W I M g C q A D v shut ∧ life A W I q v false ≤ dueT st.N K' W I q v ∧
      (shut = true → life A W I q v true ≤ life A W I q v false + K' * (st.N.S + held (M.recs (I.loc W v)) g.dom))

/-- **D4**: a high cell from the groups in its layers. -/
def HighOk (B : ℕ) (T : ∀ A : Maker, HighTool A) : Prop :=
  CellOk B true Stage.high (fun N K W I M g C q A D v shut =>
    let k := fun v shut => (T A).kit.one ((T A).at W I q v shut).val W.n (bits W.n)
    HighTerm N K W I M (depthOf (k v shut) I W.es.length) (k v shut) D g C ∧ ∀ u, q.D ≤ u → u ≤ v → SameHigh (k u false) (k v shut) C W.es.length u)
    fun A W I q v shut => ((T A).at W I q v shut).cost

/-- **D5**: a low cell from the groups of its two rows. -/
def LowOk (B : ℕ) (T : ∀ A : Maker, LowTool A) : Prop :=
  CellOk B false Stage.low (fun N K W I M g C q A D v shut =>
    let k := fun v shut => (T A).kit.one ((T A).at W I q v shut).val W.n (bits W.n)
    (FlatTerm K W I M (k v shut) D g C ∧ Renews N K W I M (k v shut) D g C) ∧ ∀ u, q.D ≤ u → u ≤ v → ∀ t, q.D ≤ t → t ≤ u → ((k v shut).last C t).val = ((k u false).last C t).val)
    fun A W I q v shut => ((T A).at W I q v shut).cost

/-! ### Small triangles -/

/-- The deepest dyadic node over the labels `l … h` that contains the span of `b`, with its depth: the tree of H.  The first number is fuel. -/
def nodeOf (b : Box) : ℕ → ℕ → ℤ → ℤ → ℕ × ℤ × ℤ
  | 0, k, l, h => (k, l, h)
  | f + 1, k, l, h => if l < h then
      if b.c₂ ≤ half l h then nodeOf b f (k + 1) l (half l h) else if half l h < b.r₁ then nodeOf b f (k + 1) (half l h + 1) h else (k, l, h)
    else (k, l, h)

/-- The kit of one term of a small triangle. -/
def _root_.RangeLIS.Curve.Ind.SmallTool.one (T : SmallTool) (c : T.High ⊕ T.Flat) (n b : ℕ) : TermKit := match c with
  | .inl x => T.high.one x n b
  | .inr x => T.flat.one x n b

/-- **B4, B5**: one small triangle with all its terms.  `c`: the state of the term number `i` in the list of `build`. -/
def SmallOk (B : ℕ) (T : SmallTool) : Prop := ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K K' : ℕ) (W : Truth) (I : Place) (M : Meaning) (g : Gen) (q : Plot) (D v : ℕ) (shut : Bool),
  Big B b p st κ₀ K K' → W.Ok B → W.n = p.n → Living W I st.N M g q D v shut → g.dom.Small → g.dom = q.dom → q.dom = tri q.dom.r₁ q.dom.c₂ → (∀ C ∈ g.terms, M.PC C = 0 ∧ M.AC C = 0) →
  let L := (T.build q).val.2; let x := fun v shut => (T.at W I q v shut).val.2
  (g.terms.map Term.dom = L.map Prod.fst → g.Cut K' ∧ (∀ b₁ ∈ L, (L.filter fun b₂ => b₂.2.isLeft && decide (nodeOf b₂.1 (bits W.n) 0 I.d I.e = nodeOf b₁.1 (bits W.n) 0 I.d I.e)).length ≤ K') ∧
    ∀ (i : ℕ) (C : Term) (c : T.High ⊕ T.Flat), g.terms[i]? = some C → (x v shut)[i]? = some c → let k := T.one c W.n (bits W.n)
      (if k.high C then HighTerm st.N K' W I M (depthOf k I W.es.length) k D g C else FlatTerm K' W I M k D g C ∧ Renews st.N K' W I M k D g C) ∧
      ∀ u, q.D ≤ u → u ≤ v → ∃ c', (x u false)[i]? = some c' ∧ let k' := T.one c' W.n (bits W.n); k'.high C = k.high C ∧ SameHigh k' k C W.es.length u ∧ (k.high C = false → ∀ t, q.D ≤ t → t ≤ u → (k.last C t).val = (k'.last C t).val)) ∧
  (x v shut).length = L.length ∧
  /- (24) -/
  ((x v shut).map fun c => 1 + (((T.one c W.n (bits W.n)).stand ⟨0, q.dom⟩).map fun l => (l.p₁ + 1 - l.p₀).toNat).sum).sum * st.N.S ≤ K' * (st.N.S + q.p) ∧
  (T.at W I q v false).cost ≤ dueT st.N K' W I q v ∧ (shut = true → (T.at W I q v true).cost ≤ (T.at W I q v false).cost + K' * (st.N.S + held (M.recs (I.loc W v)) g.dom))

end RangeLIS.Curve.Ind.Comp
