import RangeLIS.PaperText.FOuter

/-!
# `E*.lean`, part 34: the algorithm of the text on the outer level (a section of an earlier version of the text, a section of an earlier version of the text, a section of an earlier version of the text, a section of an earlier version of the text), as functions on states

An *epoch* with its snapshot (the points `P₀` at its start), the outer partition, the small piece of each leaf, the two routes of each layer, the two routes with the saved states and the log of each low
rectangle; one event; a query. The random numbers `χ` are the parameter `χ : Fin Q → ℕ`: they are the same for the whole life of the structure.

**Five places where a value is taken from its definition.** The text reads these values from structures. Here they are `ch`, `tr` or `rank` of a set of points. For each place there are separate theorems about the structure that keeps the value;
no theorem puts their programs into this algorithm.
1. *A leaf of the outer level, if the pair lies in a leaf or a low rectangle of its small piece* (`LeafSt.read`): the short transfer `T(x,z)` of the present points. This is the answer itself, so in this case the answer is right **by definition**, once the file,
   the search and (below-answer) are right. The structure: `lem_general_a_time`, `lem_piece_time` (f).
2. *A leaf of the outer level, if the pair lies in a high rectangle of its small piece* (`LeafSt.read`): the two legs of the pivots, from the present points. The structure: `lem_general_b_time`, `lem_piece_time` (f). That the best offer is the answer is proved here.
3. *The start of every route* (`RouteData.start`, also for the two routes of a low rectangle): the **start profiles** `ch(v,(a,·))` of each source `v` at all cuts `a` and at `X`, from the points at the start of the epoch. So directly after the start of an epoch
   the legs in (high-query), and the function `q` of a low rectangle, are right by definition. The structure ("the values at birth are given by *one* structure of lem:static-scores"): `lem_static_scores` (`D*.lean`).
4. *Inside the pieces of a route* (`Piece.read`, `Piece.applyJ`, `Piece.inputJ` of `F*.lean`): the value of one term or of one pivot, `ω(s) + ch(…)`, its live maxima and best rows, for the stored input `ω` and the points of that date.
   The structure: `lem_piece_time` (c), (d), (e); `lem_shared`, `lem_live_base`, `lem_live`. The maximum over the terms, the vote, the tie search and the union are those of the text.
5. *The birth of a partition* (`find`, `Term.x₁`, `Term.z₂`, `layO`, and in small pieces `Piece.terms`, `Piece.lay`): the values of `T₀`, the ends of the terms, the ranks and the layers, from the points at birth. The structure: `lem_terms_d` (terms, spans, search), `lem_static`;
   for the ranks and layers `BelowHalf.layersS_spec` and `layersS_cost` of the library, with `rank_eq` and `layer_mem` (`F*.lean`).

**Not from the definition:** after the start of a route its profiles are the stored ones, changed only by the intervals that go through the pieces; so are the saved states, the function `q` and the log. Outside of the leaves the present transfer is never read.
All choices and searches are those of the text: which term, which layers and pivots, when a piece is built again, when `Save` is done, when an epoch begins, which drops, which saved state, which rounds.
-/

namespace RangeLIS.PaperText.Below
open Finset

namespace Whole

/-- The parameters: the sizes `R` and `G`, the length `n` of the array and the number `X` of slots of the file. -/
structure Par where
  R : ℕ
  G : ℕ
  n : ℕ
  X : ℕ

namespace Par
variable (g : Par)
/-- (sizes): "`S = RG`, `E = RS`, `H = G²`". -/
def S : ℕ := g.R * g.G
@[inherit_doc S] def E : ℕ := g.R * g.S
@[inherit_doc S] def H : ℕ := g.G ^ 2

/-- (sizes) and what the proofs use: "powers of two with `R ≥ 2`", "`n ≤ RS² = R³G²`", "`G ≥ R³`"; and `1 ≤ n ≤ X ≤ 12n` from lem:file.
(That they are powers of two is not needed for the answers.) -/
structure Ok (g : Par) : Prop where
  two : 2 ≤ g.R
  big : g.R ^ 3 ≤ g.G
  len : g.n ≤ g.R * g.S ^ 2
  pos : 1 ≤ g.n
  slots : g.n ≤ g.X ∧ g.X ≤ 12 * g.n
end Par

/-! ### The search for a term -/

/-- lem:terms (d): "For a pair we go down the tree and look for its two values."  In the node `[α,β]`: a leaf, if at most `Pm` points have heights in `(α,β]`; otherwise the left child if `z < μ`, the
right child if `μ ≤ x`, and otherwise a rectangle of the node: the low one if both values are below `256V`, and the one with the classes of both values if not.
The first argument only makes the recursion end (as in `termsAux`). -/
def find (P₀ : Finset Pt) (a b : ℤ) (Pm V : ℕ) : ℕ → ℤ → ℤ → ℤ → ℤ → Term
  | 0, α, β, _, _ => .leaf α β
  | k + 1, α, β, x, z =>
    if (btw P₀ (a, α) (b, β)).card ≤ Pm then .leaf α β
    else if z < mid α β then find P₀ a b Pm V k α (mid α β - 1) x z
    else if mid α β ≤ x then find P₀ a b Pm V k (mid α β) β x z
    else if tr P₀ a b x (mid α β) < 256 * V ∧ tr P₀ a b (mid α β) z < 256 * V then .low α β
    else .high α β (cls V (tr P₀ a b x (mid α β))) (cls V (tr P₀ a b (mid α β) z))

/-- (high-query) and lem:piece (f): "the best offer of all pivots of all layers", for the pivots `p` with `x ≤ p₂ ≤ z` and two given legs. -/
def best {Q : ℕ} (L : Fin Q → Finset Pt) (leg₁ leg₂ : Fin Q → Pt → ℕ) (x z : ℤ) : ℕ :=
  univ.sup fun q => ((L q).filter fun p => x ≤ p.2 ∧ p.2 ≤ z).sup fun p => leg₁ q p + leg₂ q p

/-! ### Leaves (a section of an earlier version of the text, "Leaves") -/

/-- What a leaf keeps: the present points ("Its points are also kept in a search tree by slots"), the points at the birth of its small piece, and the number of events in it since then. -/
structure LeafSt where
  P : Finset Pt
  birth : Finset Pt
  age : ℕ

namespace LeafSt
variable (g : Par) (α β : ℤ)

/-- "one small piece without inputs, for the slab of all slots and the heights `[α,β]`" -/
def start (P₀ : Finset Pt) : LeafSt := ⟨P₀, P₀, 0⟩

/-- "After every `S` events in it we build the piece again from this tree". -/
def step (st : LeafSt) (e : Ev) : LeafSt :=
  if e.InBox 0 g.X α β then
    if st.age + 1 = g.S then ⟨e.app st.P, e.app st.P, 0⟩ else ⟨e.app st.P, st.birth, st.age + 1⟩
  else { st with P := e.app st.P }

def run (st : LeafSt) (es : List Ev) : LeafSt := es.foldl (step g α β) st

/-- the present small piece -/
def piece (st : LeafSt) : Piece := ⟨0, g.X, α, β, st.birth, g.S⟩

/-- lem:piece (f): "we look for the term of the pair and read the short transfer, or the best offer of all pivots of all layers". -/
def read {Q : ℕ} (χ : Fin Q → ℕ) (st : LeafSt) (x z : ℤ) : ℕ :=
  let η := find st.birth 0 g.X g.S g.S (β - α).toNat α β x z
  if η.isHigh then best ((piece g α β st).lay χ η) (fun _ p => ch st.P (0, x) p) (fun _ p => ch st.P p (g.X, z)) x z
  else tr st.P 0 g.X x z
end LeafSt

/-! ### Layers with their two routes (a section of an earlier version of the text, "High rectangles") -/

/-- `L` can be listed as the sources of a route: different slots, an antichain, in the order of the heights. -/
def Listed (L : Finset Pt) : Prop := ∃ v : Fin L.card → Pt, Sources _ v ∧ (Function.Injective fun i => (v i).1) ∧ (∀ i, v i ∈ L) ∧ ∀ p ∈ L, ∃ i, v i = p

section
open Classical in
/-- The pivots of a layer (or the turned ones), "listed by increasing heights" as the sources of a route.  There is such a list, see `layer_sources`; which one is taken does not matter. -/
noncomputable def srcs (L : Finset Pt) : Fin L.card → Pt :=
  if h : Listed L then h.choose else fun _ => (0, 0)

/-- "a route with the range …, with the pivots as sources and with the division of lem:tiling". -/
noncomputable def layerRoute (g : Par) (xm xp : ℤ) (L : Finset Pt) : RouteData L.card where
  xm := xm
  xp := xp
  X := g.X
  S := g.S
  v := srcs L
  path i := divide g.R g.S g.X (univ.image fun i => (srcs L i).1) (srcs L i).1

open Classical in
/-- The stored profile at `X` of the source `p`, at the height `s`. -/
noncomputable def profAt {L : Finset Pt} (st : RouteSt L.card) (p : Pt) (s : ℤ) : ℤ :=
  if h : ∃ i, srcs L i = p then st.last h.choose s else 0
end

/-! ### An epoch -/

section
variable (g : Par) {Q : ℕ} (χ : Fin Q → ℕ) (P₀ : Finset Pt)

/-- The `q`-th layer of an outer term, "fixed at the start of the epoch". -/
def layO (η : Term) (q : Fin Q) : Finset Pt := layer P₀ 0 g.X (η.x₁ P₀ 0 g.X g.H) (η.z₂ P₀ 0 g.X g.H) (χ q)

/-- The turned pivots `p̄` of this layer. -/
def layT (η : Term) (q : Fin Q) : Finset Pt := (layO g χ P₀ η q).image (turnV g.X g.n)

/-- The route for the second legs: "a route with the range `[x₁,z₂]`, with the pivots as sources". -/
noncomputable def routeO (η : Term) (q : Fin Q) : RouteData (layO g χ P₀ η q).card :=
  layerRoute g (η.x₁ P₀ 0 g.X g.H) (η.z₂ P₀ 0 g.X g.H) _

/-- "For the first legs we take the same route in the turned grid", with the range that belongs to `[x₁,z₂]` and a division of its own. -/
noncomputable def routeT (η : Term) (q : Fin Q) : RouteData (layT g χ P₀ η q).card :=
  layerRoute g (g.n - η.z₂ P₀ 0 g.X g.H) (g.n - η.x₁ P₀ 0 g.X g.H) _

/-- The low rectangle of the node `[α,β]`, with the division of lem:tiling for a single source in slot `0`, for both routes. -/
def lowData (α β : ℤ) : LowData where
  X := g.X
  n := g.n
  x₁ := (Term.low α β).x₁ P₀ 0 g.X g.H
  μ := mid α β
  z₂ := (Term.low α β).z₂ P₀ 0 g.X g.H
  S := g.S
  G := g.G
  pathF := divide g.R g.S g.X {0} 0
  pathB := divide g.R g.S g.X {0} 0

/-- What exists during an epoch that began with the points `P₀`: the present points, the number of events since its start, and the structures of the outer terms.
(They are functions of the node or of the term; the entries that belong to no outer term are never read.) -/
structure Epoch where
  P : Finset Pt
  age : ℕ
  leaf : ℤ → ℤ → LeafSt
  low : ℤ → ℤ → LowSt
  fwd : ∀ (η : Term) (q : Fin Q), RouteSt (layO g χ P₀ η q).card
  bwd : ∀ (η : Term) (q : Fin Q), RouteSt (layT g χ P₀ η q).card

/-- **`Epoch`**: "for each leaf: a small piece; for each layer: two routes; for each low rectangle: the forward and the backward route, and `Save`". -/
noncomputable def Epoch.start : Epoch g χ P₀ where
  P := P₀
  age := 0
  leaf _ _ := LeafSt.start P₀
  low α β := (lowData g P₀ α β).start χ P₀
  fwd η q := (routeO g χ P₀ η q).start P₀
  bwd η q := (routeT g χ P₀ η q).start (turn g.X g.n P₀)

variable {g χ P₀}

/-- One event: "for each outer term whose span contains the height of `c*`: change its small piece or its routes; in a low rectangle also write the log, and `Save` after `G` events".
(Whether the height is in the span is asked by the `step` functions; if it is not, they only take note of the present points.) -/
noncomputable def Epoch.step (st : Epoch g χ P₀) (e : Ev) : Epoch g χ P₀ where
  P := e.app st.P
  age := st.age + 1
  leaf α β := (st.leaf α β).step g α β e
  low α β := (lowData g P₀ α β).step χ (st.low α β) e
  fwd η q := (routeO g χ P₀ η q).step χ (st.fwd η q) e
  bwd η q := (routeT g χ P₀ η q).step χ (st.bwd η q) (e.turn g.X g.n)

/-- **`Query`**, for the pair `(x,z)`: "find the outer term of the pair; read it by lem:piece (f), by (high-query), or by `LowQuery`".
In a high rectangle: `ch((0,x),p)` is the profile of `p̄` at `X` in the turned route, at the height `n-x`; `ch(p,(X,z))` is the profile of `p` at `X`, at the height `z`. -/
noncomputable def Epoch.read (st : Epoch g χ P₀) (x z : ℤ) : ℕ :=
  match find P₀ 0 g.X (g.S ^ 2) g.H g.n 0 g.n x z with
  | .leaf α β => (st.leaf α β).read g α β χ x z
  | .low α β => (((lowData g P₀ α β).query χ (st.low α β) x z).1.unbotD 0).toNat
  | .high α β i j => best (layO g χ P₀ (.high α β i j))
      (fun q p => (profAt (st.bwd (.high α β i j) q) (turnV g.X g.n p) (g.n - x)).toNat) (fun q p => (profAt (st.fwd (.high α β i j) q) p z).toNat) x z
end

/-! ### The whole life -/

/-- What exists at any time besides the file: one epoch and its snapshot. -/
abbrev Mem (g : Par) {Q : ℕ} (χ : Fin Q → ℕ) := (P₀ : Finset Pt) × Epoch g χ P₀

section
variable {g : Par} {Q : ℕ} {χ : Fin Q → ℕ}

/-- A new epoch: "forget the last epoch; list the present points; …". -/
noncomputable def Mem.new (g : Par) {Q : ℕ} (χ : Fin Q → ℕ) (P : Finset Pt) : Mem g χ := ⟨P, Epoch.start g χ P⟩

/-- One event of the file: change the structures; "if the epoch has had `E` events: `Epoch`".  So a new epoch may begin in the middle of an assignment. -/
noncomputable def Mem.event (M : Mem g χ) (e : Ev) : Mem g χ :=
  if (M.2.step e).age = g.E then Mem.new g χ (M.2.step e).P else ⟨M.1, M.2.step e⟩

/-- the answer for a pair -/
noncomputable def Mem.read (M : Mem g χ) (x z : ℤ) : ℕ := M.2.read x z
end

end Whole
end RangeLIS.PaperText.Below
