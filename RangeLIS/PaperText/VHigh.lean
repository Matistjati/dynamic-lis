import RangeLIS.PaperText.VBorn

/-!
# A high rectangle with free sizes: the programs, and one layer in time

`highV O P`: any small piece `O` (`lem:piece`), any selector `P` (`LayerPick`, `PSpec.lean`).  The state is the box of the rectangle with the period `D = ⌈Λ/S⌉`, and for each layer its two routes and its selector.
* `build`: the layers (`layersS` also gives `Λ`), then for each layer the pivots with halved slots, both routes (`pairV`), the array of their profiles (`legsT`), the selector.
* `edit`: an event in both routes; the new array of profiles, the report of the changed arguments (`reportT`), the event of the selector.
* `ask`: the best answer of the selectors of all layers, and `0`.

`RowsAtV`: one layer at the date `t`.  The account: that of the routes, and `U · 2S` for each event since the last build of the selector, `U` its unit price: a build of `U (1+k+2Λ)` steps every `D ≥ Λ/S` events.
-/

namespace RangeLIS.PaperText.Below.Trade
open Finset RangeLIS.Steps RangeLIS.PaperText.Below.All
open RangeLIS.BelowHalf (layersS Entry Kind)
open RangeLIS.BelowHalf.Route (back back_spec)
open RangeLIS.BelowHalf.Piece (PieceOps PieceInv PieceGood)
open RangeLIS.BelowHalf.Frame (Env TermOps)
open RangeLIS.BelowHalf.Odds (gridN)
open RangeLIS.SqrtIndel (digitsS digitsS_spec)
open DynLIS.CubeOuter (Price lg)

section programs
variable {ι γ τ ν ζ : Type}

/-- The readers of the legs of a layer. -/
def legsQ (O : PieceOps ι γ τ ν) (env : Env) : PickLegs (Array (TPivot Twin)) := legsV (kitU O env) ((2 * env.n : ℕ) : ℤ)

/-- "For each layer we need the legs `ch((0,x),p)` and `ch(p,(X,z))` of all its pivots `p`."  "For each layer we keep the selector of `lem:pick`."  So: the pivots with halved slots, both routes, and the selector.  `f` levels of the halving trees, `Z` the points by halved slots. -/
def layerV (O : PieceOps ι γ τ ν) (P : PickOps (Array (TPivot Twin)) ζ) (env : Env) (f : ℕ) (q : PickBox) (Z vs : List Pt) : Steps (TPair Twin (VerO ι γ) (NmO ν) × ζ) := do
  let us ← mapL half vs
  let p ← pairV (kitU O env) (staticT (gridN env.n)) f (12 * sizeR env.n env.R) env.R ((2 * env.n : ℕ) : ℤ) q.x1 q.z2 (lastS env) us Z
  let a ← legsT p
  let st ← P.build q (legsQ O env) us a
  return (p, st)

/-- One event at a layer: "an event returns for each pivot the interval on which its leg changes", and the selector gets them with the new legs. -/
def eventV (O : PieceOps ι γ τ ν) (P : PickOps (Array (TPivot Twin)) ζ) (env : Env) (q : PickBox) (z : Pt) (up : Bool) (x : TPair Twin (VerO ι γ) (NmO ν) × ζ) : Steps (TPair Twin (VerO ι γ) (NmO ν) × ζ) := do
  let r ← twoEvV (kitU O env) env.R ((2 * env.n : ℕ) : ℤ) q.x1 q.z2 (lastS env) x.1 z up
  let a ← legsT r.1
  let us ← back r.2.2 []
  let rep ← reportT ((2 * env.n : ℕ) : ℤ) r.2.1 us
  let st ← P.event q (legsQ O env) x.2 a rep
  return (r.1, st)

/-- The larger one of `m` and the answer of a selector, if there is one. -/
def joinV (m : ℤ) : Option ℤ → ℤ
  | some v => max m v
  | none => m

/-- "a query takes the largest of their best offers": of all layers.  A layer without a feasible pivot offers nothing; the loop begins with `m = 0`. -/
def bestV (O : PieceOps ι γ τ ν) (P : PickOps (Array (TPivot Twin)) ζ) (env : Env) (q : PickBox) (x z : ℤ) : List (TPair Twin (VerO ι γ) (NmO ν) × ζ) → ℤ → Steps ℤ
  | [], m => do tick; return m
  | r :: rs, m => do
    tick
    let o ← P.read q (legsQ O env) r.2 x z
    bestV O P env q x z rs (joinV m o)

/-- **A high rectangle**, `n^(3/7) ≤ S ≤ n`: "For each layer we keep the selector of `lem:pick` with the period `d = ⌈Λ/S⌉` of `eq:period`."  "There are `Q = Õ(1)` layers, and a query takes the largest of their best offers." -/
def highV (O : PieceOps ι γ τ ν) (P : PickOps (Array (TPivot Twin)) ζ) : TermOps where
  State := PickBox × List (TPair Twin (VerO ι γ) (NmO ν) × ζ)
  build env e := do
    let L ← layersS env.B env.ws e.pts
    let Z ← mapL half e.pts
    let f ← digitsS (gridN env.n + 2)
    let q : PickBox := ⟨e.term.l, e.term.h, e.term.v, e.term.w, perV env.R L.1, gridN env.n⟩
    let rows ← traverseL (layerV O P env f q Z) L.2
    return (q, rows)
  edit env s z up := do
    let rows ← traverseL (eventV O P env s.1 (half z) up) s.2
    return (s.1, rows)
  ask env s x z := bestV O P env s.1 x z s.2 0

end programs

variable {a c : ℕ} {C : Run a c} {s t : ℕ} {en : Entry} {vs : List Pt} {ι γ τ ν ζ : Type} {O : PieceOps ι γ τ ν} {V : PieceInv ι γ τ ν} {Pr : Price} {P : PickOps (Array (TPivot Twin)) ζ}

/-- The box of the rectangle. -/
def boxV (C : Run a c) (en : Entry) : PickBox := ⟨en.term.l, en.term.h, en.term.v, en.term.w, perV C.S (lamV en), gridN C.n⟩

/-- The type of the invariants in `LayerPick`. -/
abbrev PickInv (σ ζ : Type) := PickBox → PickLegs σ → ℕ → ℤ × ℤ → (k : ℕ) → (ℤ → E.Pt) → ℕ → ζ → σ → Finset E.Pt → ℕ → Prop

/-- The price of an operation of a profile, and one step for the look at the array. -/
def readV (Pr : Price) (C : Run a c) : ℕ := kitPrice Pr (gridN C.n) C.ws.length + 1

/-- The unit price of the selector. -/
def pickV (Pr R : Price) (C : Run a c) : ℕ := R.unit (gridN C.n) (readV Pr C)

/-- Both routes of a layer, at the date `t`. -/
def PairAtV (V : PieceInv ι γ τ ν) (Pr : Price) (C : Run a c) (s t : ℕ) (en : Entry) (vs : List Pt) (p : TPair Twin (VerO ι γ) (NmO ν)) (φ : ℕ) : Prop :=
  TwoAtV V Pr (chiOf C.ws) (lg (gridN C.n)) (12 * sizeR C.n C.S) C.S (gridN C.n) (nY C.toCtx : ℕ) en.term.l en.term.w (xP C.toCtx : ℕ) (vs.map half) (ptsP C.toCtx s) (evsP C.toCtx s t) p φ

/-- **A layer with its two routes and its selector, at the date `t`.**  `j` events since the last build of the selector. -/
def RowsAtV (O : PieceOps ι γ τ ν) (V : PieceInv ι γ τ ν) (Pr R : Price) (inv : PickInv (Array (TPivot Twin)) ζ) (C : Run a c) (s t : ℕ) (en : Entry) (vs : List Pt) (x : TPair Twin (VerO ι γ) (NmO ν) × ζ) (φ : ℕ) : Prop :=
  ∃ φ₁ j, φ = φ₁ + pickV Pr R C * (2 * C.S) * j ∧ PairAtV V Pr C s t en vs x.1 φ₁ ∧
    ∃ legs, inv (boxV C en) (legsQ O C.par) (readV Pr C) (0, (xP C.toCtx : ℕ)) (vs.map half).length (pivOf (vs.map half)) (2 * lamV en) x.2 legs (spanV (ptsP C.toCtx t) en.term.l en.term.w) j

/-! ### What the selector asks for -/

theorem legsQ_eq (O : PieceOps ι γ τ ν) (C : Run a c) : legsQ O C.par = legsV (kitO O (gridN C.n) C.S (chiOf C.ws)) (nY C.toCtx : ℕ) := by
  unfold legsQ; rw [kitU_eq]; rfl

/-- `lem:pick` may be used: the pivots are "an antichain of vertices of the closed slab with heights in `[x_1,z_2]`, listed by increasing heights". -/
theorem layer_ok (h : Born C s en) (hk : en.term.kind = .high) (hv : vs ∈ (layersS 256 C.ws en.pts).val.2) :
    PickLayer (boxV C en) 0 (xP C.toCtx : ℕ) (vs.map half).length (pivOf (vs.map half)) := by
  have r := rowV_high h hk hv
  have b := h.ok.bounds
  have cr := h.ok.cross (not_leaf_high hk)
  have big := h.big hk
  have He := C.sized.H_eq
  have SH : C.S ≤ sizeH C.n C.S := by rw [He]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos C.sized.R_one)
  have sp := h.span
  have get : ∀ i : ℤ, 1 ≤ i → i ≤ (vs.map half).length → ∃ (k : ℕ) (hk : k < (vs.map half).length), i = k + 1 ∧ pivOf (vs.map half) i = (vs.map half)[k] := fun i i1 i2 => by
    refine ⟨(i - 1).toNat, by omega, by omega, ?_⟩
    have := pivOf_get (vs := vs.map half) (i := (i - 1).toNat) (by omega)
    rwa [show (((i - 1).toNat : ℕ) : ℤ) + 1 = i by omega] at this
  refine ⟨by positivity, ⟨b.2.1, cr, b.2.2.1⟩, ?_, (perV_spec (S_one C) (by omega)).1, ⟨fun i j i1 ij j2 => ?_, fun i j i1 i2 j1 j2 => ?_⟩, fun i i1 i2 => ?_⟩
  · change -((gridN C.n : ℕ) : ℤ) ≤ en.term.l ∧ en.term.w ≤ (gridN C.n : ℕ)
    unfold gridN; push_cast; omega
  · obtain ⟨k, hk, rfl, e⟩ := get i i1 (by omega)
    obtain ⟨l, hl, rfl, e'⟩ := get j (by omega) j2
    rw [e, e']
    exact (List.pairwise_iff_getElem.1 r.order k l hk hl (by omega)).2
  · obtain ⟨k, hk, rfl, e⟩ := get i i1 i2
    obtain ⟨l, hl, rfl, e'⟩ := get j j1 j2
    rw [e, e']
    rintro ⟨h1, h2⟩
    rcases lt_trichotomy k l with g | g | g
    · have := (List.pairwise_iff_getElem.1 r.order k l hk hl g).1; omega
    · subst g; exact lt_irrefl _ h1
    · have := (List.pairwise_iff_getElem.1 r.order l k hl hk g).2; omega
  · obtain ⟨k, hk, rfl, e⟩ := get i i1 i2
    rw [e]
    exact ⟨r.slot _ (List.getElem_mem hk), r.inside _ (List.getElem_mem hk)⟩

/-- The points of the span, at a date of the epoch. -/
theorem span_ok (h : Born C s en) (hk : en.term.kind = .high) (hs : s ≤ t) (hE : t ≤ s + sizeE C.n C.S) (ht : t ≤ C.zs.length) :
    PickPts (boxV C en) 0 (xP C.toCtx : ℕ) (2 * lamV en) (spanV (ptsP C.toCtx t) en.term.l en.term.w) where
  rect p hp := by
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    have := All.slots_in C.toCtx t p h1
    exact ⟨⟨by omega, this.2⟩, h2⟩
  one p hp q hq e := ptsP_one C.toCtx t p (mem_filter.1 hp).1 q (mem_filter.1 hq).1 e
  len := len_span h hk hs hE ht

/-- An event in the span puts a point into the span or takes one out. -/
theorem span_step (ht : t < C.zs.length) (see : en.term.Sees C.zs[t].head.2) : PickStep (spanV (ptsP C.toCtx t) en.term.l en.term.w) (spanV (ptsP C.toCtx (t + 1)) en.term.l en.term.w) := by
  obtain ⟨ok, e⟩ := ptsP_next C.toCtx ht
  have hin : en.term.l < (evH C.zs[t]).c.2 ∧ (evH C.zs[t]).c.2 ≤ en.term.w := see
  rw [← e]
  refine ⟨(evH C.zs[t]).c, ?_⟩
  unfold Ev.Ok at ok
  unfold Ev.app spanV
  split_ifs at ok ⊢ with hb
  · exact .inl ⟨fun h => ok.1 (mem_filter.1 h).1, by rw [filter_insert, ite_eq_left hin]⟩
  · exact .inr ⟨mem_filter.2 ⟨ok, hin⟩, by rw [filter_erase]⟩

/-- Another event does not change the points of the span. -/
theorem span_same (ht : t < C.zs.length) (see : ¬ en.term.Sees C.zs[t].head.2) : spanV (ptsP C.toCtx (t + 1)) en.term.l en.term.w = spanV (ptsP C.toCtx t) en.term.l en.term.w := by
  obtain ⟨ok, e⟩ := ptsP_next C.toCtx ht
  have hin : ¬ (en.term.l < (evH C.zs[t]).c.2 ∧ (evH C.zs[t]).c.2 ≤ en.term.w) := see
  rw [← e]
  unfold Ev.app spanV
  split_ifs with hb
  · rw [filter_insert, ite_eq_right hin]
  · rw [filter_erase, erase_eq_of_notMem]
    exact fun h => hin (mem_filter.1 h).2

end RangeLIS.PaperText.Below.Trade
