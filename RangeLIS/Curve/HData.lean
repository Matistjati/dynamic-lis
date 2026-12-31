import RangeLIS.Curve.HBasic

/-!
# Letter H: the data of a group, what is asked, what is assumed

**Paper:** `thm:ordered-maxima`.

One group (slab): inputs `f_i` (requested date) and `f̂_i` (old), its transfer `T` at the requested date, requests `i = 0, …, b-1` with terminals `j_i`, high cells `X × Z` with layers, other terms.  "For indexing in this section *repeat a name for each request*" (center, 4.1): so `i` is the number
of a request, and two requests with the same input have two equal rows.

**Clips.**  The text has inputs on `l_i ≤ x ≤ e` and pivots in the suffixes `Q_i`.  Here all matrices are full: below `l_i` the weights go down with a steep slope, and infeasible entries of the legs and of the transfer have steep values too.  `HClip.lean` proves that this keeps increasing differences; `HGiven.lean` and `HWeights.lean` treat the masks on the real domain `l_i ≤ x ≤ e`, so the final theorem `high_terms` (`HMasks.lean`) has the clips of the text.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.BelowHalf.Meet (Rising)

/-- The numbers of a layer that the program reads: its cell `X × Z = [x0,x1] × [z0,z1]`, its pivots `p0, …, p1` in the order of increasing height (none if `p1 < p0`), and the requests `a, …, e-1` that have their terminal in `Z`. -/
structure LayerBox where
  (x0 x1 z0 z1 p0 p1 a e : ℤ)

/-- The axes of the first legs: sites × pivots. -/
def LayerBox.sites (B : LayerBox) : BelowHalf.Meet.Shape := full B.x0 B.x1 B.p0 B.p1

/-- The axes of the second legs: pivots × terminals. -/
def LayerBox.ends (B : LayerBox) : BelowHalf.Meet.Shape := full B.p0 B.p1 B.z0 B.z1

/-- The four legs of a layer: `A(x,p)`, `C(p,j)` at the requested date, `A⁰`, `C⁰` at the reference. Only for statements. -/
structure Legs where
  (A C A0 C0 : ℤ → ℤ → ℤ)

/-- A group.  `ι`: names of the layers.  `vis`: the layers of the cells that are incident to a requested terminal ("visited"), with repetitions of equal layers and empty layers. -/
structure Group (ι : Type) where
  /-- sites `[d, e]` -/
  (d e : ℤ)
  /-- number of requests -/
  b : ℤ
  /-- terminal of a request -/
  j : ℤ → ℤ
  /-- the supplied site interval `[dl i, dh i]` of a request -/
  (dl dh : ℤ → ℤ)
  /-- inputs at the requested date, old inputs, transfer at the requested date -/
  (f fh T : ℤ → ℤ → ℤ)
  box : ι → LayerBox
  leg : ι → Legs
  /-- the high cell of a layer -/
  cell : ι → ℕ
  vis : List ι
  /-- `(x, j)` belongs to one of the other terms -/
  oth : ℤ → ℤ → Prop

namespace Group

variable {ι : Type} (G : Group ι)

/-- What the request `i` maximizes over the site `x`: `ω_i(x) + T(x, j_i)`. -/
def goal (i x : ℤ) : ℤ := G.f i x + G.T x (G.j i)

/-- `O_i = G_i(j_i)`, the target. -/
def O (i : ℤ) : ℤ := mx G.d G.e (G.goal i)

/-- `x` is the true least winning site of the request `i`. -/
def Win (i x : ℤ) : Prop := First G.d G.e (G.goal i) x

/-- `W_i(p) = max_{x ∈ X} (ω̂_i(x) + A⁰(x,p))` -/
def W (c : ι) (i p : ℤ) : ℤ := mx (G.box c).x0 (G.box c).x1 fun x => G.fh i x + (G.leg c).A0 x p

/-- `V_i(p) = max_{x ∈ X} (ω_i(x) + A(x,p))` -/
def V (c : ι) (i p : ℤ) : ℤ := mx (G.box c).x0 (G.box c).x1 fun x => G.f i x + (G.leg c).A x p

/-- `K_i(p) = W_i(p) + C⁰(p, j_i)`: the old search of the request. -/
def K (c : ι) (i p : ℤ) : ℤ := G.W c i p + (G.leg c).C0 p (G.j i)

/-- `g_i(p) = t_i(p) + E_i(p)`: the whole change of the offer.  It is used **only for analysis**. -/
def g (c : ι) (i p : ℤ) : ℤ := G.V c i p - G.W c i p + ((G.leg c).C p (G.j i) - (G.leg c).C0 p (G.j i))

/-- `R_i(p) = max_{x ∈ S} (ω̂_i(x) + A⁰(x,p))` for `S = [s0, s1]` -/
def R (c : ι) (i s0 s1 p : ℤ) : ℤ := mx s0 s1 fun x => G.fh i x + (G.leg c).A0 x p

/-- `C*_i(p) = max_{x ∈ S} (ω_i(x) + A(x,p))` for `S = [s0, s1]` -/
def B (c : ι) (i s0 s1 p : ℤ) : ℤ := mx s0 s1 fun x => G.f i x + (G.leg c).A x p

/-- `Y = C*_i - R_i + E_i`: the part of `θ` that is known by runs. -/
def Y (c : ι) (i s0 s1 p : ℤ) : ℤ := G.B c i s0 s1 p - G.R c i s0 s1 p + ((G.leg c).C p (G.j i) - (G.leg c).C0 p (G.j i))

/-- The pair of the request `i` with the site `x` lies in the cell of the layer. -/
def In (c : ι) (i x : ℤ) : Prop := (G.box c).x0 ≤ x ∧ x ≤ (G.box c).x1 ∧ (G.box c).z0 ≤ G.j i ∧ G.j i ≤ (G.box c).z1

/-- `p` is a **contact** of the layer for the site `x` and the request `i`: `A(x,p) + C(p,j_i) = T(x,j_i)`. -/
def Contact (c : ι) (i x p : ℤ) : Prop := (G.box c).p0 ≤ p ∧ p ≤ (G.box c).p1 ∧ (G.leg c).A x p + (G.leg c).C p (G.j i) = G.T x (G.j i)

/-- The first contact. -/
def First (c : ι) (i x p : ℤ) : Prop := G.Contact c i x p ∧ ∀ p', G.Contact c i x p' → p ≤ p'

/-- **What is assumed of the matrices and the cells** (H, "Statement").  `t`: every requested terminal is incident to at most `t` layers. -/
structure Ok (t : ℕ) : Prop where
  sites : G.d ≤ G.e
  ends : ∀ i i', 0 ≤ i → i ≤ i' → i' < G.b → G.j i ≤ G.j i'
  /-- the weights have increasing differences, at both dates -/
  f : Rising (full 0 (G.b - 1) G.d G.e) G.f
  fh : Rising (full 0 (G.b - 1) G.d G.e) G.fh
  /-- so has the transfer, at the requested terminals -/
  T : Rising (full 0 (G.b - 1) G.d G.e) fun i x => G.T x (G.j i)
  /-- and the legs, at both dates -/
  first : ∀ c ∈ G.vis, Rising (G.box c).sites (G.leg c).A ∧ Rising (G.box c).sites (G.leg c).A0
  second : ∀ c ∈ G.vis, Rising (G.box c).ends (G.leg c).C ∧ Rising (G.box c).ends (G.leg c).C0
  /-- "one is given a closed site interval containing this least winner" -/
  given : ∀ i x, 0 ≤ i → i < G.b → G.Win i x → G.dl i ≤ x ∧ x ≤ G.dh i
  cellX : ∀ c ∈ G.vis, G.d ≤ (G.box c).x0 ∧ (G.box c).x0 ≤ (G.box c).x1 ∧ (G.box c).x1 ≤ G.e
  same : ∀ c ∈ G.vis, ∀ c' ∈ G.vis, G.cell c = G.cell c' → (G.box c).x0 = (G.box c').x0 ∧ (G.box c).x1 = (G.box c').x1 ∧ (G.box c).z0 = (G.box c').z0 ∧ (G.box c).z1 = (G.box c').z1
  /-- "a feasible offer concatenates at a vertex and an ineligible one loses by the extension" -/
  below : ∀ c ∈ G.vis, ∀ i x p, G.In c i x → (G.box c).p0 ≤ p → p ≤ (G.box c).p1 → (G.leg c).A x p + (G.leg c).C p (G.j i) ≤ G.T x (G.j i)
  /-- `[a, e)` are the requests with terminal in `Z`, and there is one -/
  range : ∀ c ∈ G.vis, 0 ≤ (G.box c).a ∧ (G.box c).a < (G.box c).e ∧ (G.box c).e ≤ G.b ∧ ∀ i, 0 ≤ i → i < G.b → ((G.box c).a ≤ i ∧ i < (G.box c).e ↔ (G.box c).z0 ≤ G.j i ∧ G.j i ≤ (G.box c).z1)
  nodup : G.vis.Nodup
  incident : ∀ i, 0 ≤ i → i < G.b → (G.vis.filter fun c => (G.box c).a ≤ i ∧ i < (G.box c).e).length ≤ t

open Classical in
/-- **Coverage**, with integers: a requested pair with a winning site lies in another term, or in a high cell.  For the pairs of the least winners that lie in a cell, at most `miss` of its layers have no contact, and `(D+1)·miss` is less than the number of its layers.
(H: "each actual pair has a contact in at least `1-η` of the layers", "`(2+⌈log₂(1+b₀)⌉)η < 1`".) -/
structure Dense (D miss : ℕ) : Prop where
  covered : ∀ i x, 0 ≤ i → i < G.b → G.Win i x → G.oth x (G.j i) ∨ ∃ c ∈ G.vis, G.In c i x
  few : ∀ i x, 0 ≤ i → i < G.b → G.Win i x → ∀ c ∈ G.vis, G.In c i x → (G.vis.filter fun c' => G.cell c' = G.cell c ∧ ¬∃ p, G.Contact c' i x p).length ≤ miss
  many : ∀ c ∈ G.vis, (D + 1) * miss < (G.vis.filter fun c' => G.cell c' = G.cell c).length

/-- An interval `[lo, hi]` of pivots for a request. -/
structure Strip where
  (i lo hi : ℤ)

/-- Strips of one layer that are **ordered** in the request and in the pivots; repetitions and common ends are allowed. -/
def Strips (c : ι) (L : List Strip) : Prop :=
  L.Pairwise (fun l l' => l.i ≤ l'.i ∧ l.hi ≤ l'.lo) ∧ ∀ l ∈ L, 0 ≤ l.i ∧ l.i < G.b ∧ (G.box c).z0 ≤ G.j l.i ∧ G.j l.i ≤ (G.box c).z1 ∧ (G.box c).p0 ≤ l.lo ∧ l.lo ≤ l.hi ∧ l.hi ≤ (G.box c).p1

end Group

/-- A box `S × P = [s0,s1] × [lo,hi]` of a layer for a request. -/
structure Ask (ι : Type) where
  c : ι
  (i s0 s1 lo hi : ℤ)

/-- The boxes of one depth: **for each layer** they are ordered in the request, in the sites and in the pivots; `S` is a part of the supplied interval and of `X`. -/
def Group.Asks {ι : Type} (G : Group ι) (qs : List (Ask ι)) : Prop :=
  qs.Pairwise (fun q q' => q.c = q'.c → q.i ≤ q'.i ∧ q.s1 ≤ q'.s0 ∧ q.hi ≤ q'.lo) ∧
    ∀ q ∈ qs, q.c ∈ G.vis ∧ 0 ≤ q.i ∧ q.i < G.b ∧ (G.box q.c).z0 ≤ G.j q.i ∧ G.j q.i ≤ (G.box q.c).z1 ∧ G.dl q.i ≤ q.s0 ∧ (G.box q.c).x0 ≤ q.s0 ∧ q.s0 ≤ q.s1 ∧ q.s1 ≤ G.dh q.i ∧ q.s1 ≤ (G.box q.c).x1 ∧
      (G.box q.c).p0 ≤ q.lo ∧ q.lo ≤ q.hi ∧ q.hi ≤ (G.box q.c).p1

/-- **The two budgets** of every layer, for the sums over ordered lists.  `A c` bounds the oscillations of `g`, `v c` the internal variations of `Y`.  `HMasks.lean` proves them from the masks: `A = 2k_c + 4c_c`, `v = 2h_c + 4c_c`. -/
structure Group.Budget {ι : Type} (G : Group ι) (A v : ι → ℕ) : Prop where
  osc : ∀ c ∈ G.vis, ∀ L, G.Strips c L → (L.map fun l => osc l.lo l.hi (G.g c l.i)).sum ≤ A c
  var : ∀ c ∈ G.vis, ∀ qs, G.Asks qs → (∀ q ∈ qs, q.c = c) → sumL qs (fun q => vary (G.Y c q.i q.s0 q.s1) q.lo q.hi) ≤ v c

end RangeLIS.Curve.High
