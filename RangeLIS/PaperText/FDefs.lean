import Mathlib

/-!
# Definitions of the part "below" (`F*.lean`), written from the text

Sources: a section of an earlier version of the text (points, vertices, slabs, transfers, turning), a section of an earlier version of the text (chains, `ch`),
a section of an earlier version of the text (terms, spans, layers, offers, good rectangles), a section of an earlier version of the text (random numbers).
A point and a vertex are both a pair of integers `(slot, height)`.
-/

namespace RangeLIS.PaperText.Below

/-- A point `(slot, height)` or a vertex. -/
abbrev Pt := ℤ × ℤ

/-- "we write `u < v` if it holds strictly *in both* coordinates". -/
def Slt (u v : Pt) : Prop := u.1 < v.1 ∧ u.2 < v.2

@[inherit_doc] infix:50 " ≺ " => Slt

instance (u v : Pt) : Decidable (u ≺ v) := inferInstanceAs (Decidable (_ ∧ _))
instance (u v : Pt) : Decidable (u ≤ v) := inferInstanceAs (Decidable (_ ∧ _))

/-- A chain `c¹ < c² < …`, as a set of points: any two different ones are comparable. -/
def IsCh (C : Finset Pt) : Prop := ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → c ≺ c' ∨ c' ≺ c

instance (C : Finset Pt) : Decidable (IsCh C) := by unfold IsCh; infer_instance

/-- "The *length* of a set of points is the length of its longest chain". -/
def len (A : Finset Pt) : ℕ := (A.powerset.filter IsCh).sup Finset.card

/-- The points `c` of `P` with `u < c ≤ v`. -/
def btw (P : Finset Pt) (u v : Pt) : Finset Pt := P.filter fun c => u ≺ c ∧ c ≤ v

/-- `ch(u,v)`, the length of `{c ∈ P : u < c ≤ v}`.  The text uses negative values for `u ≰ v`; in the
sections of this part only pairs `u ≤ v` occur. -/
def ch (P : Finset Pt) (u v : Pt) : ℕ := len (btw P u v)

/-- The transfer `T(x,z) = ch((a,x),(b,z))` of the slab `(a,b]`. -/
def tr (P : Finset Pt) (a b x z : ℤ) : ℕ := ch P (a, x) (b, z)

/-- "At any time there is at most one point in a slot and at a height." -/
def OneEach (P : Finset Pt) : Prop := ∀ c ∈ P, ∀ c' ∈ P, (c.1 = c'.1 ∨ c.2 = c'.2) → c = c'

instance (P : Finset Pt) : Decidable (OneEach P) := by unfold OneEach; infer_instance

/-- All points lie in the grid: slots `1..X`, heights `1..n`. -/
def InGrid (X n : ℤ) (P : Finset Pt) : Prop := ∀ c ∈ P, 1 ≤ c.1 ∧ c.1 ≤ X ∧ 1 ≤ c.2 ∧ c.2 ≤ n

/-! ### Events -/

/-- An event: the point `c` appears (`ins = true`) or disappears. -/
structure Ev where
  /-- the point `c*` -/
  c : Pt
  /-- does it appear? -/
  ins : Bool

/-- The points after the event. -/
def Ev.app (e : Ev) (P : Finset Pt) : Finset Pt := if e.ins then insert e.c P else P.erase e.c

/-- The event is possible: a point that appears is new and its slot and its height are free; a point that
disappears was there. -/
def Ev.Ok (e : Ev) (P : Finset Pt) : Prop :=
  if e.ins then e.c ∉ P ∧ OneEach (insert e.c P) else e.c ∈ P

/-- The higher state `+`, with `c*`. -/
def Ev.hi (e : Ev) (P : Finset Pt) : Finset Pt := insert e.c P

/-- The lower state `-`, without `c*`. -/
def Ev.lo (e : Ev) (P : Finset Pt) : Finset Pt := P.erase e.c

/-- `+1` if the point appears and `-1` if it disappears. -/
def Ev.sgn (e : Ev) : ℤ := if e.ins then 1 else -1

/-- The points after a sequence of events. -/
def runEv (P : Finset Pt) (es : List Ev) : Finset Pt := es.foldl (fun P e => e.app P) P

/-- Every event of the sequence is possible when it comes. -/
def OkRun : Finset Pt → List Ev → Prop
  | _, [] => True
  | P, e :: es => e.Ok P ∧ OkRun (e.app P) es

/-- The point of the event lies in the slab `(a,b]` and has a height in `(x,z]`. -/
def Ev.InBox (a b x z : ℤ) (e : Ev) : Prop := a < e.c.1 ∧ e.c.1 ≤ b ∧ x < e.c.2 ∧ e.c.2 ≤ z

instance (a b x z : ℤ) : DecidablePred (Ev.InBox a b x z) := fun e =>
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-! ### Maxima of weights and scores -/

/-- The largest `w s` over the rows `s ∈ R`, and `⊥` if there is no row. -/
def maxW (R : Finset ℤ) (w : ℤ → ℤ) : WithBot ℤ := R.sup fun s => (w s : WithBot ℤ)

/-- Output of an input `ω` that begins at `l`: `g(z) = max_{l ≤ s ≤ z} (ω(s) + T(s,z))`, equation (output). -/
def out (P : Finset Pt) (a b l : ℤ) (ω : ℤ → ℤ) (z : ℤ) : WithBot ℤ :=
  maxW (Finset.Icc l z) fun s => ω s + tr P a b s z

/-- `s` is a best row at `z`. -/
def Best (P : Finset Pt) (a b l : ℤ) (ω : ℤ → ℤ) (z s : ℤ) : Prop :=
  s ∈ Finset.Icc l z ∧ out P a b l ω z = ((ω s + tr P a b s z : ℤ) : WithBot ℤ)

/-- `ω` changed by `τ` on `[y₁,y₂]`. -/
def bump (ω : ℤ → ℤ) (y₁ y₂ τ : ℤ) : ℤ → ℤ := fun s => if y₁ ≤ s ∧ s ≤ y₂ then ω s + τ else ω s

/-! ### High rectangles: ranks, layers, hits (a section of an earlier version of the text) -/

/-- The *span*: the points of the slab with heights in `(x₁,z₂]`. -/
def span (P₀ : Finset Pt) (a b x₁ z₂ : ℤ) : Finset Pt := btw P₀ (a, x₁) (b, z₂)

/-- "The *rank* of a point of the span is the length of a longest chain of points of the span, at birth,
that ends there." -/
def rank (P₀ : Finset Pt) (a b x₁ z₂ : ℤ) (p : Pt) : ℕ :=
  ((span P₀ a b x₁ z₂).powerset.filter fun C => IsCh C ∧ p ∈ C ∧ ∀ c ∈ C, c ≤ p).sup Finset.card

/-- The points of the span with the rank `ρ`; none "if there are more than `256 m_* / Λ` of them". -/
def layerAt (P₀ : Finset Pt) (a b x₁ z₂ : ℤ) (ρ : ℕ) : Finset Pt :=
  let L := (span P₀ a b x₁ z₂).filter fun p => rank P₀ a b x₁ z₂ p = ρ
  if L.card * tr P₀ a b x₁ z₂ ≤ 256 * (span P₀ a b x₁ z₂).card then L else ∅

/-- The layer that the random number `χ` selects: the rank `1 + (χ mod Λ)`. -/
def layer (P₀ : Finset Pt) (a b x₁ z₂ : ℤ) (χ : ℕ) : Finset Pt :=
  layerAt P₀ a b x₁ z₂ (1 + χ % tr P₀ a b x₁ z₂)

/-- The *offer* of `p` for the pair `(x,z)`, equation (offer). -/
def offer (P : Finset Pt) (a b x z : ℤ) (p : Pt) : ℕ := ch P (a, x) p + ch P p (b, z)

/-- "A layer *hits* the pair if its best offer is `T(x,z)`"; the pivots that make an offer are those with
`x ≤ p₂ ≤ z`.  (No offer is larger than `T(x,z)`, see `offer_le`.) -/
def Hits (P : Finset Pt) (a b : ℤ) (L : Finset Pt) (x z : ℤ) : Prop :=
  ∃ p ∈ L, x ≤ p.2 ∧ p.2 ≤ z ∧ offer P a b x z p = tr P a b x z

instance (P : Finset Pt) (a b : ℤ) (L : Finset Pt) (x z : ℤ) : Decidable (Hits P a b L x z) := by
  unfold Hits; infer_instance

/-- How many of the `Q` layers do not hit the pair. -/
def misses {Q : ℕ} (χ : Fin Q → ℕ) (P₀ P : Finset Pt) (a b x₁ z₂ x z : ℤ) : ℕ :=
  (Finset.univ.filter fun q => ¬ Hits P a b (layer P₀ a b x₁ z₂ (χ q)) x z).card

/-- "each of its pairs is hit by more than `3Q/4` of its `Q` layers", for one pair. -/
def GoodPair {Q : ℕ} (χ : Fin Q → ℕ) (P₀ P : Finset Pt) (a b x₁ z₂ x z : ℤ) : Prop :=
  3 * Q < 4 * (Finset.univ.filter fun q => Hits P a b (layer P₀ a b x₁ z₂ (χ q)) x z).card

/-! ### The random numbers (a section of an earlier version of the text) -/

/-- `N = 64 (n+2)`. -/
def NN (n : ℕ) : ℕ := 64 * (n + 2)
/-- `b = ⌈log₂ N⌉`. -/
def bits (n : ℕ) : ℕ := Nat.clog 2 (NN n)
/-- `Q = 8 (3B+12) b`. -/
def QQ (B n : ℕ) : ℕ := 8 * (3 * B + 12) * bits n

/-- The outcomes: `Q` random numbers with `b` bits each. -/
abbrev Omega (Q b : ℕ) := Fin Q → Fin (2 ^ b)

/-- The probability of an event when the bits are uniform and independent: the part of the outcomes. -/
noncomputable def Pr {Q b : ℕ} (A : Set (Omega Q b)) : ℝ :=
  (Nat.card A : ℝ) / (Fintype.card (Omega Q b) : ℝ)

/-- The outcome as natural numbers. -/
def num {Q b : ℕ} (χ : Omega Q b) : Fin Q → ℕ := fun q => (χ q : ℕ)

/-! ### Turning (a section of an earlier version of the text) -/

/-- "The *turned* grid has the point `(X+1-c₁, n+1-c₂)` for each point `c`." -/
def turnPt (X n : ℤ) (c : Pt) : Pt := (X + 1 - c.1, n + 1 - c.2)
/-- "A vertex `u` becomes `ū = (X-u₁, n-u₂)`." -/
def turnV (X n : ℤ) (u : Pt) : Pt := (X - u.1, n - u.2)
/-- The turned set of points. -/
def turn (X n : ℤ) (P : Finset Pt) : Finset Pt := P.image (turnPt X n)

/-! Small checks. -/

example : ch {((1 : ℤ), (3 : ℤ)), (2, 1), (3, 4)} (0, 0) (3, 4) = 2 := by decide
example : tr {((1 : ℤ), (3 : ℤ)), (2, 1), (3, 4)} 1 3 0 4 = 2 := by decide
example : tr {((1 : ℤ), (3 : ℤ)), (2, 1), (3, 4)} 1 3 1 4 = 1 := by decide
example : rank {((1 : ℤ), (3 : ℤ)), (2, 1), (3, 4)} 0 3 0 4 (3, 4) = 2 := by decide

end RangeLIS.PaperText.Below
