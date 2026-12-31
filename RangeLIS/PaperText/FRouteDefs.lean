import RangeLIS.PaperText.FWave

/-!
# Routes (a section of an earlier version of the text, "Any division into pieces"): the data, the procedure `Route`

A slab `(a,a']` is a pair `(a,a')`.  A route keeps, for each slab that is a piece of some path, the points at the birth of
its present copy and the number of events in it since then; for each source the versions of its inputs in the pieces of
its path, and its profile at the last cut `X`.
-/

namespace RangeLIS.PaperText.Below
open Finset

/-- The profile `ψ_v(a;s) = ch(v,(a,s))`. -/
def prof (P : Finset Pt) (v : Pt) (a s : ℤ) : ℤ := ch P v (a, s)

/-- The sources: "vertices in different slots, with heights in the range.  They form an antichain and are listed by
increasing heights, so from south-east to north-west".  In words: a later source is not lower, and it is further west.
(If the text means different heights, `sources_of` gives this; sources of the same height are also allowed here.) -/
structure Sources (r : ℕ) (v : Fin r → Pt) : Prop where
  heights : ∀ i i', i ≤ i' → (v i).2 ≤ (v i').2
  west : ∀ i i', i < i' → (v i').1 < (v i).1

theorem sources_of {r : ℕ} {v : Fin r → Pt} (slots : ∀ i i', i ≠ i' → (v i).1 ≠ (v i').1)
    (anti : ∀ i i', ¬ v i ≺ v i') (inc : ∀ i i', i < i' → (v i).2 < (v i').2) : Sources r v where
  heights i i' h := by
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (inc _ _ h).le
  west i i' h := by
    by_contra hn
    exact anti i i' ⟨lt_of_le_of_ne (not_lt.1 hn) (slots i i' h.ne), inc _ _ h⟩

theorem Sources.anti {r : ℕ} {v : Fin r → Pt} (h : Sources r v) (i i' : Fin r) : ¬ v i ≺ v i' := by
  rintro ⟨h1, h2⟩
  rcases lt_trichotomy i i' with c | rfl | c
  · exact absurd (h.west _ _ c) (not_lt.2 h1.le)
  · exact lt_irrefl _ h1
  · exact absurd (h.heights _ _ c.le) (not_le.2 h2)

/-- What a route is given: range, last slot, the size `S`, the sources and their paths. -/
structure RouteData (r : ℕ) where
  xm : ℤ
  xp : ℤ
  X : ℤ
  S : ℕ
  v : Fin r → Pt
  path : Fin r → List (ℤ × ℤ)

/-- "A *path*: a sequence of adjacent pieces that covers exactly the slots `v₁+1,…,X`", with pieces "of at most `S²`
slots". -/
def PathOk (S : ℕ) (X : ℤ) : ℤ → List (ℤ × ℤ) → Prop
  | a, [] => a = X
  | a, L :: Ls => L.1 = a ∧ L.1 < L.2 ∧ L.2 - L.1 ≤ (S : ℤ) ^ 2 ∧ PathOk S X L.2 Ls

namespace RouteData
variable {r : ℕ}

structure Ok (D : RouteData r) : Prop where
  size : 1 ≤ D.S
  few : r ≤ D.S
  range : D.xm ≤ D.xp
  sources : Sources r D.v
  inside : ∀ i, D.xm ≤ (D.v i).2 ∧ (D.v i).2 ≤ D.xp
  paths : ∀ i, PathOk D.S D.X (D.v i).1 (D.path i)

/-- Is the slab a piece of the route? -/
def isPiece (D : RouteData r) (L : ℤ × ℤ) : Prop := ∃ i, L ∈ D.path i

end RouteData

/-- What `Route` keeps.  `built` counts how often a piece was built again. -/
structure RouteSt (r : ℕ) where
  P : Finset Pt
  birth : ℤ × ℤ → Finset Pt
  age : ℤ × ℤ → ℕ
  built : ℤ × ℤ → ℕ
  store : Fin r → List (ℤ → ℤ)
  last : Fin r → ℤ → ℤ

namespace RouteData
variable {r Q : ℕ} (D : RouteData r) (χ : Fin Q → ℕ)

/-- The present copy of a piece. -/
def piece (birth : ℤ × ℤ → Finset Pt) (L : ℤ × ℤ) : Piece :=
  { a := L.1, b := L.2, xm := D.xm, xp := D.xp, P₀ := birth L, S := D.S }

/-- The pieces of a path with the versions of the inputs. -/
def chain (birth : ℤ × ℤ → Finset Pt) (i : Fin r) (vs : List (ℤ → ℤ)) : Chain := ((D.path i).map (D.piece birth)).zip vs

/-- The birth of the route: "The values at the birth of the route" are the true profiles. -/
def start (P : Finset Pt) : RouteSt r where
  P := P
  birth _ := P
  age _ := 0
  built _ := 0
  store i := (D.path i).map fun L => prof P (D.v i) L.1
  last i := prof P (D.v i) D.X

/-- The event concerns the slab. -/
def meets (e : Ev) (L : ℤ × ℤ) : Prop := L.1 < e.c.1 ∧ e.c.1 ≤ L.2
instance (e : Ev) (L : ℤ × ℤ) : Decidable (meets e L) := inferInstanceAs (Decidable (_ ∧ _))

/-- The point has a height of the range: "Only points with heights in `(x₋,x₊]` belong to the route." -/
def inRange (e : Ev) : Prop := D.xm < e.c.2 ∧ e.c.2 ≤ D.xp
instance (e : Ev) : Decidable (D.inRange e) := inferInstanceAs (Decidable (_ ∧ _))

/-- The work for one source: the new versions, the interval on which the profile at `X` changes, and the number of
piece operations.  For a source in the slot of `c*` or to the right of it no piece of the path contains the slot, and
`event` changes nothing. -/
def work (st : RouteSt r) (e : Ev) (i : Fin r) : Chain × Finset ℤ × ℕ :=
  event χ (D.v i).2 (e.ticket st.P) (D.chain st.birth i (st.store i))

/-- The procedure `Route(c*,±)`.  Last line: "for each piece of the first line that has had `S` events since its birth:
build it again for the present points and profiles". -/
def step (st : RouteSt r) (e : Ev) : RouteSt r :=
  if D.inRange e then
    { P := e.app st.P
      birth := fun L => if meets e L ∧ st.age L + 1 = D.S then e.app st.P else st.birth L
      age := fun L => if meets e L then (if st.age L + 1 = D.S then 0 else st.age L + 1) else st.age L
      built := fun L => if meets e L ∧ st.age L + 1 = D.S then st.built L + 1 else st.built L
      store := fun i => (D.work χ st e i).1.map Prod.snd
      last := fun i => chg (st.last i) (D.work χ st e i).2.1 e.sgn }
  else { st with P := e.app st.P }

/-- The route after a sequence of events. -/
def run (st : RouteSt r) (es : List Ev) : RouteSt r := es.foldl (D.step χ) st

/-- The present copies of all pieces are good for the points `P`. -/
def GoodAt (st : RouteSt r) (P : Finset Pt) : Prop := ∀ i, ∀ L ∈ D.path i, (D.piece st.birth L).Good χ P

/-- "all high rectangles of the pieces are good at all dates": at each date the copies that are in use are good for the
points of this date; the copies that receive an event are used before and after it. -/
def AllGood : RouteSt r → List Ev → Prop
  | st, [] => D.GoodAt χ st st.P
  | st, e :: es => D.GoodAt χ st st.P ∧ (D.inRange e → D.GoodAt χ st (e.app st.P)) ∧ AllGood (D.step χ st e) es

/-- "all profiles are right": each stored profile, at each cut of the path, and at `X`. -/
def Right (st : RouteSt r) : Prop := ∀ i,
  List.Forall₂ (fun L ω => ∀ s, (D.v i).2 ≤ s → s ≤ D.xp → ω s = (ch st.P (D.v i) (L.1, s) : ℤ)) (D.path i) (st.store i) ∧
  ∀ z, (D.v i).2 ≤ z → z ≤ D.xp → st.last i z = ch st.P (D.v i) (D.X, z)

/-- `Π_c`: "the number of pairs of a source to the left of `c` and a piece of its path that contains `c` or lies to the
right of `c`". -/
def pairs (c : ℤ) : ℕ := ∑ i ∈ univ.filter (fun i => (D.v i).1 < c), ((D.path i).filter fun L => c ≤ L.2).length

end RouteData

end RangeLIS.PaperText.Below
