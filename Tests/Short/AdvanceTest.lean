import RangeLIS.Short.AdvanceMove

/-!
# Short proof: the programs against brute force

Random slabs, sources and cuts; terms from a random tree of heights, high terms with random layers.  lem:group-intervals is computed by brute force here.  After the birth, the cold start and each advance all answers of the desk and of the finished helper are compared with longest chains.
-/

set_option autoImplicit false

namespace RangeLIS.Short.AdvanceTest

open RangeLIS.Curve
open RangeLIS.Curve.Ind (Place)

abbrev Pt := ℤ × ℤ
abbrev R := StateM ℕ
def rnd (m : ℕ) : R ℕ := do modifyThe ℕ fun g => (g * 6364136223846793005 + 1442695040888963407) % 2 ^ 64; return ((← getThe ℕ) / 2 ^ 24) % max m 1

/-- Longest chain of points `c` with `u < c ≤ v`; `Z` in the order of the slots. -/
def ch (Z : List Pt) (u v : Pt) : ℤ :=
  let Z := Z.filter fun c => decide (u.1 < c.1 ∧ u.2 < c.2 ∧ c.1 ≤ v.1 ∧ c.2 ≤ v.2)
  let D := Z.foldl (fun (D : List (ℤ × ℤ)) c => (c.2, 1 + D.foldl (fun m e => if e.1 < c.2 then max m e.2 else m) 0) :: D) []
  D.foldl (fun m e => max m e.2) 0

def om : ℤ := Om 12
def tr (Z : List Pt) (a b x z : ℤ) : ℤ := if x ≤ z then ch Z (a, x) (b, z) else -om * (x - z)
def leg (Z : List Pt) (b : ℤ) (v : Pt) (z : ℤ) : ℤ := if v.2 ≤ z then ch Z v (b, z) else -om * (v.2 - z)
def fleg (Z : List Pt) (a : ℤ) (v : Pt) (x : ℤ) : ℤ := if x ≤ v.2 then ch Z (a, x) v else -om * (x - v.2)

/-- A matrix as a table, so that nothing is computed twice. -/
def table (r0 r1 c0 c1 : ℤ) (f : ℤ → ℤ → ℤ) : ℤ → ℤ → ℤ :=
  let w := (c1 - c0 + 1).toNat
  let A := ((List.range (r1 - r0 + 1).toNat).map fun i => ((List.range w).map fun j => f (r0 + i) (c0 + j)).toArray).toArray
  fun i j => if r0 ≤ i ∧ i ≤ r1 ∧ c0 ≤ j ∧ j ≤ c1 then (A.getD (i - r0).toNat #[]).getD (j - c0).toNat 0 else 777777

def exact (D : ℤ → ℤ → ℤ) : BoxTest := fun b =>
  let v := D b.r₁ b.c₁
  return if (List.range (b.r₂ - b.r₁ + 1).toNat).all (fun i => (List.range (b.c₂ - b.c₁ + 1).toNat).all fun j => D (b.r₁ + i) (b.c₁ + j) == v) then some v else none

/-- A finished helper. -/
def side (r0 r1 c0 c1 : ℤ) (f g : ℤ → ℤ → ℤ) : Side :=
  let A := table r0 r1 c0 c1 f
  let B := table r0 r1 c0 c1 g
  let D := fun i j => B i j - A i j
  ⟨fun i j => return A i j, fun i j => return B i j, ⟨fun L => return L.map fun x => D x.1 x.2, fun L => L.mapM (exact D)⟩, exact D⟩

/-- The terms: node `lo … hi`; layers as lists of pivots. -/
inductive Shp | ord (leaf : Bool) (t : Pass.Term) | high (t : Pass.Term) (ls : List (List Pt))

def pivots (Z : List Pt) (a b : ℤ) (t : Pass.Term) : R (List Pt) := do
  let mut l : List Pt := []
  let mut s := b
  for y in List.range (t.C₁ - t.X₀).toNat do
    let h := t.X₀ + 1 + y
    if (← rnd 3) = 0 then
      match Z.find? fun c => c.2 = h with
      | some c => if c.1 < s then l := l ++ [c]; s := c.1
      | none => pure ()
  let _ := a
  return l

def shapes (Z : List Pt) (a b : ℤ) : ℕ → ℤ → ℤ → R (List Shp)
  | 0, lo, hi => return [.ord true ⟨lo, hi, lo, hi⟩]
  | e + 1, lo, hi => do
    if hi - lo ≤ 1 ∨ (← rnd 4) = 0 then return [.ord true ⟨lo, hi, lo, hi⟩]
    let m := lo + 1 + (← rnd (hi - lo).toNat)
    let t : Pass.Term := ⟨lo, m - 1, m, hi⟩
    let c ← if (← rnd 2) = 0 then pure (Shp.ord false t) else do
      let l₁ ← pivots Z a b t
      let l₂ ← pivots Z a b t
      pure (Shp.high t [l₁, l₂])
    return c :: ((← shapes Z a b e lo (m - 1)) ++ (← shapes Z a b e m hi))

def Shp.box : Shp → Pass.Term | .ord _ t => t | .high t _ => t

def sideT (Z Z' : List Pt) (a b : ℤ) (t : Pass.Term) : Side := side t.X₀ t.X₁ t.C₀ t.C₁ (tr Z a b) (tr Z' a b)

/-- The view of a term between the points `Z` and `Z'` of the slab. -/
def Shp.view (Z Z' : List Pt) (a b : ℤ) (s : Shp) : TermView :=
  let t := s.box
  let rows := ((List.range (t.X₁ - t.X₀ + 1).toNat).map fun i => t.X₀ + (i : ℤ)).filter fun x => x = t.X₁ || Z.any fun c => c.2 == x + 1
  match s with
  | .ord l _ => ⟨t, l, .ord (sideT Z Z' a b t), rows, 1, 100⟩
  | .high _ ls => ⟨t, false, .high (ls.map fun ps =>
      let A := ps.toArray
      let mk := fun p : ℤ => A.getD (p - 1).toNat (0, 0)
      ⟨A, side t.X₀ t.X₁ 1 A.size (fun x p => fleg Z a (mk p) x) (fun x p => fleg Z' a (mk p) x), side 1 A.size t.C₀ t.C₁ (fun p z => leg Z b (mk p) z) (fun p z => leg Z' b (mk p) z)⟩), rows, 100, 100⟩

def inSlab (a b : ℤ) (Z : List Pt) : List Pt := Z.filter fun c => decide (a < c.1 ∧ c.1 ≤ b)

/-- The view of a group; numbers of terms are `7 q + 3`; `ch`: heights of the events. -/
def gview (Z Z' : List Pt) (a b : ℤ) (ev : List ℤ) (ss : List Shp) (legs : Side) : GView :=
  let Z := inSlab a b Z
  let Z' := inSlab a b Z'
  let V := (ss.map (Shp.view Z Z' a b)).toArray
  let ids := fun (q : TermView → Bool) => ((List.range V.size).filter fun j => match V[j]? with | some τ => q τ | none => false).map (7 * · + 3)
  ⟨return ids fun _ => true, fun j => return if j % 7 = 3 then V[j / 7]? else none, fun z => return ids fun τ => decide (τ.box.C₀ ≤ z ∧ z ≤ τ.box.C₁), fun x => return ids fun τ => decide (τ.box.X₀ ≤ x ∧ x ≤ τ.box.X₁),
    return ids fun τ => ev.any fun h => decide (τ.box.X₀ < h ∧ h ≤ τ.box.C₁), legs⟩

/-- lem:group-intervals by brute force, from the old profiles, the runs, and the present scores of the slab. -/
def brute (T : ℕ → ℤ → ℤ → ℤ) : Intervals := fun Y qs => return qs.map fun q =>
  let xs := (List.range (Y.e - Y.d + 1).toNat).map fun i => Y.d + (i : ℤ)
  let F := (xs.map fun x => (Y.K.prof (Y.f - 1) q.i x).val + ((q.runs.find? fun r => decide (r.1 ≤ x ∧ x ≤ r.2.1)).map fun r => r.2.2).getD 0).toArray
  let g := fun z => xs.foldl (fun m x => max m (F.getD (x - Y.d).toNat 0 + T Y.f x z)) (-10 ^ 12)
  let D := xs.map fun z => (z, g z - (Y.K.prof Y.f q.i z).val)
  (D.foldl (fun (L : List Piece) x => match L with
    | r :: L => if r.2.2 = x.2 then (r.1, x.1, r.2.2) :: L else (x.1, x.1, x.2) :: r :: L
    | [] => [(x.1, x.1, x.2)]) []).reverse

/-- Largest value with the least and the greatest place. -/
def best (lo hi : ℤ) (f : ℤ → ℤ) : ℤ × ℤ × ℤ :=
  (List.range (hi - lo + 1).toNat).foldl (fun m i => let x := lo + (i : ℤ); let v := f x; if v > m.1 then (v, x, x) else if v = m.1 then (v, m.2.1, x) else m) (-10 ^ 15, 0, 0)

/-- One wrong answer, printed. -/
def wrong (w : Unit → String) (b : Bool) : ℕ := if b then dbgTrace (w ()) fun _ => 1 else 0

structure Tally where
  (bad profs asks edges changed flats steps : ℕ)
deriving Repr

def irange (lo hi : ℤ) : List ℤ := (List.range (hi - lo + 1).toNat).map fun i => lo + (i : ℤ)

/-- All answers of an old state, with a shift of the weights by one, too. -/
def askAll (E : OldRow.Old AVer) (r0 r1 c0 c1 i : ℤ) (F S : ℤ → ℤ) (M : ℤ → ℤ → ℤ) : R (ℕ × ℕ) := do
  let v := (E.start i).val
  let u := r0 + (← rnd (r1 - r0 + 1).toNat)
  let w := u + (← rnd (r1 - u + 1).toNat)
  let v' := ((E.live i).shift v true u w).val
  let mut bad := 0
  let _ := S
  for z in irange c0 c1 do
    let a := ((E.live i).ask v z).val; let b := best r0 r1 fun p => F p + M p z
    bad := bad + wrong (fun _ => s!"  ask i {i} z {z} box {(r0, r1, c0, c1)} got {a} want {b} F {(irange r0 r1).map F} M {(irange r0 r1).map fun p => M p z}") (a != b)
    let a' := ((E.live i).ask v' z).val; let b' := best r0 r1 fun p => F p + (if u ≤ p ∧ p ≤ w then 1 else 0) + M p z
    bad := bad + wrong (fun _ => s!"  shifted ask i {i} z {z} by {(u, w)} got {a'} want {b'}") (a' != b')
  for p in irange r0 r1 do
    bad := bad + wrong (fun _ => s!"  weight i {i} p {p} got {(E.F i p).val} want {F p}") ((E.F i p).val != F p)
  return (bad, 2 * (c1 - c0 + 1).toNat)

end RangeLIS.Short.AdvanceTest
