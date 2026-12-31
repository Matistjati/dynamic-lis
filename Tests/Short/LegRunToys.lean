import RangeLIS.Short.ClaimsCross

/-!
# Short proof, test: toys for the programs `legOf`, `lowOf`

A toy group knows its points at the last save and now, and answers by brute force; from time to time it makes terms with new names, in mid-period (as a suspension) and at saves.
A toy kit keeps the old profiles.  **It gives the wrong number `bad` if a term of a view has not been prepared.**  `toySolvers` find the present profiles from the old ones and the helpers of the parts alone, so a wrong date or a wrong part is noticed.
No costs are tested here.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Toy

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve (Screen Box Rect)
open RangeLIS.Curve.Ind (Place Seed)
open Pass (Term)

def bad : ℤ := 777777

/-- Longest increasing chain with slots in `(s, s']` and heights in `(h, h']`; `Z` by slots. -/
def lis (Z : List PaperText.Below.Pt) (s h s' h' : ℤ) : ℤ := Id.run do
  let mut best : List (ℤ × ℤ) := []
  let mut r : ℤ := 0
  for c in Z do
    if s < c.1 ∧ c.1 ≤ s' ∧ h < c.2 ∧ c.2 ≤ h' then
      let m := best.foldl (fun m x => if x.1 < c.2 then max m x.2 else m) 0 + 1
      best := (c.2, m) :: best
      r := max r m
  return r

def tr (n : ℕ) (Z : List PaperText.Below.Pt) (a b x z : ℤ) : ℤ := if x ≤ z then lis Z a x b z else -Om n * (x - z)
def leg (n : ℕ) (Z : List PaperText.Below.Pt) (b : ℤ) (v : PaperText.Below.Pt) (z : ℤ) : ℤ := if v.2 ≤ z then lis Z v.1 v.2 b z else -Om n * (v.2 - z)

def ints (a b : ℤ) : List ℤ := (List.range (b + 1 - a).toNat).map fun i => a + i

/-- The exact screen of a difference. -/
def exactTest (D : ℤ → ℤ → ℤ) (b : Box) : Option ℤ :=
  let c := D b.r₁ b.c₁
  if (ints b.r₁ b.r₂).all fun p => (ints b.c₁ b.c₂).all fun j => D p j == c then some c else none
def exact (D : ℤ → ℤ → ℤ) : Screen := ⟨fun l => return l.map fun x => D x.1 x.2, fun l => return l.map (exactTest D)⟩
def sideOf (A B : ℤ → ℤ → ℤ) (fin : Bool) : Side :=
  let D := fun p z => B p z - A p z
  ⟨fun p z => return A p z, fun p z => return if fin then B p z else bad, exact D, fun b => return if fin then exactTest D b else none⟩

/-! ### Groups -/

structure GSt where
  G : Given
  (old now : List PaperText.Below.Pt)
  terms : List (ℕ × Term × Bool)
  next : ℕ
  cnt : ℕ
  fin : Bool

def put (Z : List PaperText.Below.Pt) (v : Ev) : List PaperText.Below.Pt := if v.ins then (Z.filter fun c => c.1 < v.c.1) ++ v.c :: (Z.filter fun c => v.c.1 < c.1) else Z.filter fun c => c != v.c

/-- The leaves and crossings of `[d, e]`, cut at some heights. -/
def cutTerms (j : ℕ) (d e : ℤ) : ℕ → List (ℕ × Term × Bool)
  | 0 => [(j, ⟨d, e, d, e⟩, true)]
  | f + 1 => if e ≤ d then [(j, ⟨d, e, d, e⟩, true)] else
    let μ := (d + e + 1) / 2
    let l := cutTerms (j + 1) d (μ - 1) f
    let r := cutTerms (j + 1 + l.length) μ e f
    (j, ⟨d, μ - 1, μ, e⟩, false) :: (l ++ r)

def gView (s : GSt) : GView :=
  let I := s.G.I
  let n := s.G.sd.n
  let some? := fun (p : ℕ × Term × Bool → Bool) => (s.terms.filter p).map Prod.fst
  let leg' := fun (Z : List PaperText.Below.Pt) (i z : ℤ) => leg n Z I.b (s.G.src.getD (i - s.G.i₀).toNat (0, 0)) z
  ⟨return some? fun _ => true,
   fun j => return (s.terms.find? fun t => t.1 = j).map fun t => ⟨t.2.1, t.2.2, .ord (sideOf (tr n s.old I.a I.b) (tr n s.now I.a I.b) s.fin), [], 1, 0⟩,
   fun z => return some? fun t => decide (t.2.1.C₀ ≤ z ∧ z ≤ t.2.1.C₁),
   fun x => return some? fun t => decide (t.2.1.X₀ ≤ x ∧ x ≤ t.2.1.X₁),
   return some? fun _ => true, sideOf (leg' s.old) (leg' s.now) s.fin⟩

def toyGroup : GMaker where
  State := GSt
  birth G := return ⟨G, G.Z, G.Z, cutTerms 0 G.I.d G.I.e 1, 3, 0, false⟩
  act s _ c := match c with
    | .event v =>
      let s := { s with now := put s.now v, cnt := s.cnt + 1, fin := false }
      if s.cnt % 3 = 0 then match s.terms with
        | t :: l => return ({ s with terms := (s.next, t.2) :: l, next := s.next + 1 }, [s.next])
        | [] => return (s, [])
      else return (s, [])
    | .finish => return ({ s with fin := true }, [])
    | .renew =>
      let s := { s with old := s.now, fin := false }
      if s.cnt % 2 = 0 then
        let t := cutTerms s.next s.G.I.d s.G.I.e (s.cnt / 2 % 3)
        return ({ s with terms := t, next := s.next + t.length }, t.map Prod.fst)
      else return (s, [])
  view := gView

/-! ### Profiles from the parts -/

def maxL : List ℤ → ℤ
  | [] => -bad * bad
  | [x] => x
  | x :: l => max x (maxL l)

/-- `max_x (F x + T_f(x,z))` over all terms of a view, with a reader of the scores. -/
def pass (d e : ℤ) (V : GView) (r : Side → ℤ → ℤ → ℤ) (F : ℤ → ℤ) (z : ℤ) : ℤ :=
  maxL <| (V.ends z).val.map fun j => match (V.term j).val with
    | some ⟨t, _, .ord s, _, _, _⟩ => maxL <| ((ints d e).filter fun x => decide (t.X₀ ≤ x ∧ x ≤ t.X₁)).map fun x => F x + r s x z
    | _ => bad

def nowOf (s : Side) (x z : ℤ) : ℤ := (s.old x z).val + ((s.diff.points [(x, z)]).val.headD bad)

/-- The profiles at the cuts `0 … t` as tables, for one name. -/
def profiles (C : CalcData) (d e : ℤ) (X : Parts) (r : Side → ℤ → ℤ → ℤ) (i : ℤ) : List (List ℤ) :=
  (List.range (C.t + 1)).foldl (fun l f =>
    let row := if i < C.fst f then [] else
      if f = 0 ∨ i < C.fst (f - 1) then (ints d e).map (r (X.enter f) i)
      else let p := l.getLast?.getD []; (ints d e).map (pass d e (X.group f) r fun x => p.getD (x - d).toNat bad)
    l ++ [row]) []

/-- The table of one cut. -/
structure KSt where
  C : CalcData
  (d e : ℤ)
  /-- for each name (from `fst t` on) the profiles at all cuts -/
  tab : List (List (List ℤ))
  ready : List (ℕ × ℕ)
  before : List (List (List ℤ))

def look (C : CalcData) (d : ℤ) (T : List (List (List ℤ))) (f : ℕ) (i z : ℤ) : ℤ := ((T.getD (i - C.fst C.t).toNat []).getD f []).getD (z - d).toNat bad

def isReady (C : CalcData) (ready : List (ℕ × ℕ)) (G : ℕ → GView) : Bool := (List.range C.t).all fun f => (G (f + 1)).all.val.all fun j => ready.contains (f + 1, j)

/-- A desk of which only the profiles are used. -/
def toyDesk (s : KSt) (G : ℕ → GView) : Desk Unit :=
  let ok := isReady s.C s.ready G
  let o : OldRow.Old Unit := ⟨fun _ => ⟨fun _ _ => return (0, 0), fun _ _ _ _ => return ()⟩, fun _ => return (), fun _ _ => return 0, fun _ _ => return 0⟩
  ⟨fun f i z => return if ok then look s.C s.d s.tab f i z else bad, fun _ _ => o, fun _ _ _ => o, fun _ _ _ => o, fun _ _ _ _ _ _ _ => return (0, 0)⟩

def names (C : CalcData) : List ℤ := ints (C.fst C.t) C.i₁

def toyLegKit : LegKit where
  St := KSt
  τ := Unit
  desk := toyDesk
  birth n _ C I Z src i₀ := return ⟨C, I.d, I.e, (names C).map fun i => (List.range (C.t + 1)).map fun f => if i < C.fst f then [] else
    (ints I.d I.e).map fun z => leg n Z (C.cut f) (src.getD (i - i₀).toNat (0, 0)) z, [], []⟩
  cold _ s _ _ f j _ := return { s with ready := (f, j) :: s.ready }
  advance _ s C I X _ :=
    let ok := isReady C s.ready X.group
    return { s with tab := (names C).map (profiles C I.d I.e X fun s x z => if ok then (s.new x z).val else bad), before := s.tab }
  last s := sideOf (look s.C s.d s.before s.C.t) (look s.C s.d s.tab s.C.t) true

def toySolvers : Solvers where
  screen _ C d e K X _ :=
    let T := (names C).map (profiles C d e X nowOf)
    exact fun i z => look C d T C.t i z - (K.prof C.t i z).val
  input n _ _ μ Q _ :=
    let D := fun x : ℤ => (Q.points [(0, n - min x μ)]).val.headD bad
    return exact fun i x => if i ≤ x then 0 else D i - D x

def toyLowKit : LowKit where
  St := KSt
  τ := Unit
  desk := toyDesk
  sweep _ C I μ dv G :=
    let inp : Side := sideOf (fun i x => min 0 ((dv (min i μ)).val - (dv (min x μ)).val)) (fun _ _ => bad) false
    let X : Parts := ⟨G, fun _ => inp⟩
    return ⟨C, I.d, I.e, (names C).map (profiles C I.d I.e X fun s x z => (s.old x z).val), (List.range C.t).flatMap fun f => (G (f + 1)).all.val.map fun j => (f + 1, j), []⟩
  cold _ s _ _ f j _ := return { s with ready := (f, j) :: s.ready }
  read s i z := return look s.C s.d s.tab s.C.t i z
  rects s := (ints s.d (s.C.i₁ - 1)).flatMap fun i => (ints s.C.i₁ s.e).map fun z => ((⟨i, i, z, z⟩ : Box), look s.C s.d s.tab s.C.t i z)

end RangeLIS.Short.Toy
