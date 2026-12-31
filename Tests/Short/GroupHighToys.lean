import Tests.Short.GroupTest

/-!
# Short proof, test: high terms with real layers

A slab with its points at the save (`Z`) and now (`Z'`).  A layer is an antichain of vertices of the slab, by increasing heights; its legs are the extended scores at both dates, as tables.
`good`: the layer hits every pair of the term at both dates.  A high term has a list of base layers and, for each of its `Q` layers, the number of a base layer: so `Q = 1000` layers need only a few tables.
`HGroup.view`, `HGroup.desk`: the view and the desk of the last save, by brute force.  `truth`: the report that `Told` asks for.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp.Test

open Steps
open RangeLIS.Curve (Screen Box Piece Solver)
open RangeLIS.Short.Toy (tr leg ints bad exactTest sideOf)

abbrev Pts := List RangeLIS.PaperText.Below.Pt

/-- A table `lo ≤ x`, `1 ≤ p` or the other way round. -/
def tab2 (r₀ r₁ c₀ c₁ : ℤ) (f : ℤ → ℤ → ℤ) : ℤ → ℤ → ℤ :=
  let A := ((ints r₀ r₁).map fun r => ((ints c₀ c₁).map fun c => f r c).toArray).toArray
  fun r c => if r₀ ≤ r ∧ r ≤ r₁ ∧ c₀ ≤ c ∧ c ≤ c₁ then (A.getD (r - r₀).toNat #[]).getD (c - c₀).toNat bad else bad

structure Lay where
  ps : Pts
  (f0 f1 s0 s1 : ℤ → ℤ → ℤ)

structure HTerm where
  box : Pass.Term
  leaf : Bool
  /-- empty: an ordinary term -/
  base : Array Lay
  kind : Array ℕ

structure HGroup where
  (d e : ℤ)
  (T0 T1 : ℤ → ℤ → ℤ)
  terms : Array HTerm
  /-- the family at the cut before, at the save and now -/
  (F0 F1 : ℤ → ℤ → ℤ)

instance : Inhabited Lay := ⟨⟨[], fun _ _ => bad, fun _ _ => bad, fun _ _ => bad, fun _ _ => bad⟩⟩
instance : Inhabited HTerm := ⟨⟨⟨0, -1, 0, -1⟩, true, #[], #[]⟩⟩

def mkLay (n : ℕ) (Z Z' : Pts) (a b : ℤ) (t : Pass.Term) (ps : Pts) : Lay :=
  let W : ℤ := ps.length
  let pt := fun p : ℤ => ps.getD (p - 1).toNat (0, 0)
  let fl := fun (Z : Pts) (x p : ℤ) => if x ≤ (pt p).2 then RangeLIS.Short.Toy.lis Z a x (pt p).1 (pt p).2 else -Om n * (x - (pt p).2)
  ⟨ps, tab2 t.X₀ t.X₁ 1 W (fl Z), tab2 t.X₀ t.X₁ 1 W (fl Z'), tab2 1 W t.C₀ t.C₁ fun p z => leg n Z b (pt p) z, tab2 1 W t.C₀ t.C₁ fun p z => leg n Z' b (pt p) z⟩

/-- The first contact now. -/
def Lay.first (l : Lay) (T : ℤ → ℤ → ℤ) (x z : ℤ) : Option ℤ := (ints 1 l.ps.length).find? fun p => l.f1 x p + l.s1 p z == T x z

def goodLay (T0 T1 : ℤ → ℤ → ℤ) (t : Pass.Term) (l : Lay) : Bool := (ints t.X₀ t.X₁).all fun x => (ints t.C₀ t.C₁).all fun z =>
  (l.first T1 x z).isSome && (ints 1 l.ps.length).any fun p => l.f0 x p + l.s0 p z == T0 x z

/-- All antichains of a list of points that is sorted by increasing heights. -/
def antis : Pts → List Pts
  | [] => [[]]
  | c :: l => let r := antis l; r ++ (r.filter fun s => match s with | [] => true | q :: _ => decide (c.2 < q.2 ∧ q.1 < c.1)).map fun s => c :: s

/-- Random antichains of vertices. -/
def randAnti (s w : ℕ) (a b d e : ℤ) : Pts := Id.run do
  let mut s := s
  let mut hs : List ℤ := []
  let mut xs : List ℤ := []
  for _ in List.range w do
    s := Calcul.Test.rnd s; hs := (d + (Calcul.Test.draw s (e - d + 1).toNat : ℕ)) :: hs
    s := Calcul.Test.rnd s; xs := (a + (Calcul.Test.draw s (b - a + 1).toNat : ℕ)) :: xs
  let h := (hs.mergeSort fun a b => decide (a ≤ b)).eraseDups
  let x := (xs.mergeSort fun a b => decide (b ≤ a)).eraseDups
  return x.zip h

def termAt (G : HGroup) (j : ℕ) : HTerm := G.terms.getD j default
def layAt (G : HGroup) (j q : ℕ) : Lay := let t := termAt G j; t.base.getD (t.kind.getD q 99999) default

/-- The terms of `[d,e]`: `[d,x₁]` with `[c₀,e]` is high, divided at some sites and ends; the pairs between are ordinary. -/
def boxesOf (d e x₁ c₀ : ℤ) (xm cm : Option ℤ) : List (Pass.Term × Bool × Bool) :=
  let xs := match xm with | some m => [(d, m), (m + 1, x₁)] | none => [(d, x₁)]
  let zs := match cm with | some m => [(c₀, m), (m + 1, e)] | none => [(c₀, e)]
  (xs.flatMap fun x => zs.map fun z => ((⟨x.1, x.2, z.1, z.2⟩ : Pass.Term), false, true)) ++ [(⟨d, x₁, d, x₁⟩, true, false), (⟨x₁ + 1, e, x₁ + 1, e⟩, true, false)] ++
    if x₁ + 1 < c₀ then [(⟨d, x₁, x₁ + 1, c₀ - 1⟩, false, false)] else []

def HGroup.view (G : HGroup) : GView :=
  let js := List.range G.terms.size
  let pick := fun (p : Pass.Term → Bool) => js.filter fun j => p (termAt G j).box
  let bodies : Array Body := G.terms.map fun t => if t.base.isEmpty then Body.ord (sideOf G.T0 G.T1 false) else
    let b : Array LayerView := t.base.map fun l => ⟨l.ps.toArray, sideOf l.f0 l.f1 false, sideOf l.s0 l.s1 false⟩
    Body.high (t.kind.toList.map fun k => b.getD k ⟨#[], idleSide, idleSide⟩)
  ⟨return js, fun j => return if j < G.terms.size then some ⟨(termAt G j).box, (termAt G j).leaf, bodies.getD j (.ord idleSide), [], 1, 0⟩ else none,
   fun z => return pick fun t => decide (t.C₀ ≤ z ∧ z ≤ t.C₁), fun x => return pick fun t => decide (t.X₀ ≤ x ∧ x ≤ t.X₁), return js, idleSide⟩

/-- Live maxima of `w s + S s z` for `r₀ ≤ s ≤ r₁`, by brute force. -/
def liveOf (r₀ r₁ : ℤ) (F S : ℤ → ℤ → ℤ) : OldRow.Old (ℤ → ℤ) :=
  let V : Solver (ℤ → ℤ) := ⟨fun w z => return (ints r₀ r₁).foldl (fun b p => let v := w p + S p z; if b.1 < v then (v, p, p) else if b.1 = v then (v, b.2.1, p) else b) (-10 ^ 9, 0, 0),
    fun w up v v' => return fun p => if v ≤ p ∧ p ≤ v' then w p + (if up then 1 else -1) else w p⟩
  ⟨fun _ => V, fun i => return F i, fun i s => return F i s, fun s z => return S s z⟩

/-- The desk of all groups. -/
def deskH (Gs : ℕ → HGroup) : Desk (ℤ → ℤ) :=
  ⟨fun _ _ _ => return bad, fun f j => let t := (termAt (Gs f) j).box; liveOf t.X₀ t.X₁ (Gs f).F0 (Gs f).T0,
   fun f j q => let t := (termAt (Gs f) j).box; liveOf t.X₀ t.X₁ (Gs f).F0 (layAt (Gs f) j q).f0,
   fun f j q => let t := (termAt (Gs f) j).box; let l := layAt (Gs f) j q
    liveOf 1 l.ps.length (fun i p => (ints t.X₀ t.X₁).foldl (fun m x => max m ((Gs f).F0 i x + l.f0 x p)) (-10 ^ 9)) l.s0,
   fun f j q last x u v => let t := (termAt (Gs f) j).box; let l := layAt (Gs f) j q
    return (ints u v).foldl (fun b p => let w := l.f0 x p + l.s0 p (if last then t.C₁ else t.C₀); if b.1 < w then (w, p) else b) (-10 ^ 9, 0)⟩

/-- The high term of a pair. -/
def highOf (G : HGroup) (x z : ℤ) : Option ℕ := (List.range G.terms.size).find? fun j => let t := termAt G j; !t.base.isEmpty && decide (t.box.X₀ ≤ x ∧ x ≤ t.box.X₁ ∧ t.box.C₀ ≤ z ∧ z ≤ t.box.C₁)

def said (r : Rep) (j q : ℕ) : Bool := match r.high with | some h => h.1 == j && ((h.2.getD q none).isSome) | none => false

/-- The layer `q` of the term `j` can be used between the neighbours (`loUse`, `upUse`). -/
def usable (G : HGroup) (lo up : Option Rep) (j q : ℕ) : Bool :=
  let t := (termAt G j).box
  let l := layAt G j q
  let on := fun r : Rep => decide (t.X₀ ≤ r.x ∧ r.x ≤ t.X₁)
  (lo.all fun r => !on r || if t.C₀ ≤ r.z then said r j q else (l.first G.T1 r.x t.C₀).isSome) && up.all fun r => !on r || if r.z ≤ t.C₁ then said r j q else (l.first G.T1 r.x t.C₁).isSome

/-- The solved pair, with the reports that `Told` asks for. -/
def truth (G : HGroup) (lo up : Option Rep) (i z : ℤ) : Rep :=
  let b := (ints G.d G.e).foldl (fun (b : ℤ × ℤ) x => let v := G.F1 i x + G.T1 x z; if b.1 < v then (v, x) else b) (-10 ^ 9, 0)
  ⟨i, z, b.2, b.1, (highOf G b.2 z).map fun j => (j, (List.range (termAt G j).kind.size).map fun q => if usable G lo up j q then (layAt G j q).first G.T1 b.2 z else none)⟩

end RangeLIS.Short.Grp.Test
