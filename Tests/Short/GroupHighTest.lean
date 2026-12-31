import Tests.Short.GroupHighToys

/-!
# Short proof, test: the three programs and `calcWith` with high terms

The calculations are those of `GroupTest`; each group has up to four high terms next to each other, and ordinary terms in the same columns.
`mode`: 0: 3 to 6 good layers, `ηQ = 0`.  1: `Q = 1000`, `ηQ = 1`: one layer is empty or misses pairs.  2: `Q = 2000`, `ηQ = 2`, both.  3: 8 layers, one empty, one that misses pairs: more than `ηQ = 0`, so outside of `Dense`, but half of the layers are right.
Each answer of `pointsG` is compared in all fields with `truth`: value, site, and each report of each layer.
`plant`: 1: a layer that is lost at a neighbour is used all the same, with the contact 1; 2: one layer offers one too much.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp.Test

open Steps
open RangeLIS.Curve (Screen Box Piece Solver)
open RangeLIS.Short.Toy (tr leg ints bad exactTest sideOf)
open RangeLIS.Short.Calcul (calcWith Trio)
open RangeLIS.Short.Calcul.Test

/-- The group `f` of a calculation with high terms. -/
def groupOf (g : Gen) (f mode seed : ℕ) : HGroup := Id.run do
  let I := g.I
  let a := I.C.cut (f - 1)
  let b := I.C.cut f
  let inn := fun c : ℤ × ℤ => decide (a < c.1 ∧ c.1 ≤ b ∧ I.d < c.2 ∧ c.2 ≤ I.e)
  let P := (((g.Z ++ g.Z'.filter fun c => !g.Z.contains c).filter inn).mergeSort fun x y => decide (x.2 ≤ y.2)).take 7
  let mut s := rnd (seed + 77 * f)
  let mut best : Array HTerm := #[⟨⟨I.d, I.e, I.d, I.e⟩, true, #[], #[]⟩]
  let mut num := 0
  let base := antis P
  for _ in List.range 6 do
    if num < 2 then
      s := rnd s; let x₁ := I.d + (draw s ((I.e - I.d) / 2 + 1).toNat : ℕ)
      s := rnd s; let c₀ := x₁ + 1 + (draw s ((I.e - x₁) / 2 + 1).toNat : ℕ)
      s := rnd s; let xm := if draw s 3 ≠ 0 ∧ I.d < x₁ then some ((I.d + x₁) / 2) else none
      s := rnd s; let cm := if draw s 3 = 0 ∧ c₀ < I.e then some ((c₀ + I.e) / 2) else none
      if c₀ ≤ I.e then
        let mut ts : Array HTerm := #[]
        for x in boxesOf I.d I.e x₁ c₀ xm cm do
          if x.2.2 then
            let cand := (base ++ (List.range 25).map fun j => randAnti (s + 131 * j) (1 + j % 4) a b I.d I.e).filter fun l => l != []
            let cand := (cand.map fun l => mkLay I.n g.Z g.Z' a b x.1 l)
            let (yes, no) := cand.partition (goodLay (I.T false f) (I.T true f) x.1)
            if yes.isEmpty then ts := ts.push ⟨x.1, x.2.1, #[], #[]⟩ else
              s := rnd s
              let yes := (yes.drop (draw s yes.length)).take 3
              let bads : List Lay := [mkLay I.n g.Z g.Z' a b x.1 [], (no.drop (draw s (max 1 no.length))).headD (mkLay I.n g.Z g.Z' a b x.1 [])]
              let y := yes.length
              let k0 := fun Q : ℕ => (Array.range Q).map fun q => 2 + (q * q + q / 3) % y
              let p := draw (rnd s) 1000
              let kind := match mode with
                | 0 => k0 (3 + p % 4)
                | 1 => (k0 1000).setIfInBounds p (p % 2)
                | 2 => ((k0 2000).setIfInBounds p 0).setIfInBounds (p + 1 + p % 900) 1
                | _ => ((k0 8).setIfInBounds (p % 4) 0).setIfInBounds (4 + p % 3) 1
              ts := ts.push ⟨x.1, x.2.1, (bads ++ yes).toArray, kind⟩
          else ts := ts.push ⟨x.1, x.2.1, #[], #[]⟩
        let m := ts.toList.countP fun t => !t.base.isEmpty
        if num < m then best := ts; num := m
  return ⟨I.d, I.e, tab2 I.d I.e I.d I.e (I.T false f), tab2 I.d I.e I.d I.e (I.T true f), best, I.F false (f - 1), I.F true (f - 1)⟩

/-- A planted error in the layers. -/
def spoil (G : HGroup) : HGroup := { G with terms := G.terms.map fun t => if t.base.isEmpty then t else
  { t with base := t.base.modify (t.kind.getD 0 0) fun l => { l with f1 := fun x p => if x = t.box.X₁ then l.f1 x p + 1 else l.f1 x p } } }

def sameRep (a b : Rep) : Bool := a.i == b.i && a.z == b.z && a.x == b.x && a.v == b.v && a.high == b.high

/-- All layers of a high term that the pair cannot use. -/
def lostOf (G : HGroup) (lo up : Option Rep) (j : ℕ) : ℕ := (List.range (termAt G j).kind.size).countP fun q => !usable G lo up j q

def atEnd (G : HGroup) (high : Bool) (z : ℤ) : List ℕ := (List.range G.terms.size).filter fun j => let t := termAt G j; (t.base.isEmpty != high) && decide (t.box.C₀ ≤ z ∧ z ≤ t.box.C₁)

def b2n (b : Bool) : ℕ := if b then 1 else 0

def addL (a b : List ℕ) : List ℕ := (a.zip b).map fun x => x.1 + x.2

/-- One group: the three programs on lists between the pairs `ps`. -/
def oneGroup (I : Inst) (Gs : ℕ → HGroup) (f k plant : ℕ) (ps : List (ℤ × ℤ)) : Bool × List ℕ :=
  let G := Gs f
  let bad' := if plant = 2 then fun f => spoil (Gs f) else Gs
  let Y : Station (ℤ → ℤ) := ⟨I.n, I.C, I.d, I.e, deskH Gs, (bad' f).view, f, k⟩
  let gap := I.gap (f - 1)
  let pa := ps.toArray
  let R := (ps.map fun x => truth G none none x.1 x.2).toArray
  let at_ := fun j => R.getD j ⟨0, 0, 0, 0, none⟩
  let use := fun r : Rep => if plant = 1 then { r with high := r.high.map fun h => (h.1, h.2.map fun o => some (o.getD 1)) } else r
  let few := fun (lo up : Option Rep) (z₁ z₂ : ℤ) => (ints z₁ z₂).all fun z => (atEnd G true z).all fun j => decide (2 * lostOf G lo up j ≤ (termAt G j).kind.size)
  let trip := (List.range (ps.length / 2)).filterMap fun j => if 2 * j + 2 < ps.length then some (2 * j) else none
  -- points
  let Q := trip.map fun j => (at_ j, pa.getD (j + 1) (0, 0), at_ (j + 2))
  let okQ := Q.all fun q => few (some q.1) (some q.2.2) q.2.1.2 q.2.1.2
  let qs := Q.map fun q => (⟨q.2.1.1, q.2.1.2, q.2.1.2, some (use q.1), some (use q.2.2), runsB (gap q.2.1.1) q.1.x q.2.2.x⟩ : Quest)
  let want := Q.map fun q => truth G (some q.1) (some q.2.2) q.2.1.1 q.2.1.2
  let out := (pointsG Y qs).val
  let g1 := !okQ || (decide (out.length = want.length) && (out.zip want).all fun x => sameRep x.1 x.2)
  -- one pair without neighbours
  let single := ps.take 1 |>.map fun x => (⟨x.1, x.2, x.2, none, none, runsB (gap x.1) I.d I.e⟩ : Quest)
  let g2 := ((pointsG Y single).val.zip (R.toList.take 1)).all fun x => sameRep x.1 x.2
  -- boxes
  let B := (List.range (ps.length - 1)).filterMap fun j =>
    let a := at_ j; let c := at_ (j + 1)
    let ξ := gap a.i a.x
    if (ints a.i c.i).all fun i => (ints a.x c.x).all fun x => gap i x == ξ then some (⟨⟨a.i, c.i, a.z, c.z⟩, a, c, ξ⟩ : Block) else none
  let okB := B.all fun q => match q.fst.high, q.lst.high with
    | some h, some h' => h.1 ≠ h'.1 || decide (2 * ((h.2.zip h'.2).countP fun x => x.1.isNone || x.2.isNone) ≤ h.2.length)
    | _, _ => true
  let ans := (groupB Y B).val
  let g3 := !okB || (decide (ans.length = B.length) && (B.zip ans).all fun x => match x.2 with
    | some c => (ints x.1.B.r₁ x.1.B.r₂).all fun i => (ints x.1.B.c₁ x.1.B.c₂).all fun z => I.gap f i z == c
    | none => true)
  -- intervals
  let S := trip.filterMap fun j => if j % 4 = 0 ∧ j + 3 < ps.length then
      let x := pa.getD (j + 1) (0, 0); let y := pa.getD (j + 2) (0, 0)
      some (⟨x.1, x.2, y.2, some (use (at_ j)), some (use (at_ (j + 3))), runsB (gap x.1) (at_ j).x (at_ (j + 3)).x⟩ : Quest) else none
  let okS := S.all fun q => few q.lo q.up q.z₁ q.z₂
  let ex := S.map fun q => runsB (I.gap f q.i) q.z₁ q.z₂
  let g4 := !okS || (intsG Y S).val == ex
  -- counters
  let hi := want.filter fun r => r.high.isSome
  let miss := hi.countP fun r => (r.high.elim (0, []) id).2.any Option.isNone
  let empt := hi.countP fun r => let j := (r.high.elim (0, []) id).1; (termAt G j).kind.any fun q => ((termAt G j).base.getD q default).ps.isEmpty
  let lost := Q.countP fun q => (atEnd G true q.2.1.2).any fun j => 0 < lostOf G (some q.1) (some q.2.2) j
  let two := b2n (decide (2 ≤ ((hi.filterMap fun r => r.high.map Prod.fst).eraseDups).length))
  let mixed := Q.countP fun q => !(atEnd G true q.2.1.2).isEmpty && !(atEnd G false q.2.1.2).isEmpty
  let inH := fun q : Block => match q.fst.high, q.lst.high with | some h, some h' => h.1 == h'.1 && decide (q.B.c₁ < q.B.c₂) | _, _ => false
  let accH := (B.zip ans).countP fun x => inH x.1 && x.2.isSome
  let accN := (B.zip ans).countP fun x => inH x.1 && x.2.isSome && x.2 != some 0
  let refH := (B.zip ans).countP fun x => inH x.1 && x.2.isNone
  let intH := S.countP fun q => decide (q.z₁ + 1 < q.z₂) && !(atEnd G true q.z₁).isEmpty && !(atEnd G true q.z₂).isEmpty
  (g1 && g2 && g3 && g4, [1, b2n (!okQ || !okB || !okS), Q.length, hi.length, miss, empt, lost, two, mixed, accH, accN, refH, intH, ex.countP fun P => decide (2 ≤ P.length)])

/-- One calculation with high terms: each group alone, and `calcWith`. -/
def runH (seed kind mode plant : ℕ) : Bool × List ℕ := Id.run do
  let g := gen seed kind
  let I := g.I
  let C := I.C
  let As := (Array.range (C.t + 1)).map fun f => if f = 0 then ⟨0, -1, fun _ _ => bad, fun _ _ => bad, #[], fun _ _ => bad, fun _ _ => bad⟩ else groupOf g f mode (seed * 31 + mode)
  let Gs := fun f => As.getD f ⟨0, -1, fun _ _ => bad, fun _ _ => bad, #[], fun _ _ => bad, fun _ _ => bad⟩
  let mut s := g.s
  let len := if mode = 1 ∨ mode = 2 then 5 else 12
  let mut rs : List ℤ := []
  let mut zs : List ℤ := []
  for _ in List.range len do
    s := rnd s; rs := rs ++ [C.fst C.t + (draw s (C.i₁ - C.fst C.t + 1).toNat : ℕ)]
    s := rnd s; zs := zs ++ [I.d + (draw s (I.e - I.d + 1).toNat : ℕ)]
  let le := fun a b : ℤ => decide (a ≤ b)
  let ps := (rs.mergeSort le).zip (zs.mergeSort le)
  let mut ok := true
  let mut cnt := List.replicate 14 0
  for f in List.range C.t do
    let f := f + 1
    if C.fst (f - 1) ≤ C.i₁ ∧ (termAt (Gs f) 0).base.size ≠ 0 then
      let o := oneGroup I Gs f g.kk plant (ps.map fun x => (max (C.fst (f - 1)) x.1, x.2))
      ok := ok && o.1
      cnt := addL cnt o.2
  let bads := if plant = 2 then fun f => spoil (Gs f) else Gs
  let X : Parts := { toyParts I .none 0 with group := fun f => (bads f).view }
  let scr := calcWith (⟨pointsG, groupB, intsG⟩ : Trio (ℤ → ℤ)) I.n C I.d I.e (deskH Gs) X g.kk
  let D := I.gap C.t
  let v := (scr.points ps).val
  let bs := (List.range (ps.length / 2)).map fun j => let x := ps.getD (2 * j) (0, 0); let y := ps.getD (2 * j + 1) (0, 0); (⟨x.1, y.1, x.2, y.2⟩ : Box)
  let w := (scr.test bs).val
  let c1 := v == ps.map fun x => D x.1 x.2
  let c2 := decide (w.length = bs.length) && (bs.zip w).all fun x => match x.2 with
    | some c => (ints x.1.r₁ x.1.r₂).all fun i => (ints x.1.c₁ x.1.c₂).all fun z => D i z == c
    | none => true
  return (ok && c1 && c2, cnt ++ [b2n (decide (0 < g.kk)), v.countP fun x => x != 0, w.countP Option.isSome])

/-- Wrong runs; groups with a high term; skipped lists; pairs; pairs in a high term; of these with a layer that does not report; with an empty layer; pairs with a lost layer; lists in two or more high terms; pairs with ordinary and high terms in their column;
boxes of a high term with two or more ends: accepted, with a constant that is not `0`, refused; intervals with inner ends and both ends in columns of high terms; intervals with two or more runs; calculations with events; points with a change; constants of `calcWith`. -/
def totalH (N₀ N kind mode plant : ℕ) : ℕ × List ℕ := (List.range N).foldl (fun r i => let o := runH (N₀ + i) kind mode plant; (r.1 + b2n (!o.1), addL r.2 o.2)) (0, List.replicate 17 0)

end RangeLIS.Short.Grp.Test
