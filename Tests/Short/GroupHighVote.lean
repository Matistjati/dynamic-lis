import Tests.Short.GroupHighTest

/-!
# Short proof, test: exactly `ηQ` and `ηQ + 1` wrong votes

"If more than `η Q` layers return the same number `ξ'`, we accept it" (lem:group-boxes).  Here `groupB` itself runs on one slab with one name, one high term `[0,0] × [1,e]`, the box of all its ends, and `Q = 1000` layers with `ηQ = 1`.
A *liar* is a layer that alone (`Q = 1`, where one vote suffices) makes `groupB` accept a wrong constant.  `votes`: one liar among 999 good layers (`ηQ` wrong votes): the answer must be right.  Two liars (`ηQ + 1` wrong votes, so the term is not dense): a wrong constant is accepted, which shows that the bound is sharp.
The planted rule "at least `ηQ` votes": the same station with `n = 1022`, where `L n = 11` and `Q / L³ = 0 = ηQ - 1`: one liar must then be believed.
`theExample`: the heights `4,5,2,1`, which become `4,5,2,3,1`.  `rand`: random slabs and one event.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp.Test

open RangeLIS.Curve (Box)
open RangeLIS.Short.Toy (tr ints bad)
open RangeLIS.Short.Calcul.Test

/-- The slab `(0,b] × (0,e]` with one high term. -/
def oneTerm (n : ℕ) (b e : ℤ) (Z Z' : Pts) (base : Array Lay) (kind : Array ℕ) : HGroup :=
  ⟨0, e, tab2 0 e 0 e (tr n Z 0 b), tab2 0 e 0 e (tr n Z' 0 b), #[⟨⟨0, 0, 1, e⟩, false, base, kind⟩, ⟨⟨0, 0, 0, 0⟩, true, #[], #[]⟩, ⟨⟨1, e, 1, e⟩, true, #[], #[]⟩], fun _ _ => 0, fun _ _ => 0⟩

def oneBox (e : ℤ) : Pass.Term := ⟨0, 0, 1, e⟩

/-- `groupB` on the box of all ends: is a constant accepted, and is the answer right?  `none`: a corner is not reported by three quarters of the layers. -/
def ask (n : ℕ) (b e : ℤ) (Z Z' : Pts) (base : Array Lay) (kind : Array ℕ) : Option (Option ℤ × Bool) :=
  let G := oneTerm n b e Z Z' base kind
  let C : CalcData := ⟨1, #[0, b], #[1, 1], 1⟩
  let Y : Station (ℤ → ℤ) := ⟨n, C, 0, e, deskH fun _ => G, G.view, 1, 1⟩
  let p := truth G none none 1 1
  let q := truth G none none 1 e
  let all := match p.high, q.high with | some h, some h' => decide (4 * ((h.2.zip h'.2).countP fun x => x.1.isNone || x.2.isNone) ≤ h.2.length) | _, _ => false
  if !all then none else
    let r := (groupB Y [⟨⟨1, 1, 1, e⟩, p, q, 0⟩]).val.headD none
    some (r, r.elim true fun c => (ints 1 e).all fun z => G.T1 0 z - G.T0 0 z == c)

/-- The layers of a list that lie alone, and the good ones. -/
def liars (b e : ℤ) (Z Z' : Pts) (ls : List Lay) : List Lay := ls.filter fun l => (ask 9 b e Z Z' #[l] #[0]).elim false fun r => !r.2
def goods (b e : ℤ) (Z Z' : Pts) (ls : List Lay) : List Lay := ls.filter (goodLay (tr 9 Z 0 b) (tr 9 Z' 0 b) (oneBox e))

/-- Right with `ηQ` wrong votes; wrong with `ηQ + 1`; wrong with `ηQ` if `ηQ` votes suffice; right with `ηQ + 1` votes for the true constant. -/
def votes (b e : ℤ) (Z Z' : Pts) (bad' good : Pts) : List Bool :=
  let base := fun n => #[mkLay n Z Z' 0 b (oneBox e) good, mkLay n Z Z' 0 b (oneBox e) bad']
  let k := Array.replicate 1000 0
  let right := fun (n : ℕ) (k : Array ℕ) => (ask n b e Z Z' (base n) k).map Prod.snd
  [right 9 (k.set! 333 1) == some true, right 9 ((k.set! 333 1).set! 334 1) == some false, right 1022 (k.set! 333 1) == some false]

/-- The example that needs more than one vote. -/
def theExample : List Bool := votes 5 5 [(1, 4), (2, 5), (3, 2), (5, 1)] [(1, 4), (2, 5), (3, 2), (4, 3), (5, 1)] [(5, 1), (1, 4)] [(5, 1), (3, 2), (1, 4)]

/-- A random slab with `m` positions, one event, and all antichains of its points: (layers, liars, good layers, one liar and one good layer). -/
def rand (seed m : ℕ) : Pts × Pts × List Lay × List Lay := Id.run do
  let mut s := rnd (seed * 6007 + 17)
  let mut hs : List ℕ := []
  for _ in List.range (4 * m) do
    s := rnd s; let h := 1 + draw s m
    if !hs.contains h ∧ hs.length < m then hs := hs ++ [h]
  let Zall : Pts := (hs.zipIdx).map fun x => (((x.2 : ℕ) : ℤ) + 1, ((x.1 : ℕ) : ℤ))
  s := rnd s; let j := draw s Zall.length
  let less := Zall.eraseIdx j
  let up := draw (rnd s) 3 ≠ 0
  let (Z, Z') := if up then (less, Zall) else (Zall, less)
  let P := Zall.mergeSort fun x y => decide (x.2 ≤ y.2)
  let ls := ((antis P).filter fun l => l != []).map fun l => mkLay 9 Z Z' 0 m (oneBox m) l
  return (Z, Z', liars m m Z Z' ls, goods m m Z Z' ls)

/-- Slabs; slabs with a liar; liars; slabs with a liar and a good layer; of these: right with `ηQ` wrong votes, wrong with `ηQ + 1`, wrong with `ηQ` under the planted rule. -/
def totalV (N₀ N m : ℕ) : List ℕ := (List.range N).foldl (fun r i =>
  let (Z, Z', bs, gs) := rand (N₀ + i) m
  let v := match bs, gs with | b :: _, g :: _ => 1 :: (votes m m Z Z' b.ps g.ps).map b2n | _, _ => [0, 0, 0, 0]
  addL r ([1, b2n !bs.isEmpty, bs.length] ++ v)) (List.replicate 7 0)

end RangeLIS.Short.Grp.Test
