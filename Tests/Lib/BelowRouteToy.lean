module

public import RangeLIS.BelowHalf.RouteKit
public meta import RangeLIS.BelowHalf.RouteKit

/-!
# Parts 8 and 9: a piece by brute force, for tests and as an example (definitions only)

A version is a table of all `H(i, j)`, a name is its start and the table of its weights, a vector is a table. Changes of the output are found by comparing all entries.
Nothing is charged. The tests use it to compare with brute force. That it satisfies the contract `Kit.Good` is not proved; the piece of `PieceKit.lean` does.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route.Toy

open Steps WaveLIS
open Piece (sign)

/-- The values `v` at `a`, `a + 1`, … -/
structure Tab where
  a : ℤ
  v : Array ℤ
deriving Repr, Inhabited, BEq

def Tab.get (T : Tab) (t : ℤ) : ℤ := T.v.getD (t - T.a).toNat 0

/-- The values of `f` on `a … b`. -/
def Tab.of (a b : ℤ) (f : ℤ → ℤ) : Tab := ⟨a, ((List.range (b + 1 - a).toNat).map fun k : ℕ => f (a + k)).toArray⟩

def Tab.fix (T : Tab) (e : Wave) : Tab := ⟨T.a, ((List.range T.v.size).map fun k : ℕ => T.get (T.a + k) + e.at (T.a + k)).toArray⟩

structure Ver where
  F : Frame
  base : List Point
  Z : List Point
  age : ℕ
  H : Array Tab

instance : Inhabited Ver := ⟨⟨⟨0, 0, 0, 0⟩, [], [], 0, #[]⟩⟩

def Ver.of (F : Frame) (base Z : List Point) (age : ℕ) : Ver :=
  ⟨F, base, Z, age, ((List.range (F.b + 1 - F.a).toNat).map fun k : ℕ => Tab.of F.a F.b (strip Z F.x₀ F.x₁ (F.a + k))).toArray⟩

def Ver.at (g : Ver) (i j : ℤ) : ℤ := (g.H.getD (i - g.F.a).toNat default).get j

/-- One name: start and weights. -/
structure Name where
  l : ℤ
  w : Tab
deriving Inhabited

structure Tkt where
  up : Bool
  old : Ver
  new : Ver

/-- The first and the last place of `l … b` where `f` and `g` differ. -/
def diff (up : Bool) (l b : ℤ) (f g : ℤ → ℤ) : Wave :=
  let ds := (List.range (b + 1 - l).toNat).filterMap fun k : ℕ => if f (l + k) = g (l + k) then none else some (l + k)
  match ds.head?, ds.getLast? with
  | some x, some y => ⟨up, x, y⟩
  | _, _ => .none

def out (g : Ver) (l : ℤ) (w : Tab) : Tab := Tab.of l g.F.b (thru g.at l w.get)

def kit : Kit Tab Ver Tkt Name where
  rd r t := return r.get t
  fix r e := return r.fix e
  build F ins Z := return (Ver.of F Z Z 0, ins.map fun i => ⟨i.1, Tab.of i.1 F.b i.2.get⟩)
  edit g z up :=
    let Z := if up then (g.Z.filter fun p => decide (p.1 < z.1)) ++ z :: g.Z.filter fun p => decide (z.1 < p.1) else g.Z.erase z
    let g' := Ver.of g.F g.base Z (g.age + 1)
    return (g', ⟨up, g, g'⟩)
  apply t x := return (x, diff t.up x.l t.new.F.b (out t.old x.l x.w).get (out t.new x.l x.w).get)
  shift g x e :=
    let w := x.w.fix e
    return (⟨x.l, w⟩, diff e.up x.l g.F.b (out g x.l x.w).get (out g x.l w).get)
  raw g i j := return g.at i j

end RangeLIS.BelowHalf.Route.Toy
