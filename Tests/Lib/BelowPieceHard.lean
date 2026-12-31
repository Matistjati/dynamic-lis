module

public import Tests.Lib.BelowPieceWrong
public meta import Tests.Lib.BelowPieceWrong

/-!
# Part 7: rare cases of the layers, found from the truth alone (used by `Tests/BelowPiece.lean`; do not import elsewhere)

In random runs of a size that can be interpreted the layers of a high term nearly always agree. Here one edit is chosen first, by enumeration of the definitions, such that

* `split`: at an output where the term ties, some layer changes and the term does not;
* `late`: a layer that is not empty has no mark for the terminal, since all marks that the name can reach are higher;
* `wide`: in all layers the last best site has a later mark than the last best site of the first best mark.

Only then the programs run: installation, name, readings, the edit, the ticket, readings. The words are biased, so that most layers have the same rank and one or two differ.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece.Cases

open Steps WaveLIS Store Sel

/-- All ways of one layer at `j`: value, site, height of the mark. -/
def ways (q : Spot) (Z : List Point) (t : Term) (l : ℤ) (β : Tab) (M : List Point) (j : ℤ) : List (ℤ × ℤ × ℤ) :=
  M.flatMap fun p => if p.2 ≤ j then (rng (max l t.l) (min t.h p.2)).map fun z => (β.getD z.toNat 0 + dist Z (q.x₀, z) p + dist Z p (q.x₁, j), z, p.2) else []

def bestW (l : List (ℤ × ℤ × ℤ)) : Option (ℤ × ℤ × ℤ) := l.foldl (fun r x => match r with | none => some x | some y => if y.1 < x.1 then some x else r) none

structure Hard where
  split : Bool := false
  late : Bool := false
  wide : Bool := false

def hardOf (q : Spot) (P : List (Term × List (List Point))) (Lo Hi : List Point) (l : ℤ) (β : Tab) : Hard := Id.run do
  let mut r : Hard := {}
  for (t, Ms) in P do
    if t.kind = .high ∧ max l t.l ≤ t.h then
      for j in rng t.v t.w do
        let a := Ms.map fun M => bestW (ways q Lo t l β M j)
        let b := Ms.map fun M => bestW (ways q Hi t l β M j)
        let V := (a.filterMap id).foldl (fun m x => max m x.1) (-100000)
        let V' := (b.filterMap id).foldl (fun m x => max m x.1) (-100000)
        let ties := V == (out q Lo l β j).1
        if ties ∧ V = V' ∧ (a.zip b).any (fun x => match x with | (some x, some y) => x.1 != y.1 | _ => false) then r := { r with split := true }
        if (Ms.zip a).any fun x => !x.1.isEmpty && x.2.isNone then r := { r with late := true }
        -- the last best site, over all layers; and the same from the first best mark of each layer
        let W := Ms.map fun M => (ways q Lo t l β M j).filter fun x => x.1 == V
        let g := (W.flatten.map fun x => x.2.1).foldl max (-1)
        let g' := (W.map fun w => let p := (w.map fun x => x.2.2).foldl min 1000; ((w.filter fun x => x.2.2 == p).map fun x => x.2.1).foldl max (-1)).foldl max (-1)
        if ties ∧ g' < g then r := { r with wide := true }
  return r

structure Shot where
  w : World
  z : Point
  up : Bool
  Z' : List Point

/-- One random state and edit. A high term whose score varies needs a chain of more than `2 B` points, so `wild` should be small and `cols` large; `none` without the certificate. -/
def shot (cols B d wild seed : ℕ) : Option Shot := Id.run do
  let w := world cols 1 1 B 0 seed wild
  let mut s := next (seed * 101 + 9)
  let r := die s cols
  let mut ws := []
  for _ in [0:d] do
    s := next s
    let k := die s 4
    s := next s
    ws := (if k = 0 then die s cols else r) :: ws
  let q := { w.q with ws := ws }
  s := next s
  let x : ℤ := 1 + die s cols
  s := next s
  let y : ℤ := 1 + die s cols
  let old := w.Z.find? fun z => z.1 == x
  let z := old.getD (x, y)
  let up := old.isNone
  if up ∧ w.Z.any (fun p => p.2 == y) then return none
  let Z' := flip w.Z z up
  let P := partOf q w.Z
  if !(P.any fun x => x.1.kind = .high) then return none
  if !(covered q P w.Z && covered q P Z') then return none
  return some ⟨{ w with q := q }, z, up, Z'⟩

variable {ι γ τ ν : Type}

/-- Are all outputs right, before and after the ticket, and the reported interval? -/
def fire (O : PieceOps ι γ τ ν) (s : Shot) : Bool :=
  let q := s.w.q
  let I := s.w.ink
  let l := s.w.lo.getD 0 0
  let β := s.w.F.getD 0 #[]
  let b := (O.build q I s.w.Z).val
  let v := (O.name q I b.1 0).val
  let r := (O.edit q b.1 b.2 s.z s.up).val
  let a := (O.apply q I b.1 r.2 v).val
  (rng l q.b).all fun j =>
    let o := out q s.w.Z l β j
    let o' := out q s.Z' l β j
    (O.ask q I b.1 b.2 v j).val == o && (O.ask q I b.1 r.1 a.1 j).val == o' && o'.1 == o.1 + (if a.2.1 ≤ j ∧ j ≤ a.2.2 then sign s.up else 0)

/-- For each of the three cases the first `m` shots; how many of the wrong ones `bugs` are noticed there. Returned: how often the right piece is wrong, and for each variant how often it is noticed. -/
def hunt (cols B d wild from' seeds m : ℕ) : IO (ℕ × List (ℕ × ℕ)) := do
  let mut a := 0
  let mut b := 0
  let mut c := 0
  let mut all := 0
  let mut wrong := 0
  let mut seen : List (ℕ × ℕ) := [(4, 0), (11, 0), (13, 0)]
  for k in [from':from' + seeds] do
    match shot cols B d wild k with
    | none => pure ()
    | some s =>
      all := all + 1
      let q := s.w.q
      let P := partOf q s.w.Z
      let h := hardOf q P (if s.up then s.w.Z else s.Z') (if s.up then s.Z' else s.w.Z) (s.w.lo.getD 0 0) (s.w.F.getD 0 #[])
      let mut bugs := []
      if h.split ∧ a < m then a := a + 1; bugs := 4 :: bugs
      if h.wide ∧ b < m then b := b + 1; bugs := 11 :: bugs
      if h.late ∧ c < m then c := c + 1; bugs := 13 :: bugs
      if !bugs.isEmpty then
        if !fire (pieceOps naive) s then wrong := wrong + 1
        for i in bugs do
          if !fire (Wrong.ops i naive) s then seen := seen.map fun x => if x.1 = i then (i, x.2 + 1) else x
  IO.println s!"{cols} columns, B = {B}, {d} words: {all} states with a high term and the certificate; split {a}, wide {b}, late {c}; right piece wrong {wrong} times; noticed {seen}"
  return (wrong, seen)

end RangeLIS.BelowHalf.Piece.Cases
