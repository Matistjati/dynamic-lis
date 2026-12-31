module

public import Tests.Lib.BelowPieceHard
public meta import Tests.Lib.BelowPieceHard

/-!
# Part 7: states built by hand where one layer differs from the others (used by `Tests/BelowPiece.lean`; do not import elsewhere)

Random runs never notice the wrong variants 4 and 13 of `BelowPieceWrong.lean`. Both matter only if one layer of a high term does not attain, and the certificate allows that for less than a
quarter of the layers. With `T = 1`, `B = 2` a bin holds two different scores only from score 4 on; so the term needs chains of five points on one side of the middle. The words are chosen
for the term: four of five have a rank whose mark every best chain of the term can use, the fifth is the odd one.

* **`votes`** (variant 4, "one vote is enough"). Main chain `1, 3, 4, 7, 8` (heights), and `s` at height 5 in the first column. The term has the sites `0 … 2` and the terminals `8 … 15`. The
  odd layer has rank 1: the mark at height 1 and `s`. The name starts at site 2, above the first mark, so in this layer it must go through `s`: `s, 7, 8`, three points, and the best is
  `3, 4, 7, 8`. The new point at height 6 gives `s, 6, 7, 8`: the odd layer goes from 3 to 4, and the maximum of the term, 4, does not change. The term ties with the whole at every terminal.
* **`marks c`** (variant 13, "marks before the first one of the name"). One chain with the heights `1 … 10`; all weights of the name are `c`. A term has the site 4 and the terminals `9, 10`.
  The odd layer has the top rank: its only mark is at height 10. At the terminal 9 it has no site at all, and there `Seed.ext` answers its default 0 less the first weight, `-c`. The right
  value, less the first weight, is 5. So the variant is wrong exactly for `-c ≥ 5` (at `-c = 5` a false tie can only widen the sites). `Inputs.Good` does not forbid negative weights; all
  names of `Tests/BelowPiece.lean` begin with weights of at least 0, and this is why the variant is not noticed there.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece.Cases

open Steps WaveLIS Store Sel

/-- One name with the first site `lo` and the weights `β`. -/
def shotOf (cols b : ℤ) (ws : List ℕ) (Z : List Point) (z : Point) (up : Bool) (lo : ℤ) (β : List ℤ) : Shot :=
  ⟨⟨⟨200, 1, 2, ws, 0, cols, 0, b, 0, 0⟩, Z, #[β.toArray], #[lo]⟩, z, up, flip Z z up⟩

def votes : Shot := shotOf 7 15 [1, 1, 1, 1, 0] [(1, 5), (2, 1), (3, 3), (5, 4), (6, 7), (7, 8)] (4, 6) true 2 (List.replicate 16 0)

def marks (c : ℤ) : Shot := shotOf 10 10 [0, 0, 0, 0, 5] ((List.range 10).map fun k => ((k : ℤ) + 1, (k : ℤ) + 1)) (7, 7) false 4 (List.replicate 11 c)

/-- What is right and what the piece answers, before and after the edit: (terminal, right, answered), only where they differ. -/
def faults {ι γ τ ν : Type} (O : PieceOps ι γ τ ν) (s : Shot) : List (String × ℤ × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
  let q := s.w.q
  let I := s.w.ink
  let l := s.w.lo.getD 0 0
  let β := s.w.F.getD 0 #[]
  let b := (O.build q I s.w.Z).val
  let v := (O.name q I b.1 0).val
  let r := (O.edit q b.1 b.2 s.z s.up).val
  let a := (O.apply q I b.1 r.2 v).val
  (rng l q.b).flatMap fun j =>
    let o := out q s.w.Z l β j
    let o' := out q s.Z' l β j
    let x := (O.ask q I b.1 b.2 v j).val
    let y := (O.ask q I b.1 r.1 a.1 j).val
    let d : ℤ := if a.2.1 ≤ j ∧ j ≤ a.2.2 then sign s.up else 0
    (if x == o then [] else [("before", j, o, x)]) ++ (if y == o' then [] else [("after", j, o', y)]) ++
      (if o'.1 == o.1 + d then [] else [("reported change", j, (o'.1 - o.1, 0, 0), (d, 0, 0))])

/-- The state is one that the contract admits: points inside, different heights, the certificate before and after. -/
def admitted (s : Shot) : Bool :=
  let q := s.w.q
  let P := partOf q s.w.Z
  let fine := fun Z : List Point => Z.all (fun z => decide ((q.x₀ < z.1 ∧ z.1 ≤ q.x₁) ∧ q.a < z.2 ∧ z.2 ≤ q.b)) && (Z.map Prod.snd).eraseDups.length == Z.length && covered q P Z
  fine s.w.Z && fine s.Z'

/-- One shot, the right piece and the variants `bugs`. -/
def tell (name : String) (s : Shot) (K : Inner NS NL) (bugs : List ℕ) : IO Unit := do
  let q := s.w.q
  let P := partOf q s.w.Z
  let h := hardOf q P (if s.up then s.w.Z else s.Z') (if s.up then s.Z' else s.w.Z) (s.w.lo.getD 0 0) (s.w.F.getD 0 #[])
  IO.println s!"{name}: admitted {admitted s}; high terms {(P.filter fun x => x.1.kind = .high).length}; split {h.split}, late {h.late}, wide {h.wide}; right piece: faults {(faults (pieceOps K) s).length}"
  for i in bugs do
    let f := faults (Wrong.ops i K) s
    IO.println s!"    variant {i} ({Wrong.names.getD i ""}): {f.length} faults, first (terminal, right, answered) {f.head?}"

end RangeLIS.BelowHalf.Piece.Cases
