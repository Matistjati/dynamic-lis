module

public import Tests.Lib.BelowPieceBuilt
public meta import Tests.Lib.BelowPieceBuilt

/-!
# Part 7: the small piece against brute force

Every output of every live name, also of private copies and of old versions, is compared with the maximum over all sites, with its first and last best site (`Tests/Lib/BelowPieceCases.lean`).
The imported indices are naive here and report nonsense wherever their contracts allow it.

Fails if one is wrong, if a case of the proof did not occur (`cases`), or if one of the fifteen planted errors (`Tests/Lib/BelowPieceWrong.lean`) is not noticed. Twelve are noticed by random runs;
11 on a state that `hunt` finds from the truth (`BelowPieceHard`); 4 and 13 only on states built by hand from the proof (`BelowPieceBuilt`), 13 only with weights below −5.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece.Cases

def need (b : Bool) (msg : String) : IO Unit := unless b do throw <| IO.userError s!"FAILED: {msg}"

/-- What has to occur, from the truth alone. -/
def cases : List String :=
  ["run with a high term", "run with a low term", "ticket up", "ticket down", "outputs change", "no output changes", "two terms change the output",
  "a term gains and never ties", "a high term changes the output", "a gain without a tie", "gains and ties do not meet", "both lower extremes miss the gain",
  "shift of a present name", "shift of a private copy", "shift that has the first site of the name", "shift changes outputs", "ticket for a private copy"]

/-- A state built by hand: admitted, the right piece right, the variant `b` wrong. -/
def onState (name : String) (s : Shot) (b : ℕ) : IO Unit := do
  tell name s naive [b]
  need (admitted s && (faults (pieceOps naive) s).isEmpty) name
  need (!(faults (Wrong.ops b naive) s).isEmpty) s!"NOT NOTICED: {b} ({Wrong.names.getD b ""})"

#eval show IO Unit from do
  let (bad, c) ← runMany (pieceOps naive) 5 2 2 2 5 1 6 6 12
  let (bad', c) ← runMany (pieceOps naive) 8 2 1 3 7 1 3 8 6 false 0 c
  for (s, k) in c.toArray.qsort (fun a b => a.1 < b.1) do IO.println s!"    {s}: {k}"
  need (!bad && !bad') "the piece"
  for s in cases do need (c.any (·.1 == s)) s!"did not occur: {s}"

#eval show IO Unit from do
  for b in List.range' 1 (Wrong.names.length - 1) do
    if !([4, 11, 13].contains b) then
      IO.print s!"{b} ({Wrong.names.getD b ""}): "
      let (seen, _) ← runMany (Wrong.ops b naive) 5 2 2 2 5 1 6 6 20 true
      if !seen then
        let (seen, _) ← runMany (Wrong.ops b naive) 8 2 1 3 7 1 3 8 20 true
        need seen s!"NOT NOTICED: {b}"

#eval show IO Unit from do
  onState "votes" votes 4
  onState "marks, weight -6" (marks (-6)) 13
  let (wrong, seen) ← hunt 9 2 9 2 120 30 1
  need (wrong = 0) "the piece on a state of `hunt`"
  need (seen.any fun x => x.1 = 11 ∧ 0 < x.2) "NOT NOTICED: 11"

#eval IO.println "BELOW Piece OK"

end RangeLIS.BelowHalf.Piece.Cases
