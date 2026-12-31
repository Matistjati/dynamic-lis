module

public import Tests.Lib.CorridorParts
public meta import Tests.Lib.CorridorParts

/-!
# Tests of the corridor algorithm (`RangeLIS/Corridor/AlgDefs*.lean`)

1. The brute force of the tests against the specification.
2. For each of three wrong variants of `compare` a box that it certifies although the difference is not constant there: the four corners
   of `Cert*.lean` (no corner stage), a node on 3 heights (no certificate between the snapshot paths), and the diagonal corners alone.

The procedures of single blocks: `Tests/CorridorBlocks.lean`. Whole queries: `Tests/CorridorAsk.lean`. The contracts of `AlgSpec.lean`:
`Tests/CorridorContracts.lean`. Each file takes about a minute.
-/

@[expose] public section

open RangeLIS RangeLIS.Corridor RangeLIS.Corridor.Alg Smoke.Corridor

/-! ### 1. The brute force -/

def lists : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => (lists n).flatMap fun l => [0, 1, 2, 3].map (· :: l)

#eval show IO Unit from do
  let ls := (List.range 7).flatMap lists
  let bad := (ls.filter fun l => lis l != lisP l).length
  IO.println s!"lisP and lis on {ls.length} lists: {bad} differences"
  unless bad = 0 do throw (IO.userError "FAILED")

/-! ### 2. Every stage of `compare` is necessary

A node with three children of height 1, given by their old and present words, and one box. In the direction of the example the
algorithm must answer "undecided" and the variant certifies the box with a wrong value. In the opposite direction the canonical paths
can be others, and the variant may be right; the algorithm must not certify the box there either. -/

def witness (name : String) (n : ℕ) (kids : List (Word × Word)) (q : Box) (m : Mut) (c : ℤ) : IO Unit := do
  let b := ofWords n kids
  let old := wordOld 2 b; let new := wordNew 2 b
  IO.println s!"{name}: {kids.map Prod.fst} -> {kids.map Prod.snd}, {b.d} edits"
  unless old = kids.flatMap Prod.fst ∧ new = kids.flatMap Prod.snd do throw (IO.userError "FAILED: wrong block")
  for rev in [false, true] do
    let t := tab n (dirW n rev new); let u := tab n (dirW n rev old)
    let q' : Box := if rev then ⟨n - q.z1, n - q.z0, n - q.x1, n - q.x0⟩ else q
    let ds := [(q'.x0, q'.z0), (q'.x0, q'.z1), (q'.x1, q'.z0), (q'.x1, q'.z1)].map fun (x, z) => look t x z - look u x z
    let right := oneBox .none n b rev q'
    let wrong := oneBox m n b rev q'
    IO.println s!"  rev {rev}: corners {ds}, screen {right}, variant {wrong}"
    unless right = none do throw (IO.userError "FAILED: screen certifies the box")
    unless rev ∨ (wrong = some c ∧ ds.any (· != c)) do throw (IO.userError "FAILED: the variant is not caught")

/-- The example of `Cert*.lean`. -/
def a3 : List (Word × Word) := [([4, 1], [4, 1]), ([], [2, 3, 7, 8, 9]), ([10, 5, 6], [10, 5, 6])]
#eval witness "no corner stage (A3)" 10 a3 ⟨0, 1, 9, 10⟩ .noCorner 3
#eval witness "no certificate for the snapshot paths" 3 [([], []), ([3], []), ([1], [2, 1])] ⟨0, 1, 2, 3⟩ .noOld 0
#eval witness "only the diagonal corners" 10 a3 ⟨0, 1, 9, 10⟩ .diagonal 0
