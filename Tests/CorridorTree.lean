module

public import Tests.Lib.CorridorUtil
public import RangeLIS.Corridor.ValTreeAsk
public meta import Tests.Lib.CorridorUtil
public meta import RangeLIS.Corridor.ValTreeAsk

/-!
# Test: the snapshot tree with the edits of a query (about 20 s)

Random arrays of up to 8 cells, fan-out 2 to 4, up to 4 changed cells: the present and the snapshot word of the root, the number of edits in every
node, the shape of the leaves. Two wrong variants must fail: the edits of one gap in descending key order, and new points one gap too late.
-/

@[expose] public section

open RangeLIS RangeLIS.Corridor RangeLIS.Corridor.Alg RangeLIS.Steps Smoke.Corridor

/-- The leaves: snapshot word, present word, number of edits. -/
def lvs : (j : ℕ) → Blk j → List (Word × Word × ℕ)
  | 0, b => [(LeafBody.old b.body, LeafBody.new b.body, b.d)]
  | j + 1, b => (show List (Blk j) from b.body).flatMap (lvs j)

/-- The edits of a node are those of its children, and no node is empty. -/
def dOK : (j : ℕ) → Blk j → Bool
  | 0, _ => true
  | j + 1, b => decide (((show List (Blk j) from b.body).map (·.d)).sum = b.d) && !(show List (Blk j) from b.body).isEmpty &&
      (show List (Blk j) from b.body).all (dOK j)

/-- `edited`, and two wrong variants of it. -/
def editedM (m : ℕ) (S : Snap) (ch : List (ℕ × Option ℤ)) : Blk (S.j + 1) :=
  let cs := (mkChgs S.arr S.keys ch).val
  let cs := if m = 2 then cs.map fun c => if c.ins.isSome then { c with leaf := min (c.leaf + 2) (2 * S.keys.size) } else c else cs
  let le := if m = 1 then fun a b : Chg => decide (a.leaf < b.leaf ∨ (a.leaf = b.leaf ∧ b.key ≤ a.key)) else chgLe
  (put S.n (S.j + 1) S.root 0 (msort le cs.length cs).1).val

/-- Counters: errors, errors of the two wrong variants, heights above 1, edits, runs with a gap that gets two points, with a cell that gets its old
content. -/
def one (s : ℕ) : List ℕ × ℕ :=
  let n := s / 65536 % 9; let K := 2 + s / 65536 / 9 % 3; let V := 1 + s / 65536 / 27 % 5
  let (a, s) := rndArr (rng s) n V
  let (ch, s) := if n = 0 then ([], s) else rndChg (rng s) n V (s / 65536 % 5)
  let S := (buildK K a).val
  let good := fun b : Blk (S.j + 1) => decide (wordNew _ b = wordOf (opsApply a ch) ∧ wordOld _ b = wordOf a ∧ b.d ≤ 2 * ch.length ∧
    dOK _ b ∧ S.n = a.length ∧ (lvs _ b).all fun t => decide (t.1 = [] ∨ t.2.1 = [] ∨ (t.2.2 = 0 ∧ t.1 = t.2.1)))
  let b := (edited S ch).val
  let n1 := fun x : Bool => if x then 1 else 0
  ([n1 !(good b), n1 !(good (editedM 1 S ch)), n1 !(good (editedM 2 S ch)), S.j, b.d, n1 ((lvs _ b).any fun t => t.2.1.length ≥ 2),
    n1 (ch.any fun c => c.2.isSome && decide (a.getD c.1 none = c.2))], s)

#eval ((List.range 3000).foldl (fun (r, s) _ => let (v, s) := one (rng s); (List.zipWith (· + ·) r v, s)) (List.replicate 7 0, 5)).1
