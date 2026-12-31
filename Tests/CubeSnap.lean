module

public import RangeLIS.CubeBlock.SnapDefs
public meta import RangeLIS.CubeBlock.SnapDefs

/-!
# The snapshot against brute force

Run: `lake build Tests.CubeSnap`, 10 s. Random permutations: up to 4 sources on an antichain and the other points; every read is compared
with the score. Planted errors: two wrong rules for the links of the snapshot, and the sources in the wrong order. At the end the steps, for `n` up
to 400 with `n / 2` sources, against `n log³ n` and `log² n`.

Printed: wrong reads, reads, reads of a score of at least 2.
-/

@[expose] public section

set_option autoImplicit false

open DynLIS.CubeBlock DynLIS.CubeBlock.K4 WaveLIS RangeLIS

namespace DynLIS.CubeBlock.K4.Test

def nxt (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648

def shuffle (s : ℕ) (l : List ℕ) : List ℕ × ℕ := Id.run do
  let mut a := l.toArray; let mut s := s
  for i in [0:a.size] do
    s := nxt s
    let j := i + (s / 65536) % (a.size - i)
    let x := a[i]!; a := (a.set! i a[j]!).set! j x
  return (a.toList, s)
/-- positions and keys in 0..n, k sources on an antichain, m points -/
def gen (s n k m : ℕ) : List Point × List Point × ℕ :=
  let (xs, s) := shuffle s (List.range (n + 1)); let (ys, s) := shuffle s (List.range (n + 1))
  let sx := (xs.take k).mergeSort (fun a b => b ≤ a); let sy := (ys.take k).mergeSort (· ≤ ·)
  let zs := (((xs.drop k).take m).mergeSort (· ≤ ·)).zip ((ys.drop k).take m)
  ((sx.zip sy).map fun p => ((p.1 : ℤ), (p.2 : ℤ)), zs.map fun p => ((p.1 : ℤ), (p.2 : ℤ)), s)

def mutant (f : Entry → Entry) (n : ℕ) (src Z : List Point) : Snap :=
  let ts := (terminals src Z).val; let sp := (gather (2 * n + 1) ts).val
  let V := (msort spotLe sp.length sp).1; let A := V.toArray
  let es := (links A 0 (-2, -2) V).val.map f; let P := (src.map fun p : Point => ((2 * p.1, 2 * p.2) : Point)).toArray
  ⟨2 * n + 1, P, A, (halve P 0 P.size es).val⟩

def bad (S : Snap) (n : ℕ) (src Z : List Point) : ℕ × ℕ × ℕ := Id.run do
  let mut b := 0; let mut t := 0; let mut pos := 0
  for (p, i) in src.zipIdx do
    for x in [0:n+1] do for y in [0:n+1] do
      if p.1 ≤ x ∧ p.2 ≤ y then
        let e := score Z p (x, y); t := t + 1
        if e ≥ 2 then pos := pos + 1
        if (K4.read S i (x, y)).val ≠ e then b := b + 1
  return (b, t, pos)

def run (f : ℕ → List Point → List Point → Snap) (runs n : ℕ) : ℕ × ℕ × ℕ := Id.run do
  let mut s := 7; let mut r := (0, 0, 0)
  for q in [0:runs] do
    let k := q % 5; let (src, Z, s') := gen (s + q) n k (n + 1 - k - q % 3); s := s'
    let o := bad (f n src Z) n src Z; r := (r.1 + o.1, r.2.1 + o.2.1, r.2.2 + o.2.2)
  return r

/-- Print the line; fail if it is not as expected. -/
def say (line : String) (ok : Bool) : IO Unit := do
  IO.println line
  unless ok do throw <| IO.userError s!"NOT AS EXPECTED: {line}"

#eval show IO Unit from do
  let real := fun n s Z => (K4.build n s Z).val
  for (f, k, n, name) in [(real, 300, 8, "small"), (real, 40, 13, "larger"), (mutant id, 60, 9, "the frame of the planted errors, without one")] do
    let c := run f k n
    say s!"{name}: {c}" (c.1 == 0 && c.2.1 > 2000 && c.2.2 > 200)
  for (f, name) in [(mutant fun e => { e with yD := -9 }, "west whenever possible"), (mutant fun e => { e with xW := -9 }, "never west"),
      (fun n s Z => (K4.build n s.reverse Z).val, "sources in the wrong order")] do
    let c := run f 60 9
    say s!"planted, {name}: {c}" (c.1 > 0)
  for n in [50, 100, 200, 400] do
    let (src, Z, _) := gen 5 n (n / 2) (n / 2); let B := K4.build n src Z
    let w := (List.range (n / 2)).foldl (fun w i => max w (K4.read B.val i (n, n)).cost) 0
    let l := Nat.log2 n + 1
    say s!"n = {n}: build {B.cost} steps, read at most {w}" (B.cost ≤ 4 * n * l ^ 3 && w ≤ 4 * l ^ 2)
  IO.println "CUBE SNAP OK"

end DynLIS.CubeBlock.K4.Test
