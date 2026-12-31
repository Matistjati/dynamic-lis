module

public import RangeLIS.BelowHalf.CertTicket
public import RangeLIS.BelowHalf.PartBuild
public meta import RangeLIS.BelowHalf.CertTicket
public meta import RangeLIS.BelowHalf.PartBuild

/-!
# Tests of layers and certificates against brute force

Random points, then up to `k` points erased or added. For every pair of heights that loses at most `2 H / B` against the whole span at birth, and every
rank: does its layer attain the present score? The statement `high_ranks`: at most `4 H / B` ranks do not. Also: offers are never too good, sizes of layers,
the order in a layer, `layersS` against its description, and that an edit changes one leg only.

**Wrong variants**, each of which must be noticed: offers through marks outside of `[i, j]`; layers that are not discarded; the one-leg claim for marks
that are not a layer; all points replaced by another chain, more edits than `H / B`; pairs that lose more than `2 H / B`; a certificate with one half in place of three quarters.

At the end: the axioms of the main statements of part 6.
-/

@[expose] public section

open RangeLIS RangeLIS.BelowHalf WaveLIS
open DynLIS.CubeOuter (lg)
open DynLIS.CubeBlock (rank)

def rnd (s : ℕ) : ℕ := ((s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64) / 4096

def need (b : Bool) (msg : String) : IO Unit := unless b do throw <| IO.userError msg

/-- Scores by dynamic programming (`score` goes over all sublists; `Tests/BelowPart.lean` and `Tests/BelowFile.lean` compare the two). -/
def fast (Z : List Point) (u v : Point) : ℤ := Id.run do
  let c := ((Z.filter (interior u v)).map Prod.snd).toArray; let mut e : Array ℕ := #[]; let mut top := 0
  for i in [0:c.size] do
    let mut m := 1
    for j in [0:i] do if c.getD j 0 < c.getD i 0 then m := max m (e.getD j 0 + 1)
    e := e.push m; top := max top m
  return top

/-- `rank`, `layer` and `Attains` with `fast`. -/
def rk (Z : List Point) (p : Point) : ℤ := fast Z (0, 0) p

def fastLevel (Z : List Point) (r : ℕ) : List Point := Z.filter fun p => decide (rk Z p = r)

def fastLayer (B H : ℕ) (Z : List Point) (r : ℕ) : List Point := if (fastLevel Z r).length * H ≤ B * Z.length then (fastLevel Z r).reverse else []

def hits (Z : List Point) (top : ℤ) (M : List Point) (i j : ℤ) : Bool :=
  M.any fun p => decide (i ≤ p.2 ∧ p.2 ≤ j) && fast Z (0, i) p + fast Z p (top, j) == fast Z (0, i) (top, j)

/-- Points in columns `2, 4, …`, with different even heights; `noise` shifts them away from increasing order. -/
def points (n noise s : ℕ) : List Point :=
  let ys := (List.range n).map fun i => (i * 100 + rnd (s + 31 * i) % (100 * noise + 1), i)
  let order := ys.mergeSort fun a b => decide (a.1 ≤ b.1)
  (((order.zip (List.range n)).map fun x => ((2 * (x.1.2 : ℤ) + 2, 2 * (x.2 : ℤ) + 2) : Point)).mergeSort fun a b => decide (a.1 ≤ b.1))

/-- A long chain, and in its middle many points of one rank: that layer is discarded. -/
def fan (n : ℕ) : List Point :=
  let q := n / 2
  (List.range n).map fun i => if i < q / 2 then (2 * (i : ℤ) + 2, 2 * (i : ℤ) + 2) else if i < q / 2 + (n - q) then
    (2 * (i : ℤ) + 2, 2 * ((q / 2 + (n - q) - 1 - (i - q / 2) : ℕ) : ℤ) + 2) else (2 * (i : ℤ) + 2, 2 * (i : ℤ) + 2)

/-- Another chain, longer by one, in the corner over all points of the old one. -/
def other (H : ℕ) (top : ℤ) : List Point := (List.range (H + 1)).map fun q => (2 * (q : ℤ) + 1, top - H + q)

/-- Erase a point, or add one at an odd column with an odd height. -/
def edit (Z : List Point) (n s : ℕ) : List Point :=
  if rnd s % 3 = 0 then Z.eraseIdx (rnd (s + 1) % (max Z.length 1))
  else
    let z : Point := (2 * (rnd (s + 2) % n : ℕ) + 3, 2 * (rnd (s + 3) % n : ℕ) + 3)
    if Z.any fun q => q.1 = z.1 ∨ q.2 = z.2 then Z else (z :: Z).mergeSort fun a b => decide (a.1 ≤ b.1)

#eval show IO Unit from do
  let mut pairs := 0; let mut some_bad := 0; let mut worst := 0; let mut gone := 0; let mut far := 0; let mut lossy := 0; let mut outside := 0
  let mut uncut := 0; let mut wide := 0; let mut two := 0; let mut legs := 0
  for s in List.range 40 do
    let n := 14 + s % 14; let B := 5 + s % 4
    let Z := if s % 5 = 4 then fan (n + 12) else points n (s % 4) (999 * s)
    let n := Z.length
    let top : ℤ := 2 * n + 4
    need (decide (Sorted Z) && decide ((Z.map Prod.snd).Nodup)) "points"
    let ws := (List.range 6).map fun i => rnd (s + 7 * i)
    let L := layersS B ws Z
    let H := L.val.1
    need ((H : ℤ) == fast Z (0, 0) (top, top)) "height"
    need (L.val.2 == ws.map fun w => fastLayer B H Z (1 + w % H)) "layersS"
    need (L.cost ≤ (40 * lg n + 5 * ws.length) * (Z.length + 1)) "layersS steps"
    let ranks := (List.range H).map (· + 1)
    for r in ranks do
      let M := fastLayer B H Z r
      need (M.length * H ≤ B * Z.length) "size"
      need (decide (M.Pairwise fun p q => q.1 < p.1 ∧ p.2 < q.2)) "order"
      if 1 < M.length then wide := wide + 1
      if B * Z.length < (fastLevel Z r).length * H then uncut := uncut + 1; need (M.isEmpty) "discard"
    let k := H / B
    let mut Y := Z
    for e in List.range k do Y := edit Y n (s * 50 + 5 * e)
    let Y' := other H top
    need (decide (Apart (0, 0) (top, top) k Z Y)) "apart"
    let layers := ranks.map fun r => fastLayer B H Z r
    for i in List.range (n + 2) do for j in List.range (n + 2) do
      let (i, j) : ℤ × ℤ := (2 * i + (s % 2 : ℕ), 2 * j + 1)
      if i ≤ j then
        let bad := (layers.filter fun M => !hits Y top M i j).length
        if (B : ℤ) * (H - fast Z (0, i) (top, j)) ≤ 2 * H then
          pairs := pairs + 1
          need (B * bad ≤ 4 * H) "high_ranks"
          if 0 < bad then some_bad := some_bad + 1
          worst := max worst (100 * B * bad / (max H 1))
          let bad' := (layers.filter fun M => !hits Y' top M i j).length
          if 4 * H < B * bad' then far := far + 1
        else if 4 * H < B * bad then lossy := lossy + 1
        for M in layers.take 4 do for p in M do
          if i ≤ p.2 ∧ p.2 ≤ j then need (decide (fast Y (0, i) p + fast Y p (top, j) ≤ fast Y (0, i) (top, j))) "offer"
          else if fast Y (0, i) (top, j) < fast Y (0, i) p + fast Y p (top, j) then outside := outside + 1
    -- one leg
    for z in Y.take 6 do
      let low := Y.erase z
      let A := fun p : Point => [0, 5, 9, z.2 - 1].any fun i => decide (0 ≤ i ∧ fast low (0, i) p < fast Y (0, i) p)
      let C := fun p : Point => [z.2, z.2 + 5, top].any fun j => decide (fast low p (top, j) < fast Y p (top, j))
      for r in ranks do
        let M := fastLevel Z r
        if M.any A || M.any C then legs := legs + 1
        need (!(M.any A && M.any C)) "one leg"
      if Z.any A && Z.any C then two := two + 1
    gone := gone + k
  IO.println s!"certificates: {pairs} pairs, {some_bad} with a rank that fails, at most {worst}% of H/B, {gone} edits, {wide} layers with more points, {uncut} discarded, {legs} layers touched"
  IO.println s!"wrong variants noticed: mark outside {outside}, all points replaced {far}, lossy pairs {lossy}, both legs for all points as marks {two}"
  need (500 ≤ pairs && 100 ≤ some_bad && 20 ≤ gone && 20 ≤ wide && 5 ≤ uncut && 100 ≤ legs) "not exercised"
  need (10 ≤ outside && 10 ≤ far && 10 ≤ lossy && 10 ≤ two) "variants"

/-! The definitions themselves, on few points. -/

#eval show IO Unit from do
  let mut c := 0; let mut yes := 0
  for s in List.range 12 do
    let n := 6 + s % 3; let Z := points n (s % 4) (999 * s); let top : ℤ := 2 * n + 4
    let H := (fast Z (0, 0) (top, top)).toNat
    for r in List.range (H + 2) do
      need (layer 5 H Z r == fastLayer 5 H Z r && BelowHalf.level Z r == fastLevel Z r) "layer"
      for i in [0, 3, 6] do for j in [6, 9, top] do
        c := c + 1
        let y := decide (Attains Z 0 top (layer 5 H Z r) i j)
        if y then yes := yes + 1
        need (y == hits Z top (layer 5 H Z r) i j) "Attains"
  IO.println s!"definitions: {c} cases, {yes} attain"
  need (100 ≤ yes && 100 ≤ c - yes) "definitions"

/-- Two versions: with more than three quarters each, more than half are right in both; with more than one half each there may be none in common. -/
def majority (a b : List Bool) (num den : ℕ) : Bool := decide (num * a.length < den * a.count true) && decide (num * b.length < den * b.count true)

def bits : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (bits n).flatMap fun l => [true :: l, false :: l]

#eval show IO Unit from do
  let mut c := 0; let mut half := 0
  for n in [1, 2, 3, 4, 5, 6] do for a in bits n do for b in bits n do
    let both := ((a.zip b).filter fun x => x.1 && x.2).length
    if majority a b 3 4 then c := c + 1; need (decide (n < 2 * both)) "both"
    if majority a b 1 2 && decide (2 * both ≤ n) then half := half + 1
  IO.println s!"two versions: {c} cases with three quarters; with one half {half} without a common majority"
  need (20 ≤ c && 20 ≤ half) "majority"

#eval IO.println "BELOW Cert OK"
