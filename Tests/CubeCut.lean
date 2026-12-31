module

public import RangeLIS.CubeOuter.CutDefs
public meta import RangeLIS.CubeOuter.CutDefs

/-!
# The cutter against the definitions

Run: `lake build Tests.CubeCut`, 20 s.

Random strips with equal values, small caps (`κ` in place of 400, so that there are several chunks), three repetitions, some layers too large. The
output is compared with `Win.pts`, `Win.pivots` and the windows of `Fixed.pairs`. Four planted errors must be found, and the planted cost
error (reading on until a chunk is known to close) must read far more keys than there are.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O2.Test

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps

/-- windows with cap κ, by the reference program -/
def refWins (κ T M : ℕ) (Y : Grid) (l r : ℤ) : Finset Win :=
  (scales T M).biUnion fun k => (Fixed.pairs Y l r (κ * (T * 2 ^ k))).image (Win.of Y k)

def lcg (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648

/-- random strip in (l, r] = (0, n] -/
def mk (s n V : ℕ) : Grid × ℕ := (List.range n).foldl (fun (g, s) i =>
  let s1 := lcg s; let s2 := lcg s1
  (if s1 / 65536 % 5 = 0 then g else g ++ [(((i + 1 : ℕ) : ℤ), ((s2 / 65536 % V : ℕ) : ℤ))], s2)) ([], s)

structure Cnt where
  cases : ℕ := 0
  wins : ℕ := 0
  multi : ℕ := 0
  layers : ℕ := 0
  nonempty : ℕ := 0
  ties : ℕ := 0
  dropped : ℕ := 0
  bad : ℕ := 0
  worst : ℕ := 0
deriving Repr

def okOne {M R : ℕ} (κ T c : ℕ) (ω : Tape (Shared.Scale M) R) (S : Grid) (l r : ℤ) (o : List WinData) : Bool :=
  let ws := o.map WinData.win
  decide ws.Nodup && decide (ws.toFinset = refWins κ T M S l r) && o.all fun d =>
    decide (d.pts = d.win.pts S l r) && decide (d.vals = ((d.pts.map Prod.snd).toFinset.sort (· ≤ ·))) && decide (d.layers.length = R) &&
    (List.finRange R).all fun q => match d.layers[q.val]? with
      | none => false
      | some ps => decide ps.Nodup && decide (ps.toFinset = d.win.pivots S l r T c ω q) &&
          decide (ps.Pairwise fun p p' => p.2 < p'.2 ∨ (p.2 = p'.2 ∧ p'.1 < p.1))

def runT (κ T M n V c : ℕ) (cut : Cutter M 3) (s0 k : ℕ) : Cnt := ((List.range k).foldl (fun (z : Cnt × ℕ) _ =>
  let (C, s) := z
  let (S, s) := mk s n V
  let ω : Tape (Shared.Scale M) 3 := fun k q => (lcg (s + 17 * k.val + 101 * q.val) / 65536) % 4 + 1
  let o := cut T c ω S
  let np := (o.val.map fun d => (d.layers.filter fun l => !l.isEmpty).length).sum
  let full (d : WinData) (q : Fin 3) := (d.win.pts S 0 n).toFinset.filter fun z => d.win.rank S 0 n z = ω (Shared.tag M d.win.k) q
  let ex := (o.val.map fun d => ((List.finRange 3).filter fun q => decide (full d q).Nonempty).length).sum
  ({ cases := C.cases + 1, wins := C.wins + o.val.length, multi := C.multi + (if o.val.length > (scales T M).card then 1 else 0),
     layers := C.layers + (o.val.map fun d => d.layers.length).sum, nonempty := C.nonempty + np, dropped := C.dropped + (ex - np),
     ties := C.ties + (if (S.map Prod.snd).dedup.length < S.length then 1 else 0),
     bad := C.bad + (if okOne κ T c ω S 0 n o.val then 0 else 1), worst := max C.worst o.cost }, lcg s)) (({} : Cnt), s0)).1

def base : Cnt := runT 1 1 8 8 9 2 (cutterWith 1) 2 300
def runs : List Cnt := [runT 1 1 8 8 5 3 (cutterWith 1) 1 300, base, runT 2 1 8 12 5 3 (cutterWith 2) 3 150, runT 1 2 12 12 8 3 (cutterWith 1) 4 150,
  runT 400 1 8 8 5 3 cutter 1 50]

/-! ### Planted errors -/

/-- The keys with changed heights or in a changed order. -/
def mutant {M R : ℕ} (κ : ℕ) (le : Point → Point → Bool) (f : ℕ → ℕ) : Cutter M R := fun T c ω S =>
  let ks := (msort le S.length S).1
  loop κ T c ω ks ((tops ks).val.1.map fun p => (p.1, f p.2)) (M + 1) 0 1 isPow_zero

def bad (cut : Cutter 8 3) : ℕ := (runT 1 1 8 8 9 2 cut 2 300).bad

/-! ### Steps on `K` chains of `K` values, each above and to the left of the one before, and one value on top at the far right -/

def fam (K : ℕ) : Grid := ((List.range K).reverse.flatMap fun c => (List.range K).map fun i =>
  ((((K - 1 - c) * K + i + 1 : ℕ) : ℤ), ((c * K + i : ℕ) : ℤ))) ++ [(((K * K + 1 : ℕ) : ℤ), ((K * K : ℕ) : ℤ))]

def tailsLen (l : List ℤ) : ℕ :=
  (l.foldl (fun (t : Array ℤ) y => match t.findIdx? (· ≥ y) with | some i => t.set! i y | none => t.push y) #[]).size

/-- Keys read if each chunk is read on until its height exceeds the cap. -/
def lookAhead (cap : ℕ) : ℕ → List Point → ℕ
  | 0, _ => 0
  | n + 1, ks =>
    let h (i : ℕ) := tailsLen ((ks.take i).map Prod.fst)
    match (List.range (ks.length + 1)).find? fun i => h i > cap with
    | none => ks.length
    | some i => i + lookAhead cap n (ks.drop (((List.range (ks.length + 1)).find? fun i => h i ≥ cap).getD 0))

def steps (K : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let S := fam K
  let ks := (msort byKey S.length S).1
  let r := cuts K .nil none (tops ks).val.1
  (S.length, r.val.length, (tops ks).cost + r.cost, lookAhead K (K + 2) ks)

/-- Print the line; fail if it is not as expected. -/
def say (line : String) (ok : Bool) : IO Unit := do
  IO.println line
  unless ok do throw <| IO.userError s!"NOT AS EXPECTED: {line}"

#eval show IO Unit from do
  for C in runs do
    say s!"{(repr C).pretty (width := 1000)}" (C.bad == 0 && C.nonempty > 0 && C.dropped > 0 && C.ties > 0)
  say s!"strips with more windows than scales: {base.multi}" (base.multi > 200)
  let b := bad (mutant 1 byKey id)
  say s!"the frame of the planted errors, without one: {b} errors" (b == 0)
  let b := bad (mutant 1 byKey fun _ => 1000)
  say s!"planted, cuts although the rest is within the cap: {b} errors" (b > 50)
  let b := bad (mutant 1 byKey (· + 1))
  say s!"planted, off by one in that test: {b} errors" (b > 50)
  let b := bad (mutant 2 byKey id)
  say s!"planted, wrong cap: {b} errors" (b > 50)
  let b := bad (mutant 1 (fun p q => decide (p.2 < q.2 ∨ p.2 = q.2 ∧ p.1 ≤ q.1)) id)
  say s!"planted, equal values from left to right: {b} errors" (b > 50)
  for K in [4, 8, 16] do
    let (n, m, s, slow) := steps K
    say s!"{n} keys, {m} chunks, {s} steps; the planted slow cutter reads {slow} keys" (m == K && s ≤ 5 * lg n * n && (K < 16 || slow > 8 * n))
  IO.println "CUBE CUT OK"

end DynLIS.CubeOuter.O2.Test
