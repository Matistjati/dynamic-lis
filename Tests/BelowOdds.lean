module

public import RangeLIS.BelowHalf.OddsPolicy
public import RangeLIS.BelowHalf.PartBuild
public meta import RangeLIS.BelowHalf.OddsPolicy
public meta import RangeLIS.BelowHalf.PartBuild

/-!
# Tests of `Odds*.lean` (not imported by the library)

Exact counts, each with a variant that must fail: the words of all tapes; the modulo bias (control: no bias); the tail (control: `16 ^ (-m)`); the number of tests
and the union bound with the exact tail (control: the number of draws divided by 8); and a run on a real grid, where 4 words fail on every tape and the words of
the proof on paper do not. `blind`: a service that satisfies all hypotheses. At the end: the axioms.
-/

@[expose] public section

open RangeLIS RangeLIS.BelowHalf RangeLIS.BelowHalf.Odds WaveLIS Steps

/-- Splitmix. (Low bits of a linear generator are too regular for a tape: a quarter of the words came out alike.) -/
def rnd (s : ℕ) : ℕ :=
  let z : UInt64 := (s.toUInt64 + 1) * 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (z ^^^ (z >>> 31)).toNat

def need (b : Bool) (msg : String) : IO Unit := unless b do throw <| IO.userError msg

def allBits : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBits n).flatMap fun l => [true :: l, false :: l]

/-! ### The tape -/

#eval show IO Unit from do
  let ws := (allBits 6).map fun l => (wordsS 3 2 l).val
  for x in List.range 8 do for y in List.range 8 do need (ws.count [x, y] == 1) "words: not uniform"
  for n in [1, 2, 5, 63, 64, 1000] do
    let l : List Bool := (List.range (numBits 1 1 n)).map fun i => decide (rnd (n + i) % 2 = 1)
    let r := drawS 1 1 n l
    need (r.val.length == numDraws 1 1 n && r.val.all fun w => decide (w < 2 ^ wordBits n)) "draw"
    need (decide (l.length ≤ r.cost ∧ r.cost ≤ numDraws 1 1 n * (wordBits n + 2) + wordBits n + 3)) "cost of the draws"
    need (decide (gridN n ≤ 2 ^ wordBits n ∧ 2 ^ wordBits n < 2 * gridN n)) "bits"
  IO.println "tape: every pair of words from exactly one tape; sizes and steps"

/-! ### Bias and tail -/

#eval show IO Unit from do
  let mut c := 0; let mut biased := 0
  for b in [0, 1, 2, 3, 4, 5, 6, 7, 8] do for h in List.range (2 ^ b) do
    let H := h + 1; let M := 2 ^ b
    for r in [1, 2, H / 3, H / 2, H] do if 1 ≤ r && r ≤ H then
      -- the `r` ranks that most words draw are the first ones
      let k := ((List.range M).filter fun x => decide (1 + x % H ≤ r)).length
      c := c + 1
      need (decide (H * k ≤ 2 * (r * M))) "bias"
      if decide (r * M < H * k) then biased := biased + 1
  IO.println s!"bias: {c} cases; with factor 1 in place of 2 {biased} are wrong"
  need (100 ≤ biased) "control: bias"

/-- `Σ_{4 k ≥ d} C(d, k) p ^ k (q - p) ^ (d - k)`: the exact tail for a share `p / q` of bad words, times `q ^ d`. -/
def exactTail (d p q : ℕ) : ℕ := Id.run do
  let mut c := 1; let mut s := 0
  for k in List.range (d + 1) do
    if d ≤ 4 * k then s := s + c * p ^ k * (q - p) ^ (d - k)
    c := c * (d - k) / (k + 1)
  return s

#eval show IO Unit from do
  let mut wrong := 0
  for m in List.range 30 do
    need (decide (exactTail (8 * m) 10 256 * 8 ^ m ≤ 256 ^ (8 * m))) "tail"
    if decide (256 ^ (8 * m) < exactTail (8 * m) 10 256 * 16 ^ m) then wrong := wrong + 1
  IO.println s!"tail: m < 30; with 16 in place of 8 {wrong} are wrong"
  need (3 ≤ wrong) "control: tail"

/-! ### The union bound -/

#eval show IO Unit from do
  for n in List.range 60 do for a in [0, 1, 2, 3] do
    let T := n ^ a * (4 * n)
    need (decide (2 * (T + 1) ^ 2 * gridN n ^ 6 ≤ gridN n ^ (2 * a + 11))) "number of tests"
  -- the exact tail, for the exact number of tests with coordinates of the grid only, and 1 / 32 bad words
  let bound (n a c d : ℕ) : Bool :=
    let X := 2 * Gap.slotN n + 1
    decide (2 * (4 * n ^ (a + 1) + 1) ^ 2 * X ^ 2 * (2 * n + 1) ^ 4 * exactTail d 1 32 * n ^ c ≤ 32 ^ d)
  need (bound 65536 3 2 (numDraws 3 2 65536)) "PROOF"
  need (bound 65536 3 2 (numDraws 3 2 65536 / 2)) "half of the draws"
  need (!bound 65536 3 2 (numDraws 3 2 65536 / 8)) "control: an eighth of the draws is enough"
  need (bound 4096 1 1 (numDraws 1 1 4096) && !bound 4096 1 1 (numDraws 1 1 4096 / 8)) "4096"
  IO.println s!"union bound: right with d = {numDraws 3 2 65536} and with half of it, wrong with an eighth (n = 65536, a = 3, c = 2)"

/-! ### A real grid -/

/-- Scores by patience, looking for the place from the end (`score` goes over all sublists). -/
def fast (Z : List Point) (u v : Point) : ℤ := Id.run do
  let mut tails : Array ℤ := #[]
  for z in Z do if interior u v z then
    let mut k := tails.size
    while 0 < k && z.2 ≤ tails.getD (k - 1) 0 do k := k - 1
    tails := if k = tails.size then tails.push z.2 else tails.setIfInBounds k z.2
  return tails.size

/-- `Attains`, with `fast`. -/
def hits (Z : List Point) (top : Point) (M : List Point) (i j : ℤ) : Bool :=
  M.any fun p => decide (i ≤ p.2 ∧ p.2 ≤ j) && fast Z (0, i) p + fast Z p (top.1, j) == fast Z (0, i) (top.1, j)

/-- The increasing array, with every other slot empty. Rank `r + 1` has the point `r` only. -/
def line (n : ℕ) : List Point := (List.range n).map fun q => (4 * (q : ℤ) + 4, 2 * (q : ℤ) + 2)

/-- Three phases later: point `r` is away, and point `r - 1` has moved to the right of its place. No best chain passes the old places of `r - 1` and `r`. -/
def moved (n r : ℕ) : List Point := (line n).filterMap fun p =>
  if p.2 = 2 * (r : ℤ) + 2 then some (p.1 + 2, 2 * (r : ℤ)) else if p.2 = 2 * (r : ℤ) then none else some p

#eval show IO Unit from do
  let g : List Point := [(2, 6), (4, 2), (6, 8), (8, 4), (10, 6), (12, 10)]
  for u in [0, 2, 4] do for v in [6, 8, 10] do need (fast g (u, u) (12, v) == score g (u, u) (12, v)) "fast"
  for r in List.range 11 do need (((List.range 12).filter fun x => !hits (moved 12 (r + 1)) (50, 24) ((line 12).drop x |>.take 1) 0 24) == [r, r + 1]) "small"
  let n := 768
  for r in [1, 400, 767] do
    need (decide (Sorted (moved n r)) && (moved n r).length == n - 1 && fast (moved n r) (0, 0) (4 * n + 4, 2 * n) == n - 1) "moved"
    let bad := [0, 1, r - 1, r, r + 1, 500, 766, 767].dedup.filter fun x => x < n && !hits (moved n r) (4 * n + 4, 2 * n) ((line n).drop x |>.take 1) 0 (2 * n)
    need (bad.all (fun x => x == r - 1 || x == r) && bad.length == 2) "ranks"
  -- these are tests that count (`256 · 3 ≤ 768`), one for each `r`
  let worst (ws : List ℕ) : ℕ := (List.range n).foldl (fun m r => max m (ws.filter fun x => x % n + 1 = r ∨ x % n = r).length) 0
  let mut none' := 0
  for s in List.range 50 do
    let ws := (List.range 4).map fun i => rnd (99 * s + i) % 2 ^ wordBits n
    if decide (4 ≤ 4 * worst ws) then none' := none' + 1
  let ws := (drawS 2 1 n ((List.range (numBits 2 1 n)).map fun i => decide (rnd i % 2 = 1))).val
  IO.println s!"three phases: with 4 words {none'} of 50 tapes fail at some date; of {ws.length} words at most {worst ws} are bad at one date"
  need (none' == 50 && decide (20 * worst ws < ws.length)) "a real grid"
  -- the partition has high terms with the constant 256
  let P := (partS 256 1 100 1100 0 1200 0 ((List.range 600).map fun q => (2 * (q : ℤ) + 2, 2 * (q : ℤ) + 2))).val.1
  let high := P.entries.filter fun e => e.term.kind = .high
  IO.println s!"600 points: {high.length} high terms"
  need (decide (10 ≤ high.length)) "high terms"

/-! ### A service that satisfies the hypotheses -/

/-- It copies the slots, does not use its words, and looks at the whole grid for a query (**uncharged**, so its bounds mean nothing). -/
def blind : Index (List Bool) where
  State := Array (Option ℕ)
  build _ _ M := do tick; return M
  push M z := mirS M z
  ask M i j := do tick; return (score (gridOf M.toList) (0, i) (wide M.toList, j)).toNat

theorem blind_push (zs : List Phase) : ∀ M : Array (Option ℕ), Array.toList (blind.pushS M zs).val = after M.toList zs := by
  induction zs with
  | nil => intro M; rfl
  | cons z zs ih =>
    intro M
    have e : (blind.pushS M (z :: zs)).val = (blind.pushS (mirS M z).val zs).val := rfl
    rw [e, ih, (mirS_spec M z).1]; rfl

theorem blind_right (A : List ℤ) (a c : ℕ) : RightIfGood (service blind) A a c := right_index A blind fun bits _ as _ has _ => by
  intro pre hpre l r _ _
  have h := file_run A pre fun a ha => has a (hpre.subset ha)
  have e : Array.toList (blind.stateAt bits A pre) = (fileRun (buildS A).val pre).slots := (blind_push _ _).trans h.2.2
  have h1 := file_answer h.1 l r
  change (((score (gridOf (Array.toList (blind.stateAt bits A pre))) (0, ((2 * l : ℕ) : ℤ))
    (wide (Array.toList (blind.stateAt bits A pre)), ((2 * r + 2 : ℕ) : ℤ))).toNat : ℕ) : ℤ) = _
  rw [e]
  push_cast
  rw [← h1]; simp

example (A : List ℤ) (hA : 0 < A.length) (π : Policy) (hπ : π.Valid A.length) :
    1 - 1 / (A.length : ℝ) ^ 3 ≤ Headline.prob (tapes (numBits 2 3 A.length)) fun bits => Exact A π (A.length ^ 2) ((service blind).play bits A π (A.length ^ 2)) :=
  exact_policy (service blind) A (blind_right A 2 3) hA hπ le_rfl

/-- `Good` is not empty: for two or more cells some tape is good. -/
example {n : ℕ} (hn : 2 ≤ n) {f : Slots} {zs : List Phase} (hf : Proper n f) (hz : Legal n f zs) (hT : zs.length ≤ n ^ 1 * (4 * n)) :
    ∃ bits ∈ tapes (numBits 1 1 n), Good 256 n f zs (drawS 1 1 n bits).val := by
  classical
  by_contra h
  push Not at h
  have few := few_bad_draws (a := 1) (c := 1) hf hz hT
  have all : ((tapes (numBits 1 1 n)).filter fun bits => ¬ Good 256 n f zs (drawS 1 1 n bits).val) = tapes (numBits 1 1 n) := Finset.filter_true_of_mem h
  have few' : (tapes (numBits 1 1 n)).card * n ^ 1 ≤ (tapes (numBits 1 1 n)).card := by
    conv_lhs => rw [← all]
    convert few
  have := (tapes_nonempty (numBits 1 1 n)).card_pos
  nlinarith

#eval IO.println "BELOW Odds OK"
