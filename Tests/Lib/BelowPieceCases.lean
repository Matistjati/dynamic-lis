module

public import RangeLIS.BelowHalf.PieceNameDefs
public import RangeLIS.BelowHalf.CertCount
public meta import RangeLIS.BelowHalf.PieceNameDefs
public meta import RangeLIS.BelowHalf.CertCount

/-!
# Part 7: brute force and random runs for the tests of a piece (used by `Tests/BelowPiece.lean`; do not import elsewhere)

`naive`: inner indices by enumeration. They return nonsense for a pair outside of the window, and their reports say anything they like about pairs that do not exist, as
the contracts `ShortGoodS`, `LegsGoodS` allow. `World`: a grid, names with weights, starts. `play` makes random edits and shifts, on the present names and on saved private copies, and
compares every output, both extreme sites and every reported interval with the truth. The certificate (`covered`) is decided by enumeration from its definition; a run ends where it
does not hold. The programs are a parameter (`PieceOps`), so wrong variants run on the same cases.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece.Cases

open Steps WaveLIS Store Sel
open DynLIS.CubeOuter (Win ShortOps LegOps Band Jump)

def rng (a b : ℤ) : List ℤ := (List.range (b + 1 - a).toNat).map fun (i : ℕ) => a + (i : ℤ)

/-- The longest chain in `(u, v]`; the points are given by column. -/
def dist (Z : List Point) (u v : Point) : ℤ := Id.run do
  let mut ends : List (ℤ × ℤ) := []
  for z in Z do
    if u.1 < z.1 ∧ z.1 ≤ v.1 ∧ u.2 < z.2 ∧ z.2 ≤ v.2 then
      ends := (z.2, ((ends.filter fun e => e.1 < z.2).map Prod.snd).foldl max 0 + 1) :: ends
  return (ends.map Prod.snd).foldl max 0

def ends (l : List ℤ) : Option (ℤ × ℤ) := match l with
  | [] => none
  | x :: xs => some (xs.foldl min x, xs.foldl max x)

/-- Grid and window. -/
abbrev NS := List Point × ℤ × ℤ
abbrev NL := List Point × List Point × ℤ × ℤ

def flip (Z : List Point) (z : Point) (up : Bool) : List Point :=
  if up then (Z.filter fun p => decide (p.1 < z.1)) ++ [z] ++ Z.filter fun p => decide (z.1 < p.1) else Z.filter fun p => decide (p ≠ z)

def ofWin (w : Win) : ℤ × ℤ := (w.a.getD (-1000), w.b.getD 1000)

def naive : Inner NS NL where
  shorts q :=
    { build := fun w ps => do tick; return (ps, ofWin w)
      read := fun s i j => do tick; return if s.2.1 ≤ i ∧ i ≤ j ∧ j ≤ s.2.2 then dist s.1 (q.x₀, i) (q.x₁, j) else 5000 + 11 * i - 7 * j
      event := fun s z up => do
        tick
        let Z' := flip s.1 z up
        let bs := (rng s.2.1 s.2.2).filterMap fun j =>
          (ends ((rng s.2.1 j).filter fun i => dist s.1 (q.x₀, i) (q.x₁, j) ≠ dist Z' (q.x₀, i) (q.x₁, j))).map fun e =>
            (⟨j, some j, if e.1 = s.2.1 then none else some e.1, if e.2 = j ∨ j % 2 = 0 ∧ e.2 + 1 = z.2 ∧ j < z.2 then 900 else e.2⟩ : Band)
        let junk := (rng s.2.1 (z.2 - 1)).map fun j => (⟨j, some j, some (j + 1), 800⟩ : Band)
        return (s, (Z', s.2), junk ++ bs) }
  legs q :=
    { build := fun w ps ms => do tick; return (ps, ms, ofWin w)
      readF := fun s t i => do tick; return let p := s.2.1.getD t (0, 0); if s.2.2.1 ≤ i ∧ i ≤ p.2 ∧ t < s.2.1.length then dist s.1 (q.x₀, i) p else 7000 - 13 * i
      readB := fun s t j => do tick; return let p := s.2.1.getD t (0, 0); if j ≤ s.2.2.2 ∧ p.2 ≤ j ∧ t < s.2.1.length then dist s.1 p (q.x₁, j) else 6000 - 17 * j
      event := fun s z up => do
        tick
        let Z' := flip s.1 z up
        let r := s.2.1.map fun p =>
          ((ends ((rng s.2.2.1 p.2).filter fun i => dist s.1 (q.x₀, i) p ≠ dist Z' (q.x₀, i) p)).elim
              (if p.1 % 2 = 0 then some (⟨0, none, some (p.2 + 1), 900⟩ : Band) else none)
              fun e => some ⟨3, some 1, if e.1 = s.2.2.1 then none else some e.1, if e.2 = p.2 then 900 else e.2⟩,
            (ends ((rng p.2 s.2.2.2).filter fun j => dist s.1 p (q.x₁, j) ≠ dist Z' p (q.x₁, j))).map fun e =>
              (⟨if e.1 = p.2 then -50 else e.1, if e.2 = s.2.2.2 then none else some (e.2 + 1)⟩ : Jump))
        return (s, (Z', s.2), r) }

/-! ### The certificate and the partition, by enumeration -/

def partOf (q : Spot) (Z₀ : List Point) : List (Term × List (List Point)) :=
  (q.part Z₀).entries.map fun e => (e.term, if e.term.kind = .high then (layersS q.B q.ws e.pts).val.2 else [])

def covered (q : Spot) (P : List (Term × List (List Point))) (Z : List Point) : Bool := P.all fun (t, Ls) => t.kind ≠ .high ||
  (rng t.l t.h).all fun i => (rng t.v t.w).all fun j => !(decide (i ≤ j)) ||
    decide (3 * Ls.length < 4 * (Ls.filter fun M => M.any fun p => decide (i ≤ p.2 ∧ p.2 ≤ j) &&
      dist Z (q.x₀, i) p + dist Z p (q.x₁, j) == dist Z (q.x₀, i) (q.x₁, j)).length)

/-! ### Truth -/

abbrev Tab := Array ℤ

/-- Value, first and last site at `j`. -/
def out (q : Spot) (Z : List Point) (l : ℤ) (β : Tab) (j : ℤ) : ℤ × ℤ × ℤ :=
  let vs := (rng l j).map fun t => (β.getD t.toNat 0 + dist Z (q.x₀, t) (q.x₁, j), t)
  let m := (vs.map Prod.fst).foldl max (-100000)
  let w := (vs.filter fun x => x.1 == m).map Prod.snd
  (m, w.headD (-1), w.getLastD (-1))

structure Copy (ν : Type) where
  i : ℕ
  lo : ℤ
  β : Tab
  at' : ℕ
  v : ν

structure World where
  q : Spot
  Z : List Point
  F : Array Tab
  lo : Tab

def World.ink (w : World) : Ink where
  wt i t := do tick; return if 0 ≤ i ∧ i < w.F.size ∧ w.lo.getD i.toNat 0 ≤ t ∧ t ≤ w.q.b then (w.F.getD i.toNat #[]).getD t.toNat 0 else 30000 - 5 * t
  low i := do tick; return w.lo.getD i.toNat 0

/-! ### Random worlds -/

def next (s : ℕ) : ℕ := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
def die (s k : ℕ) : ℕ := (s / 2 ^ 33) % k

abbrev Count := List (String × ℕ)
def bump (c : Count) (s : String) : Count := if c.any (·.1 == s) then c.map fun (t, k) => if t == s then (t, k + 1) else (t, k) else (s, 1) :: c

/-- `cols` columns; `d` words, of 40 choices the first with the certificate at the start; heights near the diagonal, so that long chains occur; about one column in six is empty. -/
def world (cols N T B d seed : ℕ) (wild : ℕ) : World := Id.run do
  let mut s := next (seed * 7919 + 17)
  let mut Z : List Point := []
  let mut used : List ℤ := []
  for x in [1:cols + 1] do
    s := next s
    if die s 7 ≠ 0 then
      s := next s
      let y : ℤ := (x : ℤ) + (die s (2 * wild + 1) : ℕ) - wild
      if 1 ≤ y ∧ y ≤ cols ∧ !used.contains y then Z := Z ++ [((x : ℤ), y)]; used := y :: used
  let mut F : Array Tab := #[]
  let mut acc : Tab := Array.replicate (cols + 1) 0
  let mut los : List ℕ := []
  for _ in [0:N] do
    let mut run : ℤ := 0
    for z in [0:cols + 1] do
      s := next s
      run := run + (if die s 5 = 0 then 1 else 0)
      acc := acc.set! z (acc.getD z 0 + run)
    F := F.push acc
    s := next s
    los := (if die s 3 = 0 then 0 else die (next s) (cols + 1)) :: los
  let mut q : Spot := ⟨200, T, B, [], 0, cols, 0, cols, 0, N - 1⟩
  for _ in [0:40] do
    let mut ws := []
    for _ in [0:d] do s := next s; ws := die s 1000 :: ws
    q := { q with ws := ws }
    if covered q (partOf q Z) Z then break
  return ⟨q, Z, F, (los.mergeSort.map fun x => (x : ℤ)).toArray⟩

variable {ι γ τ ν : Type}

structure Res where
  c : Count
  ok : Bool
  steps : ℕ := 0
  events : ℕ := 0

/-- Which cases of the proof occur when the points change from `Z` to `Z'`; from the truth alone. -/
def editCases (q : Spot) (P : List (Term × List (List Point))) (up : Bool) (Z Z' : List Point) (l : ℤ) (β : Tab) (J : ℤ × ℤ) : List String := Id.run do
  let L := if up then Z else Z'
  let H := if up then Z' else Z
  let mut r := [if up then "ticket up" else "ticket down", if J.1 ≤ J.2 then "outputs change" else "no output changes"]
  let val := fun (Y : List Point) (t : Term) (j : ℤ) => (((rng (max l t.l) (min t.h j)).map fun s => β.getD s.toNat 0 + dist Y (q.x₀, s) (q.x₁, j)).foldl max (-100000))
  let mut hit := 0
  for (t, _) in P do
    let js := (rng (max t.v (max l t.l)) t.w).filter fun _ => decide (max l t.l ≤ t.h)
    let gain := js.filter fun j => val H t j ≠ val L t j
    let ties := js.filter fun j => val L t j == (out q L l β j).1
    if !gain.isEmpty then
      if ties.isEmpty then r := "a term gains and never ties" :: r
      else if (gain.filter ties.contains).isEmpty then r := "gains and ties do not meet" :: r
      else
        hit := hit + 1
        if gain.any fun j => !ties.contains j then r := "a gain without a tie" :: r
        if t.kind = .high then r := "a high term changes the output" :: r
  if hit ≥ 2 then r := "two terms change the output" :: r
  if J.1 ≤ J.2 && (rng J.1 J.2).any fun j =>
      let o := out q L l β j
      [o.2.1, o.2.2].all fun s => dist L (q.x₀, s) (q.x₁, j) == dist H (q.x₀, s) (q.x₁, j) then r := "both lower extremes miss the gain" :: r
  return r

/-- One run. `life`: the number of edits; the scale `T` of these tests is too small to be the lifetime. -/
def play (O : PieceOps ι γ τ ν) (w : World) (life len seed : ℕ) (c : Count) : Res := Id.run do
  let q := w.q
  let I := w.ink
  let P := partOf q w.Z
  let mut c := c
  if P.any fun x => x.1.kind = .high then c := bump c "run with a high term"
  if P.any fun x => x.1.kind = .low then c := bump c "run with a low term"
  let b := (O.build q I w.Z).val
  let ι := b.1
  let mut gs := #[b.2]
  let mut Zs := #[w.Z]
  let mut ts : Array (τ × Bool) := #[]
  let mut cp : List (Copy ν) := (List.range w.F.size).map fun i => ⟨i, w.lo.getD i 0, w.F.getD i #[], 0, (O.name q I ι i).val⟩
  let mut saved : List (Copy ν) := cp
  let mut s := next (seed * 31 + 5)
  let mut mx := 0
  let mut ev := 0
  let good := fun (Z : List Point) (g : γ) (x : Copy ν) => (rng x.lo q.b).all fun j => (O.ask q I ι g x.v j).val == out q Z x.lo x.β j
  let same := fun (up : Bool) (J : ℤ × ℤ) (o o' : ℤ → ℤ) (l : ℤ) => (rng l q.b).all fun j => o' j == o j + (if J.1 ≤ j ∧ j ≤ J.2 then sign up else 0)
  if !covered q P w.Z then return ⟨bump c "left at the start: no certificate", true, 0, 0⟩
  if !(cp.all (good w.Z b.2)) then return ⟨c, false, 0, 0⟩
  let mut age := 0
  for _ in [0:len] do
    s := next s
    let Z := Zs.getD (Zs.size - 1) []
    let g := gs.getD (gs.size - 1) b.2
    if die s 2 = 0 ∧ age < life then
      -- an edit, applied to all present names
      s := next s
      let x : ℤ := 1 + die s q.x₁.toNat
      s := next s
      let y : ℤ := 1 + die s q.b.toNat
      let old := Z.find? fun z => z.1 == x
      let z := old.getD (x, y)
      let up := old.isNone
      if up ∧ Z.any (fun p => p.2 == y) then continue
      let Z' := flip Z z up
      if !covered q P Z' then return ⟨bump c "left later: no certificate", true, mx, ev⟩
      let r := (O.edit q ι g z up).val
      age := age + 1; ev := ev + 1
      let mut cp' := []
      for x in cp do
        let a := O.apply q I ι r.2 x.v
        mx := max mx a.cost
        let x' : Copy ν := { x with at' := x.at' + 1, v := a.val.1 }
        c := (editCases q P up Z Z' x.lo x.β a.val.2).eraseDups.foldl bump c
        if !(same up a.val.2 (fun j => (out q Z x.lo x.β j).1) (fun j => (out q Z' x.lo x.β j).1) x.lo) then return ⟨c, false, mx, ev⟩
        if !(good Z' r.1 x') then return ⟨c, false, mx, ev⟩
        cp' := x' :: cp'
      if !((rng q.a q.b).all fun i => (rng i q.b).all fun j => (O.raw q ι r.1 i j).val == dist Z' (q.x₀, i) (q.x₁, j)) then return ⟨c, false, mx, ev⟩
      cp := cp'.reverse; gs := gs.push r.1; Zs := Zs.push Z'; ts := ts.push (r.2, up)
    else
      -- a shift of a present name or of a saved copy, which is then replayed to the present
      s := next s
      let u : ℤ := die s (q.b.toNat + 3) - 1
      s := next s
      let v : ℤ := u + die s 5 - 1
      s := next s
      let up := die s 2 = 0
      s := next s
      let private' := die s 3 = 0
      let l := if private' then saved else cp
      s := next s
      let k := die s l.length
      match l[k]? with
      | none => pure ()
      | some x =>
        let Z₁ := Zs.getD x.at' []
        let g₁ := gs.getD x.at' b.2
        let r := O.shift q I ι g₁ x.v up u v
        mx := max mx r.cost; ev := ev + 1
        let β : Tab := (rng 0 q.b).toArray.map fun t => x.β.getD t.toNat 0 + if u ≤ t ∧ t ≤ v then sign up else 0
        c := bump c (if private' then "shift of a private copy" else "shift of a present name")
        if u ≤ x.lo ∧ x.lo ≤ v ∧ v < q.b then c := bump c "shift that has the first site of the name"
        if r.val.2.1 ≤ r.val.2.2 then c := bump c "shift changes outputs"
        let mut x' : Copy ν := { x with β := β, v := r.val.1 }
        if !(same up r.val.2 (fun j => (out q Z₁ x.lo x.β j).1) (fun j => (out q Z₁ x.lo β j).1) x.lo) then return ⟨c, false, mx, ev⟩
        if !(good Z₁ g₁ x') then return ⟨c, false, mx, ev⟩
        if private' then
          for a in [x'.at':ts.size] do
            let some (t, up) := ts[a]? | return ⟨c, false, mx, ev⟩
            let e := O.apply q I ι t x'.v
            c := bump c "ticket for a private copy"
            if !(same up e.val.2 (fun j => (out q (Zs.getD a []) x'.lo β j).1) (fun j => (out q (Zs.getD (a + 1) []) x'.lo β j).1) x'.lo) then return ⟨c, false, mx, ev⟩
            x' := { x' with at' := a + 1, v := e.val.1 }
            if !(good (Zs.getD (a + 1) []) (gs.getD (a + 1) b.2) x') then return ⟨c, false, mx, ev⟩
        else
          saved := x' :: saved
          cp := cp.set k x'
  return ⟨c, true, mx, ev⟩

/-- Many runs. Returned: is one wrong, and how often each case occurred. With `quiet` it stops at the first wrong run. -/
def runMany (O : PieceOps ι γ τ ν) (cols N T B d wild life len seeds : ℕ) (quiet : Bool := false) (from' : ℕ := 0) (c₀ : Count := []) : IO (Bool × Count) := do
  let mut c := c₀
  let mut bad := 0
  let mut mx := 0
  let mut ev := 0
  for k in [from':from' + seeds] do
    let r := play O (world cols N T B d k wild) life len k c
    c := r.c; mx := max mx r.steps; ev := ev + r.events
    if !r.ok then bad := bad + 1
    if quiet ∧ bad > 0 then
      IO.println s!"noticed by run {k} of {cols} columns, T = {T}, B = {B}"
      return (true, c)
  if quiet then return (false, c)
  IO.println s!"{cols} columns, {N} names, T = {T}, B = {B}, {d} words: {seeds} runs, {ev} events, {bad} runs wrong; most steps of one event {mx}"
  return (bad > 0, c)

end RangeLIS.BelowHalf.Piece.Cases
