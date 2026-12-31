module

public import RangeLIS.CubeBlock.SelProg
public meta import RangeLIS.CubeBlock.SelProg

/-!
# The selector against brute force

Run: `lake build Tests.CubeSel`, 35 s.

Random strips between two level cuts, random sources, then random points on and off. A point below the strip changes the sources one after the
other, and the whole tree is compared with the definition after each source, so also while the sources see different grids. A point in the strip is
one `strip` edit. Checked: every entry (source, column that sees the whole stretch), every flat stretch, random probes. A reading that the contract
does not allow gives a wrong value and 10⁹ steps. Planted errors in `run`: 1, 2, 3; each must give wrong entries (2 only on thick strips).
-/

@[expose] public section

set_option autoImplicit false

open DynLIS.CubeBlock DynLIS.CubeBlock.K5 DynLIS.CubeOuter WaveLIS DirectLIS RangeLIS RangeLIS.Steps

namespace DynLIS.CubeBlock.K5.Test

instance (p q : ℤ × ℤ) : Decidable (DynLIS.Dom p q) := inferInstanceAs (Decidable (_ ∧ _))

abbrev Hist := List (ℤ × ℤ × ℤ)
def look (h : Hist) (i : ℤ) : ℤ := ((h.find? fun x => decide (x.1 ≤ i ∧ i ≤ x.2.1)).map (·.2.2)).getD 0
def toy : MapOps Hist where
  const _ v := do tick; return [(-1000000, 1000000, v)]
  set h lo hi v := do tick; return (lo, hi, v) :: h
  get h i := do tick; return look h i

/-- longest chain in `(p, q]` -/
def sc (Z : Grid) (p q : Point) : ℤ := Id.run do
  let mut best : Array (ℤ × ℤ) := #[]
  let mut m := 0
  for z in Z do
    if p.1 < z.1 ∧ p.2 < z.2 ∧ z.1 ≤ q.1 ∧ z.2 ≤ q.2 then
      let mut l := 1
      for b in best do if b.1 < z.2 ∧ l ≤ b.2 then l := b.2 + 1
      best := best.push (z.2, l); m := max m l
  return m
def ex (Z : Grid) (u v : Point) : ℤ := if u ≤ v then sc Z u v else - max 0 (u.1 - v.1) - max 0 (u.2 - v.2)

structure World where
  X : ℤ
  Y : ℤ
  P : ℤ → ℤ
  Q : ℤ → ℤ
  Z₀ : Grid
  src : List Point

def tab (X Y : ℤ) (f : ℤ → ℤ) : Array ℤ := ((List.range (X + Y + 1).toNat).map fun k => f (k - X)).toArray
def get1 (X : ℤ) (a : Array ℤ) (s : ℤ) : ℤ := a.getD (s + X).toNat 0
def rows (w : World) : List ℤ := (List.range (w.X + w.Y + 1).toNat).map fun k => (k : ℤ) - w.X
def matrix (w : World) (Z : Grid) : Array (Array ℤ) :=
  let B := between w.P w.Q Z
  ((rows w).map fun s => ((rows w).map fun t => ex B (vertex w.P s) (vertex w.Q t)).toArray).toArray
def get2 (X : ℤ) (a : Array (Array ℤ)) (s t : ℤ) : ℤ := (a.getD (s + X).toNat #[]).getD (t + X).toNat 0
def scores (w : World) (Z : Grid) (i : ℕ) : Array ℤ :=
  let p := w.src.getD i (0, 0)
  tab w.X w.Y fun s => if p ≤ vertex w.P s then sc Z p (vertex w.P s) else 1000

def eyes (w : World) (f : ℕ → ℤ → ℤ) (A : ℤ → ℤ → ℤ) : Eyes where
  P s := do tick; return w.P s
  Q s := do tick; return w.Q s
  f i s := if (w.src.getD i (0, 0)) ≤ vertex w.P s ∧ -w.X ≤ s ∧ s ≤ w.Y ∧ i < w.src.length then do tick; return f i s
    else ⟨12345, 1000000000⟩
  A s t := if -w.X ≤ s ∧ s ≤ w.Y ∧ -w.X ≤ t ∧ t ≤ w.Y then do tick; return A s t else ⟨54321, 1000000000⟩

/-- the label of a row edge is one of the grid -/
def lab (P : ℤ → ℤ) (Z : Grid) (e : ℤ) : Bool :=
  let l := label P e
  Z.any fun z => if l.1 then decide (z.2 = l.2) else decide (z.1 = l.2)

/-- wrong entries, checked entries, forks, wrong flats -/
partial def ok (w : World) (f : ℕ → ℤ → ℤ) (A : ℤ → ℤ → ℤ) (Z : Grid) (T : Node Hist) (a b : ℤ) : ℕ × ℕ × ℕ × ℕ :=
  match T with
  | .flat =>
    (0, 0, 0, ((rows w).filter fun e => decide (a ≤ e ∧ e < b) && (lab w.P w.Z₀ e || lab w.P Z e)).length)
  | .fork θ l r => Id.run do
    let m := (a + b) / 2
    let x := ok w f A Z l a m
    let y := ok w f A Z r (m + 1) b
    let mut bad := 0; let mut n := 0
    let R := (rows w).filter fun s => decide (a ≤ s ∧ s ≤ b)
    for i in List.range w.src.length do
      let p := w.src.getD i (0, 0)
      for t in rows w do
        if R.all fun s => decide (p ≤ vertex w.P s ∧ vertex w.P s ≤ vertex w.Q t) then
          let v := fun s => f i s + A s t
          let win := (R.filter fun s => decide (m < s)).any fun s' => (R.filter fun s => decide (s ≤ m)).all fun s => decide (v s ≤ v s')
          n := n + 1
          if decide (look θ i ≤ t) != win then bad := bad + 1
    if ¬ a < b then bad := bad + 1
    return (bad + x.1 + y.1, n + x.2.1 + y.2.1, 1 + x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

/-- forks repaired by `patch`, and entries that moved there -/
partial def moved (k : ℕ) (d : Edit) (mv : List (ℤ × ℤ × ℤ)) (T T' : Node Hist) (a b : ℤ) : ℕ × ℕ :=
  match T, T' with
  | .fork θ l r, .fork θ' l' r' =>
    let m := (a + b) / 2
    let x := moved k d mv l l' a m
    let y := moved k d mv r r' (m + 1) b
    if hot d.x d.y a b || !(mv.any fun e => decide (a ≤ e.1 ∧ e.1 < b)) then (x.1 + y.1, x.2 + y.2)
    else (1 + x.1 + y.1, ((List.range k).filter fun (i : ℕ) => look θ i ≠ look θ' i).length + x.2 + y.2)
  | _, _ => (0, 0)

def rnd (a b : ℤ) : IO ℤ := do return a + (← IO.rand 0 (b - a).toNat)

def randCut (X Y : ℤ) : IO (ℤ → ℤ) := do
  let mut x := X; let mut y : ℤ := 0; let mut a := #[X]
  for _ in List.range (X + Y).toNat do
    if (← rnd 1 (x + (Y - y))) ≤ x then x := x - 1 else y := y + 1
    a := a.push x
  let c := a
  return fun s => c.getD (s + X).toNat 0

def ins (z : Point) (Z : Grid) : Grid := (Z.filter fun p => decide (p.1 < z.1)) ++ z :: Z.filter fun p => decide (z.1 < p.1)

def sorted (l : List ℤ) : Bool := decide (l.Pairwise (· < ·))

/-- mutant 0: none; 1: no hot stretches; 2: columns one too late; 3: one end of a source change forgotten -/
def run (mutant seed cases steps : ℕ) (lo hi : ℤ) (thick : Bool := false) : IO (ℕ × ℕ) := do
  IO.setRandSeed seed
  let mut c := Array.replicate 14 0
  let mut mx := Array.replicate 4 0
  for _ in List.range cases do
    let X ← rnd lo hi; let Y ← rnd lo hi
    let mut W : Grid := []
    for _ in List.range (X + Y).toNat do
      let z := (← rnd 1 X, ← rnd 1 Y)
      if W.all fun p => decide (p.1 ≠ z.1 ∧ p.2 ≠ z.2) then W := ins z W
    let rk : Point → ℕ := fun z => DynLIS.CubeBlock.rank W z
    let h := (W.map rk).foldr max 0
    if h < 2 then continue
    let a := (← rnd (if (← rnd 0 3) = 0 then 0 else 1) (h - 1)).toNat
    let b := (← rnd (a + 1) h).toNat
    let a := if thick then 1 else a
    let ht ← rnd 5 12
    let b := if thick then min h (a + ht.toNat) else b
    let R := W.map fun z => (z, rk z)
    let Pa := tab X Y (above X Y ((R.filter fun x => x.2 = a + 1).map (·.1)))
    let Qa := tab X Y (above X Y ((R.filter fun x => x.2 = b + 1).map (·.1)))
    let P := get1 X Pa; let Q := get1 X Qa
    let V₁ ← randCut X Y; let V₂ ← randCut X Y; let V₃ ← randCut X Y
    let V := fun s => min (V₁ s) (min (V₂ s) (V₃ s))
    let mut src : List Point := []
    for k in List.range (X + Y + 1).toNat do
      let s : ℤ := k - X
      let p := (min (V s) (P s), min (V s) (P s) + s)
      if (← rnd 0 3) ≠ 0 && (!thick || (← rnd 0 2) = 0) then
        if src.all fun q => decide (p.1 < q.1 ∧ q.2 < p.2) then src := src ++ [p]
    let w : World := ⟨X, Y, P, Q, between P Q W, src⟩
    let raws := fun (A : ℤ → ℤ → ℤ) => (rows w).flatMap fun e =>
      ((rows w).filter fun c => decide (e < Y ∧ c < Y) && decide (raw A e c = 1)).map fun c => (e, c)
    let mut Am := matrix w W; let mut A := get2 X Am
    let mut fs := (List.range src.length).map (scores w W)
    let read := fun (fs : List (Array ℤ)) (i : ℕ) (s : ℤ) => get1 X (fs.getD i #[]) s
    let cells := (raws A).filter fun x => lab P w.Z₀ x.1
    let o := eyes w (read fs) A
    let out := (selOps toy).build 5 X Y o src cells
    let mut s := out.val
    mx := mx.modify 0 (max (out.cost / (cells.length + src.length + 1)))
    let v := ok w (read fs) A (between P Q W) s.root (-X) Y
    c := c.modify 0 (· + v.1 + v.2.2.2) |>.modify 1 (· + v.2.1) |>.modify 2 (· + v.2.2.1)
    for _ in List.range steps do
      let z ← do
        if (← rnd 0 1) = 0 ∧ W ≠ [] then pure (W.getD (← IO.rand 0 (W.length - 1)) (1, 1)) else pure (← rnd 1 X, ← rnd 1 Y)
      let del := decide (z ∈ W)
      if !del && W.any (fun p => decide (p.1 = z.1 ∨ p.2 = z.2)) then continue
      let W' := if del then W.erase z else ins z W
      if !decide (Past P z) then
        for i in List.range src.length do
          let ga := scores w W' i; let g := get1 X ga; let g₀ := read fs i
          let D := (rows w).filter fun s => g s ≠ g₀ s
          fs := fs.set i ga
          let o := eyes w (read fs) A
          if D ≠ [] then
            let x := D.headD 0; let y := D.getLastD 0
            if D.length ≠ (y + 1 - x).toNat then throw (IO.userError "not an interval")
            let r := if mutant = 3 then ⟨⟨s.base, (shift toy o s.base i (x - 1) (x - 1) s.root (-X) Y).val⟩, 0⟩
              else (selOps toy).source o s i x y
            s := r.val; mx := mx.modify 1 (max r.cost)
            c := c.modify 3 (· + 1)
          -- in the middle of the wave
          let v := ok w (read fs) A (between P Q W) s.root (-X) Y
          c := c.modify 0 (· + v.1 + v.2.2.2) |>.modify 1 (· + v.2.1)
          if i + 1 < src.length then c := c.modify 4 (· + 1)
        W := W'
      else if decide (Past Q z) then W := W'
      else
        let Am' := matrix w W'; let A' := get2 X Am'
        let r₀ := raws A; let r₁ := raws A'
        let mv := r₀.flatMap fun x => (r₁.filter fun y => decide (y.1 = x.1 ∧ y.2 ≠ x.2)).map fun y => (x.1, x.2, y.2)
        let box := r₁.filter fun x => decide ((DynLIS.Dom (vertex P x.1) z ∨ DynLIS.Dom (vertex P (x.1 + 1)) z) ∧
          (z ≤ vertex Q x.2 ∨ z ≤ vertex Q (x.2 + 1)))
        let o := eyes w (read fs) A'
        let r := if mutant = 1 ∨ mutant = 2 then
            let d := (locate o s.base z).val
            let d : Edit := if mutant = 1 then ⟨-100, -100, d.c₁, d.c₂⟩ else ⟨d.x, d.y, min (d.c₁ + 1) d.c₂, d.c₂⟩
            ⟨⟨s.base, (fix toy o s.base d mv (byCol box).val s.root (-X) Y).val⟩, 0⟩
          else (selOps toy).strip o s z mv box
        let mo := moved src.length (locate o s.base z).val mv s.root r.val.root (-X) Y
        c := c.modify 11 (· + mo.1) |>.modify 12 (· + mo.2)
        s := r.val; mx := mx.modify 2 (max (r.cost / (mv.length + box.length + src.length + 1)))
        Am := Am'; A := A'; W := W'
        let v := ok w (read fs) A (between P Q W) s.root (-X) Y
        c := c.modify 0 (· + v.1 + v.2.2.2) |>.modify 1 (· + v.2.1) |>.modify 5 (· + 1) |>.modify 6 (· + mv.length)
      let o := eyes w (read fs) A
      for _ in List.range 6 do
        if src.length = 0 then continue
        let i ← IO.rand 0 (src.length - 1); let t ← rnd (-X) Y
        let a₀ ← rnd (-X - 1) (Y + 1); let b₀ ← rnd (-X - 1) (Y + 1)
        let full := (← rnd 0 2) = 0
        let a := if full then -X - 2 else min a₀ b₀; let b := if full then Y + 2 else max a₀ b₀
        let p := src.getD i (0, 0)
        let F := (rows w).filter fun s => decide (a ≤ s ∧ s ≤ b ∧ p ≤ vertex P s ∧ vertex P s ≤ vertex Q t)
        let want := (F.map fun s => read fs i s + A s t).foldl (fun x y => optMax x (some y)) none
        let r := (selOps toy).probe o s i t a b
        mx := mx.modify 3 (max r.cost)
        c := c.modify 7 (· + 1) |>.modify (if want = none then 8 else 9) (· + 1)
        if r.val ≠ want then c := c.modify 10 (· + 1)
  IO.println (s!"mutant {mutant}: WRONG entries {c.getD 0 0}, wrong probes {c.getD 10 0} | entries {c.getD 1 0}, forks at build {c.getD 2 0}, " ++
    s!"source changes {c.getD 3 0}, checks mid-wave {c.getD 4 0}, strip edits {c.getD 5 0}, moved cells {c.getD 6 0}, forks patched {c.getD 11 0} " ++
    s!"with {c.getD 12 0} entries moved, probes {c.getD 7 0} (empty {c.getD 8 0}) | max steps: build/unit {mx.getD 0 0}, " ++
    s!"source {mx.getD 1 0}, strip/unit {mx.getD 2 0}, probe {mx.getD 3 0}")
  return (c.getD 0 0 + c.getD 10 0, c.getD 11 0)

/-- `patched`: at least so many forks were patched. -/
def right (patched : ℕ) (r : IO (ℕ × ℕ)) : IO Unit := do
  let v ← r
  unless v.1 = 0 && patched ≤ v.2 do throw <| IO.userError "NOT AS EXPECTED: wrong, or too few forks"

def seen (r : IO (ℕ × ℕ)) : IO Unit := do
  if (← r).1 = 0 then throw <| IO.userError "NOT AS EXPECTED: the planted error was not seen"

#eval show IO Unit from do
  right 0 (run 0 1 40 10 4 8)
  right 10 (run 0 2 12 14 12 16)
  right 100 (run 0 4 5 40 24 30 true)
  seen (run 1 1 20 10 4 8)
  seen (run 3 1 20 10 4 8)
  seen (run 2 4 5 40 24 30 true)
  IO.println "CUBE SEL OK"

end DynLIS.CubeBlock.K5.Test
