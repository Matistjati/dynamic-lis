import RangeLIS.Curve.OOpenDefs
import RangeLIS.Curve.ODivDefs

/-!
# O2, O3: the programs against brute force (tests, no theorem)

**Paper:** `lem:divider`, `lem:opening`.

Random points in a slab of `g` groups, random `a < μ ≤ b`.  Every group is halved into crossings; a crossing is an ordinary term, or one or two layers at a random slot (all heights as pivots, or the even and the odd ones apart, so that a layer can miss).
Compared: every entry of the crossing; every entrance store; every version, by all restricted first questions and all second questions with both ties; the period comparison; the turned divider; the screen and the initial corrections of `Q_t - Q_s`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low.OTest

open Steps

abbrev P2 := ℤ × ℤ

/-- Longest increasing chain with slots in `(s, s']` and heights in `(x, j]`. -/
def lis (P : List P2) (s s' x j : ℤ) : ℤ := Id.run do
  let L := P.filter fun p => s < p.1 && p.1 ≤ s' && x < p.2 && p.2 ≤ j
  let mut B : List (ℤ × ℤ) := []
  for p in L do
    let m := B.foldl (fun m q => if q.1 < p.2 then max m q.2 else m) 0
    B := (p.2, m + 1) :: B
  return B.foldl (fun m q => max m q.2) 0

def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407
def rnd (s : UInt64) (k : ℕ) : ℕ := ((s >>> 33).toNat) % (max k 1)

def range (l h : ℤ) : List ℤ := (List.range (h + 1 - l).toNat).map fun i => l + i

structure Tst where
  term : TermOps Ver
  lay : Option Layered
  pl : Option Plain
  A : ℤ → ℤ → ℤ
  C : ℤ → ℤ → ℤ

/-- The terms of the pairs `l ≤ x ≤ j ≤ h` in the slots `(s, s']`. -/
def terms (P : List P2) (s s' : ℤ) : ℕ → UInt64 → ℤ → ℤ → List Tst
  | 0, _, _, _ => []
  | fuel + 1, r, l, h => Id.run do
    let L : ℤ := 1000
    if l = h then
      let A := fun _ _ => (0 : ℤ)
      let T : Plain := ⟨l, l, l, l, 1, fun x j => return A x j⟩
      return [⟨T.ops, none, some T, A, A⟩]
    let m := (l + h) / 2
    let r := next r
    let A := fun x j => lis P s s' x j
    let c := s + rnd (next r) ((s' - s).toNat + 1)
    let here : List Tst := if rnd r 3 = 0 then
        let T : Plain := ⟨l, m, m + 1, h, 8, fun x j => return A x j⟩
        [⟨T.ops, none, some T, A, A⟩]
      else
        let mk := fun (o k : ℤ) =>
          let p₁ := (h - l - o) / k
          let hp := fun p : ℤ => l + o + k * p
          let A := fun x p => if x ≤ hp p then lis P s c x (hp p) else -L * (x - hp p)
          let C := fun p j => if hp p ≤ j then lis P c s' (hp p) j else -L * (hp p - j)
          let T : Layered := ⟨l, m, m + 1, h, 0, p₁, 8, fun x p => return A x p, fun p j => return C p j, fun p => return hp p⟩
          (⟨T.ops, some T, none, A, C⟩ : Tst)
        if rnd r 3 = 1 then [mk 0 1] else [mk 0 2, mk 1 2]
    return here ++ terms P s s' fuel (next r) l m ++ terms P s s' fuel (next (next r)) (m + 1) h

def block (T : List Tst) : Block Ver where
  N := T.length
  term k := match T[k]? with | some t => t.term | none => ⟨0, 0, 0, 0, return default, fun s _ => return s, fun _ _ => return none⟩
  ends j := return (List.range T.length).filter fun k => match T[k]? with | some t => t.term.z₀ ≤ j && j ≤ t.term.z₁ | none => false
  across x := return (List.range T.length).filter fun k => match T[k]? with | some t => t.term.x₀ < x && x ≤ t.term.x₁ | none => false
where default : Ver := ⟨((RangeLIS.BelowHalf.Store.Vec.start 0 0).val, .nil), none⟩

def best (l h : ℤ) (f : ℤ → ℤ) : ℤ × ℤ × ℤ := Id.run do
  let mut v := f l
  let mut a := l
  let mut b := l
  for x in range l h do
    if f x > v then v := f x; a := x; b := x
    else if f x = v then b := x
  return (v, a, b)

/-- Errors in what is kept of a group; `F` the true incoming family; counters: versions with a changed weight, ties, terms. -/
def kept (T : List Tst) (K : Kept Ver) (a n₁ d e : ℤ) (F : ℤ → ℤ → ℤ) : ℕ × ℕ × ℕ × ℕ := Id.run do
  let mut bad := 0
  let mut moved := 0
  let mut ties := 0
  for i in range a n₁ do
    for x in range d e do
      if (famReadT K.store i x).val ≠ F i x then bad := bad + 1
    for k in List.range T.length do
      match T[k]?, (K.vers.getT i k).val with
      | some t, some s =>
        let w := fun x => F i x - F i t.term.x₀
        if (range t.term.x₀ t.term.x₁).any fun x => w x ≠ 0 then moved := moved + 1
        let q := fun (ar : Entry) (X : Slab) => Id.run do
          let mut bad := 0
          for p in range X.p₀ X.p₁ do
            for u in range X.x₀ X.x₁ do
              for v in range u X.x₁ do
                let r := (oneAskT ar X s.one p u v).val
                if r ≠ best u v (fun x => w x + t.A x p) then bad := bad + 1
          return bad
        match t.lay, t.pl with
        | some Y, _ =>
          bad := bad + q Y.a Y.slab
          let W := fun p => (best Y.x₀ Y.x₁ fun x => w x + t.A x p).1
          let s₂ := (Y.twoStart s).val
          for j in range Y.z₀ Y.z₁ do
            let r := (Y.twoSolver.ask s₂ j).val
            let o := best Y.p₀ Y.p₁ fun p => W p + t.C p j
            if r ≠ o then bad := bad + 1
            if o.2.1 ≠ o.2.2 then ties := ties + 1
          -- one private shift
          let v := Y.p₀ + (Y.p₁ - Y.p₀) / 3
          let v' := Y.p₀ + 2 * (Y.p₁ - Y.p₀) / 3
          let s₃ := (Y.twoSolver.shift s₂ (i % 2 = 0) v v').val
          for j in range Y.z₀ Y.z₁ do
            let o := best Y.p₀ Y.p₁ fun p => W p + t.C p j + if v ≤ p && p ≤ v' then (if i % 2 = 0 then 1 else -1) else 0
            if (Y.twoSolver.ask s₃ j).val ≠ o then bad := bad + 1
        | none, some Y => bad := bad + q Y.a Y.slab
        | _, _ => bad := bad + 1
      | _, _ => bad := bad + 1
  return (bad, moved, ties, T.length)

structure Sum where
  bad : ℕ := 0
  drops : ℕ := 0
  rises : ℕ := 0
  moved : ℕ := 0
  ties : ℕ := 0
  none : ℕ := 0
  flags : ℕ := 0
  runs : ℕ := 0
  period : ℕ := 0
deriving Repr

/-- `X` slots, heights a permutation-like list. -/
def points (r : UInt64) (X H : ℕ) : List P2 := Id.run do
  let mut r := r
  let mut hs := (List.range H).map fun i => (i : ℤ) + 1
  let mut L : List P2 := []
  for s in List.range X do
    r := next r
    if hs.length > 0 && rnd r 5 > 0 then
      let bias := rnd (next r) 2
      let k := if bias = 0 then rnd (next (next r)) hs.length else min (rnd (next (next r)) 3) (hs.length - 1)
      L := L ++ [((s : ℤ) + 1, hs[k]!)]
      hs := hs.eraseIdx k
  return L

def rows (P : List P2) (r : UInt64) (cuts : List ℤ) (d e : ℤ) : List (List Tst) := (cuts.zip cuts.tail).map fun c => terms P c.1 c.2 8 (r + UInt64.ofNat c.1.natAbs) d e

-- names run from the middle of `a … μ`, sites from `a`: on `x ≥ i` the inputs are zero at every date
/-- One opening against brute force. `mode` 2 is a control: the versions are compared with the family of the name before. -/
def one (S : Sum) (r : UInt64) (X H g : ℕ) (mode : ℕ := 0) : Sum := Id.run do
  let mut S := S
  let P := points r X H
  let a : ℤ := rnd (next r) (H / 2)
  let μ := a + 1 + rnd (next (next r)) (H / 2)
  let b := μ + rnd (next (next (next r))) (H + 1 - μ.toNat)
  let cuts := (List.range (g + 1)).map fun k => ((k * X / g : ℕ) : ℤ)
  let back := P.reverse.map fun p => ((1 - p.1, μ + 1 - p.2) : P2)
  let cuts' := cuts.reverse.map fun c => -c
  let R := rows P r cuts a b
  let R' := rows back (next r) cuts' 0 (μ - a)
  let O := (openT a μ b (R'.map block) (R.map block)).val
  let q := fun x => lis P 0 X (min x μ) μ
  for i in range a μ do
    for j in range μ b do
      let t := lis P 0 X i j
      if rectSum' O.rects i j ≠ t || (O.index.readT i j).val ≠ t then S := { S with bad := S.bad + 1 }
  -- entrance families by the definition of O1
  let fam := fun (y i x : ℤ) => (best a x fun s => min 0 (q i - q s) + lis P 0 y s x).1
  for k in List.range g do
    match R[k]?, O.front[k]?, cuts[k]? with
    | some T, some K, some c =>
      let F := fun i x => if mode = 2 then fam c (max a (i - 1)) x else fam c i x
      let (x, m, t, _) := kept T K a μ a b F
      S := { S with bad := S.bad + x, moved := S.moved + m, ties := S.ties + t }
    | _, _, _ => S := { S with bad := S.bad + 1 }
    match R'[k]?, O.back[k]?, cuts'[k]? with
    | some T, some K, some c =>
      let F := fun _ x => lis back (-(X : ℤ)) c 0 x
      let (x, m, t, _) := kept T K 0 0 0 (μ - a) F
      S := { S with bad := S.bad + x, moved := S.moved + m, ties := S.ties + t }
    | _, _, _ => S := { S with bad := S.bad + 1 }
  -- BackProfile
  for x in range a μ do
    if lis back (-(X : ℤ)) 0 0 (μ - x) ≠ q x then S := { S with bad := S.bad + 1 }
  S := { S with drops := S.drops + (range (a + 1) μ).countP fun i => q i ≠ q (i - 1), rises := S.rises + O.rects.length }
  -- a second date after some events: the period and O2
  let z := rnd (next (next (next (next r)))) 5
  let P' := (P.eraseIdx z).eraseIdx (z + 2)
  let out := (P.filter fun p => !(P'.contains p)).filter fun p => a < p.2 && p.2 ≤ b
  let k := out.length
  let R₂ := rows P' (next (next r)) cuts a b
  let back₂ := P'.reverse.map fun p => ((1 - p.1, μ + 1 - p.2) : P2)
  let R₂' := rows back₂ (next r) cuts' 0 (μ - a)
  let O₂ := (openT a μ b (R₂'.map block) (R₂.map block)).val
  let N := (periodT a μ b O.rects O₂.rects).val
  let D := fun i j => lis P' 0 X i j - lis P 0 X i j
  for i in range a μ do
    for j in range μ b do
      if D i j ≠ 0 then S := { S with period := S.period + 1 }
      for i' in range i μ do
        for j' in range j b do
          let flat := (range i i').all fun x => (range j j').all fun y => D x y = D i j
          if (N.testT ⟨i, i', j, j'⟩).val ≠ (if flat then some (D i j) else none) then S := { S with bad := S.bad + 1 }
  let q' := fun x => lis P' 0 X (min x μ) μ
  let q₀ := fun x : ℤ => (x * x) % 3
  let runs := fun (f : ℤ → ℤ) => (mergeT ((range a μ).map fun x => ((x, x, f x) : Piece))).val
  let A := runs fun x => q x - q₀ x
  let A' := runs fun x => q' x - q₀ x
  if (gapT A A').val ≠ runs (fun x => q' x - q x) || (gapT A A').val.length > 2 * k + 1 then S := { S with bad := S.bad + 1 }
  let Q := (inputT a μ b A A').val
  let E := fun i x => min 0 (q' i - q' x) - min 0 (q i - q x)
  -- an ordered list of boxes and of segments
  let m := (μ - a) / 2
  let Bs : List Box := (range 0 m).map fun t => ⟨min μ (a + m + t), min μ (a + m + t + 1), min b (a + 2 * t), min b (a + 2 * t + 2)⟩
  let T := (Q.test Bs).val
  if T.length ≠ Bs.length || T.countP Option.isNone > 6 * k then S := { S with bad := S.bad + 1 }
  for (B, o) in Bs.zip T do
    match o with
    | none => S := { S with flags := S.flags + 1 }
    | some c =>
      S := { S with none := S.none + 1 }
      for i in range B.r₁ B.r₂ do
        for x in range B.c₁ B.c₂ do
          if E i x ≠ c then S := { S with bad := S.bad + 1 }
  let Ls := (range 0 m).map fun t => ((min μ (a + m + t + 1), min b (a + 2 * t), min b (a + 2 * t + 2)) : ℤ × ℤ × ℤ)
  let W := (firstRunsT Q 7 Ls).val
  for (l, w) in Ls.zip W do
    let g := (mergeT ((range l.2.1 l.2.2).map fun x => ((x, x, E l.1 x) : Piece))).val
    if w.length > 1 then S := { S with runs := S.runs + 1 }
    if w ≠ g then S := { S with bad := S.bad + 1 }
  return S
where
  rectSum' (rs : List Rect) (i j : ℤ) : ℤ := (rs.map fun x => if x.1.r₁ ≤ i && i ≤ x.1.r₂ && x.1.c₁ ≤ j && j ≤ x.1.c₂ then x.2 else 0).sum

def many (n : ℕ) (X H g : ℕ) (mode : ℕ := 0) : Sum := (List.range n).foldl (fun S t => one S (next (next (UInt64.ofNat (7919 * t + X + 31 * H + g)))) X H g mode) {}

#eval many 40 6 6 2
#eval many 25 9 8 3
#eval many 12 12 11 3
#eval many 25 9 8 1
-- a control that must fail: the versions compared with those of the name before
#eval many 25 9 8 3 2

end RangeLIS.Curve.Low.OTest
