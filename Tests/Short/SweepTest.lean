import RangeLIS.Short.SweepKitDefs
import Tests.Short.OldRowTest

/-!
# Test of `lowSweepT`, `coldTermT` and `inputScreenT` against brute force (no theorem depends on this file)

Random points in a slab with 1 to 4 groups (some groups are empty); in each group a random tree of terms, some of them high, with the antichains that hit all pairs as layers, and one empty layer.  All desks are asked for all names and ends, before and after a random shift of the weights.
-/

set_option autoImplicit false

namespace RangeLIS.Short.SweepTest

open RangeLIS.Curve hiding Term Place
open RangeLIS.Curve.Ind (Place)
open RangeLIS.BelowHalf.Meet (Mat)
open OldRow (Old)
open OldRow.Test (draw drawI)
open Pass (Term)

abbrev Pt := ℤ × ℤ

/-- The longest chain in `(u, v]`; `Z` by increasing slots. -/
def lcs (Z : List Pt) (u v : Pt) : ℤ := Id.run do
  let mut D : List (Pt × ℤ) := []
  let mut m : ℤ := 0
  for c in Z do
    if u.1 < c.1 ∧ c.1 ≤ v.1 ∧ u.2 < c.2 ∧ c.2 ≤ v.2 then
      let t := D.foldl (fun b x => if x.1.2 < c.2 then max b (x.2 + 1) else b) 1
      D := (c, t) :: D
      m := max m t
  return m

def rng (l h : ℤ) : List ℤ := (List.range (h - l + 1).toNat).map fun t : ℕ => l + t

/-- A table of a matrix.  (Two definitions: the table must be made once, not at each look.) -/
def tab (r0 r1 c0 c1 : ℤ) (M : Mat) : Array (Array ℤ) := ((rng r0 r1).map fun i => ((rng c0 c1).map fun j => M i j).toArray).toArray
def look (A : Array (Array ℤ)) (r0 c0 : ℤ) : Entry := fun i j => ⟨(A.getD (i - r0).toNat #[]).getD (j - c0).toNat 0, 1⟩

def sideOf (E : Entry) : Side := ⟨E, E, ⟨fun _ => ⟨[], 1⟩, fun _ => ⟨[], 1⟩⟩, fun _ => ⟨default, 1⟩⟩

/-- Extended scores with the slope `Om n`. -/
def tra (n : ℕ) (Z : List Pt) (a b : ℤ) : Mat := fun x z => if x ≤ z then lcs Z (a, x) (b, z) else -Om n * (x - z)

/-- The terms below `lo … hi`; a high term if some antichains of points hit all its pairs. -/
def terms (n : ℕ) (Z : List Pt) (a b : ℤ) : ℕ → ℤ → ℤ → StateM ℕ (List TermView)
  | 0, _, _ => return []
  | s + 1, lo, hi => do
    let T := tra n Z a b
    let mk (t : Term) (leaf : Bool) (high : Bool) : TermView := Id.run do
      let rows := (rng t.X₀ t.X₁).filter fun x => x = t.X₁ ∨ Z.any fun c => c.2 = x + 1
      let pts := (Z.filter fun c => t.X₀ < c.2 ∧ c.2 ≤ t.C₁).length
      let ls : List LayerView := if ¬ high then [] else
        let In := Z.filter fun c => t.X₀ < c.2 ∧ c.2 ≤ t.C₁
        let lev := fun c : Pt => lcs Z (a, t.X₀) c
        let all := (List.range 12).map fun r : ℕ => (In.filter fun c => lev c = (r : ℤ) + 1).mergeSort fun p q => p.2 ≤ q.2
        let ok := all.filter fun L => (rng t.X₀ t.X₁).all fun x => (rng t.C₀ t.C₁).all fun z => L.any fun p => x < p.2 ∧ p.2 ≤ z ∧ lcs Z (a, x) p + lcs Z p (b, z) = T x z
        ok.map fun L =>
          let A := L.toArray
          let p := fun i : ℤ => A.getD (i - 1).toNat (0, 0)
          ⟨A, sideOf (look (tab t.X₀ t.X₁ 1 L.length fun x i => if x ≤ (p i).2 then lcs Z (a, x) (p i) else -Om n * (x - (p i).2)) t.X₀ 1),
            sideOf (look (tab 1 L.length t.C₀ t.C₁ fun i z => if (p i).2 ≤ z then lcs Z (p i) (b, z) else -Om n * ((p i).2 - z)) 1 t.C₀)⟩
      let ls := if ls = [] then [] else ls ++ [⟨#[], sideOf fun _ _ => ⟨0, 1⟩, sideOf fun _ _ => ⟨0, 1⟩⟩]
      let body := if ls = [] then Body.ord (sideOf (look (tab t.X₀ t.X₁ t.C₀ t.C₁ T) t.X₀ t.C₀)) else Body.high ls
      return ⟨t, leaf, body, rows, 1 + (ls.map fun l => l.ps.size).sum, pts⟩
    let leaf := mk ⟨lo, hi, lo, hi⟩ true false
    if hi ≤ lo ∨ (← draw 5) = 0 then return [leaf]
    let m ← drawI lo (hi - 1)
    let A ← terms n Z a b s lo m
    let B ← terms n Z a b s (m + 1) hi
    let high := (← draw 3) ≠ 0
    return mk ⟨lo, m, m + 1, hi⟩ false high :: (A ++ B)

def viewOf (T : List TermView) : GView where
  all := ⟨List.range T.length, 1⟩
  term j := ⟨T[j]?, 1⟩
  ends z := ⟨(List.range T.length).filter fun j => (T[j]?).any fun τ => τ.box.C₀ ≤ z ∧ z ≤ τ.box.C₁, 1⟩
  sites x := ⟨(List.range T.length).filter fun j => (T[j]?).any fun τ => τ.box.X₀ ≤ x ∧ x ≤ τ.box.X₁, 1⟩
  marked := ⟨[], 1⟩
  legs := sideOf fun _ _ => ⟨0, 1⟩

/-- Greatest value, first and last best row. -/
def best (l h : ℤ) (f : ℤ → ℤ) : ℤ × ℤ × ℤ := (rng l h).foldl (fun b s => if b.1 < f s then (f s, s, s) else if b.1 = f s then (b.1, b.2.1, s) else b) (f l, l, l)

/-- Wrong answers of live maxima for the weights `F i` and the matrix `S`, before and after one shift (on a prefix, up). -/
def badOld {τ : Type} (E : Old τ) (r0 r1 c0 c1 i0 i1 : ℤ) (F S : Mat) (cut : ℤ) : ℕ × ℕ := (rng i0 i1).foldl (fun a i => Id.run do
  let s := (E.start i).val
  let s' := ((E.live i).shift s true r0 (min cut r1)).val
  let mut a := a
  for z in rng c0 c1 do
    if ((E.live i).ask s z).val ≠ best r0 r1 (fun x => F i x + S x z) then a := (a.1 + 1, a.2)
    if ((E.live i).ask s' z).val ≠ best r0 r1 (fun x => F i x + (if x ≤ cut then 1 else 0) + S x z) then a := (a.1 + 1, a.2)
    a := (a.1, a.2 + 2)
  for x in rng r0 r1 do if (E.F i x).val ≠ F i x then a := (a.1 + 1, a.2)
  return a) (0, 0)

/-- Wrong answers of the desk of one term, and the number of questions; the third number: questions to layers. -/
def badTerm (E : TermDesk) (τ : TermView) (i0 i1 : ℤ) (F : Mat) (cut : ℤ) : ℕ × ℕ × ℕ := match τ.body with
  | .ord s => let r := badOld E.live τ.box.X₀ τ.box.X₁ τ.box.C₀ τ.box.C₁ i0 i1 F (fun x z => (s.old x z).val) cut; (r.1, r.2, 0)
  | .high ls => (List.range ls.length).foldl (fun a q => match ls[q]? with
    | some l => if l.ps.size = 0 then a else Id.run do
      let fl : Mat := fun x p => (l.fst.old x p).val
      let sl : Mat := fun p z => (l.snd.old p z).val
      let w : Mat := fun i p => (best τ.box.X₀ τ.box.X₁ fun x => F i x + fl x p).1
      let r := badOld (E.site q) τ.box.X₀ τ.box.X₁ 1 l.W i0 i1 F fl cut
      let r' := badOld (E.pivot q) 1 l.W τ.box.C₀ τ.box.C₁ i0 i1 w sl 1
      let mut bad := 0
      for x in rng τ.box.X₀ τ.box.X₁ do for (e, c) in [(false, τ.box.C₀), (true, τ.box.C₁)] do for p in rng 1 l.W do
        let b := best p l.W fun p => fl x p + sl p c
        let g := (E.edge q e x p l.W).val
        if g.1 ≠ b.2.1 ∧ g.1 ≠ b.1 ∨ g.2 ≠ b.1 ∧ g.2 ≠ b.2.1 then bad := bad + 1
      return (a.1 + r.1 + r'.1 + bad, a.2.1 + r.2 + r'.2, a.2.2 + r.2 + r'.2)
    | none => a) (0, 0, 0)

/-- Points with different slots `1 … s` and different heights `1 … n`. -/
def points (s n k : ℕ) : StateM ℕ (List Pt) := do
  let mut Z : List Pt := []
  for _ in [0:k] do
    let c : Pt := (← drawI 1 s, ← drawI 1 n)
    if Z.all fun p => p.1 ≠ c.1 ∧ p.2 ≠ c.2 then Z := c :: Z
  return Z.mergeSort fun p q => p.1 ≤ q.1

/-- One case: (sweep: wrong rectangles or profiles, too many rectangles, wrong desk answers), wrong answers of cold desks, wrong inputs, questions, questions to layers, drops of `dv`. -/
def one (low big : ℕ) (mutant : Bool) : StateM ℕ (List ℕ) := do
  let n := low + (← draw big)
  let s := 12
  let Z ← points s n (← draw (if low = 3 then 13 else 2 * big))
  let t := 1 + (← draw 4)
  let inner := ((← (List.range (t - 1)).mapM fun _ => drawI 0 s) : List ℤ).mergeSort fun p q => p ≤ q
  let cuts : List ℤ := 0 :: (inner ++ [(s : ℤ)])
  let I : Place := ⟨false, 0, s, 0, n, 0⟩
  let μ ← drawI 1 n
  let cut := fun f : ℕ => cuts.getD f 0
  let vs ← (List.range t).mapM fun f => terms n (Z.filter fun c => cut f < c.1 ∧ c.1 ≤ cut (f + 1)) (cut f) (cut (f + 1)) (n + 2) 0 n
  let G := fun f : ℕ => viewOf (vs.getD (f - 1) [])
  let T := tra n Z 0 s
  let Z' := if mutant then Z.drop 1 else Z
  let dT := tab 0 n μ μ (tra n Z' 0 s)
  let dv := fun x : ℤ => look dT 0 μ (min x μ) μ
  let S := (lowSweepT n t I μ dv G).val
  let qT := tab 0 n μ μ T
  let q := fun x : ℤ => (look qT 0 μ (min x μ) μ).val
  let F0 := look (tab 0 μ 0 n fun i x => min 0 (q i - q x)) 0 0
  let Fs := (List.range (t + 1)).map fun f => if f = 0 then F0 else
    let Tf := look (tab 0 n 0 n (tra n Z 0 (cut f))) 0 0
    look (tab 0 μ 0 n fun i z => (best 0 z fun x => (F0 i x).val + (Tf x z).val).1) 0 0
  let F := fun f : ℕ => (fun i x => ((Fs.getD f F0) i x).val : Mat)
  let mut bad := 0
  for x in rng 0 μ do for z in rng μ n do
    if rectSum S.rects x z ≠ T x z then bad := bad + 1
  for x in rng 0 μ do for z in rng 0 n do
    if (Low.famReadT S.last x z).val ≠ F t x z then bad := bad + 1
  let many := if S.rects.length ≤ 2 * (T 0 n).toNat + 1 then 0 else 1
  let c ← drawI 0 n
  let mut d := 0; let mut cold := 0; let mut m := 0; let mut m2 := 0
  for f in List.range t do
    for τ in vs.getD f [] do
      match S.groups[f]? with
      | none => d := d + 1000
      | some g => match (groupDesk n g τ.box).val with
        | none => d := d + 1000
        | some E => let r := badTerm E τ 0 μ (F f) c; d := d + r.1; m := m + r.2.1; m2 := m2 + r.2.2
      let E := (coldTermT n 0 μ (Fs.getD f F0) τ).val
      cold := cold + (badTerm E τ 0 μ (F f) c).1
      -- no names at all
      let E := (coldTermT n 1 0 (Fs.getD f F0) τ).val
      cold := cold + (badTerm E τ 1 0 (F f) c).1
  -- inputs: another date
  let W ← points s n (← draw 5)
  let D := (Z.filter fun c => W.all fun p => p.1 ≠ c.1 ∧ p.2 ≠ c.2) ++ W
  let D := D.mergeSort fun p q => p.1 ≤ q.1
  let qE := tab 0 n μ μ (tra n D 0 s)
  let qD := fun x : ℤ => (look qE 0 μ (min x μ) μ).val
  let Δ := fun x : ℤ => qD x - q x
  let ch := fun b : Box => if (rng b.c₁ b.c₂).all fun j => Δ (n - j) = Δ (n - b.c₁) then some (Δ (n - b.c₁)) else none
  let Q : Screen := ⟨fun L => ⟨L.map fun p => Δ (n - p.2), L.length + 1⟩, fun L => ⟨L.map ch, L.length + 1⟩⟩
  let R := (inputScreenT n 0 n μ Q 1).val
  let w := fun i x : ℤ => min 0 (qD i - qD x) - min 0 (q i - q x)
  let mut inp := 0; let mut flags := 0; let mut boxes := 0
  for i in rng 0 μ do for x in rng 0 n do
    if (R.points [(i, x)]).val ≠ [w i x] then inp := inp + 1
  for _ in [0:10] do
    let i ← drawI 0 μ; let i' ← drawI i μ; let x ← drawI 0 n; let x' ← drawI x n
    boxes := boxes + 1
    match (R.test [⟨i, i', x, x'⟩]).val with
    | [some c] => if ¬ (rng i i').all fun p => (rng x x').all fun j => w p j = c then inp := inp + 1
    | [none] => flags := flags + 1
    | _ => inp := inp + 100
  return [bad, many, d, cold, inp, m, m2, if (S.rects.length > 1) then 1 else 0, flags, boxes, if (rng 0 μ).all fun x => Δ x = 0 then 1 else 0]

/-- Sums over `k` cases. -/
def run (low big k seed : ℕ) (mutant := false) : List ℕ := Id.run do
  let mut s := seed
  let mut r : List ℕ := List.replicate 11 0
  for _ in [0:k] do
    let (x, s') := (one low big mutant).run s
    s := s'; r := List.zipWith (· + ·) r x
  return r

end RangeLIS.Short.SweepTest
