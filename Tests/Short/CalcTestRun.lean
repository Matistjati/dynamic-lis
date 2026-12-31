import Tests.Short.CalcTest

/-!
# Short proof, thm:calc, test: random instances

`all`: wrong runs, and the counters `names`: see `counters`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Calcul.Test

open Steps
open RangeLIS.Curve (Screen Box Piece)
open Toy (tr leg ints bad exactTest)

abbrev Pt := RangeLIS.PaperText.Below.Pt

/-- One run: `kind` 0 leg, 1 low, 2 transfer. -/
def one (seed kind : ℕ) (bug : Bug) : Bool × List ℕ := Id.run do
  let mut s := rnd (seed * 7919 + 13)
  let nx := fun (s : ℕ) => rnd s
  let X := 10
  let n := 9
  s := nx s; let d : ℤ := (draw s 3 : ℕ)
  s := nx s; let e : ℤ := (n - draw s 3 : ℕ)
  -- points
  let mut Z : List Pt := []
  for x in List.range X do
    s := nx s
    let h : ℤ := (1 + draw s n : ℕ)
    if draw s 1000 % 4 ≠ 0 ∧ Z.all (fun c => decide (c.2 ≠ h)) then Z := Z ++ [((x : ℤ) + 1, h)]
  -- cuts
  s := nx s; let t := 1 + draw s 5
  let mut cs : List ℤ := []
  for _ in List.range (t - 1) do
    s := nx s; cs := cs ++ [((draw s (X + 1) : ℕ) : ℤ)]
  cs := 0 :: (cs.mergeSort (fun a b => decide (a ≤ b))) ++ [(X : ℤ)]
  -- events in the range
  s := nx s; let k := draw s 5
  let mut Z' := Z
  let mut hot : List ℤ := []
  let mut kk := 0
  for _ in List.range k do
    s := nx s; let x : ℤ := (1 + draw s X : ℕ)
    s := nx s; let h : ℤ := (1 + draw s n : ℕ)
    match Z'.find? (fun c => decide (c.1 = x)) with
    | some c => if d < c.2 ∧ c.2 ≤ e then Z' := Z'.filter (fun c => decide (c.1 ≠ x)); hot := x :: hot; kk := kk + 1
    | Option.none => if d < h ∧ h ≤ e ∧ Z'.all (fun c => decide (c.2 ≠ h)) then
        Z' := (Z'.filter fun c => decide (c.1 < x)) ++ (x, h) :: Z'.filter (fun c => decide (x < c.1)); hot := x :: hot; kk := kk + 1
  -- names
  let mut src : List Pt := []
  let mut x₀ : ℤ := 6
  for h in ints d e do
    s := nx s
    if draw s 3 ≠ 0 ∧ 0 ≤ x₀ then src := src ++ [(x₀, h)]; s := nx s; x₀ := x₀ - (draw s 4 : ℕ)
  if src = [] then src := [(0, d)]
  let i₁ : ℤ := if kind = 0 then src.length - 1 else if kind = 1 then (d + e) / 2 + 1 else e
  let fsts : List ℤ := if kind = 0 then (i₁ + 1) :: cs.tail.map fun c => ((src.findIdx fun v => decide (v.1 ≤ c) : ℕ) : ℤ) else cs.map fun _ => d
  let C : CalcData := ⟨t, cs.toArray, fsts.toArray, i₁⟩
  let cut := fun f => cs.getD f 0
  let prof := fun (Z : List Pt) (f : ℕ) (i z : ℤ) => if kind = 0 then leg n Z (cut f) (src.getD i.toNat (0, 0)) z else if kind = 2 then tr n Z 0 (cut f) i z else
    let w := fun x => min 0 (tr n Z 0 X (min i i₁) i₁ - tr n Z 0 X (min x i₁) i₁)
    if f = 0 then w z else (ints d e).foldl (fun m x => max m (w x + tr n Z 0 (cut f) x z)) (-100000)
  let i₀ := C.fst t
  let tab := fun (Z : List Pt) => ((List.range (t + 1)).map fun f => mkTab (C.fst f) i₁ d e (prof Z f)).toArray
  let tabT := fun (Z : List Pt) => ((List.range (t + 1)).map fun f => mkTab d e d e (tr n Z (cut (f - 1)) (cut f))).toArray
  let (F0, F1, T0, T1) := (tab Z, tab Z', tabT Z, tabT Z')
  let I : Inst := ⟨n, C, d, e, fun b f => ((if b then F1 else F0).getD f ⟨0, -1, 0, -1, #[]⟩).at_, fun b f => ((if b then T1 else T0).getD f ⟨0, -1, 0, -1, #[]⟩).at_⟩
  s := nx s; let m := if draw s 2 = 0 then 0 else 1 + draw s 1000
  let T := toyTrio I bug m
  let X' := toyParts I bug m
  let scr := calcWith T n C d e noDesk X' kk
  let slow := slowScreen (⟨T, n, C, d, e, noDesk, X', kk, 8⟩ : Env Unit)
  -- lists
  s := nx s; let len := draw s 9
  let mut rs : List ℤ := []
  let mut zs : List ℤ := []
  for _ in List.range (2 * len) do
    s := nx s; rs := rs ++ [i₀ + (draw s (i₁ - i₀ + 1).toNat : ℕ)]
    s := nx s; zs := zs ++ [d + (draw s (e - d + 1).toNat : ℕ)]
  let le := fun a b : ℤ => decide (a ≤ b)
  let ra := (rs.mergeSort le).toArray
  let za := (zs.mergeSort le).toArray
  let ps := (List.range (2 * len)).map fun j => (ra.getD j 0, za.getD j 0)
  let bs := (List.range len).map fun j => (⟨ra.getD (2 * j) 0, ra.getD (2 * j + 1) 0, za.getD (2 * j) 0, za.getD (2 * j + 1) 0⟩ : Box)
  let D := I.gap t
  let want := ps.map fun x => D x.1 x.2
  let v1 := (scr.points ps).val
  let v2 := if kk = 0 then want else (slow.points ps).val
  let t1 := (scr.test bs).val
  let t2 := if kk = 0 then bs.map (fun _ => some 0) else (slow.test bs).val
  let right := fun (L : List (Option ℤ)) => decide (L.length = bs.length) && (bs.zip L).all fun x => match x.2 with
    | some c => (ints x.1.r₁ x.1.r₂).all fun i => (ints x.1.c₁ x.1.c₂).all fun z => D i z == c
    | Option.none => true
  let flat := bs.map fun b => (exactTest D b).isSome
  let flags := t2.countP Option.isNone
  -- "fewer than `t`" mixed ones, and `≲ k` in each group
  let few := m ≠ 0 || decide (flags ≤ t + 6 * kk * (t + 1))
  let ok := v1 == want && v2 == want && right t1 && right t2 && few
  let mixed := bs.countP fun b => (List.range t).any fun f => decide (b.r₁ < C.fst f ∧ C.fst f ≤ b.r₂)
  let calm := (List.range t).countP fun f => hot.all fun x => decide (¬ (cut f < x ∧ x ≤ cut (f + 1)))
  let b2n := fun b : Bool => if b then 1 else 0
  return (ok, [b2n (decide (kk = 0)), b2n (decide (t = 1)), (List.range t).countP fun f => decide (cut f = cut (f + 1)), if kk = 0 then 0 else calm, want.countP fun v => v != 0,
    (ps.zip ps.tail).countP fun x => x.1 == x.2, mixed, flags, (flat.zip t2).countP fun x => x.1 && x.2.isNone, t2.countP Option.isSome,
    (bs.zip t2).countP fun x => x.2.isSome && decide (x.1.r₁ < x.1.r₂ ∧ x.1.c₁ < x.1.c₂) && x.2 != some 0])

/-- Runs without an event; with one group; empty groups; groups without an event in other runs; points with a change; repeated points; boxes with different first cuts; flags of the slower helper; flags on constant boxes; constants found; constants `≠ 0` on boxes with several rows and columns. -/
def all (N₀ N kind : ℕ) (bug : Bug) : ℕ × List ℕ := Id.run do
  let mut r := (0, List.replicate 11 0)
  for i in List.range N do
    let o := one (N₀ + i) kind bug
    r := (r.1 + (if o.1 then 0 else 1), (r.2.zip o.2).map fun x => x.1 + x.2)
  return r

end RangeLIS.Short.Calcul.Test
