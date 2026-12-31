import Tests.Curve.STest
import RangeLIS.Curve.SRawDefs

/-!
# A run of the tests of one raw factor, with high cells and layers, against brute force

**Paper:** `thm:two-dates`.

The first or the last of three factors is raw: `M_d = A_d ⊗ C_d` on five indices with five base pivots; its rectangle is cut into at most four parts, some of them high cells with `Q = 20` layers, the others ordinary terms.  A layer repeats some base pivots and shifts its legs by a function of the pivot, so all layers cover all pairs, with contacts at different places.
Only the parts whose scores differ between the dates are listed.  Every note lacks one layer.  `rawT` runs with these services inside `prodScreen` and `thinScreen`; every answer is compared with the difference of the products by brute force.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.SRun

def layers : ℕ := 20

/-- The base pivots of layer `γ`, in order, with repetitions. -/
def pivots (γ : ℕ) : List ℤ := (List.range sz).flatMap fun (p : ℕ) => List.replicate (1 + (γ * 7 + p * 3) % 3) (p : ℤ)

def shift (γ p : ℕ) : ℤ := ((γ + 3) * (p + 5) * 7919 % 11 : ℕ)

/-- One layer: the number of its pivots, and tables of its legs at both dates. -/
structure LayTab where
  n : ℕ
  a : Array (Array ℤ)
  a' : Array (Array ℤ)
  c : Array (Array ℤ)
  c' : Array (Array ℤ)
  deriving Inhabited

/-- The layer `γ` over the base legs `a, a'` (sites × base pivots) and `c, c'`. -/
def layTab (a a' c c' : Array (Array ℤ)) (γ : ℕ) : LayTab :=
  let P := pivots γ
  let f := fun (a : Array (Array ℤ)) => ((List.range sz).map fun (x : ℕ) => (P.mapIdx fun i p => at2 a x p + shift γ i).toArray).toArray
  let g := fun (c : Array (Array ℤ)) => (P.mapIdx fun i p => ((List.range sz).map fun (j : ℕ) => at2 c p j - shift γ i).toArray).toArray
  ⟨P.length, f a, f a', g c, g c'⟩

/-- The raw factor, its layers, the ends of the cuts of the rectangle (`5`: none), and which of the four parts are high cells. -/
structure Base where
  tab : Tab
  lay : Array LayTab
  xs : ℕ
  zs : ℕ
  high : List Bool

def Base.first (b : Base) (γ : ℕ) (d : Bool) (x p : ℤ) : ℤ := let l := b.lay.getD γ default; at2 (if d then l.a' else l.a) x p

def Base.last (b : Base) (γ : ℕ) (d : Bool) (p j : ℤ) : ℤ := let l := b.lay.getD γ default; at2 (if d then l.c' else l.c) p j

def times (a c : Array (Array ℤ)) : Array (Array ℤ) := table fun x j => (idx.map fun p => at2 a x p + at2 c p j).foldl max (-1000000)

def baseOf (a a' c c' : Array (Array ℤ)) (xs zs : ℕ) (high : List Bool) : Base := ⟨⟨#[0, 0, 0, 0, 0], times a c, times a' c'⟩, ((List.range layers).map (layTab a a' c c')).toArray, xs, zs, high⟩

/-- The least optimal paths of all pairs, stored. -/
structure Memo where
  old : Array (List ℤ × ℤ)
  new : Array (List ℤ × ℤ)

def memo (T : List Tab) : Memo := let f := fun d => (idx.flatMap fun i => idx.map fun j => best T d (i, j)).toArray; ⟨f false, f true⟩

def Memo.get (m : Memo) (d : Bool) (x : ℤ × ℤ) : List ℤ × ℤ := (if d then m.new else m.old).getD (x.1.toNat * sz + x.2.toNat) ([], 0)

/-- The parts of the rectangle that are listed: some score differs. -/
def Base.parts (b : Base) : List (ℕ × Box × Bool) :=
  let all := [(0, (⟨0, b.xs - 1, 0, b.zs - 1⟩ : Box)), (1, ⟨0, b.xs - 1, b.zs, 4⟩), (2, ⟨b.xs, 4, 0, b.zs - 1⟩), (3, ⟨b.xs, 4, b.zs, 4⟩)]
  (all.zip b.high).filterMap fun (z, h) => if (cells z.2).any fun x => at2 b.tab.m' x.1 x.2 ≠ at2 b.tab.m x.1 x.2 then some (z.1, z.2, h) else none

/-- A screen by brute force; `free`: planted error, it passes everything with zero. -/
def force (free : Bool) (D : ℤ → ℤ → ℤ) : Screen where
  points L := Steps.mapL (fun x => D x.1 x.2) L
  test L := Steps.mapL (fun b =>
    let l := (List.range (b.r₂ - b.r₁ + 1).toNat).flatMap fun (s : ℕ) => (List.range (b.c₂ - b.c₁ + 1).toNat).map fun (t : ℕ) => D (b.r₁ + s) (b.c₁ + t)
    if free then some 0 else if l.all fun v => v = l.headD 0 then some (l.headD 0) else none) L

/-- The runs of `g` on `lo … hi`. -/
def runsOf (g : ℤ → ℤ) (lo hi : ℤ) : List Piece :=
  ((List.range (hi - lo + 1).toNat).map fun (t : ℕ) => lo + t).foldr (fun x L => match L with
    | [] => [(x, x, g x)]
    | p :: L => if p.2.2 = g x then (x, p.2.1, g x) :: L else (x, x, g x) :: p :: L) []

/-- `bug = 0`: right.  Planted errors: `1`, the first legs are not tested; `2`, the last legs are not tested; `3`, neither; `4`, the four lines are not tested; `5`, the listed ordinary terms are not tested; `6`, the first listed part is left out. -/
def Base.raw (b : Base) (bug : ℕ) : RawS ℕ :=
  let P := if bug = 6 then b.parts.tail else b.parts
  let D := fun x j => at2 b.tab.m' x j - at2 b.tab.m x j
  ⟨P.filterMap fun z => if z.2.2 then none else some ⟨z.2.1, force (bug = 5) D⟩,
   P.filterMap fun z => if z.2.2 then some ⟨z.2.1, (List.range layers).map fun γ => ⟨100 * z.1 + γ, 0, ((b.lay.getD γ default).n : ℤ) - 1,
        force (bug = 1 || bug = 3) fun x p => b.first γ true x p - b.first γ false x p, force (bug = 2 || bug = 3) fun p j => b.last γ true p j - b.last γ false p j⟩,
      fun a s => ⟨let g := if a then D (if s then z.2.1.r₂ else z.2.1.r₁) else fun x => D x (if s then z.2.1.c₂ else z.2.1.c₁)
                  let r := sideOf a z.2.1
                  if bug = 4 then [(r.1, r.2, 0)] else runsOf g r.1 r.2, 1⟩⟩ else none⟩

/-- The first contacts of the edge `(x, j)` in the listed cell with this pair; one layer is left out. -/
def Base.note (b : Base) (d : Bool) (x j : ℤ) : Notes ℕ :=
  b.parts.flatMap fun z => if z.2.2 ∧ z.2.1.r₁ ≤ x ∧ x ≤ z.2.1.r₂ ∧ z.2.1.c₁ ≤ j ∧ j ≤ z.2.1.c₂ then
    (List.range layers).filterMap fun γ =>
      if γ = (x.toNat * 5 + j.toNat * 3 + (if d then 7 else 0)) % layers then none
      else ((List.range (b.lay.getD γ default).n).find? fun (p : ℕ) => b.first γ d x p + b.last γ d p j = at2 (if d then b.tab.m' else b.tab.m) x j).map fun (p : ℕ) => (100 * z.1 + γ, (p : ℤ))
  else []

/-- The factor at the place `pos` is raw, the others have ordinary tests. -/
def rawWalker (b : Base) (T : List Tab) (M : Memo) (pos bug : ℕ) : Walker (Notes ℕ) :=
  let R := b.raw bug
  { path := fun d L => Steps.mapL (fun x => let r := M.get d x; (r.1, (List.range 3).map fun k => if k = pos then b.note d (r.1.getD k 0) (r.1.getD (k + 1) 0) else [], r.2)) L
    test := fun k L => if k = pos then rawT R L else Steps.mapL (fun x => flat (T.getD k default) (x.box false) && flat (T.getD k default) (x.box true)) L
    low := fun i => ⟨low T i, 1⟩ }

/-- How the places of the raw factor are, for the counters. -/
structure Seen where
  /-- passed with both dates in one listed high cell -/
  same : ℕ := 0
  /-- passed with exactly one date in a listed high cell -/
  edge : ℕ := 0
  /-- failed in a high cell with both dates, although the raw difference is constant at both dates -/
  legs : ℕ := 0
  /-- failures of the test `monge` for the tables -/
  odd : ℕ := 0
  /-- failures; steps and their bound (`rawT_spec`); lists over the bound -/
  fails : ℕ := 0
  steps : ℕ := 0
  price : ℕ := 0
  bad : ℕ := 0
  deriving Repr

def inBox (b z : Box) : Bool := within b z

/-- One list of places at the raw factor. -/
def look (b : Base) (T : List Tab) (M : Memo) (pos bug : ℕ) (s : Seen) (L : List Box) : Seen :=
  let R := b.raw bug
  let C : List (Case (Notes ℕ)) := (L.filter fun b => b.r₁ ≤ b.r₂).map fun z => ⟨.of fun d => let p := (M.get d (z.r₁, z.c₁)).1; let q := (M.get d (z.r₂, z.c₂)).1; ⟨p.getD pos 0, q.getD pos 0, p.getD (pos + 1) 0, q.getD (pos + 1) 0⟩,
    .of fun d => .of fun e => let p := (M.get d (if e then (z.r₂, z.c₂) else (z.r₁, z.c₁))).1; b.note d (p.getD pos 0) (p.getD (pos + 1) 0)⟩
  let r := rawT R C
  let s := (C.zip r.val).foldl (fun s (x, t) =>
    let both := R.high.any fun h => inBox (x.box false) h.box && inBox (x.box true) h.box
    let one := R.high.any fun h => inBox (x.box false) h.box != inBox (x.box true) h.box
    let fl := flat (T.getD pos default) (x.box false) && flat (T.getD pos default) (x.box true)
    { s with same := s.same + (if t && both then 1 else 0), edge := s.edge + (if t && one then 1 else 0), legs := s.legs + (if !t && both && fl then 1 else 0), fails := s.fails + (if t then 0 else 1) }) s
  let q := layers
  let n := C.length
  let k := R.usual.length + R.high.length
  -- the services cost one step for each box
  let price := (q + 1) * (4 + 4 * q + 160) * (n + 1 + k) + 60 * k * (Nat.log 2 (n + 1) + 1) + 20 * (q + 1) * (k * 20)
  { s with steps := s.steps + r.cost, price := s.price + price, bad := s.bad + (if r.cost ≤ price ∧ r.val.length = n then 0 else 1) }

/-- A factor on `a x ≤ j` whose second date changes some densities (one in `p`) and some potentials (one in `q`) by one: both dates have increasing differences by construction. -/
def near (a : Array ℤ) (p q : ℕ) : Rnd Tab := do
  let w ← (List.range (sz * sz)).mapM fun _ => rnd 0 3
  let v ← (List.range (sz * sz)).mapM fun _ => rnd 1 p
  let r ← (List.range (2 * sz)).mapM fun _ => rnd 0 3
  let u ← (List.range (2 * sz)).mapM fun _ => rnd 1 (2 * q)
  let w := (w.map fun x => if x = 3 then (1 : ℤ) else 0).toArray
  let v := v.toArray; let r := r.toArray; let u := u.toArray
  let mat := fun (new : Bool) => table fun x j =>
    ((List.range (x.toNat + 1)).map fun s => ((List.range (j.toNat + 1)).map fun t => let e := w.getD (s * sz + t) 0; if new && v.getD (s * sz + t) 0 = 1 then 1 - e else e).sum).sum
      + (((List.range (2 * sz)).filter fun i => i = x.toNat ∨ i = sz + j.toNat).map fun i => (if i < sz then (1 : ℤ) else -2) * r.getD i 0 + (if new then (if u.getD i 0 = 1 then 1 else if u.getD i 0 = 2 then -1 else 0) else 0)).sum
  return ⟨a, mat false, mat true⟩

def base : Rnd Base := do
  let p ← rnd 6 40
  let q ← rnd 3 12
  let t ← near #[0, 0, 0, 0, 0] p q
  let u ← near #[0, 0, 0, 0, 0] p q
  let xs ← rnd 1 5
  let zs ← rnd 1 5
  let h ← (List.range 4).mapM fun _ => rnd 0 3
  return baseOf t.m t.m' u.m u.m' xs zs (h.map fun x => x ≠ 0)

def oneRaw (bug : ℕ) (c : Count × Count × ℕ × Seen) : Rnd (Count × Count × ℕ × Seen) := do
  let b ← base
  let t ← near (← sorted sz (if (← rnd 0 2) = 0 then 2 else 0)) 20 8
  let u ← near (← sorted sz 0) 20 8
  let k ← rnd 0 1
  -- in half of the products only the raw factor changes
  let (t, u) := if k = 0 then (t, u) else (⟨t.adm, t.m, t.m⟩, ⟨u.adm, u.m, u.m⟩)
  let pos := 2 * (← rnd 0 1)
  let T := if pos = 0 then [b.tab, t, u] else [t, u, b.tab]
  let M := memo T
  let g := at2 (table (gain T))
  let Q := prodScreen (rawWalker b T M pos bug) 3 3
  let c₁ := allBoxes.foldl (fun c x => judge T g c x ((Q.test [x]).val.headD none)) c.1
  let mut c₂ := c.2.1
  let mut s := c.2.2.2
  for _ in List.range 4 do
    let L ← someBoxes 40
    c₂ := (L.zip ((thinScreen Q 5).test L).val).foldl (fun c x => judge T g c x.1 x.2) c₂
    if (idx.all fun x => low T x ≤ 0) then s := look b T M pos bug s L
  unless T.all fun t => monge t.adm t.m && monge t.adm t.m' do s := { s with odd := s.odd + 1 }
  return (c₁, c₂, c.2.2.1 + 1, s)

/-- The example of `STest.lean` as a raw factor: its first two factors are the legs. -/
def fixedRaw (bug : ℕ) : List ℕ := [false, true].flatMap fun back => [5, 3].map fun e =>
  match straddle back with
  | [a, c, s] =>
    let b := baseOf a.m a.m' c.m c.m' e e [true, true, true, true]
    let T := [b.tab, s, s]
    let M := memo T
    let Q := prodScreen (rawWalker b T M 0 bug) 3 3
    (allBoxes.foldl (fun c x => judge T (gain T) c x ((Q.test [x]).val.headD none)) ({} : Count)).wrong
  | _ => 1000

def runRaw (bug : ℕ) (n seed : ℕ) : Count × Count × ℕ × Seen :=
  ((List.range n).foldlM (fun c _ => oneRaw bug c) (({}, {}, 0, {}) : Count × Count × ℕ × Seen) (mkStdGen seed)).run.1

end RangeLIS.Curve.SRun
