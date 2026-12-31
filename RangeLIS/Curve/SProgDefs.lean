import RangeLIS.Curve.SPlaces

/-!
# S4: the screen of a product, as a program (definitions only)

**Paper:** `lem:flags`, `lem:term-tests`.

"**Obtain the least internal paths for lower-left and upper-right corners.** … Test the projected boxes at each factor. … Compute the four exterior corner differences."

The program knows the product only through a `Walker`: least paths and values at ordered pairs, the tests of one factor on ordered lists of projected boxes, and the domain `l_i ≤ j`.

**Feasibility** (the last paragraph of S4).  The screen is one for the difference *extended by zero* (`wide`) on the whole rectangle of rows and columns: "extend below it by the same negative steep penalty at both dates" (`wide_steep`).
"For an arbitrary box, an empty feasible subset gives difference zero.  Otherwise restrict its lower end in `j` to at least `l_{i_min}` and its upper end in `i` to the last row with `l_i ≤ j_max`" (`clipOneT`).  "A nonzero constant on the feasible subset with some infeasible original entries is a genuine failure on the extended box.  Zero passes" (`answer`).

**Differences from the text.**  (1) A box without a feasible pair is not removed from the lists: it is replaced by the point `(i_min, l_{i_min})`, which keeps the order.  (2) The fourth corner `(i_max, j_min)` of the clipped box may be infeasible; then the first feasible pair above it in the same row is used.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat)
open Steps

/-! ### The extension -/

/-- `D` where `l_i ≤ j`, and zero below. -/
def wide (S : Shape) (D : Mat) : Mat := fun x j => if S.adm x ≤ j then D x j else 0

/-- A matrix with a penalty below its domain. -/
def steep (S : Shape) (pen : Mat) (M : Mat) : Mat := fun x j => if S.adm x ≤ j then M x j else pen x j

theorem wide_steep (S : Shape) (pen : Mat) (D : Bool → Mat) (x j : ℤ) : wide S (fun x j => D true x j - D false x j) x j = steep S pen (D true) x j - steep S pen (D false) x j := by
  unfold wide steep; split
  · rfl
  · omega

/-- All rows of `S`, and all columns from `c₀` on. -/
def rect (S : Shape) (c₀ : ℤ) : Shape := full S.lo (S.hi - 1) c₀ (S.stop - 1)

/-! ### The given operations -/

/-- **Two stored values**, one for each `Bool` (a date, or the lower and the upper corner).  A state of a program holds no functions (COST_MODEL, rule 2): a function on `Bool` that calls the one of the step before would be read again and again, so after `k` factors one read would run through `k` functions.  Here both values are there when the pair is made: `StoredPair.of f` computes `f false` and `f true` once, at the step that is paid, and `s d` is one read. -/
@[ext] structure StoredPair (α : Type) where
  no : α
  yes : α

namespace StoredPair

variable {α : Type}

/-- One read. -/
def at_ (s : StoredPair α) (d : Bool) : α := match d with
  | false => s.no
  | true => s.yes

instance : CoeFun (StoredPair α) fun _ => Bool → α := ⟨StoredPair.at_⟩

/-- Both values of `f`, computed now. -/
def of (f : Bool → α) : StoredPair α := ⟨f false, f true⟩

@[simp] theorem of_at (f : Bool → α) (d : Bool) : (of f) d = f d := by cases d <;> rfl

@[simp] theorem of_fun (f : Bool → α) : (of f).at_ = f := funext (of_at f)

theorem of_eq {s : StoredPair α} {f : Bool → α} (h : ∀ d, s d = f d) : s = of f := StoredPair.ext (h false) (h true)

end StoredPair

/-- **One place of a list at one factor**: the projected boxes at the two dates, and what the path computation has noted for the four edges in question: `note d e` belongs to the path of the lower (`e = false`) or upper (`e = true`) corner at the date `d`.  (StoredPair values, not functions.) -/
structure Case (ν : Type) where
  box : StoredPair Box
  note : StoredPair (StoredPair ν)

/-- What a product offers.  `path d`: for each pair of an ordered list the least optimal path at the date `d` (its indices at the cuts `0 … n`), one note for each of the `n` factors, and the value.  "On each chosen diagonal path in the cell assume the path computation gives the raw first contact": this is what a note is for.
`test k`: has the place passed at factor `k`?  `low i = l_i`. -/
structure Walker (ν : Type) where
  path : Bool → List (ℤ × ℤ) → Steps (List (List ℤ × List ν × ℤ))
  test : ℕ → List (Case ν) → Steps (List Bool)
  low : ℤ → Steps ℤ

/-- The place `x` is allowed at the factor `k`: feasible corners, and four right notes. -/
structure Case.Ok {ν : Type} (f : ℕ → Factor) (Note : ℕ → Bool → ℤ → ℤ → ν → Prop) (k : ℕ) (x : Case ν) : Prop where
  ends : ∀ d, Ends (f k).F (x.box d)
  low : ∀ d, Note k d (x.box d).r₁ (x.box d).c₁ (x.note d false)
  high : ∀ d, Note k d (x.box d).r₂ (x.box d).c₂ (x.note d true)

/-- "At each date the projected factor boxes are ordered." -/
def Case.Before {ν : Type} (x y : Case ν) : Prop := ∀ d, (x.box d).r₂ ≤ (y.box d).r₁ ∧ (x.box d).c₂ ≤ (y.box d).c₁

/-- **The tests of one factor are right**: at most `N` places fail, for `κ (m + 1) + τ` steps on `m` places. -/
def TestGood {ν : Type} (f : ℕ → Factor) (Note : ℕ → Bool → ℤ → ℤ → ν → Prop) (k : ℕ) (test : List (Case ν) → Steps (List Bool)) (N κ τ : ℕ) : Prop :=
  ∀ L : List (Case ν), (∀ x ∈ L, x.Ok f Note k) → L.Pairwise Case.Before →
    List.Forall₂ (fun x t => t = true → Test (f k) x.box) L (test L).val ∧ (test L).val.countP (fun t => !t) ≤ N ∧ (test L).cost ≤ κ * (L.length + 1) + τ

/-- What a path call returns for the pair `x`. -/
def PathAns {ν : Type} (n : ℕ) (D : Bool → Mat) (can : Bool → ℤ × ℤ → ℕ → ℤ) (Note : ℕ → Bool → ℤ → ℤ → ν → Prop) (d : Bool) (x : ℤ × ℤ) (a : List ℤ × List ν × ℤ) : Prop :=
  (a.1 = (List.range' 0 (n + 1)).map (can d x) ∧ a.2.2 = D d x.1 x.2) ∧ a.2.1.length = n ∧ ∀ k ν, a.2.1[k]? = some ν → Note k d (can d x k) (can d x (k + 1)) ν

/-- **The operations are right**, for the product `f 0 … f (n-1)` with the values `D` on the domain `S`.  A list of `m` members costs at most `κp (m + 1) + ρ` for paths and `κ (m + 1) + τ k` for the tests of factor `k`.  Paths have a price `κp` of their own, since the program asks for them at eight lists only and not once for each factor; `κp` is the last argument, and it is `κ` if it is left out.  These tests fail on at most `N k` places of a list.  `Note k d x j ν`: `ν` is a right note for the edge `(x, j)` of factor `k` at the date `d`. -/
structure Walker.Good {ν : Type} (W : Walker ν) (f : ℕ → Factor) (n : ℕ) (S : Shape) (D : Bool → Mat) (can : Bool → ℤ × ℤ → ℕ → ℤ) (Note : ℕ → Bool → ℤ → ℤ → ν → Prop) (N : ℕ → ℕ) (κ ρ : ℕ) (τ : ℕ → ℕ) (κp : ℕ := κ) : Prop where
  canon : ∀ d x, S.Feas x.1 x.2 → Canon f n d x.1 x.2 (can d x)
  path : ∀ d L, (∀ x ∈ L, S.Feas x.1 x.2) → OrderedPts L → List.Forall₂ (PathAns n D can Note d) L (W.path d L).val ∧ (W.path d L).cost ≤ κp * (L.length + 1) + ρ
  test : ∀ k < n, TestGood f Note k (W.test k) (N k) κ (τ k)
  low : ∀ x, S.Row x → (W.low x).val = S.adm x ∧ (W.low x).cost ≤ κ

/-! ### Lists -/

variable {α β γ : Type}

/-- Two lists member by member. -/
def zipT (g : α → β → γ) : List α → List β → Steps (List γ)
  | a :: L, b :: R => do
    tick
    let r ← zipT g L R
    return g a b :: r
  | _, _ => do tick; return []

/-! ### Clipping -/

/-- "The last row with `l_i ≤ j_max`", between `l` and `h`, by bisection; `l` itself is such a row. -/
def lastRowT (low : ℤ → Steps ℤ) (y : ℤ) : ℕ → ℤ → ℤ → Steps ℤ
  | 0, l, _ => do tick; return l
  | e + 1, l, h => do
    tick
    if h ≤ l then return l
    else
      let a ← low ((l + h + 1) / 2)
      if a ≤ y then lastRowT low y e ((l + h + 1) / 2) h else lastRowT low y e l ((l + h + 1) / 2 - 1)

/-- A clipped box; the column of its fourth corner; `none`: the original box has no feasible pair; `whole`: all its pairs are feasible. -/
structure Clip where
  box : Box
  mid : ℤ
  none : Bool
  whole : Bool

def clipOneT (low : ℤ → Steps ℤ) (e : ℕ) (b : Box) : Steps Clip := do
  tick
  let u ← low b.r₁
  let v ← low b.r₂
  let r ← lastRowT low (max b.c₂ u) e b.r₁ b.r₂
  let w ← low r
  return ⟨⟨b.r₁, r, max b.c₁ u, max b.c₂ u⟩, max (max b.c₁ u) w, decide (b.c₂ < u), decide (v ≤ b.c₁)⟩

def Clip.lo (c : Clip) : ℤ × ℤ := (c.box.r₁, c.box.c₁)
def Clip.hi (c : Clip) : ℤ × ℤ := (c.box.r₂, c.box.c₂)
def Clip.up (c : Clip) : ℤ × ℤ := (c.box.r₁, c.box.c₂)
def Clip.down (c : Clip) : ℤ × ℤ := (c.box.r₂, c.mid)

/-! ### The factors, one after the other -/

/-- What is left of the paths of the lower corner (`p`, with its notes `s`) and of the upper corner (`q`, `t`) at both dates, from the current cut on. -/
structure Cuts (ν : Type) where
  p : StoredPair (List ℤ)
  q : StoredPair (List ℤ)
  s : StoredPair (List ν)
  t : StoredPair (List ν)

variable {ν : Type}

/-- The place between the current cut and the next one. -/
def Cuts.case [Inhabited ν] (c : Cuts ν) : Case ν :=
  ⟨.of fun d => ⟨(c.p d).headD 0, (c.q d).headD 0, (c.p d).tail.headD 0, (c.q d).tail.headD 0⟩, .of fun d => .of fun e => if e then (c.t d).headD default else (c.s d).headD default⟩

/-- The next cut: eight `tail`s, made now and stored; no step looks back at the lists of the step before. -/
def Cuts.next (c : Cuts ν) : Cuts ν := ⟨.of fun d => (c.p d).tail, .of fun d => (c.q d).tail, .of fun d => (c.s d).tail, .of fun d => (c.t d).tail⟩

/-- The tests of `m` factors, from factor `k` on; `ok`: the box has passed until now. -/
def factorsT [Inhabited ν] (W : Walker ν) : ℕ → ℕ → List (Cuts ν) → List Bool → Steps (List Bool)
  | 0, _, _, ok => do tick; return ok
  | m + 1, k, K, ok => do
    tick
    let B ← mapL Cuts.case K
    let t ← W.test k B
    let ok' ← zipT (fun a b => a && b) ok t
    let K' ← mapL Cuts.next K
    factorsT W m (k + 1) K' ok'

/-! ### The screen -/

/-- The paths of one pair at both dates with their notes, and the difference of the values. -/
structure Pair (ν : Type) where
  cut : StoredPair (List ℤ)
  note : StoredPair (List ν)
  gain : ℤ

def pairOf (x y : List ℤ × List ν × ℤ) : Pair ν := ⟨⟨x.1, y.1⟩, ⟨x.2.1, y.2.1⟩, y.2.2 - x.2.2⟩

def diffT (W : Walker ν) (L : List (ℤ × ℤ)) : Steps (List (Pair ν)) := do
  let a ← W.path false L
  let b ← W.path true L
  zipT pairOf a b

/-- The answer for a box, from its clip, the four corner differences and the tests of all factors. -/
def answer (c : Clip) (v : (ℤ × ℤ) × ℤ × ℤ) (ok : Bool) : Option ℤ :=
  if c.none then some 0
  else if ok ∧ v.1.2 = v.1.1 ∧ v.2.1 = v.1.1 ∧ v.2.2 = v.1.1 ∧ (v.1.1 = 0 ∨ c.whole) then some v.1.1
  else none

/-- The factors, and the answers, from the four lists of corners `(i_min, j_min)`, `(i_max, j_max)`, `(i_min, j_max)`, `(i_max, j_min)`. -/
def judgeT [Inhabited ν] (W : Walker ν) (n : ℕ) (C : List Clip) (P Q U V : List (Pair ν)) : Steps (List (Option ℤ)) := do
  let K ← zipT (fun p q => (⟨p.cut, q.cut, p.note, q.note⟩ : Cuts ν)) P Q
  let ok₀ ← mapL (fun _ => true) K
  let ok ← factorsT W n 0 K ok₀
  let a ← zipT (fun p q => (p.gain, q.gain)) P Q
  let b ← zipT (fun u v => (u.gain, v.gain)) U V
  let c ← zipT (fun x y => (x, y)) a b
  let g ← zipT (fun x y => (x, y)) C c
  zipT (fun h t => answer h.1 h.2 t) g ok

def boxesT [Inhabited ν] (W : Walker ν) (n e : ℕ) (L : List Box) : Steps (List (Option ℤ)) := do
  let C ← traverseL (clipOneT W.low e) L
  let l₁ ← mapL Clip.lo C
  let l₂ ← mapL Clip.hi C
  let l₃ ← mapL Clip.up C
  let l₄ ← mapL Clip.down C
  let P ← diffT W l₁
  let Q ← diffT W l₂
  let U ← diffT W l₃
  let V ← diffT W l₄
  judgeT W n C P Q U V

/-- A point is replaced by a feasible one in the same row; `true`: it was not feasible. -/
def liftT (low : ℤ → Steps ℤ) (x : ℤ × ℤ) : Steps ((ℤ × ℤ) × Bool) := do
  tick
  let u ← low x.1
  return ((x.1, max x.2 u), decide (x.2 < u))

def valuesT (W : Walker ν) (L : List (ℤ × ℤ)) : Steps (List ℤ) := do
  let C ← traverseL (liftT W.low) L
  let l ← mapL Prod.fst C
  let P ← diffT W l
  zipT (fun c p => if c.2 then 0 else p.gain) C P

/-- **The screen of the product of `n` factors**, on at most `2 ^ e` rows. -/
def prodScreen [Inhabited ν] (W : Walker ν) (n e : ℕ) : Screen := ⟨valuesT W, boxesT W n e⟩

end RangeLIS.Curve
