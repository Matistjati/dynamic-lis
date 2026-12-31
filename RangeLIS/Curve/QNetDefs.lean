import RangeLIS.Curve.QRole
import RangeLIS.Curve.QRowDefs
import RangeLIS.Curve.SRawDefs
import RangeLIS.Curve.TProg

/-!
# P6, second case: physical sources — the program (definitions only)

**Paper:** `lem:row-screen`, `cor:row-long`.

| text | here |
|---|---|
| "a touched role … receiving an actual point event in `(s,t]` … Enumerate these group roles from event logs" | `touchedT`: `log` are the slots of the events, `at_` the roles over a slot; sorted by identifier, once each |
| "flag any box on which **membership of the source in its traversing list is not constant** … Use searches on the source axis, including full containment" | `splitsT`: for each touched role the box that contains `p-1, p` and the box that contains `q, q+1`; two searches in the ordered list |
| "store the touched-role set in a search tree" | the sorted array; `seekT` |
| "For each unflagged box enumerate the roles of its first source in forward order, with the already recovered entrance and exit labels for both endpoint paths. Keep only the touched ones" | `keepT`, `casesT`, `itemsT` |
| "On each touched role gather the sublist using it **over all starting classes**" | `fillT`: one bucket for each touched role |
| "Apply T5 once per such list" | `rolesT`: one call `raw r` for each touched role |
| "The intervening spans are unchanged on every requested pair and can be merged into single factors for the proof" | they do not occur in the program |
| "Use P4–P5 at both dates for the lower and upper diagonal corners and for the feasible off-diagonal corners" | `duosT`, four lists |
| "Finally if the period start has direct exterior values, apply S5" | `netScreenT` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Net

open Steps

variable {ν : Type}

/-- What the program reads.  `path d`: P5 at the date `d`; `raw r`: the raw test of the slab of `r` between the two dates. -/
structure Tools (ν : Type) where
  path : Bool → List (ℤ × ℤ) → Steps (List (List (Visit ν) × ℤ))
  low : ℤ → Steps ℤ
  log : Steps (List ℤ)
  at_ : ℤ → Steps (List Role)
  raw : Role → List (Case ν) → Steps (List Bool)

/-! ### The touched roles, and the boxes that they cut -/

def touchedT (W : Tools ν) : Steps (List Role) := do
  let L ← W.log
  let A ← bindT W.at_ L
  uniqT Role.id A

/-- The box of an ordered list with `r₁ < y ≤ r₂`, if there is one. -/
def cutT (A : Array Box) (y : ℤ) : Steps (List ℕ) := do
  let i ← firstA A fun b => decide (y ≤ b.r₂)
  tick
  return if (A[i]?).any fun b => decide (b.r₁ < y) then [i] else []

/-- The names of `r` are neither all nor none of the names of these boxes. -/
def splitsT (A : Array Box) (r : Role) : Steps (List ℕ) := do
  let a ← cutT A r.p
  let b ← cutT A (r.q + 1)
  appendL a b

/-- `true` for the members of `L` whose number is not in `F`. -/
def passT {α : Type} (F : List ℕ) (L : List α) : Steps (List Bool) := do
  let l ← mapL (fun _ => true) L
  let O ← toArrayL l
  let M ← markT F O
  let n ← lenL L
  listT M 0 n

/-! ### The places of a box -/

/-- The paths of one pair at the two dates (stored, `StoredPair`), and the difference of the values. -/
structure Duo (ν : Type) where
  way : StoredPair (List (Visit ν))
  gain : ℤ

def duoOf (x y : List (Visit ν) × ℤ) : Duo ν := ⟨⟨x.1, y.1⟩, y.2 - x.2⟩

def duosT (W : Tools ν) (L : List (ℤ × ℤ)) : Steps (List (Duo ν)) := do
  let a ← W.path false L
  let b ← W.path true L
  zipT duoOf a b

/-- The number of the role with the identifier `k` in the sorted array. -/
def seekT (T : Array Role) (k : ℕ) : Steps (Option ℕ) := do
  let i ← firstA T fun r => decide (k ≤ r.id)
  tick
  return if (T[i]?).any fun r => decide (r.id = k) then some i else none

/-- "Keep only the touched ones", with their numbers. -/
def keepT (T : Array Role) : List (Visit ν) → Steps (List (ℕ × Visit ν))
  | [] => do tick; return []
  | w :: L => do
    tick
    let o ← seekT T w.role.id
    let R ← keepT T L
    match o with
    | none => return R
    | some i => return (i, w) :: R

/-- The place at one role, from the edges of the lower corner (`w`) and of the upper corner (`z`) at the two dates. -/
def placeOf (w z : StoredPair (Visit ν)) : Case ν := ⟨.of fun d => ⟨(w d).x, (z d).x, (w d).j, (z d).j⟩, .of fun d => ⟨(w d).note, (z d).note⟩⟩

def casesT : List (ℕ × Visit ν) → List (ℕ × Visit ν) → List (ℕ × Visit ν) → List (ℕ × Visit ν) → Steps (List (ℕ × Case ν))
  | a :: A, b :: B, c :: C, d :: D => do
    tick
    let R ← casesT A B C D
    return (a.1, placeOf ⟨a.2, b.2⟩ ⟨c.2, d.2⟩) :: R
  | _, _, _, _ => do tick; return []

/-- All places of one box, each with the number of its role; none for a box that is flagged already. -/
def itemsT (T : Array Role) (x : (Duo ν × Duo ν) × Bool) : Steps (List (ℕ × Case ν)) :=
  if x.2 then do
    let a ← keepT T (x.1.1.way false)
    let b ← keepT T (x.1.1.way true)
    let c ← keepT T (x.1.2.way false)
    let d ← keepT T (x.1.2.way true)
    casesT a b c d
  else do tick; return []

/-! ### Gathering -/

/-- The places of the box number `i` in front of their buckets. -/
def putT (i : ℕ) : List (ℕ × Case ν) → Array (List (ℕ × Case ν)) → Steps (Array (List (ℕ × Case ν)))
  | [], B => do tick; return B
  | c :: L, B => do
    tick
    let B' ← writeA B c.1 ((i, c.2) :: B.getD c.1 [])
    putT i L B'

/-- The last box first, so every bucket has the order of the list. -/
def fillT : ℕ → List (List (ℕ × Case ν)) → Array (List (ℕ × Case ν)) → Steps (Array (List (ℕ × Case ν)))
  | _, [], B => do tick; return B
  | i, x :: L, B => do
    tick
    let B' ← fillT (i + 1) L B
    putT i x B'

/-- The numbers of the places that failed. -/
def lostOf : List (ℕ × Case ν) → List Bool → Steps (List ℕ)
  | x :: L, b :: O => do
    tick
    let R ← lostOf L O
    if b then return R else return x.1 :: R
  | _, _ => do tick; return []

/-- One call of the raw test for each touched role, on its bucket. -/
def rolesT (W : Tools ν) : ℕ → List Role → Array (List (ℕ × Case ν)) → Steps (List ℕ)
  | _, [], _ => do tick; return []
  | k, r :: T, B => do
    tick
    let X := B.getD k []
    let L ← mapL Prod.snd X
    let O ← W.raw r L
    let F ← lostOf X O
    let R ← rolesT W (k + 1) T B
    appendL F R

/-! ### The screen -/

/-- Has the box passed all its tests?  `T`: the touched roles; `P`, `Q`: the paths of the lower and of the upper corners. -/
def netOkT (W : Tools ν) (T : List Role) (L : List Box) (P Q : List (Duo ν)) : Steps (List Bool) := do
  let A ← toArrayL L
  let F₀ ← gatherT (splitsT A) T
  let O ← passT F₀ L
  let TA ← toArrayL T
  let Z ← zipT (fun p q => (p, q)) P Q
  let Y ← zipT (fun z o => (z, o)) Z O
  let I ← traverseL (itemsT TA) Y
  let l ← mapL (fun _ => []) T
  let B₀ ← toArrayL l
  let B ← fillT 0 I B₀
  let F₁ ← rolesT W 0 T B
  let F ← appendL F₀ F₁
  passT F L

/-- The answers from the four corner differences, as in `judgeT`. -/
def verdictT (C : List Clip) (P Q U V : List (Duo ν)) (ok : List Bool) : Steps (List (Option ℤ)) := do
  let a ← zipT (fun p q => (p.gain, q.gain)) P Q
  let b ← zipT (fun u v => (u.gain, v.gain)) U V
  let c ← zipT (fun x y => (x, y)) a b
  let g ← zipT (fun x y => (x, y)) C c
  zipT (fun h t => answer h.1 h.2 t) g ok

def netBoxesT (W : Tools ν) (e : ℕ) (L : List Box) : Steps (List (Option ℤ)) := do
  let T ← touchedT W
  let C ← traverseL (clipOneT W.low e) L
  let l₁ ← mapL Clip.lo C
  let l₂ ← mapL Clip.hi C
  let l₃ ← mapL Clip.up C
  let l₄ ← mapL Clip.down C
  let P ← duosT W l₁
  let Q ← duosT W l₂
  let U ← duosT W l₃
  let V ← duosT W l₄
  let ok ← netOkT W T L P Q
  verdictT C P Q U V ok

def netValuesT (W : Tools ν) (L : List (ℤ × ℤ)) : Steps (List ℤ) := do
  let C ← traverseL (liftT W.low) L
  let l ← mapL Prod.fst C
  let P ← duosT W l
  zipT (fun c p => if c.2 then 0 else p.gain) C P

/-- **The screen for physical sources between two dates of one period**, at most `2 ^ e` names; then S5. -/
def netScreenT (W : Tools ν) (e e' : ℕ) : Screen := thinScreen ⟨netValuesT W, netBoxesT W e⟩ e'

end RangeLIS.Curve.Net
