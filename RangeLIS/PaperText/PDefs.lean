import RangeLIS.PaperText.PSpec
import RangeLIS.BelowHalf.SelContracts
import RangeLIS.BelowHalf.StoreMaskRead

/-!
# The selector for one rectangle and one layer, the program (definitions only)

Text: `lem:pick` and its proof. The quotations are from an earlier draft of paper 2. Contract: `PSpec.lean`. Pivots have the numbers `0 … k-1`, by increasing height. The separator is `μ = z1`.

* `srcLow`, `srcHigh`: the two sublists as inputs of the shared selector of the library (`BelowHalf/SelDefs.lean`, `lem:shared` of the text). "Split the list into two contiguous sublists.
  … `y_p ≥ μ`: common variable `x`, `A = F`, other variable `z`, `C = B`; `y_p < μ`: common variable `z`, `A = B`, other variable `x`, `C = F`. Every pivot in the sublist is feasible for
  every `u`." In the words of the library: sites are the pivots, arguments are the common variable `u` (matrix `A`), names are the other variable `v` (matrix `C`). There a name has the sites
  from one on; in the upper sublist it has those up to one, so pivots, names and arguments have a minus sign there.
* `halfT`: "Put a balanced binary tree on its pivots. … For each run, binary search for the threshold in `v`."
* `rectsT`, `eventT`: "To get either interval when queried, clip each reported argument interval to `I` or `Z`. … Save the resulting step function." The step function is the directory `cols` of
  the mask of the products `{i} × [u,v)` (`lem:ends` of the text). "At the `D`-th such event rebuild from current scores and empty the log."
* `readT`: "within each sublist restrict to feasible pivots, then cut at the two boundaries of each returned interval at `x` or `z` in the log. Sort the cuts. … Evaluate that winner with the
  **current** legs and take the largest value found, returning `-∞` when no pivot is feasible." "If `k ≤ D` just enumerate at query time."
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.Steps
open DynLIS.CubeOuter (Band Jump)
open DynLIS.CubeBlock.K3 (first last)
open RangeLIS.BelowHalf.Store (Rect Dir Mask)
open RangeLIS.BelowHalf.Sel (Src Frame Tree upto)

namespace Pick

variable {σ : Type}

/-! ### The state -/

/-- `old`: the legs at the last build; the two trees, over the pivots below `z1` and over the others; for each event since then the two step functions; the number of these events. -/
structure Big (σ : Type) where
  old : σ
  low : Option Tree
  high : Option Tree
  log : List (Dir × Dir)
  num : ℕ

/-- The heights of the pivots, the number of the first one with height `≥ z1`, the current legs. `none`: at most `D` pivots, no tree. -/
structure State (σ : Type) where
  ys : Array ℤ
  mid : ℤ
  now : σ
  big : Option (Big σ)

/-! ### The two sublists -/

/-- The pivots with `y < z1`: names `x`, arguments `z`. -/
def srcLow (q : PickBox) (L : PickLegs σ) (ys : Array ℤ) (s : σ) : Src where
  F x i := L.F s i.toNat x
  low x := first 0 ((ys.size : ℤ) - 1) fun i => return decide (x ≤ ys.getD i.toNat 0)
  M i z := L.B s i.toNat z
  adm _ := return q.z1

def frameLow (q : PickBox) (mid : ℤ) : Frame := ⟨q.x1, q.x2, 0, mid - 1, q.z2⟩

/-- The pivots with `y ≥ z1`: names `-z`, arguments `-x`, sites `-i`. -/
def srcHigh (q : PickBox) (L : PickLegs σ) (ys : Array ℤ) (s : σ) : Src where
  F z i := L.B s (-i).toNat (-z)
  low z := do
    let j ← last 0 ((ys.size : ℤ) - 1) fun i => return decide (ys.getD i.toNat 0 ≤ -z)
    return -j
  M i x := L.F s (-i).toNat (-x)
  adm _ := return -q.x2

def frameHigh (q : PickBox) (k mid : ℤ) : Frame := ⟨-q.z2, -q.z1, -(k - 1), -mid, -q.x1⟩

/-- The tree over one sublist, if it is not empty; every pivot is a leaf. -/
def halfT (S : Src) (B : Frame) : Steps (Option Tree) := do
  if B.s0 ≤ B.s1 then
    let es ← upto B.s1 (B.s0 + 1)
    let T ← Tree.build S B es
    return some T
  else return none

/-- Both trees for the scores of the state `s`, and an empty log. -/
def startT (q : PickBox) (L : PickLegs σ) (ys : Array ℤ) (mid : ℤ) (s : σ) : Steps (Big σ) := do
  let l ← halfT (srcLow q L ys s) (frameLow q mid)
  let h ← halfT (srcHigh q L ys s) (frameHigh q ys.size mid)
  return ⟨s, l, h, [], 0⟩

/-- **Build.** -/
def buildT (q : PickBox) (L : PickLegs σ) (ps : List E.Pt) (s : σ) : Steps (State σ) := do
  let hs ← mapL Prod.snd ps
  let ys ← toArrayL hs
  let mid ← first 0 ((ys.size : ℤ) - 1) fun i => return decide (q.z1 ≤ ys.getD i.toNat 0)
  if ys.size ≤ q.D then return ⟨ys, mid, s, none⟩
  else
    let b ← startT q L ys mid s
    return ⟨ys, mid, s, some b⟩

/-! ### One event -/

/-- The product `{i} × [u,v)` of the `x` in `I` at which the first leg of the pivot `i`, of height `y`, changes. -/
def bandRect (q : PickBox) (i y : ℤ) : Option Band → Rect
  | none => ⟨i, i + 1, q.x1, q.x1⟩
  | some B => ⟨i, i + 1, max q.x1 (B.r0.getD q.x1), min (min q.x2 y) B.r1 + 1⟩

/-- The product `{i} × [u,v)` of the `z` in `Z` at which the second leg changes. -/
def jumpRect (q : PickBox) (i y : ℤ) : Option Jump → Rect
  | none => ⟨i, i + 1, q.z1, q.z1⟩
  | some I => ⟨i, i + 1, max (max q.z1 y) I.first, min (q.z2 + 1) (I.stop.getD (q.z2 + 1))⟩

/-- The products of the pivots from `i` on. -/
def rectsT (q : PickBox) (ys : Array ℤ) : ℕ → PickReport → Steps (List Rect × List Rect)
  | _, [] => do tick; return ([], [])
  | i, o :: os => do
    tick
    if i < ys.size then
      let r ← rectsT q ys (i + 1) os
      return (bandRect q i (ys.getD i 0) o.1 :: r.1, jumpRect q i (ys.getD i 0) o.2 :: r.2)
    else return ([], [])

/-- The two step functions of an event. -/
def entryT (q : PickBox) (ys : Array ℤ) (rep : PickReport) : Steps (Dir × Dir) := do
  let r ← rectsT q ys 0 rep
  let M ← Mask.build (2 * q.n) 0 ((ys.size : ℤ) - 1) q.x1 q.x2 r.1
  let N ← Mask.build (2 * q.n) 0 ((ys.size : ℤ) - 1) q.z1 q.z2 r.2
  return (M.cols, N.cols)

/-- **An event**: `s'` are the legs after it, `rep` is what they report. -/
def eventT (q : PickBox) (L : PickLegs σ) (st : State σ) (s' : σ) (rep : PickReport) : Steps (State σ) := do
  tick
  match st.big with
  | none => return ⟨st.ys, st.mid, s', none⟩
  | some b =>
    if b.num + 1 < q.D then
      let e ← entryT q st.ys rep
      return ⟨st.ys, st.mid, s', some ⟨b.old, b.low, b.high, e :: b.log, b.num + 1⟩⟩
    else
      let b' ← startT q L st.ys st.mid s'
      return ⟨st.ys, st.mid, s', some b'⟩

/-! ### A query -/

/-- The greater one; `none` is `-∞`. -/
def better : Option ℤ → Option ℤ → Option ℤ
  | none, v => v
  | some u, none => some u
  | some u, some v => some (max u v)

/-- `F(x,p) + B(p,z)` for the pivot `i`, in the state `s` of the legs. -/
def sumT (L : PickLegs σ) (s : σ) (x z : ℤ) (i : ℕ) : Steps ℤ := do
  let u ← L.F s i x
  let v ← L.B s i z
  return u + v

/-- "If `k ≤ D` just enumerate at query time": the pivots before `i`. -/
def allT (L : PickLegs σ) (s : σ) (ys : Array ℤ) (x z : ℤ) : ℕ → Steps (Option ℤ)
  | 0 => do tick; return none
  | i + 1 => do
    tick
    let r ← allT L s ys x z i
    if x ≤ ys.getD i 0 ∧ ys.getD i 0 ≤ z then
      let v ← sumT L s x z i
      return better r (some v)
    else return r

/-- The boundaries of the intervals of the log at `x` and at `z`. -/
def cutsT (x z : ℤ) : List (Dir × Dir) → Steps (List ℤ)
  | [] => do tick; return []
  | e :: es => do
    tick
    let u ← e.1.ends x
    let v ← e.2.ends z
    let r ← cutsT x z es
    return u.1 :: u.2 :: v.1 :: v.2 :: r

/-- The pivots `c … d-1` of the lower sublist: the winner at the last build, with its current value. -/
def askLow (q : PickBox) (L : PickLegs σ) (st : State σ) (b : Big σ) (x z c d : ℤ) : Steps (Option ℤ) :=
  match b.low with
  | none => return none
  | some T => do
    let r ← T.read (srcLow q L st.ys b.old) (frameLow q st.mid) x z c (d - 1)
    match r with
    | none => return none
    | some w => do
      let v ← sumT L st.now x z w.2.1.toNat
      return some v

/-- The same for the upper sublist. -/
def askHigh (q : PickBox) (L : PickLegs σ) (st : State σ) (b : Big σ) (x z c d : ℤ) : Steps (Option ℤ) :=
  match b.high with
  | none => return none
  | some T => do
    let r ← T.read (srcHigh q L st.ys b.old) (frameHigh q st.ys.size st.mid) (-z) (-x) (-(d - 1)) (-c)
    match r with
    | none => return none
    | some w => do
      let v ← sumT L st.now x z (-w.2.1).toNat
      return some v

/-- The parts between neighbouring cuts of a sorted list. -/
def partsT (q : PickBox) (L : PickLegs σ) (st : State σ) (b : Big σ) (x z : ℤ) : ℤ → List ℤ → Steps (Option ℤ)
  | _, [] => do tick; return none
  | c, d :: l => do
    tick
    let u ← askLow q L st b x z c d
    let v ← askHigh q L st b x z c d
    let r ← partsT q L st b x z d l
    return better (better u v) r

/-- **A query.** -/
def readT (q : PickBox) (L : PickLegs σ) (st : State σ) (x z : ℤ) : Steps (Option ℤ) := do
  match st.big with
  | none => allT L st.now st.ys x z st.ys.size
  | some b =>
    let cs ← cutsT x z b.log
    let m ← lenL cs
    let l ← ofPair (msort (fun a b => decide (a ≤ b)) (m + 1) ((st.ys.size : ℤ) :: cs))
    partsT q L st b x z 0 l

end Pick

/-- **The selector for one rectangle and one layer.** -/
def pickT {σ : Type} : PickOps σ (Pick.State σ) := ⟨Pick.buildT, Pick.eventT, Pick.readT⟩

end RangeLIS.PaperText.Below
