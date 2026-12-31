import RangeLIS.PaperText.EFile
import RangeLIS.BelowHalf.FrameReach

/-!
# The file of `lem:file` as the text describes it, counted (programs only)

"We store the slots, the array `A`, and for every node its number of elements.  A leaf with `k` elements always has them in its first `k` slots, sorted by key, and its other slots are empty."  So the tree `Cnt` has numbers only; the elements are read from the
slots.  (The file of the library, `BelowHalf.File`, has the elements a second time, as lists in the leaves.)

Slots and positions count from 0 here.  `s` slots in a leaf, height `h`, `w = 2^h` leaves.  `Phase` is an event.

**The arrays** are read and written through a `Mem` only.  `Mem.std` is the usual one, one step for each access.  A `Mem` that is `Ok` does the same *inside* of an array, and outside it may do anything, for any number of steps.  In `GFileMem.lean` the programs have
the same result and the same steps for every such `Mem`; so they never read or write outside, also not a value that is not used.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.TextFile
open RangeLIS.BelowHalf RangeLIS.Steps RangeLIS.Gap
open RangeLIS.SqrtIndel (insL delL)

/-! ### Memory -/

/-- Access to the slots and to the array of the values. -/
structure Mem where
  slot : Array (Option ℕ) → ℕ → Steps (Option ℕ)
  key : Array ℤ → ℕ → Steps ℤ
  put : Array (Option ℕ) → ℕ → Option ℕ → Steps (Array (Option ℕ))
  putKey : Array ℤ → ℕ → ℤ → Steps (Array ℤ)

/-- One step for each access. -/
def Mem.std : Mem where
  slot a i := do tick; return a.getD i none
  key a i := do tick; return a.getD i 0
  put a i x := writeA a i x
  putKey a i x := writeA a i x

/-- Right inside of the arrays; outside anything is allowed. -/
structure Mem.Ok (M : Mem) : Prop where
  slot : ∀ a i, i < a.size → M.slot a i = Mem.std.slot a i
  key : ∀ a i, i < a.size → M.key a i = Mem.std.key a i
  put : ∀ a i x, i < a.size → M.put a i x = Mem.std.put a i x
  putKey : ∀ a i x, i < a.size → M.putKey a i x = Mem.std.putKey a i x

/-! ### The file -/

/-- "for every node its number of elements" -/
inductive Cnt where
  | leaf (m : ℕ)
  | node (m : ℕ) (l r : Cnt)

def Cnt.num : Cnt → ℕ
  | .leaf m => m
  | .node m _ _ => m

/-- "We store the slots, the array `A`, and for every node its number of elements." -/
structure FileT where
  s : ℕ
  h : ℕ
  w : ℕ
  tree : Cnt
  own : Array (Option ℕ)
  keys : Array ℤ

/-! ### Ranks -/

/-- "The element with a given rank is found in `O(Lg)` time.  We start at the root.  At a node whose left child has `k` elements we go to the left if `i ≤ k`, and otherwise to the right with `i - k` in place of `i`.  In a leaf it is the element in slot number `i` of
this leaf."  (Here ranks count from 0, so the test is `i < k`.) -/
def seatT (s : ℕ) : ℕ → ℕ → ℕ → Cnt → Steps ℕ
  | _, off, i, .leaf _ => do tick; return off + i
  | w, off, i, .node _ l r => do
    tick
    if i < l.num then seatT s (w / 2) off i l
    else seatT s (w / 2) (off + s * (w / 2)) (i - l.num) r

/-- "each step finds the slot of the middle rank, reads the position in it, and compares the two keys": is the key of the element with rank `m` at least `(v, -p)`? -/
def probeT (M : Mem) (F : FileT) (v : ℤ) (p m : ℕ) : Steps Bool := do
  tick
  let k ← seatT F.s F.w 0 m F.tree
  let q ← M.slot F.own k
  let u ← M.key F.keys (q.getD 0)
  return decide (v < u ∨ (v = u ∧ q.getD 0 ≤ p))

/-- "The *place* of a key is the number of smaller keys in the file.  We find it by binary search over the ranks." -/
def placeT (M : Mem) (F : FileT) (v : ℤ) (p : ℕ) : Steps ℕ := do
  tick
  TreeAlg.searchS (probeT M F v p) 0 F.tree.num

/-! ### New contents for the slots below a node -/

/-- "We read its elements from the slots below it": the positions in the `k` slots from `off` on, in front of `acc`. -/
def gatherT (M : Mem) (own : Array (Option ℕ)) (off : ℕ) : ℕ → List ℤ → Steps (List ℤ)
  | 0, acc => do tick; return acc
  | k + 1, acc => do
    tick
    let c ← M.slot own (off + k)
    match c with
    | none => gatherT M own off k acc
    | some q => gatherT M own off k ((q : ℤ) :: acc)

/-- The numbers of a tree. -/
def numsT : Lay → Steps Cnt
  | .leaf m _ => do tick; return .leaf m
  | .node m l r => do
    tick
    let a ← numsT l
    let b ← numsT r
    return .node m a b

/-- "We read its elements from the slots below it, from left to right, and distribute them and the new one anew": at each node the two children get the same number, up to one (`mkLay`), and in a leaf the elements stand on the left (`writeLay`).  The new element `y`
gets the rank `i`.  Results: the numbers, and the new contents of all slots below the node. -/
def spreadT (M : Mem) (own : Array (Option ℕ)) (s j w off m i : ℕ) (y : ℤ) : Steps (Cnt × Moves) := do
  tick
  let L ← gatherT M own off (s * w) []
  let L' ← insL y i L
  let A ← mkLay j (m + 1) L'
  let ws ← writeLay s w off A.1 []
  let c ← numsT A.1
  return (c, ws)

/-- "go down the tree towards it.  We stop at a leaf, or when the next child is full.  …  In both cases we correct the numbers on the path."  A node of height `j` is full if it has `2^j (s - j)` elements. -/
def putInT (M : Mem) (own : Array (Option ℕ)) (s : ℕ) (y : ℤ) : ℕ → ℕ → ℕ → ℕ → Cnt → Steps (Cnt × Moves)
  | _, _, off, i, .leaf m => do tick; spreadT M own s 0 1 off m i y
  | j, w, off, i, .node m l r => do
    tick
    if i ≤ l.num then
      if l.num < w / 2 * (s - (j - 1)) then
        let A ← putInT M own s y (j - 1) (w / 2) off i l
        return (.node (m + 1) A.1 r, A.2)
      else spreadT M own s j w off m i y
    else
      if r.num < w / 2 * (s - (j - 1)) then
        let A ← putInT M own s y (j - 1) (w / 2) (off + s * (w / 2)) (i - l.num) r
        return (.node (m + 1) l A.1, A.2)
      else spreadT M own s j w off m i y

/-- "To *delete* an element we find its slot by its place, take it out, and move the later elements of its leaf one slot to the left." -/
def takeOutT (M : Mem) (own : Array (Option ℕ)) (s : ℕ) : ℕ → ℕ → ℕ → Cnt → Steps (Cnt × Moves)
  | _, off, i, .leaf m => do
    tick
    let L ← gatherT M own off s []
    let d ← delL i L
    let ws ← Gap.leafS off s d.2 []
    return (.leaf (m - 1), ws)
  | w, off, i, .node m l r => do
    tick
    if i < l.num then
      let A ← takeOutT M own s (w / 2) off i l
      return (.node (m - 1) A.1 r, A.2)
    else
      let A ← takeOutT M own s (w / 2) (off + s * (w / 2)) (i - l.num) r
      return (.node (m - 1) l A.1, A.2)

/-! ### Events -/

/-- The slots that lose their position, in front of `acc`. -/
def emptyT (M : Mem) (own : Array (Option ℕ)) : Moves → List Phase → Steps (List Phase)
  | [], acc => do tick; return acc
  | m :: ws, acc => do
    tick
    let r ← emptyT M own ws acc
    let c ← M.slot own m.1
    return match c, decode m.2 with
      | none, _ => r
      | some q, none => ⟨m.1, q, false⟩ :: r
      | some q, some q' => if q = q' then r else ⟨m.1, q, false⟩ :: r

/-- The slots that get a position that they did not have, in front of `acc`. -/
def fillT (M : Mem) (own : Array (Option ℕ)) : Moves → List Phase → Steps (List Phase)
  | [], acc => do tick; return acc
  | m :: ws, acc => do
    tick
    let r ← fillT M own ws acc
    let c ← M.slot own m.1
    return match decode m.2, c with
      | none, _ => r
      | some q, none => ⟨m.1, q, true⟩ :: r
      | some q, some q' => if q = q' then r else ⟨m.1, q, true⟩ :: r

/-- Write the new contents into the slots. -/
def writeT (M : Mem) : Array (Option ℕ) → Moves → Steps (Array (Option ℕ))
  | a, [] => do tick; return a
  | a, m :: ws => do
    tick
    let a' ← M.put a m.1 (decode m.2)
    writeT M a' ws

/-- "The slots that a deletion or a new distribution changes are first all emptied and then filled."  `R`: the new numbers, and the new contents.  The slots are read before the first one is written. -/
def renewT (M : Mem) (F : FileT) (R : Cnt × Moves) : Steps (FileT × List Phase) := do
  tick
  let B ← fillT M F.own R.2 []
  let C ← emptyT M F.own R.2 B
  let a ← writeT M F.own R.2
  return (⟨F.s, F.h, F.w, R.1, a, F.keys⟩, C)

/-! ### An assignment, and the build -/

/-- The assignment on a memory `M`. -/
def assignM (M : Mem) (F : FileT) (p : ℕ) (v : ℤ) : Steps (FileT × List Phase) := do
  tick
  let u ← M.key F.keys p
  let k ← placeT M F u p
  let D ← takeOutT M F.own F.s F.w 0 k F.tree
  let G ← renewT M F D
  let ks ← M.putKey G.1.keys p v
  let E : FileT := ⟨G.1.s, G.1.h, G.1.w, G.1.tree, G.1.own, ks⟩
  let k' ← placeT M E v p
  let I ← putInT M E.own E.s p E.h E.w 0 k' E.tree
  let H ← renewT M E I
  let zs ← appendL G.2 H.2
  return (H.1, zs)

/-- **`A[p] := v`**: "The old element of an assignment is deleted before the new one is inserted, and its key changes in between."  Results: the new file, and all events in their order. -/
def assignT (F : FileT) (p : ℕ) (v : ℤ) : Steps (FileT × List Phase) := assignM Mem.std F p v

/-- **The build**: "At the build we sort the `n` elements and distribute them below the root."  That is `buildS` of the library; of its tree only the numbers are kept.  It makes arrays from lists and reads none. -/
def buildT (A : List ℤ) : Steps FileT := do
  let F ← buildS A
  let c ← numsT F.gap.lay
  return ⟨F.gap.s, F.gap.H, F.gap.w, c, F.own, F.keys⟩

/-! ### Runs, and what is measured -/

/-- The file after the assignments `as` (position, value). -/
def fileRunT (F : FileT) (as : List (ℕ × ℤ)) : FileT := as.foldl (fun F a => (assignT F a.1 a.2).val.1) F

/-- All events of the assignments `as`, in order. -/
def eventsT : FileT → List (ℕ × ℤ) → List Phase
  | _, [] => []
  | F, a :: as => (assignT F a.1 a.2).val.2 ++ eventsT (assignT F a.1 a.2).val.1 as

/-- The steps of the assignments `as` together. -/
def fileCostT : FileT → List (ℕ × ℤ) → ℕ
  | _, [] => 0
  | F, a :: as => (assignT F a.1 a.2).cost + fileCostT (assignT F a.1 a.2).val.1 as

/-- The words of a tree: at most 4 for a node and 1 for a leaf. -/
def Cnt.cells : Cnt → ℕ
  | .leaf _ => 1
  | .node _ l r => 4 + l.cells + r.cells

/-- The words of the file: numbers, slots, values. -/
def FileT.cells (F : FileT) : ℕ := F.tree.cells + F.own.size + F.keys.size

/-! ### The service -/

/-- **The structure for the array**: the file of the text, and any index for the grid. -/
def serviceT {τ : Type} (I : Index τ) : Service τ where
  State := FileT × I.State
  start ω A := do
    let F ← buildT A
    let s ← I.build ω F.keys.size F.own
    return (F, s)
  assign σ p v := do
    let R ← assignT σ.1 p v
    let s ← I.pushS σ.2 R.2
    return (R.1, s)
  ask σ l r := do
    tick
    if r < l then return 0 else I.ask σ.2 (2 * l) (2 * r + 2)

/-! ### The same file without the lists in the leaves -/

/-- The numbers of a tree of the library. -/
def thinL : Lay → Cnt
  | .leaf m _ => .leaf m
  | .node m l r => .node m (thinL l) (thinL r)

/-- The file of the library without the lists in the leaves.  Only for the proofs. -/
def thin (F : File) : FileT := ⟨F.gap.s, F.gap.H, F.gap.w, thinL F.gap.lay, F.own, F.keys⟩

end RangeLIS.PaperText.Below.TextFile
