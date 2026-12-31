module

public import RangeLIS.Corridor.AlgDefsAsk
public import RangeLIS.Corridor.PathsNeighbour

/-!
# Deterministic range-LIS by corridors: what the procedures compute (statements only)

The contracts between the correctness parts of wave 2. Each part proves its own statements and takes the others as hypotheses.
The algorithm is `AlgDefs*.lean`.

A block stands for a `View`: the words of its children (snapshot and present), the snapshot words before and behind it under its
parent, and the number of its edits. A procedure works in a direction `rev`; `C₀`, `C` are the snapshot and the present transfer of
the block in that direction, `W q` the weights of a request. `Is n j b v` says that the block `b` of height `j` stands for `v`.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

open Steps

/-! ### Words -/

/-- A word in a direction. -/
def dirW (n : ℕ) (rev : Bool) (w : Word) : Word := if rev then flip n w else w

/-- All heights are different and on the grid. -/
def OnGrid (n : ℕ) (w : Word) : Prop := w.Nodup ∧ ∀ h ∈ w, 1 ≤ h ∧ h ≤ n

/-- At most `d` heights leave or come; the others keep their order. -/
def Diff (d : ℕ) (w w' : Word) : Prop :=
  ∃ m : Word, m.Sublist w ∧ m.Sublist w' ∧ (w.length - m.length) + (w'.length - m.length) ≤ d

/-- What a block stands for. `kids`: snapshot and present word of every child; a leaf has one entry, its own words. -/
structure View where
  kids : List (Word × Word)
  pre : Word
  post : Word
  d : ℕ

namespace View

def old (v : View) : Word := v.kids.flatMap Prod.fst
def new (v : View) : Word := v.kids.flatMap Prod.snd
/-- The number of children. -/
def k (v : View) : ℕ := v.kids.length
/-- The snapshot word that follows in a direction. -/
def next (v : View) (n : ℕ) (rev : Bool) : Word := if rev then flip n v.pre else v.post
/-- The children in the order of a direction, each in that direction. -/
def dirKids (v : View) (n : ℕ) (rev : Bool) : List (Word × Word) :=
  if rev then (v.kids.map fun p => (flip n p.1, flip n p.2)).reverse else v.kids
def C₀ (v : View) (n : ℕ) (rev : Bool) : ℕ → ℕ → ℤ := T (dirW n rev v.old)
def C (v : View) (n : ℕ) (rev : Bool) : ℕ → ℕ → ℤ := T (dirW n rev v.new)
/-- The transfers of the children, and of the first `t` children together. -/
def A₀ (v : View) (n : ℕ) (rev : Bool) (t : ℕ) : ℕ → ℕ → ℤ := T ((v.dirKids n rev).getD t ([], [])).1
def A (v : View) (n : ℕ) (rev : Bool) (t : ℕ) : ℕ → ℕ → ℤ := T ((v.dirKids n rev).getD t ([], [])).2
def P₀ (v : View) (n : ℕ) (rev : Bool) (t : ℕ) : ℕ → ℕ → ℤ := T (((v.dirKids n rev).take t).flatMap Prod.fst)
def P (v : View) (n : ℕ) (rev : Bool) (t : ℕ) : ℕ → ℕ → ℤ := T (((v.dirKids n rev).take t).flatMap Prod.snd)

end View

/-! ### Blocks -/

variable {C B : Type}

/-- The stored structures of a block are those of its words, and the words are as they should be. -/
structure Frame (n : ℕ) (b : Block C) (v : View) : Prop where
  ker : ∀ rev, b.kerD rev = (kerBuild (dirW n rev v.old)).val
  sel : ∀ rev, b.selD rev = (splitBuild (dirW n rev v.old) (v.next n rev)).val
  d : b.d = v.d
  grid : OnGrid n (v.pre ++ v.old ++ v.post)
  gridNew : OnGrid n v.new
  diff : Diff v.d v.old v.new
  kids : v.kids ≠ []

/-- A leaf: a gap that only gains, an old point that only goes, or no edit. -/
def LeafIs (n : ℕ) (b : Leaf) (v : View) : Prop :=
  Frame n b v ∧ (∃ w w', v.kids = [(w, w')] ∧ (w = [] ∨ w' = [] ∨ (v.d = 0 ∧ w = w'))) ∧
    ∀ rev, liveD b rev = (kerBuild (dirW n rev v.new)).val

/-- A node over children for which `S` says what they stand for. -/
def NodeIs (n : ℕ) (S : B → View → Prop) (b : Node B) (v : View) : Prop :=
  Frame n b v ∧ ∃ us : List View, List.Forall₂ S b.body us ∧ v.kids = us.map (fun u => (u.old, u.new)) ∧
    (us.map View.d).sum = v.d ∧
    ∀ i (h : i < us.length), us[i].pre = (us.take i).flatMap View.old ∧ us[i].post = (us.drop (i + 1)).flatMap View.old

/-- The block `b` of height `j` stands for `v`. -/
def Is (n : ℕ) : (j : ℕ) → Blk j → View → Prop
  | 0 => LeafIs n
  | j + 1 => NodeIs n (Is n j)

/-! ### Runs and requests -/

/-- The runs cover `lo, …, hi` from left to right without gaps. -/
def Covers : List Run → ℕ → ℕ → Prop
  | [], _, _ => False
  | [r], lo, hi => r.lo = lo ∧ r.hi = hi ∧ lo ≤ hi
  | r :: s :: l, lo, hi => r.lo = lo ∧ lo ≤ r.hi ∧ Covers (s :: l) (r.hi + 1) hi

/-- The value of a list of runs. -/
def runAt : List Run → ℕ → ℤ
  | [], _ => 0
  | r :: l, z => if z ≤ r.hi then r.val else runAt l z

/-- A weighted box that a procedure may be given. -/
def ReqOK (n : ℕ) (q : Req) : Prop := q.box.Good ∧ q.box.z1 ≤ q.y ∧ q.y ≤ n ∧ Covers q.runs q.box.z0 q.box.z1

/-- The weight of the end `z`, for the word `u` that follows. -/
def wt (u : Word) (q : Req) (z : ℕ) : ℤ := T u z q.y + runAt q.runs z

/-- `o` is the best value of `f` on `lo, …, hi` with the least best place; `none` for an empty interval. -/
def Pick (f : ℕ → ℤ) (lo hi : ℕ) : Option (ℤ × ℕ) → Prop
  | none => hi < lo
  | some p => IsLeast f lo hi p.2 ∧ p.1 = f p.2

/-- The runs of `f` on `lo, …, hi`. -/
def Shows (rs : List Run) (f : ℕ → ℤ) (lo hi : ℕ) : Prop := Covers rs lo hi ∧ ∀ x, lo ≤ x → x ≤ hi → runAt rs x = f x

/-- The change of a request that `profiles` answers: the best present score with the weights, minus the best snapshot score up to
`y` without offsets. -/
def View.gap (v : View) (n : ℕ) (rev : Bool) (q : Req) (x : ℕ) : ℤ :=
  gain (v.C n rev) (wt (v.next n rev) q) q.box x - opt (fun z => v.C₀ n rev x z + T (v.next n rev) z q.y) x q.y

/-! ### The contract of a height -/

def ScreenGood (n : ℕ) (S : B → View → Prop) (scr : B → Bool → List Box → Steps (List (Option ℤ))) : Prop :=
  ∀ b v, S b v → ∀ rev (qs : List Box), (∀ q ∈ qs, q.Good ∧ q.z1 ≤ n) → qs.Pairwise Box.Before →
    List.Forall₂ (fun q o => ∀ c, o = some c → Const (fun x z => v.C n rev x z - v.C₀ n rev x z) q c) qs (scr b rev qs).val

/-- The procedures of a height are right on the blocks that `S` describes. -/
structure OpsGood (n : ℕ) (S : B → View → Prop) (O : Ops B) : Prop where
  join : ∀ b v, S b v → ∀ rev x y lo hi, max lo x ≤ min hi y →
    Pick (fun t => v.C₀ n rev x t + T (v.next n rev) t y) (max lo x) (min hi y) (some (O.join b rev x y lo hi).val)
  screen : ScreenGood n S O.screen
  points : ∀ b v, S b v → ∀ rev (qs : List (Req × ℕ)), (∀ q ∈ qs, ReqOK n q.1 ∧ q.1.box.x0 ≤ q.2 ∧ q.2 ≤ q.1.box.x1) →
    (qs.map fun q => q.1.box).Pairwise Box.Before →
    List.Forall₂ (fun q r => Pick (fun z => v.C n rev q.2 z + wt (v.next n rev) q.1 z) (max q.2 q.1.box.z0) q.1.box.z1 (some r))
      qs (O.points b rev qs).val
  profiles : ∀ b v, S b v → ∀ rev (qs : List Req), (∀ q ∈ qs, ReqOK n q) → (qs.map Req.box).Pairwise Box.Before →
    List.Forall₂ (fun q rs => Shows rs (v.gap n rev q) q.box.x0 q.box.x1 ∧ rs.IsChain fun r s => r.val ≠ s.val)
      qs (O.profiles b rev qs).val

/-! ### The three steps of a level -/

/-- An ask that a procedure of the block may be given. -/
def AskOK (n : ℕ) (b : Block C) (rev : Bool) (a : Ask) : Prop :=
  ReqOK n a.job.toReq ∧ a.job.box.x0 ≤ a.x ∧ a.x ≤ a.job.box.x1 ∧ a.job = (mkJob (b.selD rev) a.job.toReq).val

/-- The same request and a later start, or a later box. -/
def Ask.Le (a a' : Ask) : Prop := (a.job.toReq = a'.job.toReq ∧ a.x ≤ a'.x) ∨ a.job.box.Before a'.job.box

/-- The boundaries of a path as a function. -/
def bdF (l : List ℕ) (t : ℕ) : ℕ := l.getD t 0

/-- `p` is the canonical present path for `a`. -/
def IsNow (n : ℕ) (v : View) (rev : Bool) (a : Ask) (p : Path) : Prop :=
  p.bd.length = v.k + 1 ∧ Canon (v.A n rev) v.k (v.P n rev) (wt (v.next n rev) a.job.toReq) a.job.box (bdF p.bd) a.x ∧
    p.score = gain (v.C n rev) (wt (v.next n rev) a.job.toReq) a.job.box a.x

/-- `p` is the canonical snapshot path for `a`. -/
def IsOld (n : ℕ) (v : View) (rev : Bool) (a : Ask) (p : Path) : Prop :=
  p.bd.length = v.k + 1 ∧ Canon (v.A₀ n rev) v.k (v.P₀ n rev) (wt (v.next n rev) a.job.toReq) a.job.box (bdF p.bd) a.x ∧
    p.score = gain (v.C₀ n rev) (wt (v.next n rev) a.job.toReq) a.job.box a.x

/-- A neighbour of a midpoint: nothing, or the canonical present path of an ask before it. -/
def LbOK (n : ℕ) (b : Block C) (v : View) (rev : Bool) (m : Mid) : Prop :=
  ∀ l, m.lb = some l → ∃ a p, AskOK n b rev a ∧ a.Le m.ask ∧ IsNow n v rev a p ∧ p.bd = l

def RbOK (n : ℕ) (b : Block C) (v : View) (rev : Bool) (m : Mid) : Prop :=
  ∀ l, m.rb = some l → ∃ a p, AskOK n b rev a ∧ m.ask.Le a ∧ IsNow n v rev a p ∧ p.bd = l

/-- The row of a midpoint at boundary `t` (`rowLo`, `rowHi` of `Paths*.lean`; no neighbour is the end of the grid). -/
def Mid.lo (v : View) (m : Mid) (t : ℕ) : ℕ := rowLo v.k (fun t => (m.lb.map fun l => bdF l t).getD 0) m.ask.job.box m.ask.x t
def Mid.hi (n : ℕ) (m : Mid) (t : ℕ) : ℕ := rowHi (fun t => (m.rb.map fun l => bdF l t).getD n) m.ask.job.box m.ask.x t

/-- Two paths, one never above the other. -/
def PairOK (n : ℕ) (v : View) (p : List ℕ × List ℕ) : Prop :=
  p.1.length = v.k + 1 ∧ p.2.length = v.k + 1 ∧ (∀ t < v.k, bdF p.1 t ≤ bdF p.1 (t + 1) ∧ bdF p.2 t ≤ bdF p.2 (t + 1)) ∧
    ∀ t ≤ v.k, bdF p.1 t ≤ bdF p.2 t ∧ bdF p.2 t ≤ n

/-- What `certs` promises for a pair of paths. -/
def Flat (n : ℕ) (v : View) (rev : Bool) (p : List ℕ × List ℕ) : Prop :=
  ∀ t < v.k, ∃ e, Const (fun x z => v.A n rev t x z - v.A₀ n rev t x z) ⟨bdF p.1 t, bdF p.2 t, bdF p.1 (t + 1), bdF p.2 (t + 1)⟩ e

def SweepGood (n : ℕ) (S : Block C → View → Prop) (sweep : Block C → Bool → List Mid → Steps (List Path)) : Prop :=
  ∀ b v, S b v → ∀ rev (ms : List Mid), (∀ m ∈ ms, AskOK n b rev m.ask ∧ LbOK n b v rev m ∧ RbOK n b v rev m) →
    ms.Pairwise (fun m m' => ∀ t ≤ v.k, m.hi n t ≤ m'.lo v t) →
    List.Forall₂ (fun m p => IsNow n v rev m.ask p) ms (sweep b rev ms).val

def OldGood (n : ℕ) (S : Block C → View → Prop) (old : Block C → Bool → Ask → Steps Path) : Prop :=
  ∀ b v, S b v → ∀ rev a, AskOK n b rev a → IsOld n v rev a (old b rev a).val

def CertsGood (n : ℕ) (S : Block C → View → Prop) (certs : Block C → Bool → List (List ℕ × List ℕ) → Steps (List Bool)) : Prop :=
  ∀ b v, S b v → ∀ rev (ps : List (List ℕ × List ℕ)), (∀ p ∈ ps, PairOK n v p) →
    ps.Pairwise (fun p p' => ∀ t ≤ v.k, bdF p.2 t ≤ bdF p'.1 t) →
    List.Forall₂ (fun p c => c = true → Flat n v rev p) ps (certs b rev ps).val

structure LvlGood (n : ℕ) (S : Block C → View → Prop) (V : Lvl C) : Prop where
  frame : ∀ b v, S b v → Frame n b v
  sweep : SweepGood n S V.sweep
  old : OldGood n S V.old
  certs : CertsGood n S V.certs

/-- The canonical present paths of ordered asks. -/
def PathsGood (n : ℕ) (S : Block C → View → Prop) (V : Lvl C) : Prop :=
  ∀ b v, S b v → ∀ rev (asks : List Ask), (∀ a ∈ asks, AskOK n b rev a) → asks.Pairwise Ask.Le →
    List.Forall₂ (IsNow n v rev) asks (paths V b rev asks).val

/-! ### The statements

`n` is the grid. All are for every type of children, so a leaf and a node share them. -/

/-- What follows from `Frame`. For `t ≥ k` the transfer of a child is that of the empty word. -/
def FactsStmt : Prop := ∀ (C : Type) (n : ℕ) (b : Block C) (v : View), Frame n b v → ∀ rev,
  1 ≤ v.k ∧
  (∀ t, IsTransfer (v.A n rev t) ∧ IsTransfer (v.A₀ n rev t) ∧ IsTransfer (v.P n rev t) ∧ IsTransfer (v.P₀ n rev t)) ∧
  (∀ t, 1 ≤ t → t ≤ v.k → Joins (v.A n rev) t (v.P n rev t) ∧ Joins (v.A₀ n rev) t (v.P₀ n rev t)) ∧
  (v.P n rev v.k = v.C n rev ∧ v.P₀ n rev v.k = v.C₀ n rev) ∧
  (IsTransfer (v.C n rev) ∧ IsTransfer (v.C₀ n rev) ∧ IsTransfer (T (v.next n rev))) ∧
  ((dirW n rev v.old).Nodup ∧ (v.next n rev).Nodup) ∧
  (v.d = 0 → v.C n rev = v.C₀ n rev) ∧
  ∃ d ≤ v.d, Edits d (dirW n rev v.old) (dirW n rev v.new)

/-- The children in the order of a direction. The second half is about the opposite direction, in which `sweepGo` asks. -/
def KidsStmt : Prop := ∀ (B : Type) (n : ℕ) (S : B → View → Prop) (b : Node B) (v : View), NodeIs n S b v → ∀ rev,
  (kidsD b rev).val.length = v.k ∧ ∀ t (h : t < (kidsD b rev).val.length), ∃ u, S (kidsD b rev).val[t] u ∧ u.d ≤ v.d ∧
    (v.A n rev t = u.C n rev ∧ v.A₀ n rev t = u.C₀ n rev) ∧
    ∀ x z, x ≤ n → z ≤ n → u.C n (!rev) (n - z) (n - x) = v.A n rev t x z ∧ u.C₀ n (!rev) (n - z) (n - x) = v.A₀ n rev t x z ∧
      T (u.next n (!rev)) (n - z) (n - x) = v.P₀ n rev t x z

/-- A canonical path is a best path to a best weighted end. -/
def CanonOptStmt : Prop := ∀ (k : ℕ) (A P : ℕ → ℕ → ℕ → ℤ) (β : ℕ → ℤ) (b : Box) (p : ℕ → ℕ) (x : ℕ), 1 ≤ k →
  (∀ t, 1 ≤ t → t ≤ k → Joins A t (P t)) → b.Good → x ≤ b.x1 → Canon A k P β b p x → IsOptW A k (P k) β b p x

/-- runs. -/
def RunsAlgStmt : Prop :=
  (∀ rs f lo hi, Shows rs f lo hi → Shows (joinRuns rs).val f lo hi ∧ (joinRuns rs).val.IsChain fun r s => r.val ≠ s.val) ∧
  (∀ rs rs' f f' lo hi, Shows rs f lo hi → Shows rs' f' lo hi → Shows (plusRuns rs rs').val (fun x => f x + f' x) lo hi) ∧
  (∀ (f : ℕ → Steps ℤ) lo hi fuel, lo < hi → hi - lo ≤ fuel →
    ((∀ x y, lo ≤ x → x ≤ y → y < hi → (f x).val ≤ (f y).val) ∨ (∀ x y, lo ≤ x → x ≤ y → y < hi → (f y).val ≤ (f x).val)) →
    Shows (monoRuns f fuel lo hi).val (fun x => (f x).val) lo (hi - 1))

/-- One weighted box. `u`: the snapshot word of the block, `w`: the word that follows. -/
def JobStmt : Prop := ∀ (n : ℕ) (u w : Word) (q : Req), u.Nodup → w.Nodup → ReqOK n q →
  let S := (splitBuild u w).val
  let J := (mkJob S q).val
  J.toReq = q ∧
  (∀ x lo hi, q.box.x0 ≤ x → x ≤ q.box.x1 →
    Pick (fun z => T u x z + wt w q z) (max (max x lo) q.box.z0) (min hi q.box.z1) (J.best S x lo hi).val) ∧
  (∀ x, q.box.x0 ≤ x → x ≤ q.box.x1 →
    Pick (fun z => T u x z + wt w q z) (max x q.box.z0) q.box.z1 (some (J.top S x).val)) ∧
  (∀ x, q.box.x0 ≤ x → x ≤ q.box.x1 → (J.sel.pick x).val ∈ q.runs ∧
    ∃ z, IsLeast (fun z => T u x z + wt w q z) (max x q.box.z0) q.box.z1 z ∧ (J.sel.pick x).val.lo ≤ z ∧ z ≤ (J.sel.pick x).val.hi) ∧
  ∀ x (rs : List Run) (f : ℕ → ℤ) lo hi, q.box.x0 ≤ x → x ≤ q.box.x1 → max x q.box.z0 ≤ lo → lo ≤ hi → hi ≤ q.box.z1 →
    (∀ r ∈ rs, lo ≤ r.lo ∧ r.lo ≤ r.hi ∧ r.hi ≤ hi ∧ ∀ z, r.lo ≤ z → z ≤ r.hi → f z = r.val) →
    (∀ z, lo ≤ z → z ≤ hi → ∃ r ∈ rs, r.lo ≤ z ∧ z ≤ r.hi) →
    Pick (fun z => T u x z + wt w q z + f z) lo hi (choose S ⟨J, x⟩ rs).val

/-- The change of weights. -/
def ConvStmt : Prop := ∀ (n : ℕ) (u w : Word) (q : Req), u.Nodup → w.Nodup → ReqOK n q →
  Shows ((mkJob (splitBuild u w).val q).val.convert (splitBuild u w).val).val
    (fun x => gain (T u) (wt w q) q.box x - opt (fun z => T u x z + T w z q.y) x q.y) q.box.x0 q.box.x1

/-- A leaf. -/
def LeafStmt : Prop := ∀ n, LvlGood n (LeafIs n) (lvlLeaf n) ∧ ScreenGood n (LeafIs n) leafScreen

/-- bisection. -/
def BisectStmt : Prop := ∀ (C : Type) (n : ℕ) (S : Block C → View → Prop) (V : Lvl C), LvlGood n S V → PathsGood n S V

/-- One depth at a node, and the snapshot path. -/
def SweepStmt : Prop := ∀ (B : Type) (n : ℕ) (S : B → View → Prop) (O : Ops B), OpsGood n S O →
  SweepGood n (NodeIs n S) (nodeSweep O n) ∧ OldGood n (NodeIs n S) (nodeOld O n)

/-- Certificates at a node. -/
def NodeCertsStmt : Prop := ∀ (B : Type) (n : ℕ) (S : B → View → Prop) (O : Ops B), ScreenGood n S O.screen →
  CertsGood n (NodeIs n S) (nodeCerts O)

/-- Stages 1 and 2. The asks come in pairs with the same request, or with two single pairs. -/
def AgreeStmt : Prop := ∀ (C : Type) (n : ℕ) (S : Block C → View → Prop) (V : Lvl C), LvlGood n S V → PathsGood n S V →
  ∀ b v, S b v → ∀ rev (as : List (Ask × Ask)), (∀ a ∈ as, AskOK n b rev a.1 ∧ AskOK n b rev a.2) →
    (as.flatMap fun a => [a.1, a.2]).Pairwise Ask.Le →
    let ps := (panes V b rev (as.flatMap fun a => [a.1, a.2])).val
    List.Forall₂ (fun a p => IsNow n v rev a.1 p.now0 ∧ IsNow n v rev a.2 p.now1 ∧ IsOld n v rev a.1 p.old0 ∧ IsOld n v rev a.2 p.old1)
      as ps ∧
    List.Forall₂ (fun p o => ∀ c, o = some c → Flat n v rev (p.now0.bd, p.now1.bd) ∧ Flat n v rev (p.old0.bd, p.old1.bd) ∧
      p.now0.score - p.old0.score = c ∧ p.now1.score - p.old1.score = c) ps (agree V b rev ps).val

/-- screening. -/
def ScreenStmt : Prop := ∀ (C : Type) (n : ℕ) (S : Block C → View → Prop) (V : Lvl C), LvlGood n S V → PathsGood n S V →
  ScreenGood n S (fun b rev qs => screenWith (test V b rev) b.d qs)

/-- Single answers and whole profiles, and with them the contract of the height. -/
def AnswerStmt : Prop := ∀ (C : Type) (n : ℕ) (S : Block C → View → Prop) (V : Lvl C)
  (scr : Block C → Bool → List Box → Steps (List (Option ℤ))), LvlGood n S V → PathsGood n S V → ScreenGood n S scr →
  OpsGood n S (opsOf V scr n)

/-- The snapshot tree with the edits of a query stands for the present array. -/
def EditedStmt : Prop := ∀ (K : ℕ) (a : Arr) (ch : List (ℕ × Option ℤ)), 2 ≤ K → (ch.map Prod.fst).Nodup →
  (∀ c ∈ ch, c.1 < a.length) → ∃ v : View, Is a.length ((buildK K a).val.j + 1) (edited (buildK K a).val ch).val v ∧
    v.pre = [] ∧ v.post = [] ∧ v.new = wordOf (opsApply a ch) ∧ v.d ≤ 2 * ch.length ∧ (buildK K a).val.n = a.length

/-- A query is right if the procedures of the root's height are. -/
def AskStmt : Prop := (∀ n j, OpsGood n (Is n j) (ops n j)) → ∀ (a : Arr) (ch : List (ℕ × Option ℤ)), (ch.map Prod.fst).Nodup →
  (∀ c ∈ ch, c.1 < a.length) → ∀ l r, (corridor.ask (corridor.build a).val ch l r).val = rangeLis (opsApply a ch) l r

/-- Together (assembly): every height is right. -/
def OpsStmt : Prop := ∀ n j, OpsGood n (Is n j) (ops n j)

end RangeLIS.Corridor.Alg
