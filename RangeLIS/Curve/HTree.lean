import RangeLIS.Curve.HProg

/-!
# Letter H: the procedure, part 2: the bisection of the requests (H2, H3)

**Paper:** `thm:ordered-maxima`, `sec:halving`, `lem:peak`.

A `Node` is a block of open requests `lo ≤ i < hi`.  The requests `lo-1` and `hi` are solved (or do not exist).  It has the layers that are still available there, each with its two enclosing contact representatives and, if `P` and `Q'` are disjoint, its private optimizer.  All nodes of one depth are treated together.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High
open RangeLIS.Steps

/-- A solved request `i` with a reported first contact `p` and its old winner `q` (a *separator*). -/
structure Sep where
  (i p q : ℤ)

/-- A private optimizer: the version `s` has the weights `W_k - off` on `P` ("up to a known scalar"), and every pivot outside of `P` loses strictly. -/
structure Kept (σ : Type) where
  k : ℤ
  s : σ
  off : ℤ

/-- One available layer of a block: the nearest enclosing separators, and the private optimizer in the disjoint case. -/
structure Lay (ι σ : Type) where
  c : ι
  (l r : Option Sep)
  keep : Option (Kept σ)

/-- A block of requests; `xl`, `xr`: the least winning sites of the two solved neighbours, or the ends `d`, `e`. -/
structure Node (ι σ : Type) where
  (lo hi xl xr : ℤ)
  lay : List (Lay ι σ)

/-- The answer of a request: the maximum, its least site, and first contacts in layers. -/
structure Ans (ι : Type) where
  (i val x : ℤ)
  con : List (ι × ℤ)

variable {ι σ : Type}

/-! ### Lists -/

/-- All lists in one, in order. -/
def joinL {α : Type} : List (List α) → Steps (List α)
  | [] => do tick; return []
  | l :: ls => do
    tick
    let r ← joinL ls
    Steps.appendL l r

/-- Cut a list into parts with the lengths of the lists `qss`. -/
def shareL {α β : Type} : List (List α) → List β → Steps (List (List β))
  | [], _ => do tick; return []
  | q :: qss, rs => do
    tick
    let n ← Steps.lenL q
    let a ← Steps.takeL n rs
    let b ← Steps.dropL n rs
    let r ← shareL qss b
    return a :: r

/-- **One read for a whole depth**: put the questions of all blocks in one list, ask once, give the answers back to the blocks. -/
def ask {α β : Type} (f : List α → Steps (List β)) (qss : List (List α)) : Steps (List (List β)) := do
  let q ← joinL qss
  let r ← f q
  shareL qss r

def zipL {α β : Type} : List α → List β → Steps (List (α × β))
  | a :: l, b :: r => do
    tick
    let z ← zipL l r
    return (a, b) :: z
  | _, _ => do tick; return []

/-- The greatest number in a list and `o`. -/
def topL {α : Type} (v : α → ℤ) : List α → Option ℤ → Steps (Option ℤ)
  | [], o => do tick; return o
  | a :: l, o => do tick; topL v l (some (o.elim (v a) (max (v a))))

/-- The least number in a list and `o`. -/
def lowL : List ℤ → Option ℤ → Steps (Option ℤ)
  | [], o => do tick; return o
  | a :: l, o => do tick; lowL l (some (o.elim a (min a)))

/-! ### One block -/

variable (E : Reads ι σ) (bx : ι → LayerBox) (jt : ℤ → ℤ) (L : ℕ)

/-- `P` and `Q'` of a layer; without a representative the end of the pivot order. -/
def Lay.pl (Y : Lay ι σ) : ℤ := Y.l.elim (bx Y.c).p0 Sep.p
def Lay.pr (Y : Lay ι σ) : ℤ := Y.r.elim (bx Y.c).p1 Sep.p
def Lay.ql (Y : Lay ι σ) : ℤ := Y.l.elim (bx Y.c).p0 Sep.q
def Lay.qr (Y : Lay ι σ) : ℤ := Y.r.elim (bx Y.c).p1 Sep.q

/-- The jobs of the middle request `i` with the site interval `[s0, s1]`: a layer needs a trial if the terminal is in its cell and the site interval meets `X`.  "If `P ∩ Q' ≠ ∅` use the old optimizer of this midpoint … If `q_r < p_l`, use `r`.  If `p_r < q_l`, use `l`." -/
def jobs (i s0 s1 : ℤ) : List (Lay ι σ) → Steps (List (Job ι σ))
  | [] => do tick; return []
  | Y :: ys => do
    tick
    let r ← jobs i s0 s1 ys
    let b := bx Y.c
    if b.z0 ≤ jt i ∧ jt i ≤ b.z1 ∧ max s0 b.x0 ≤ min s1 b.x1 then do
      let q : Ask ι := ⟨Y.c, i, max s0 b.x0, min s1 b.x1, Y.pl bx, Y.pr bx⟩
      match Y.keep with
      | some t => return ⟨q, t.k, t.s, t.off⟩ :: r
      | none => do
        let s ← E.start Y.c i
        return ⟨q, i, s, 0⟩ :: r
    else return r

/-- **The rounds of one request**: "Start with `λ = 1`.  Compare all high offers and exact other candidates at the midpoint.  Double `λ` on each provisional offer tying the largest value and repeat until none ties it."  The result: the largest value and the offers that attain it. -/
def rounds (j : ℤ) (o : Option ℤ) : ℕ → List (Trial ι σ) → Steps (ℤ × List (Offer ι σ))
  | 0, _ => do tick; return (0, [])
  | n + 1, ts => do
    tick
    let os ← Steps.traverseL (offer E bx L j) ts
    let v ← topL Offer.val os o
    let bad ← Steps.filterL (fun x => some x.val = v ∧ ¬x.pass) os
    if bad.isEmpty then do
      let ok ← Steps.filterL (fun x => some x.val = v) os
      return (v.getD 0, ok)
    else do
      let ts ← Steps.mapL (fun x => if some x.val = v ∧ ¬x.pass then { x.T with lam := 2 * x.T.lam } else x.T) os
      rounds j o n ts

/-- The private optimizer with the name `k` for the interval between the separators `l`, `r`.  `old` is the one of the parent.  At the first disjoint interval start from the optimizer of `k` on all pivots; later keep it, or change its name to `k`; then suppress the exterior between the terminals of `l` and `r`. -/
def renew (c : ι) (k : ℤ) (l r : Sep) (old : Option (Kept σ)) : Steps (Kept σ) := do
  let t ← (match old with
    | none => do let s ← E.start c k; pure (s, 0)
    | some t => if t.k = k then pure (t.s, t.off) else handover E bx L c k t.k l.p r.p (t.s, t.off) : Steps (σ × ℤ))
  let s ← suppress E bx c l.p r.p (jt l.i) (jt r.i) (2 ^ L) t.1
  return ⟨k, s, t.2⟩

/-- H5 for one child: "If `q_r < p_l`, use `b = r`.  If `p_r < q_l`, use `b = l`"; nothing is kept if `P` and `Q'` meet. -/
def child (c : ι) (old : Option (Kept σ)) : (l r : Option Sep) → Steps (Option (Kept σ))
  | some l, some r =>
    if r.q < l.p then do let t ← renew E bx jt L c r.i l r old; return some t
    else if r.p < l.q then do let t ← renew E bx jt L c l.i l r old; return some t
    else return none
  | _, _ => return none

/-- The first contact that was reported for a layer. -/
def look [DecidableEq ι] (c : ι) : List (ι × ℤ) → Steps (Option ℤ)
  | [] => do tick; return none
  | (c', p) :: l => do tick; if c' = c then return some p else look c l

/-- **One layer after the request `i` is solved** with the least site `x` (H2).  "At a midpoint already solved with least start `x` and terminal `j`, exclude a cell on its left subtree if either coordinate is strictly below the corresponding cell interval.  Exclude it on the right if either is strictly above.
If `(x,j)` belongs to the cell, keep in each still available layer the first contact `p_i` when one exists.  Restrict its descendants on the left to pivots `≤ p_i` and on the right to pivots `≥ p_i`.  With no reported contact drop this layer on both sides." -/
def split [DecidableEq ι] (i x : ℤ) (con : List (ι × ℤ)) (Y : Lay ι σ) : Steps (Option (Lay ι σ) × Option (Lay ι σ)) := do
  let b := bx Y.c
  if b.z0 ≤ jt i ∧ jt i ≤ b.z1 ∧ b.x0 ≤ x ∧ x ≤ b.x1 then do
    match ← look Y.c con with
    | none => return (none, none)
    | some p => do
      let s ← E.start Y.c i
      let q ← (E.old Y.c).ask s (jt i)
      let m : Sep := ⟨i, p, q.2.1⟩
      let kl ← child E bx jt L Y.c Y.keep Y.l (some m)
      let kr ← child E bx jt L Y.c Y.keep (some m) Y.r
      return (some ⟨Y.c, Y.l, some m, kl⟩, some ⟨Y.c, some m, Y.r, kr⟩)
  else return (if jt i < b.z0 ∨ x < b.x0 then none else some Y, if b.z1 < jt i ∨ b.x1 < x then none else some Y)

/-- All layers of the block `[lo, hi)`; a child gets a layer only if it has a request with a terminal in the cell. -/
def splits [DecidableEq ι] (lo i hi x : ℤ) (con : List (ι × ℤ)) : List (Lay ι σ) → Steps (List (Lay ι σ) × List (Lay ι σ))
  | [] => do tick; return ([], [])
  | Y :: ys => do
    tick
    let r ← splits lo i hi x con ys
    let t ← split E bx jt L i x con Y
    let b := bx Y.c
    return (if max lo b.a < min i b.e then t.1.elim r.1 (· :: r.1) else r.1, if max (i + 1) b.a < min hi b.e then t.2.elim r.2 (· :: r.2) else r.2)

/-- The least site of the largest value: among the accepted offers with their sites `xs`, and the candidate of the other terms if it attains the value. -/
def lowest (v : ℤ) (o : Option (ℤ × ℤ)) (xs : List ℤ) : Steps ℤ := do
  let m ← lowL xs (o.elim none fun q => if q.1 = v then some q.2 else none)
  return m.getD 0

/-- The reported first contacts: "It is therefore `x`": the winning pivots of the accepted offers whose least site is `x`. -/
def report (x : ℤ) : List (Offer ι σ × ℤ) → Steps (List (ι × ℤ))
  | [] => do tick; return []
  | (o, y) :: l => do
    tick
    let r ← report x l
    return if y = x then (o.T.ask.c, o.p) :: r else r

/-- One block after its middle request `i` is solved: the answer, and the children. -/
def finish [DecidableEq ι] (N : Node ι σ) (i v : ℤ) (o : Option (ℤ × ℤ)) (os : List (Offer ι σ)) (xs : List ℤ) : Steps (Ans ι × List (Node ι σ)) := do
  let x ← lowest v o xs
  let z ← zipL os xs
  let con ← report x z
  let r ← splits E bx jt L N.lo i N.hi x con N.lay
  let right := if i + 1 < N.hi then [⟨i + 1, N.hi, x, N.xr, r.2⟩] else []
  return (⟨i, v, x, con⟩, if N.lo < i then ⟨N.lo, i, N.xl, x, r.1⟩ :: right else right)

/-! ### One depth, and the whole procedure -/

/-- The middle request of a block. -/
def Node.mid (N : Node ι σ) : ℤ := (N.lo + N.hi) / 2

/-- Its site interval: the supplied one, cut at the least winners of the solved neighbours. -/
def Node.s0 (dl : ℤ → ℤ) (N : Node ι σ) : ℤ := max (dl N.mid) N.xl
def Node.s1 (dh : ℤ → ℤ) (N : Node ι σ) : ℤ := min (dh N.mid) N.xr

/-- **One depth** (H2: "Use a single depth at a time"; H3: "All bisections at a depth are batched by layer").  `fuel` limits the number of rounds. -/
def level [DecidableEq ι] (dl dh : ℤ → ℤ) (fuel : ℕ) (Ns : List (Node ι σ)) : Steps (List (Ans ι) × List (Node ι σ)) := do
  let js ← Steps.traverseL (fun N => jobs E bx jt N.mid (N.s0 dl) (N.s1 dh) N.lay) Ns
  let rs ← ask (fun l => do let q ← Steps.mapL Job.ask l; E.runs q) js
  let os ← do let q ← Steps.mapL (fun N => (N.mid, N.s0 dl, N.s1 dh)) Ns; E.other q
  let ts ← Steps.traverseL (fun p => do let z ← zipL p.1 p.2; Steps.traverseL (fun q => trial E L q.1 q.2) z) (← zipL js rs)
  let vs ← Steps.traverseL (fun p => rounds E bx L (jt p.1.mid) (p.2.1.map Prod.fst) fuel p.2.2) (← zipL Ns (← zipL os ts))
  let ps ← Steps.traverseL (fun v => Steps.mapL (fun o => { o.T.ask with lo := o.p, hi := o.p }) v.2) vs
  let xs ← ask E.sites ps
  let r ← Steps.traverseL (fun p => finish E bx jt L p.1 p.1.mid p.2.2.1.1 p.2.1 p.2.2.1.2 p.2.2.2) (← zipL Ns (← zipL os (← zipL vs xs)))
  let a ← Steps.mapL Prod.fst r
  let n ← joinL (← Steps.mapL Prod.snd r)
  return (a, n)

/-- All depths; the list of the answers. -/
def levels [DecidableEq ι] (dl dh : ℤ → ℤ) (fuel : ℕ) : ℕ → List (Node ι σ) → Steps (List (Ans ι))
  | 0, _ => do tick; return []
  | n + 1, Ns => do
    tick
    if Ns.isEmpty then return [] else do
      let r ← level E bx jt L dl dh fuel Ns
      let a ← levels dl dh fuel n r.2
      Steps.appendL r.1 a

/-- **The procedure of H** for the requests `0, …, b-1` and the visited layers `vis`.  `D`: a limit for the number of depths, `L`: a limit for the logarithms of all numbers, `fuel`: a limit for the rounds of a request.  Empty layers are left out ("Skip an empty …"). -/
def solve [DecidableEq ι] (dl dh : ℤ → ℤ) (d e b : ℤ) (vis : List ι) (D fuel : ℕ) : Steps (List (Ans ι)) := do
  let v ← Steps.filterL (fun c => (bx c).p0 ≤ (bx c).p1) vis
  let l ← Steps.mapL (fun c => (⟨c, none, none, none⟩ : Lay ι σ)) v
  if 0 < b then levels E bx jt L dl dh fuel D [⟨0, b, d, e, l⟩] else return []

end RangeLIS.Curve.High
