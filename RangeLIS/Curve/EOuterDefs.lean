import RangeLIS.Curve.PHigh

/-!
# E1: the exterior — the query program, one epoch, the whole run (definitions only)

**Paper:** `lem:query`, `lem:assignments`.

The whole file is one group with no external names, a `History` with the rule of D2.  Everything here is about this **root** group.

| text | here |
|---|---|
| E1, "Locate the current term of `(l-1, r)` in the exterior height tree" | `Door.find`, with the kind of the term |
| "Use a direct read on a small ordinary term" | `Door.direct` |
| "At a small high term enumerate all eligible pivots and compare their two-leg scores" | `Door.near`, one layer; `scanT` is the enumeration, and E2 has a faster one |
| "At a large low rectangle use (21) … at one point" | `Door.low`, on a list of one point |
| "At a large high layer list all eligible pivots in height order, obtaining one ordered point list on each leg by pairing the pivots with the given fixed start or end" | `Door.marks`, `Door.first`, `Door.second`; `layerT` |
| "Take the largest feasible sum over all layers" | `bestT`, `askT` |
| D1, "Within a generation the point operation costs `≲ 1+b+P_C` on `b` ordered pairs" | `Points` |
| E1, "Rebuild the whole group with fresh records after each epoch" | `Epoch`, `Run.work` |

**What is a hypothesis.**  `Door.Good` and `Epoch.Claims` are **the claims of D1 for the exterior, with the constant `K`; nothing here proves them.**  The prices have the form of `High4.Priced` (first row of the table), `Prices` and `Inner` of `TQuota.lean` (the third and the fourth row).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Rates

open RangeLIS.BelowHalf.Meet (Mat)

/-! ### The query -/

inductive Kind
  /-- an ordinary term of a small triangle -/
  | direct
  /-- a high cell of a small triangle -/
  | few
  /-- a low rectangle of a large crossing -/
  | low
  /-- a high cell of a large crossing -/
  | high

/-- What the exterior offers at one date. -/
structure Door where
  find : ℤ → ℤ → Steps (Term × Kind)
  direct : Term → ℤ → ℤ → Steps ℤ
  low : Term → List (ℤ × ℤ) → Steps (List ℤ)
  layers : Term → Steps (List ℕ)
  /-- the best sum of one layer of a small high cell at one pair -/
  near : Term → ℕ → ℤ → ℤ → Steps (Option ℤ)
  /-- the eligible pivots of one layer, by height -/
  marks : Term → ℕ → ℤ → ℤ → Steps (List ℤ)
  /-- the first legs at ordered pairs (start, pivot) -/
  first : Term → ℕ → List (ℤ × ℤ) → Steps (List ℤ)
  /-- the second legs at ordered pairs (pivot, end) -/
  second : Term → ℕ → List (ℤ × ℤ) → Steps (List ℤ)

def maxO : Option ℤ → Option ℤ → Option ℤ
  | none, o => o
  | some a, none => some a
  | some a, some b => some (max a b)

/-- The largest of the values `f l`. -/
def bestT (f : ℕ → Steps (Option ℤ)) : List ℕ → Steps (Option ℤ)
  | [] => do Steps.tick; return none
  | l :: L => do
    Steps.tick
    let a ← f l
    let b ← bestT f L
    return maxO a b

/-- The largest sum of two entries at the same place. -/
def sumsT : List ℤ → List ℤ → Steps (Option ℤ)
  | a :: A, b :: B => do
    Steps.tick
    let r ← sumsT A B
    return maxO (some (a + b)) r
  | _, _ => do Steps.tick; return none

/-- One layer of a large high cell. -/
def layerT (Q : Door) (C : Term) (x j : ℤ) (l : ℕ) : Steps (Option ℤ) := do
  let ps ← Q.marks C l x j
  let X ← Steps.mapL (fun p => (x, p)) ps
  let a ← Q.first C l X
  let Y ← Steps.mapL (fun p => (p, j)) ps
  let b ← Q.second C l Y
  sumsT a b

/-- **The exterior query.** -/
def askT (Q : Door) (x j : ℤ) : Steps ℤ := do
  let o ← Q.find x j
  match o.2 with
  | .direct => Q.direct o.1 x j
  | .low => do
    let v ← Q.low o.1 [(x, j)]
    return v.headD 0
  | .few => do
    let L ← Q.layers o.1
    let r ← bestT (fun l => Q.near o.1 l x j) L
    return r.getD 0
  | .high => do
    let L ← Q.layers o.1
    let r ← bestT (layerT Q o.1 x j) L
    return r.getD 0

/-- The enumeration of one layer: `ps` are its eligible pivots, `A`, `C` single reads of the two legs. -/
def scanT (A C : ℤ → Steps ℤ) : List ℤ → Steps (Option ℤ)
  | [] => do Steps.tick; return none
  | p :: ps => do
    Steps.tick
    let a ← A p
    let c ← C p
    let r ← scanT A C ps
    return maxO (some (a + c)) r

/-- `o` is the largest value of `f` on `E`; `none` if `E` is empty. -/
def Largest (E : ℤ → Prop) (f : ℤ → ℤ) : Option ℤ → Prop
  | none => ∀ p, ¬ E p
  | some v => (∃ p, E p ∧ f p = v) ∧ ∀ p, E p → f p ≤ v

/-- **The point operation of D1**: `κ (1 + b) + P` on `b` ordered pairs of `ok`. -/
def Points (f : List (ℤ × ℤ) → Steps (List ℤ)) (M : Mat) (ok : ℤ → ℤ → Prop) (κ P : ℕ) : Prop :=
  ∀ L : List (ℤ × ℤ), OrderedPts L → (∀ x ∈ L, ok x.1 x.2) → (f L).val = L.map (fun x => M x.1 x.2) ∧ (f L).cost ≤ κ * (1 + L.length) + P

/-- The layers of a high cell at the pair `(x, j)` of score `v`: `ps l` are the eligible pivots of the layer `l`, `A l`, `B l` its legs.  "Every sum is feasible by physical concatenation and a layer attaining the pair is present by B3." -/
structure Layered (ls : List ℕ) (ps : ℕ → List ℤ) (A B : ℕ → Mat) (x j v : ℤ) : Prop where
  sorted : ∀ l ∈ ls, (ps l).Pairwise (· < ·)
  le : ∀ l ∈ ls, ∀ p ∈ ps l, A l x p + B l p j ≤ v
  hit : ∃ l ∈ ls, ∃ p ∈ ps l, A l x p + B l p j = v

/-- **The claims of D1 for the exterior at the date `s`, as a query needs them (a hypothesis).**
`K` is a power of the logarithm.  `J`: a layer of a large high cell has `r ≲ S / J` pivots; `q`: the price of a layer of a small high cell.  The allowances `PC` are priced separately, by `High4.Priced`; a reading costs `≲ 1 + b + P_C`, so `PC` has the factor `K` too, as in `FlatTerm.values`. -/
structure Door.Good (Q : Door) (G : History) (s S : ℕ) (PC : Term → ℕ) (K J q : ℕ) : Prop where
  find : ∀ x j, G.d ≤ x → x ≤ j → j ≤ G.e → let o := Q.find x j
    o.cost ≤ K ∧ ∃ g ∈ G.V s, o.val.1 ∈ g.terms ∧ o.val.1.dom.Owns x j ∧
      match o.val.2 with
      | .direct => (Q.direct o.val.1 x j).val = G.T s x j ∧ (Q.direct o.val.1 x j).cost ≤ K
      | .low => ¬ g.dom.Small ∧ Points (Q.low o.val.1) (G.T s) o.val.1.dom.Owns K (K * PC o.val.1)
      | .few => (Q.layers o.val.1).cost ≤ K ∧ (Q.layers o.val.1).val.length ≤ K ∧ ∃ ps A B, Layered (Q.layers o.val.1).val ps A B x j (G.T s x j) ∧
          ∀ l ∈ (Q.layers o.val.1).val, Largest (fun p => p ∈ ps l) (fun p => A l x p + B l p j) (Q.near o.val.1 l x j).val ∧ (Q.near o.val.1 l x j).cost ≤ K * (1 + q)
      | .high => ¬ g.dom.Small ∧ (Q.layers o.val.1).cost ≤ K ∧ (Q.layers o.val.1).val.length ≤ K ∧ ∃ ps A B, Layered (Q.layers o.val.1).val ps A B x j (G.T s x j) ∧
          ∀ l ∈ (Q.layers o.val.1).val, ((Q.marks o.val.1 l x j).val = ps l ∧ (Q.marks o.val.1 l x j).cost ≤ K * (1 + (ps l).length) ∧ (ps l).length * J ≤ K * S) ∧
            Points (Q.first o.val.1 l) (A l) (fun x' p => x' = x ∧ p ∈ ps l) K (K * PC o.val.1) ∧ Points (Q.second o.val.1 l) (B l) (fun p j' => j' = j ∧ p ∈ ps l) K (K * PC o.val.1)

/-! ### Epochs -/

/-- One epoch of the exterior: the root group, and what was spent.  `event t` is the event `t + 1` of the epoch. -/
structure Epoch where
  G : History
  recs : ℕ → Finset ℤ
  PC : Term → ℕ
  born : Gen → ℕ
  fin : Gen → ℕ → ℕ
  spent : Gen → ℕ → ℕ
  build : ℕ
  event : ℕ → ℕ
  door : ℕ → Door

/-- **The claims of D1 for one epoch (a hypothesis)**, with `n` records at its start, for `E` events; `Ep` is the factor of the prices: `P_C ≤ K Ep y`.
`prices` is the third row of the table (births and retirements), `inner` the fourth ("Amortized real event work" `≲ S`), `priced` the first. -/
structure Epoch.Claims (e : Epoch) (n S E J Ep q K : ℕ) : Prop where
  good : ∃ w, e.G.Good w
  ruled : ∃ Qs, Ruled e.G S Qs e.recs ∧ S ≤ K * Qs
  start : (e.recs 0).card ≤ n
  levels : e.G.levels ≤ K
  prices : Prices e.G S K e.recs e.born e.fin
  inner : ∃ δ ρ U M, (δ ≤ K * S ∧ ρ ≤ K * S ∧ U ≤ K * S ∧ M ≤ K) ∧ ∀ t, ∀ g ∈ e.G.made t, Inner δ ρ U M (e.G.count g.dom g.birth (e.G.last g t)) (e.spent g t)
  /-- every step of the epoch is in one of the accounts, after every prefix -/
  paid : ∀ t ≤ E, e.build + ∑ i ∈ Finset.range t, e.event i ≤ ∑ g ∈ e.G.made t, (e.born g + e.spent g t) + ∑ g ∈ e.G.closed t, e.fin g (e.G.last g t)
  priced : High4.Priced e.G S e.recs e.PC K K Ep
  door : ∀ t ≤ E, (e.door t).Good e.G t S e.PC K J q

/-- The whole run: the epochs of `E` events each; `events i` file events and `file i` steps of the file at the assignment `i`. -/
structure Run where
  E : ℕ
  epoch : ℕ → Epoch
  events : ℕ → ℕ
  file : ℕ → ℕ

/-- The number of events of the first `m` assignments. -/
def Run.date (A : Run) (m : ℕ) : ℕ := ∑ i ∈ Finset.range m, A.events i

/-- All steps after the first setup, up to the date `N`: the events, and one new build after each full epoch. -/
def Run.work (A : Run) (N : ℕ) : ℕ := ∑ t ∈ Finset.range N, (A.epoch (t / A.E)).event (t % A.E) + ∑ k ∈ Finset.range (N / A.E), (A.epoch (k + 1)).build

/-- All steps of the first `m` assignments. -/
def Run.assign (A : Run) (m : ℕ) : ℕ := ∑ i ∈ Finset.range m, A.file i + A.work (A.date m)

/-- The query `(x, j)` after `N` events. -/
def Run.ask (A : Run) (N : ℕ) (x j : ℤ) : Steps ℤ := askT ((A.epoch (N / A.E)).door (N % A.E)) x j

/-- **The claims for the whole run**: those of every epoch, and those of the file of paper 2 (lem:file), amortized for every prefix. -/
structure Run.Claims (A : Run) (n S J Ep q K : ℕ) : Prop where
  epochs : ∀ k, (A.epoch k).Claims n S A.E J Ep q K
  file : ∀ m, ∑ i ∈ Finset.range m, A.file i ≤ K * m ∧ A.date m ≤ K * m

end RangeLIS.Curve.Rates
