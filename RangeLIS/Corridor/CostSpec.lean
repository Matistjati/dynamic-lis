module

public import RangeLIS.Corridor.AlgSpec
public import RangeLIS.Corridor.FrozenCostMain
public import RangeLIS.Corridor.Rate

/-!
# Deterministic range-LIS by corridors: what the procedures cost (statements only)

The cost contracts beside `OpsGood` and `LvlGood` of `AlgSpec.lean`. The arithmetic between the heights is
proved in `CostArith.lean`.

`D` bounds every number of rounds and every binary search, `U` is the unit of work, `K` the largest number of children, `M` the
largest number of edits, `N = 2 ^ (D - 2)` the longest batch.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

open Steps

/-! ### Counts -/

/-- Undecided boxes. -/
def undecided (vs : List (Option ℤ)) : ℕ := vs.countP Option.isNone
/-- Supplied runs of a batch (`h`). -/
def supply (qs : List Req) : ℕ := (qs.map fun q => q.runs.length).sum
/-- Returned runs of a batch (`r`). -/
def returned (rs : List (List Run)) : ℕ := (rs.map List.length).sum

/-! ### The constants of a height -/

/-- Undecided boxes per edit: `screen` at height `j`. -/
def aS : ℕ → ℕ
  | 0 => 2
  | j + 1 => 4 * aS j + 4

/-- Open pairs per edit in one family: `certs` at height `j`. -/
def aC : ℕ → ℕ
  | 0 => 2
  | j + 1 => aS j

/-- Steps per edit of a block of height `j`; `W = U * K`. -/
def fS (D W : ℕ) : ℕ → ℕ
  | 0 => 12 * D ^ 2 * (8 * W * aS 0)
  | j + 1 => 12 * D ^ 2 * (fS D W j + 8 * W * aS (j + 1))

/-- One static read or split on the grid `0, …, n` (`splitBest_cost`, `kerAt_cost`). -/
def sig (n : ℕ) : ℕ := cF * lg n ^ 2

/-- The unit. -/
def unitU (n D : ℕ) : ℕ := 4 * D ^ 2 * sig n

/-- What the numbers must satisfy. -/
structure ParOK (n K M D : ℕ) : Prop where
  K1 : 1 ≤ K
  D12 : 12 ≤ D
  Dlg : 6 * lg n ≤ D
  /-- searches on the grid -/
  grid : n + 1 ≤ 2 ^ (D - 2)

/-! ### Blocks with bounded numbers of children and edits -/

def LeafF (n M : ℕ) (b : Leaf) (v : View) : Prop := LeafIs n b v ∧ v.d ≤ M

def NodeF {B : Type} (n K M : ℕ) (S : B → View → Prop) (b : Node B) (v : View) : Prop := NodeIs n S b v ∧ v.k ≤ K ∧ v.d ≤ M

def IsF (n K M : ℕ) : (j : ℕ) → Blk j → View → Prop
  | 0 => LeafF n M
  | j + 1 => NodeF n K M (IsF n K M j)

/-! ### The contracts -/

variable {B C : Type}

/-- Ordered good boxes on the grid, at most `N`. -/
def BoxesOK (n N : ℕ) (qs : List Box) : Prop := (∀ q ∈ qs, q.Good ∧ q.z1 ≤ n) ∧ qs.Pairwise Box.Before ∧ qs.length ≤ N

/-- `a`: undecided boxes per edit; `F`: steps per edit. Without edits only the pass over the batch is left. -/
def ScreenCost (n N U a F : ℕ) (S : B → View → Prop) (scr : B → Bool → List Box → Steps (List (Option ℤ))) : Prop :=
  ∀ b v, S b v → ∀ rev qs, BoxesOK n N qs →
    (scr b rev qs).cost ≤ U * (1 + qs.length) + F * v.d ∧ undecided (scr b rev qs).val ≤ a * v.d

/-- The cost of the procedures of a height. Goes with `OpsGood n S O`. -/
structure OpsCost (n N U a F : ℕ) (S : B → View → Prop) (O : Ops B) : Prop where
  join : ∀ b v, S b v → ∀ rev x y lo hi, (O.join b rev x y lo hi).cost ≤ sig n + 1
  screen : ScreenCost n N U a F S O.screen
  points : ∀ b v, S b v → ∀ rev (qs : List (Req × ℕ)), (∀ q ∈ qs, ReqOK n q.1 ∧ q.1.box.x0 ≤ q.2 ∧ q.2 ≤ q.1.box.x1) →
    BoxesOK n N (qs.map fun q => q.1.box) →
    (O.points b rev qs).cost ≤ 2 * U * (1 + qs.length + supply (qs.map Prod.fst)) + F * v.d
  profiles : ∀ b v, S b v → ∀ rev (qs : List Req), (∀ q ∈ qs, ReqOK n q) → BoxesOK n N (qs.map Req.box) →
    (O.profiles b rev qs).cost ≤ 2 * U * (1 + qs.length + supply qs + returned (O.profiles b rev qs).val) + F * v.d

/-- The cost of the three steps in which leaves and nodes differ, for blocks **with edits**. `a`: open pairs per edit; `F`: steps
per edit of the children (`0` at a leaf). Goes with `LvlGood n S V`. -/
structure LvlCost (n N K U a F : ℕ) (S : Block C → View → Prop) (V : Lvl C) : Prop where
  fan : ∀ b v, S b v → v.k ≤ K
  sweep : ∀ b v, S b v → 1 ≤ v.d → ∀ rev (ms : List Mid), (∀ m ∈ ms, AskOK n b rev m.ask ∧ LbOK n b v rev m ∧ RbOK n b v rev m) →
    ms.Pairwise (fun m m' => ∀ t ≤ v.k, m.hi n t ≤ m'.lo v t) → 1 ≤ ms.length → ms.length ≤ N →
    (V.sweep b rev ms).cost ≤ U * K * (12 * ms.length + 20 * v.d) + 2 * F * v.d
  old : ∀ b v, S b v → ∀ rev a, AskOK n b rev a → (V.old b rev a).cost ≤ U * (v.k + 1)
  certs : ∀ b v, S b v → 1 ≤ v.d → ∀ rev (ps : List (List ℕ × List ℕ)), (∀ p ∈ ps, PairOK n v p) →
    ps.Pairwise (fun p p' => ∀ t ≤ v.k, bdF p.2 t ≤ bdF p'.1 t) → 1 ≤ ps.length → ps.length ≤ N →
    (V.certs b rev ps).cost ≤ U * K * (2 * ps.length + 2) + F * v.d ∧ (V.certs b rev ps).val.countP (fun c => !c) ≤ a * v.d

/-- Bisection: `q` asks. -/
def PathsCost (n N K U D F : ℕ) (S : Block C → View → Prop) (V : Lvl C) : Prop :=
  ∀ b v, S b v → 1 ≤ v.d → ∀ rev (asks : List Ask), (∀ a ∈ asks, AskOK n b rev a) → asks.Pairwise Ask.Le → asks.length ≤ N →
    (paths V b rev asks).cost ≤ U * K * (13 * asks.length + 21 * D * v.d) + 2 * D * F * v.d

/-! ### The statements. `N = 2 ^ (D - 2)`, `U = unitU n D`. -/

/-- One weighted box with `w = q.runs.length` runs. `g` is the function that `convert` lists. The unit here is `D * sig n = U / (4 D)`. -/
def JobCostStmt : Prop := ∀ (n K M D : ℕ), ParOK n K M D → ∀ (u w : Word) (q : Req), OnGrid n (u ++ w) → ReqOK n q →
  let S := (splitBuild u w).val
  let J := (mkJob S q).val
  let g := fun x => gain (T u) (wt w q) q.box x - opt (fun z => T u x z + T w z q.y) x q.y
  (mkJob S q).cost ≤ 4 * (D * sig n) * q.runs.length ∧
  (∀ x lo hi, (J.best S x lo hi).cost ≤ 4 * (D * sig n)) ∧
  (∀ x, (J.top S x).cost ≤ 5 * (D * sig n)) ∧
  (J.convert S).cost ≤ 8 * (D * sig n) * q.runs.length + 3 * (D * sig n) * breaks g q.box.x0 q.box.x1 ∧
  (J.convert S).val.length ≤ 2 * q.runs.length + breaks g q.box.x0 q.box.x1

def LeafCostStmt : Prop := ∀ n K M D, ParOK n K M D →
  LvlCost n (2 ^ (D - 2)) K (unitU n D) (aC 0) 0 (LeafF n M) (lvlLeaf n) ∧
    ScreenCost n (2 ^ (D - 2)) (unitU n D) (aS 0) 0 (LeafF n M) leafScreen

/-- One depth, the snapshot path and the certificates at a node, from the contracts of the children. Uses `RunsStmt`. `NodeIs` says nothing
about the changes of a single child, hence the hypothesis on `S` (found by `CostNode*.lean`: without it the statement is false). -/
def NodeCostStmt : Prop := ∀ (B : Type) (n K M D a F : ℕ) (S : B → View → Prop) (O : Ops B), ParOK n K M D →
  (∀ b v, S b v → Diff v.d v.old v.new) → OpsGood n S O → OpsCost n (2 ^ (D - 2)) (unitU n D) a F S O →
  LvlCost n (2 ^ (D - 2)) K (unitU n D) a F (NodeF n K M S) (lvlNode O n)

def BisectCostStmt : Prop := ∀ (C : Type) (n K M D a F : ℕ) (S : Block C → View → Prop) (V : Lvl C), ParOK n K M D →
  LvlGood n S V → LvlCost n (2 ^ (D - 2)) K (unitU n D) a F S V → PathsCost n (2 ^ (D - 2)) K (unitU n D) D F S V

/-- Screening at a node. `a` belongs to the children. Uses `NonconstStmt`. -/
def ScreenCostStmt : Prop := ∀ (C : Type) (n K M D a F : ℕ) (S : Block C → View → Prop) (V : Lvl C), ParOK n K M D →
  2 * (4 * a + 8) * M ≤ 2 ^ (D - 2) → (∀ b v, S b v → v.d ≤ M) → LvlGood n S V → PathsGood n S V →
  LvlCost n (2 ^ (D - 2)) K (unitU n D) a F S V → PathsCost n (2 ^ (D - 2)) K (unitU n D) D F S V →
  ScreenCost n (2 ^ (D - 2)) (unitU n D) (4 * a + 4) (D * (unitU n D * K * (62 * (4 * a + 4) + 64 * D) + 8 * D * F)) S
    (fun b rev qs => screenWith (test V b rev) b.d qs)

/-- Single answers and profiles. `a`, `F` belong to the children, `a'`, `F'` to the screen of this height. Uses `GainStmt`. -/
def AnswerCostStmt : Prop := ∀ (C : Type) (n K M D a F a' F' : ℕ) (S : Block C → View → Prop) (V : Lvl C)
  (scr : Block C → Bool → List Box → Steps (List (Option ℤ))), ParOK n K M D →
  2 * (4 * a + 8) * M ≤ 2 ^ (D - 2) → (∀ b v, S b v → v.d ≤ M) → a' ≤ 4 * a + 8 → LvlGood n S V → PathsGood n S V →
  ScreenGood n S scr → LvlCost n (2 ^ (D - 2)) K (unitU n D) a F S V → PathsCost n (2 ^ (D - 2)) K (unitU n D) D F S V →
  ScreenCost n (2 ^ (D - 2)) (unitU n D) a' F' S scr →
  OpsCost n (2 ^ (D - 2)) (unitU n D) a'
    (F' + D * (unitU n D * K * (36 * (4 * a + 8) + 21 * D + 5) + (2 * D + 2) * F)) S (opsOf V scr n)

/-- Together (assembly, with `CostArith.lean`): every height. The side condition is that of the steps with `a = aC j`. -/
def OpsCostStmt : Prop := ∀ n K M D, ParOK n K M D → ∀ j, 2 * (4 * aC j + 8) * M ≤ 2 ^ (D - 2) →
  OpsCost n (2 ^ (D - 2)) (unitU n D) (aS j) (fS D (unitU n D * K) j) (IsF n K M j) (ops n j)

/-- One path at a node of height `j + 1` whose children keep their contracts. `ask` calls it at the root. -/
def RootPathsStmt : Prop := ∀ n K M D, ParOK n K M D → ∀ j, 2 * (4 * aC j + 8) * M ≤ 2 ^ (D - 2) →
  PathsCost n (2 ^ (D - 2)) K (unitU n D) D (fS D (unitU n D * K) j) (NodeF n K M (IsF n K M j)) (lvlNode (ops n j) n)

/-- A query with `e` changed cells, given the cost of the paths at the root (`rootPair`). -/
def AskCostStmt : Prop := ∀ (K : ℕ) (a : Arr) (ch : List (ℕ × Option ℤ)) (D : ℕ), 2 ≤ K → (ch.map Prod.fst).Nodup →
  (∀ c ∈ ch, c.1 < a.length) → ParOK a.length K (2 * a.length) D → (buildK K a).val.j + 2 ≤ D →
  PathsCost a.length (2 ^ (D - 2)) K (unitU a.length D) D (fS D (unitU a.length D * K) (buildK K a).val.j)
    (NodeF a.length K (2 * a.length) (IsF a.length K (2 * a.length) (buildK K a).val.j)) (lvlNode (ops a.length (buildK K a).val.j) a.length) →
  ∀ l r, (ask (buildK K a).val ch l r).cost ≤ (1 + ch.length) * (2 * fS D (unitU a.length D * K) ((buildK K a).val.j + 1))

/-- Preprocessing: at every node every child pays two selectors and four passes over the word of the parent. -/
def BuildCostStmt : Prop := ∀ (K : ℕ) (a : Arr) (D : ℕ), 2 ≤ K → ParOK a.length K (2 * a.length) D → (buildK K a).val.j + 2 ≤ D →
  (buildK K a).cost ≤ (a.length + 1) * (unitU a.length D * D ^ 2 * K)

/-- The height: `K ^ j` is less than the number of leaves. -/
def HeightStmt : Prop := ∀ (K : ℕ) (a : Arr), 2 ≤ K → (buildK K a).val.j = 0 ∨ K ^ (buildK K a).val.j < 2 * a.length + 1

/-- No node of the edited tree has more than `K` children, so what stands for a view (`Is`) does so with bounds (`IsF`). -/
def FanStmt : Prop := ∀ (K : ℕ) (a : Arr) (ch : List (ℕ × Option ℤ)) (M : ℕ) (v : View), 2 ≤ K → v.d ≤ M →
  Is a.length ((buildK K a).val.j + 1) (edited (buildK K a).val ch).val v →
  IsF a.length K M ((buildK K a).val.j + 1) (edited (buildK K a).val ch).val v

/-- The fan-out is the number of `CostArith.lean`, and cheap. -/
def FanoutStmt : Prop := ∀ n, (fanout n).val = 2 ^ (Nat.sqrt (lg n * lg (lg n) - 1) + 1) ∧ (fanout n).cost ≤ cF * lg n ^ 2 * (n + 1)

end RangeLIS.Corridor.Alg
