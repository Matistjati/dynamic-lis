# The final statements

Generated from the sources. For each theorem: its statement, then the definitions that say what is claimed, except those that stand above already. The
names under "algorithm" are the programs that the theorem is about; how they work does not matter for the claim, only that they return their results with a count of
steps or, for the lower bounds, a declared cost. `Checks/surface.ref` has the complete lists, with the definitions of the programs.

**The theorems about programs of a word RAM are not here**: their statements, with everything that they need, are in `Challenge.lean` and `ChallengeBelow.lean`. They do not count steps, and they are the shorter reading.

## `RangeLIS.Headline.Corridor`

`RangeLIS/Headline/Corridor.lean`. Algorithm: `RangeLIS.Corridor.corridor`, `RangeLIS.Corridor.Wrap.build`, `RangeLIS.Corridor.Wrap.assign`, `RangeLIS.Corridor.Wrap.query`, `RangeLIS.Corridor.Wrap.run`, `RangeLIS.Corridor.Wrap.total`, `RangeLIS.Corridor.Wrap.memory`, `RangeLIS.Corridor.Wrap.fixed`, `RangeLIS.Corridor.Wrap.rootPer`.

```lean
theorem Corridor :
    (∀ (a₀ : Arr) (n E Φ : ℕ), a₀.length = n → 1 ≤ E → Φ = 2 ^ (153 * Nat.sqrt (lg n * lg (lg n))) →
      (Wrap.build corridor (Wrap.fixed E) a₀).cost ≤ (n + 1) * Φ ∧
      ∀ ops : List (ℕ × Option ℤ),
        (∀ l r, (Wrap.query corridor (Wrap.run corridor (Wrap.fixed E) a₀ ops) l r).val = rangeLis (opsApply a₀ ops) l r ∧
          (Wrap.query corridor (Wrap.run corridor (Wrap.fixed E) a₀ ops) l r).cost ≤ (1 + Wrap.changed E n ops) * Φ) ∧
        Wrap.changed E n ops < E ∧
        Wrap.total corridor (Wrap.fixed E) a₀ ops ≤ ops.length * ((n / E + 1) * Φ) ∧
        (∀ x v, (Wrap.assign corridor (Wrap.run corridor (Wrap.fixed E) a₀ ops) x v).cost ≤ (n + 1) * Φ) ∧
        Wrap.memory corridor (Wrap.fixed E) a₀ ops ≤ (n + E + 1) * Φ) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (a₀ : Arr) (n : ℕ), a₀.length = n →
      ((Wrap.build corridor Wrap.rootPer a₀).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε) ∧
      ∀ ops : List (ℕ × Option ℤ),
        (∀ l r, (Wrap.query corridor (Wrap.run corridor Wrap.rootPer a₀ ops) l r).val = rangeLis (opsApply a₀ ops) l r ∧
          ((Wrap.query corridor (Wrap.run corridor Wrap.rootPer a₀ ops) l r).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 / 2 + ε)) ∧
        (Wrap.total corridor Wrap.rootPer a₀ ops : ℝ) ≤ ops.length * (K * ((n : ℝ) + 1) ^ (1 / 2 + ε)) ∧
        (∀ x v, ((Wrap.assign corridor (Wrap.run corridor Wrap.rootPer a₀ ops) x v).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε)) ∧
        (Wrap.memory corridor Wrap.rootPer a₀ ops : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ (a₀ : Arr) (n E : ℕ), a₀.length = n → E = ⌈((n : ℝ) + 1) ^ a⌉₊ →
      ((Wrap.build corridor (Wrap.fixed E) a₀).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε) ∧
      ∀ ops : List (ℕ × Option ℤ),
        (∀ l r, (Wrap.query corridor (Wrap.run corridor (Wrap.fixed E) a₀ ops) l r).val = rangeLis (opsApply a₀ ops) l r ∧
          ((Wrap.query corridor (Wrap.run corridor (Wrap.fixed E) a₀ ops) l r).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (a + ε)) ∧
        (Wrap.total corridor (Wrap.fixed E) a₀ ops : ℝ) ≤ ops.length * (K * ((n : ℝ) + 1) ^ (1 - a + ε)) ∧
        (∀ x v, ((Wrap.assign corridor (Wrap.run corridor (Wrap.fixed E) a₀ ops) x v).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε)) ∧
        (Wrap.memory corridor (Wrap.fixed E) a₀ ops : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε))
```

From `RangeLIS/Spec.lean`:

```lean
/-- Length of a longest strictly increasing subsequence (brute force over all sublists). -/
def lis (l : List ℤ) : ℕ :=
  ((l.sublists.filter (fun s => decide (s.Pairwise (· < ·)))).map List.length).foldr max 0

/-- Array with possibly absent slots. -/
abbrev Arr := List (Option ℤ)

/-- The values present in an array, in position order. -/
def vals (a : Arr) : List ℤ := a.filterMap id

/-- The slots at positions `[l, r)` (half-open). -/
def seg (a : Arr) (l r : ℕ) : Arr := (a.take r).drop l

/-- Range LIS of `A[l..r]`, both ends inclusive (`0` when `r < l`). -/
def rangeLis (a : Arr) (l r : ℕ) : ℕ := lis (vals (seg a l (r + 1)))
```

From `RangeLIS/CostModel.lean`:

```lean
/-- A value and the number of steps spent on it. -/
structure Steps (α : Type) where
  /-- the value -/
  val : α
  /-- the number of steps -/
  cost : ℕ
```

From `RangeLIS/InstanceRun.lean`:

```lean
/-- The plain array semantics of a sequence of assignments `A[p] := o`. -/
def opsApply (a : Arr) (ops : List (ℕ × Option ℤ)) : Arr :=
  ops.foldl (fun a po => a.set po.1 po.2) a
```

From `RangeLIS/Corridor/Spec.lean`:

```lean
/-- The logarithm in all bounds. -/
def lg (n : ℕ) : ℕ := Nat.log 2 (n + 2) + 1

/-- A structure for one snapshot of an array of `n` cells: made once, then asked with a list of cells that have changed since.
`changes` has distinct cells inside the array, each with its present content. -/
structure SnapAlg where
  St : Type
  build : Arr → Steps St
  ask : St → List (ℕ × Option ℤ) → ℕ → ℕ → Steps ℕ
```

From `RangeLIS/Corridor/WrapDefs.lean`:

```lean
/-- The state. -/
structure State (S : SnapAlg) where
  /-- `S` for the snapshot -/
  inst : S.St
  /-- the current array -/
  arr : Array (Option ℤ)
  /-- one entry per cell: was it assigned since the snapshot? -/
  mark : Array Bool
  /-- the cells assigned since the snapshot, each once -/
  dirty : List ℕ
  /-- the period `E` -/
  period : ℕ
  /-- the number of assignments since the snapshot -/
  age : ℕ

/-- With the period `E`, the snapshot after the assignments `ops` is the array after the first `⌊|ops| / E⌋ · E` of them. -/
def snapAt (E : ℕ) (ops : List (ℕ × Option ℤ)) : ℕ := ops.length / E * E

/-- The cells of an array of `n` cells that `rs` assigns to. -/
def touched (n : ℕ) (rs : List (ℕ × Option ℤ)) : Finset ℕ := (rs.map Prod.fst).toFinset.filter (· < n)

/-- The number of different cells that were assigned since the snapshot. -/
def changed (E n : ℕ) (ops : List (ℕ × Option ℤ)) : ℕ := (touched n (ops.drop (snapAt E ops))).card
```

## `RangeLIS.Headline.CorridorWorst`

`RangeLIS/Headline/CorridorWorst.lean`. Algorithm: `RangeLIS.Corridor.corridor`, `RangeLIS.Corridor.Wrap.fixed`, `RangeLIS.Corridor.Wrap.rootPer`, `RangeLIS.Corridor.Worst.build`, `RangeLIS.Corridor.Worst.assign`, `RangeLIS.Corridor.Worst.query`, `RangeLIS.Corridor.Worst.run`, `RangeLIS.Corridor.Worst.memory`, `RangeLIS.Corridor.Worst.phiS`.

```lean
theorem CorridorWorst :
    (∀ (a₀ : Arr) (n E Φ : ℕ), a₀.length = n → 1 ≤ E → Φ = 2 ^ (153 * Nat.sqrt (lg n * lg (lg n))) →
      (Worst.build corridor (Wrap.fixed E) (Worst.phiS 149) a₀).cost ≤ (n + 1) * Φ ∧
      ∀ ops : List (ℕ × Option ℤ),
        (∀ l r, (Worst.query corridor (Worst.run corridor (Wrap.fixed E) (Worst.phiS 149) a₀ ops) l r).val = rangeLis (opsApply a₀ ops) l r ∧
          (Worst.query corridor (Worst.run corridor (Wrap.fixed E) (Worst.phiS 149) a₀ ops) l r).cost ≤ (1 + Worst.changed E n ops) * Φ) ∧
        Worst.changed E n ops < 2 * E ∧
        (∀ x v, (Worst.assign corridor (Worst.run corridor (Wrap.fixed E) (Worst.phiS 149) a₀ ops) x v).cost ≤ (n / E + 1) * Φ) ∧
        Worst.memory corridor (Wrap.fixed E) (Worst.phiS 149) a₀ ops ≤ (n + E + 1) * Φ) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (a₀ : Arr) (n : ℕ), a₀.length = n →
      ((Worst.build corridor Wrap.rootPer (Worst.phiS 149) a₀).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε) ∧
      ∀ ops : List (ℕ × Option ℤ),
        (∀ l r, (Worst.query corridor (Worst.run corridor Wrap.rootPer (Worst.phiS 149) a₀ ops) l r).val = rangeLis (opsApply a₀ ops) l r ∧
          ((Worst.query corridor (Worst.run corridor Wrap.rootPer (Worst.phiS 149) a₀ ops) l r).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 / 2 + ε)) ∧
        (∀ x v, ((Worst.assign corridor (Worst.run corridor Wrap.rootPer (Worst.phiS 149) a₀ ops) x v).cost : ℝ) ≤
          K * ((n : ℝ) + 1) ^ (1 / 2 + ε)) ∧
        (Worst.memory corridor Wrap.rootPer (Worst.phiS 149) a₀ ops : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ (a₀ : Arr) (n E : ℕ), a₀.length = n → E = ⌈((n : ℝ) + 1) ^ a⌉₊ →
      ((Worst.build corridor (Wrap.fixed E) (Worst.phiS 149) a₀).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε) ∧
      ∀ ops : List (ℕ × Option ℤ),
        (∀ l r, (Worst.query corridor (Worst.run corridor (Wrap.fixed E) (Worst.phiS 149) a₀ ops) l r).val = rangeLis (opsApply a₀ ops) l r ∧
          ((Worst.query corridor (Worst.run corridor (Wrap.fixed E) (Worst.phiS 149) a₀ ops) l r).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (a + ε)) ∧
        (∀ x v, ((Worst.assign corridor (Worst.run corridor (Wrap.fixed E) (Worst.phiS 149) a₀ ops) x v).cost : ℝ) ≤
          K * ((n : ℝ) + 1) ^ (1 - a + ε)) ∧
        (Worst.memory corridor (Wrap.fixed E) (Worst.phiS 149) a₀ ops : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε))
```

From `RangeLIS/Corridor/Later.lean`:

```lean
/-- A computation that was started. No algorithm may read the two fields. -/
structure Later (α : Type) where
  /-- what it will return -/
  result : α
  /-- the number of its steps that are not paid yet -/
  unpaid : ℕ
```

From `RangeLIS/Corridor/WorstDefs.lean`:

```lean
/-- The cells assigned since the last two snapshots were ordered. -/
structure Lists where
  /-- since the serving snapshot was ordered, each once -/
  old : List ℕ
  /-- since the next snapshot was ordered, each once -/
  new : List ℕ
  /-- one entry per cell: `gen` at its last assignment, `0` if there was none -/
  stamp : Array ℕ
  /-- the number of the period, counted from 2 -/
  gen : ℕ

/-- The state. -/
structure State (S : SnapAlg) where
  /-- `S` for the snapshot that serves -/
  inst : S.St
  /-- the current array -/
  arr : Array (Option ℤ)
  /-- the changed cells -/
  lists : Lists
  /-- the assignments since the next snapshot was ordered, the last one first -/
  log : List (ℕ × Option ℤ)
  /-- the next snapshot with its array, in the making -/
  job : Later (S.St × Arr)
  /-- the period `E` -/
  period : ℕ
  /-- the steps that every assignment pays for the job -/
  budget : ℕ
  /-- the number of assignments since the next snapshot was ordered -/
  age : ℕ

/-- With the period `E`, the snapshot that serves after the assignments `ops` is the array after the first `served E ops` of them: one period
before the last multiple of `E`. -/
def served (E : ℕ) (ops : List (ℕ × Option ℤ)) : ℕ := (ops.length / E - 1) * E

/-- The number of different cells of an array of `n` cells that were assigned since then. -/
def changed (E n : ℕ) (ops : List (ℕ × Option ℤ)) : ℕ := (Wrap.touched n (ops.drop (served E ops))).card
```

## `RangeLIS.Headline.CubeTime`

`RangeLIS/Headline/CubeTime.lean`. Algorithm: `DynLIS.CubeOuter.cubeOps`.

```lean
/-- **Final theorem.** -/
theorem CubeTime :
    (∀ a e : ℕ, ∃ C : ℝ, ∀ (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ((w * R : ℕ) : ℝ) ≤ C * Real.log n ^ 2 ∧
      ∀ (B : ℕ) (policy : List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ B) → (∀ seen, |(policy seen).2| ≤ B) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ fun words : Fin R → Fin (2 ^ w) =>
          Fine (cubeOps T (T ^ 2) R) B a₀ policy s (n * (C * Real.log (n + B) ^ 46)) (C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + B) ^ 46) T words) ∧
    (∀ (a e b : ℕ) (ε : ℝ), 0 < ε → ∃ K : ℝ, ∀ (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ∀ (policy : List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ n ^ b) → (∀ seen, |(policy seen).2| ≤ n ^ b) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ fun words : Fin R → Fin (2 ^ w) =>
          Fine (cubeOps T (T ^ 2) R) (n ^ b) a₀ policy s (K * (n : ℝ) ^ (1 + ε)) (K * (n : ℝ) ^ (1 / 3 + ε)) T words)
```

From `DynLIS/Spec.lean`:

```lean
/-- Length of a longest strictly increasing subsequence (brute force over all
sublists). -/
def lis (l : List ℤ) : ℕ :=
  ((l.sublists.filter (fun s => decide (s.Pairwise (· < ·)))).map List.length).foldr max 0

/-- Array with possibly absent positions. -/
abbrev Arr := List (Option ℤ)

/-- The values present in an array, in position order (absent positions dropped). -/
def vals (a : Arr) : List ℤ := a.filterMap id

/-- Point assignment `A[x] := y` (0-based; a no-op if `x` is out of range). -/
def assign (a : Arr) (x : ℕ) (y : ℤ) : Arr := a.set x (some y)

/-- Apply a sequence of point assignments, left to right. -/
def applyOps (a : Arr) (ops : List (ℕ × ℤ)) : Arr :=
  ops.foldl (fun a o => assign a o.1 o.2) a
```

From `DynLIS/Cube/WaveGrid.lean`:

```lean
abbrev Point := ℤ × ℤ
```

From `DynLIS/Cube/DirectOdds.lean`:

```lean
abbrev Tape (κ : Type) (R : ℕ) := κ → Fin R → ℕ

/-- A direct choice of repetition count for any integer failure exponent.
Each batch of 32 reduces the upper bound by at least a factor of two. -/
def repetitions (n exponent : ℕ) : ℕ := 32 * ((Nat.log 2 n + 1) * exponent)
```

From `DynLIS/Cube/DirectArray.lean`:

```lean
abbrev Op := ℕ × ℤ
```

From `DynLIS/Cube/DirectAdaptive.lean`:

```lean
abbrev Adversary := List ℕ → Op
```

From `DynLIS/Cube/DirectShared.lean`:

```lean
abbrev Scale (M : ℕ) := Fin (Nat.log 2 M + 1)
```

From `DynLIS/Cube/DirectBits.lean`:

```lean
def width (T M : ℕ) : ℕ := Nat.clog 2 (800 * (T * 2^(Nat.log 2 M)))
```

From `DynLIS/Cube/Model.lean`:

```lean
/-- The first `k` assignments of a run in which the reported lengths are `answers`: assignment number `i` (from 0) is what the policy
chooses after the first `i` lengths, which it gets latest first. -/
def played (policy : List ℕ → ℕ × ℤ) (answers : List ℕ) (k : ℕ) : List (ℕ × ℤ) :=
  (List.range k).map fun i => policy (answers.take i).reverse

/-- For some `t < s` the length reported after assignment number `t` is missing, or it is not the length of a longest strictly
increasing subsequence of the array at that time: `a₀` with the assignments `0, …, t` of this run applied. -/
abbrev SomeWrong (a₀ : Arr) (policy : List ℕ → ℕ × ℤ) (s : ℕ) (answers : List ℕ) : Prop :=
  ∃ t < s, answers[t]? ≠ some (lis (vals (applyOps a₀ (played policy answers (t + 1)))))

/-- How the algorithm reads its random words. At scale `k` word `r` gives the rank `1 + (word mod 2^p)`, where `2^p` is the least power
of two that is at least `800 T 2^k`. -/
def ranks (T M : ℕ) {w R : ℕ} (words : Fin R → Fin (2 ^ w)) : DirectLIS.Tape (DirectLIS.Shared.Scale M) R :=
  fun k r => (words r : ℕ) % 2 ^ Nat.clog 2 (800 * (T * 2 ^ (k : ℕ))) + 1
```

From `RangeLIS/CubeOuter/Spec.lean`:

```lean
/-- Counted computations: `RangeLIS/CostModel.lean`. -/
abbrev Run (α : Type) := RangeLIS.Steps α

/-- A window of the scale `T 2^k`: the values `(a, b]`, where `none` is infinite. -/
structure Win where
  a : Option ℤ
  b : Option ℤ
  k : ℕ
  deriving DecidableEq
```

From `RangeLIS/Headline/Model.lean`:

```lean
open Classical in
/-- The probability of `p ω` for `ω` uniform in the finite set `space`. -/
noncomputable def prob (space : Finset Ω) (p : Ω → Prop) : ℝ :=
  ((space.filter p).card : ℝ) / space.card
```

From `RangeLIS/CubeBlock/StoreDefs.lean`:

```lean
inductive Seg where
  | leaf (v : ℤ)
  | node (l r : Seg)

/-- The range `[-w, w)`, the depth `k`, and the tree. -/
structure SegMap where
  k : ℕ
  w : ℤ
  t : K3.Seg

/-- What a node keeps belongs to the left half of its range. -/
inductive Tr (α : Type) where
  | nil
  | node (x : α) (l r : Tr α)

structure CellSum where
  k : ℕ
  w : ℤ
  t : K3.Tr (K3.Tr ℤ)
```

From `RangeLIS/CubeBlock/SnapDefs.lean`:

```lean
/-- Where a path goes: the number of a vertex in the list at hand (`none`: the path is at its end), and the gain on the way. -/
abbrev Ref := Option ℕ × ℤ

/-- What a node of the recursion stores for a vertex: the score from its middle source, and the way for earlier and for later sources. -/
structure Cell where
  val : ℤ
  lo : Ref
  hi : Ref

inductive Halves where
  | nil
  | node (m : ℕ) (cells : Array Cell) (lo hi : Halves)

/-- A vertex; `west` is the position of its west neighbour (`-2`: none), `kind` is 1 for a point, 2 for a source, 0 for the others. -/
structure Spot where
  pos : ℤ
  key : ℤ
  west : ℤ
  kind : ℕ

structure Snap where
  top : ℤ
  src : Array Point
  spots : Array Spot
  tree : Halves
```

From `RangeLIS/CubeBlock/SelDefs.lean`:

```lean
inductive Node (μ : Type) where
  | flat
  | fork (θ : μ) (l r : Node μ)

/-- What is fixed at the build. `N` is the size of the tables; the array is only read. -/
structure Base where
  X : ℤ
  Y : ℤ
  N : ℕ
  src : Array Point

structure Sel (μ : Type) where
  base : Base
  root : Node μ
```

From `RangeLIS/CubeBlock/StripDefs.lean`:

```lean
/-- How a cut is read. -/
abbrev Eye := ℤ → Run ℤ

/-- The four kernels of a node: from `P` or `bot`, to `Q` or `top`. -/
structure Kers (δ : Type) where
  pq : δ
  pt : δ
  bq : δ
  bt : δ

inductive Tree (δ : Type) where
  | nil : Tree δ
  | node (k : Kers δ) (a b : Tree δ) : Tree δ
```

From `RangeLIS/CubeBlock/StripStat.lean`:

```lean
/-- The state: the grid, how the cuts are read, the tree. -/
structure Strip (δ : Type) where
  n : ℕ
  X : ℤ
  Y : ℤ
  p : Eye
  q : Eye
  tree : Tree δ
```

From `RangeLIS/CubeBlock/LegsDefs.lean`:

```lean
/-- The points that define a cut `above X Y L`: positions grow, keys fall. -/
abbrev Cut := Array Point

/-- What does not change. -/
structure Env (γ : Type) where
  n : ℕ
  X : ℤ
  Y : ℤ
  src : List Point
  snap : γ

/-- A strip, its two cuts, its selector, and the logged changes of the scores at its lower cut. -/
structure Stage (τ σ δ : Type) where
  lo : Cut
  hi : Cut
  strip : τ
  sel : σ
  log : δ

structure Leg (γ τ σ δ : Type) where
  env : Env γ
  /-- the present points -/
  live : δ
  /-- the upper cut of the first strip -/
  hi : Cut
  strip : τ
  rest : List (Stage τ σ δ)
  /-- the logged changes at the line `position = X` -/
  log : δ
```

From `RangeLIS/CubeBlock/FaceDefs.lean`:

```lean
/-- The pivots, the points beyond them, and the turned other points. -/
structure Face (σ : Type) where
  piv : Array Point
  up : σ
  dn : σ

/-- The lower end of the window, and the strip of all its points. -/
structure Whole (τ : Type) where
  a : Option ℤ
  strip : τ
```

From `RangeLIS/CubeOuter/TreeDefs.lean`:

```lean
/-- `lo` and `hi` are the first and the last row below the node; `strict` is the first column where the right half is better, `weak` the first
where it is at least as good (`none`: there is no such column). -/
inductive RowTree where
  | nil
  | leaf (v : ℤ)
  | node (lo hi : ℤ) (strict weak : Option ℤ) (l r : RowTree)
```

From `RangeLIS/CubeOuter/Blocks.lean`:

```lean
/-- What a block stores for one window: the short window if `k = 0`, and one layer for each repetition. -/
structure Room (π τ : Type) where
  win : Win
  short : Option τ
  layers : List π

/-- `start` is told a bound `B` for all values that will ever be stored: the searches inside a block run over fixed ranges of integers. -/
structure ChainOps (γ : Type) (M R : ℕ) where
  start : ℕ → Tape (Shared.Scale M) R → Arr → Run γ
  step : Tape (Shared.Scale M) R → γ → Op → Run (γ × ℕ)

/-- The run against an adversary who sees the answers: the answers, and the steps of all assignments together. -/
def play {γ : Type} {M R : ℕ} (O : ChainOps γ M R) (adv : Adversary) (ω : Tape (Shared.Scale M) R) : ℕ → γ → List ℕ → List ℕ × ℕ
  | 0, _, _ => ([], 0)
  | s + 1, g, h =>
    let o := O.step ω g (adv h)
    let rest := play O adv ω s o.val.1 (o.val.2 :: h)
    (o.val.2 :: rest.1, o.cost + rest.2)

/-- About the cube root. -/
def side (n : ℕ) : ℕ := max 5 (Nat.findGreatest (fun t => t ^ 3 ≤ n) n + 1)
```

From `RangeLIS/CubeOuter/LayerDefs.lean`:

```lean
/-- What is needed to compute a weight: the legs, the pivots, and the trees over the old and the new row values. -/
structure Front (σ τ : Type) where
  legs : σ
  ps : Array Point
  t1 : τ
  n1 : τ

/-- One layer. `nums` are the numbers of the pivots, `base` the values at the build, `news` those since; the numbers and `news` also as arrays. -/
structure Layer (σ τ : Type) where
  front : Front σ τ
  nums : List ℤ
  numA : Array ℤ
  base : Array ℤ
  news : List ℤ
  newA : Array ℤ
  t2 : τ
```

From `RangeLIS/CubeOuter/ShortDefs.lean`:

```lean
/-- One short window. `vals` are the values at the build, `news` those since; `base` and `newA` are the same lists as arrays. -/
structure ShortPart (σ τ : Type) where
  s : σ
  vals : List ℤ
  base : Array ℤ
  news : List ℤ
  newA : Array ℤ
  t : τ
  n : τ
```

From `RangeLIS/CubeOuter/CalmTable.lean`:

```lean
/-- A node keeps the number of the leaves in its left half. -/
inductive Tr (α : Type) where
  | nil
  | leaf (x : α)
  | node (s : ℕ) (l r : Tr α)

/-- The rooms of the scale `k`, `size` many, sorted by their lower ends. -/
structure Row (π τ : Type) where
  k : ℕ
  size : ℕ
  tree : Tr (Room π τ)

abbrev Table (π τ : Type) := List (Row π τ)
```

From `RangeLIS/CubeOuter/ChainDefs.lean`:

```lean
/-- A block, and the number of events since it was built. -/
structure Slot (β : Type) where
  st : β
  used : ℕ

structure Chain (β : Type) where
  B : ℕ
  cells : Array (Option ℤ)
  tails : Array (Ordnode ℤ)
  slots : Array (Option (Slot β))
```

From `RangeLIS/CubeOuter/MainRun.lean`:

```lean
/-- The steps of preprocessing: those of `start`, and one for every random bit, for drawing it. `start` gets the bound `B` for all values, the
initial array, and the table of ranks made from the random words (`DynLIS.Headline.ranks`). -/
def cubePrep (E : ChainOps γ M R) (B : ℕ) (a₀ : Arr) {w : ℕ} (T : ℕ) (words : Fin R → Fin (2 ^ w)) : ℕ :=
  w * R + (E.start B (DynLIS.Headline.ranks T M words) a₀).cost

/-- A run of `s` assignments against `policy`: the reported lengths, in order, and the steps of all `s` assignments together. -/
def cubeRun (E : ChainOps γ M R) (B : ℕ) (a₀ : Arr) (policy : List ℕ → ℕ × ℤ) {w : ℕ} (T : ℕ) (words : Fin R → Fin (2 ^ w)) (s : ℕ) :
    List ℕ × ℕ :=
  play E policy (DynLIS.Headline.ranks T M words) s (E.start B (DynLIS.Headline.ranks T M words) a₀).val []

/-- **What is promised of a run of `s` assignments:** every reported length is the length of a longest strictly increasing subsequence of the array
at that time; preprocessing takes at most `prep` steps; and for **every** `s' ≤ s` the first `s'` assignments take together at most `s' · rate`. -/
def Fine (E : ChainOps γ M R) (B : ℕ) (a₀ : Arr) (policy : List ℕ → ℕ × ℤ) (s : ℕ) (prep rate : ℝ) {w : ℕ} (T : ℕ)
    (words : Fin R → Fin (2 ^ w)) : Prop :=
  ¬ DynLIS.Headline.SomeWrong a₀ policy s (cubeRun E B a₀ policy T words s).1 ∧
  (cubePrep E B a₀ T words : ℝ) ≤ prep ∧
  ∀ s' ≤ s, ((cubeRun E B a₀ policy T words s').2 : ℝ) ≤ s' * rate
```

## `RangeLIS.Headline.CubeTime_coins`

`RangeLIS/Headline/CubeTime.lean`. Algorithm: `DynLIS.CubeOuter.cubeOps`.

```lean
/-- The first half of the final theorem for an adversary with coins: it draws `g` from the finite set `coins`, uniformly and independently of the
random words, and then plays `policy g`. The probability is over both. -/
theorem CubeTime_coins :
    ∀ a e : ℕ, ∃ C : ℝ, ∀ (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ∀ (Γ : Type) (coins : Finset Γ), coins.Nonempty → ∀ (B : ℕ) (policy : Γ → List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ B) → (∀ g seen, |(policy g seen).2| ≤ B) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob (coins ×ˢ Finset.univ) fun z : Γ × (Fin R → Fin (2 ^ w)) =>
          Fine (cubeOps T (T ^ 2) R) B a₀ (policy z.1) s (n * (C * Real.log (n + B) ^ 46))
            (C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + B) ^ 46) T z.2
```

## `RangeLIS.Headline.CubeWorst`

`RangeLIS/Headline/CubeWorst.lean`. Algorithm: `DynLIS.CubeOuter.cubeSlow`.

```lean
/-- **Final theorem.** -/
theorem CubeWorst :
    (∀ (a e : ℕ) (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let C : ℝ := 2 ^ 662 * ((2 * a + 8 + e : ℕ) : ℝ) ^ 2
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ((w * R : ℕ) : ℝ) ≤ C * Real.log n ^ 2 ∧
      ∀ (B : ℕ) (policy : List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ B) → (∀ seen, |(policy seen).2| ≤ B) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ fun words : Fin R → Fin (2 ^ w) =>
          FineEach (cubeSlow T (T ^ 2) R) B a₀ policy s (n * (C * Real.log (n + B) ^ 46)) (C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + B) ^ 46)
            T words) ∧
    (∀ (a e b : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ∀ (policy : List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ n ^ b) → (∀ seen, |(policy seen).2| ≤ n ^ b) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ fun words : Fin R → Fin (2 ^ w) =>
          FineEach (cubeSlow T (T ^ 2) R) (n ^ b) a₀ policy s (C * (n : ℝ) ^ (1 + ε)) (C * (n : ℝ) ^ (1 / 3 + ε)) T words)
```

From `RangeLIS/CubeOuter/Spec.lean`:

```lean
/-- The values `first ≤ i < stop`; no `stop` means no end. Not empty when `first < stop`. -/
structure Jump where
  first : ℤ
  stop : Option ℤ
```

From `RangeLIS/CubeOuter/SlowDefs.lean`:

```lean
inductive Row where
  | cell (o : Option ℤ)
  /-- `h` is the number of cells in `l`. -/
  | pair (h : ℕ) (l r : Row)

/-- An event as a block sees it: a point of the block, with the tails before the block; or a change of these tails on an interval, from `t` to
`t'`. -/
inductive Item where
  | inner (t : Ordnode ℤ) (x : ℕ) (v : ℤ) (add : Bool)
  | outer (t t' : Ordnode ℤ) (I : Jump) (add : Bool)

/-- What a piece of work leaves: a copy, and the logged events that it has to do next. -/
structure Stage (β : Type) where
  st : β
  rest : List Item

structure Job (β : Type) where
  now : Later (Stage β)
  back : List Item

/-- A block: the copy that answers, its cells, the number of events in it since the last order, the job. -/
structure Slot (β : Type) where
  st : β
  row : Row
  seen : ℕ
  job : Job β

/-- `E` is the budget of a round. -/
structure Chain (β : Type) where
  B : ℕ
  E : ℕ
  cells : Array (Option ℤ)
  tails : Array (Ordnode ℤ)
  slots : Array (Option (Slot β))
```

From `RangeLIS/CubeOuter/SlowGood.lean`:

```lean
/-- The steps of each assignment of the run `play O adv ω s g h`. -/
def costs {γ : Type} {M R : ℕ} (O : ChainOps γ M R) (adv : Adversary) (ω : Tape (Shared.Scale M) R) : ℕ → γ → List ℕ → List ℕ
  | 0, _, _ => []
  | s + 1, g, h =>
    let o := O.step ω g (adv h)
    o.cost :: costs O adv ω s o.val.1 (o.val.2 :: h)
```

From `RangeLIS/CubeOuter/SlowMain.lean`:

```lean
/-- The steps of each of the `s` assignments of the run `cubeRun E B a₀ policy T words s`, in order. -/
def cubeCosts (E : ChainOps γ M R) (B : ℕ) (a₀ : Arr) (policy : List ℕ → ℕ × ℤ) {w : ℕ} (T : ℕ) (words : Fin R → Fin (2 ^ w)) (s : ℕ) : List ℕ :=
  costs E policy (DynLIS.Headline.ranks T M words) s (E.start B (DynLIS.Headline.ranks T M words) a₀).val []

/-- **What is promised of a run of `s` assignments:** every reported length is the length of a longest strictly increasing subsequence of the array
at that time; preprocessing takes at most `prep` steps; and **every single one** of the assignments takes at most `rate` steps. -/
def FineEach (E : ChainOps γ M R) (B : ℕ) (a₀ : Arr) (policy : List ℕ → ℕ × ℤ) (s : ℕ) (prep rate : ℝ) {w : ℕ} (T : ℕ)
    (words : Fin R → Fin (2 ^ w)) : Prop :=
  ¬ DynLIS.Headline.SomeWrong a₀ policy s (cubeRun E B a₀ policy T words s).1 ∧
  (cubePrep E B a₀ T words : ℝ) ≤ prep ∧
  ∀ t ∈ cubeCosts E B a₀ policy T words s, (t : ℝ) ≤ rate
```

## `RangeLIS.Headline.CubeWorst_coins`

`RangeLIS/Headline/CubeWorst.lean`. Algorithm: `DynLIS.CubeOuter.cubeSlow`.

```lean
/-- The first half for an adversary with coins: it draws `g` from the finite set `coins`, uniformly and independently of the random words, and then
plays `policy g`. The probability is over both. -/
theorem CubeWorst_coins :
    ∀ (a e : ℕ) (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let C : ℝ := 2 ^ 662 * ((2 * a + 8 + e : ℕ) : ℝ) ^ 2
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ∀ (Γ : Type) (coins : Finset Γ), coins.Nonempty → ∀ (B : ℕ) (policy : Γ → List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ B) → (∀ g seen, |(policy g seen).2| ≤ B) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob (coins ×ˢ Finset.univ) fun z : Γ × (Fin R → Fin (2 ^ w)) =>
          FineEach (cubeSlow T (T ^ 2) R) B a₀ (policy z.1) s (n * (C * Real.log (n + B) ^ 46))
            (C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + B) ^ 46) T z.2
```

## `RangeLIS.Headline.CubeSpace`

`RangeLIS/Headline/CubeSpace.lean`. Algorithm: `DynLIS.CubeOuter.cubeSpace`, `DynLIS.CubeOuter.cubeSlow`.

```lean
/-- **Final theorem.** -/
theorem CubeSpace :
    (∀ (a e : ℕ) (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let C : ℝ := 2 ^ 671 * ((2 * a + 8 + e : ℕ) : ℝ) ^ 2
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ((w * R : ℕ) : ℝ) ≤ C * Real.log n ^ 2 ∧
      ∀ (B : ℕ) (policy : List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ B) → (∀ seen, |(policy seen).2| ≤ B) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ fun words : Fin R → Fin (2 ^ w) =>
          FineSpace (cubeSlow T (T ^ 2) R) (cubeSpace T (T ^ 2) R) B a₀ policy s (n * (C * Real.log (n + B) ^ 46))
            (C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + B) ^ 46) (n * (C * Real.log (n + B) ^ 46)) T words) ∧
    (∀ (a e b : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ∀ (policy : List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ n ^ b) → (∀ seen, |(policy seen).2| ≤ n ^ b) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob Finset.univ fun words : Fin R → Fin (2 ^ w) =>
          FineSpace (cubeSlow T (T ^ 2) R) (cubeSpace T (T ^ 2) R) (n ^ b) a₀ policy s (C * (n : ℝ) ^ (1 + ε))
            (C * (n : ℝ) ^ (1 / 3 + ε)) (C * (n : ℝ) ^ (1 + ε)) T words)
```

From `RangeLIS/CostModel.lean`:

```lean
instance : Monad Steps where
  pure a := ⟨a, 0⟩
  bind m f := ⟨(f m.val).val, m.cost + (f m.val).cost⟩

/-- One step. -/
def tick : Steps Unit := ⟨(), 1⟩

def toArrayL (l : List α) : Steps (Array α) := ⟨l.toArray, l.length + 1⟩

/-- Write one array cell (no effect outside the array). -/
def writeA (a : Array α) (i : ℕ) (x : α) : Steps (Array α) := ⟨a.setIfInBounds i x, 1⟩
```

From `RangeLIS/Renew.lean`:

```lean
/-- The cells `i, …, i + cnt − 1` of an array as a list. -/
def cells (A : Array (Option ℤ)) : ℕ → ℕ → Steps Arr
  | _, 0 => do tick; return []
  | i, cnt + 1 => do tick; let r ← cells A (i + 1) cnt; return A.getD i none :: r
```

From `RangeLIS/CubeSpace/Defs.lean`:

```lean
/-- Write the assignments `log`, the last one first in the list, into an array, in the order in which they came. -/
def writesS : List Op → Array (Option ℤ) → Run (Array (Option ℤ))
  | [], A => do tick; return A
  | (x, v) :: log, A => do
    tick
    let A ← writesS log A
    writeA A x (some v)

/-- The next `O`, and its array: `a` is the array of the `O` before, `log` the assignments since. -/
def renewS (O : ChainOps γ M R) (ω : Tape (Shared.Scale M) R) (B : ℕ) (a : Arr) (log : List Op) : Run (γ × Arr) := do
  tick
  let A ← toArrayL a
  let A ← writesS log A
  let b ← Renew.cells A 0 A.size
  let g ← O.start B ω b
  return (g, b)

/-- The next `O`: in the making, with the two lists from which the job makes it; or finished and catching up, with the array for which it was
ordered. -/
inductive Next (γ : Type) where
  | making (job : Later (γ × Arr)) (a : Arr) (log : List Op)
  | running (g : γ) (a : Arr)

structure State (γ : Type) where
  /-- the bound for all values, for `O.start` -/
  B : ℕ
  /-- what each of the first `M` assignments of a period pays for the job -/
  budget : ℕ
  /-- the `O` that answers -/
  serve : γ
  next : Next γ
  /-- the assignments of this period, the last one first -/
  log : List Op
  /-- the same: number `i` of them in cell `i`; `2M` cells -/
  ring : Array Op
  /-- their number -/
  age : ℕ
```

From `RangeLIS/CubeSpace/Ops.lean`:

```lean
/-- The state after the assignments `ops`. -/
def after (O : ChainOps γ M R) (ω : Tape (Shared.Scale M) R) (g : γ) (ops : List Op) : γ := ops.foldl (fun g o => (O.step ω g o).val.1) g
```

From `RangeLIS/CubeSpace/Memory.lean`:

```lean
/-- The steps of the present period, of the one before, and of the one before that. -/
structure Ledger where
  now : ℕ
  last : ℕ
  older : ℕ

def Ledger.total (m : Ledger) : ℕ := m.now + m.last + m.older

/-- One assignment of `cost` steps, after which the state is `W`. -/
def Ledger.add (m : Ledger) (cost : ℕ) (W : State γ) : Ledger :=
  if W.age = 0 then ⟨0, m.now + cost, m.last⟩ else ⟨m.now + cost, m.last, m.older⟩

/-- The ledger after the run `play E adv ω s W h`, if it was `m` before. -/
def ledger (E : ChainOps (State γ) M R) (adv : Adversary) (ω : Tape (Shared.Scale M) R) : ℕ → State γ → List ℕ → Ledger → Ledger
  | 0, _, _, m => m
  | s + 1, W, h, m =>
    let o := E.step ω W (adv h)
    ledger E adv ω s o.val.1 (o.val.2 :: h) (m.add o.cost o.val.1)

/-- The state after the run `play E adv ω s W h`, and its assignments, the first one first. -/
def reached (E : ChainOps (State γ) M R) (adv : Adversary) (ω : Tape (Shared.Scale M) R) : ℕ → State γ → List ℕ → State γ × List Op
  | 0, W, _ => (W, [])
  | s + 1, W, h =>
    let o := E.step ω W (adv h)
    let r := reached E adv ω s o.val.1 (o.val.2 :: h)
    (r.1, adv h :: r.2)

/-- Every cell of the array `ring` is `(0, 0)`, as preprocessing made it, or holds an assignment of `ops`. -/
def Young (ring : Array Op) (ops : List Op) : Prop := ∀ u, ring.getD u (0, 0) = (0, 0) ∨ ring.getD u (0, 0) ∈ ops

/-- **What is stored.** The assignments so far are `past`, then `old`, then `new`, from the array `a₀` on, and `W₀` is the state after
preprocessing. Each field of the state `W`: -/
structure Stored (O : ChainOps γ M R) (ω : Tape (Shared.Scale M) R) (B : ℕ) (a₀ : Arr) (W₀ : State γ) (past old new : List Op) (W : State γ) :
    Prop where
  /-- two numbers -/
  numbers : W.B = W₀.B ∧ W.budget = W₀.budget
  /-- What answers is `O`, started from the array after `past` and given the assignments since. -/
  serve : W.serve = after O ω (O.start B ω (applyOps a₀ past)).val (old ++ new)
  /-- The next one is a job that is `renewS`, of which `k` steps are not paid, for the array after `past` and the list `old`; or it is `O`, started
  from the array after `past` and `old` and given some of the assignments since. -/
  next : (∃ k, W.next = .making ⟨(renewS O ω B (applyOps a₀ past) old.reverse).val, k⟩ (applyOps a₀ past) old.reverse) ∨
    ∃ done, done <+: new ∧ W.next = .running (after O ω (O.start B ω (applyOps a₀ (past ++ old))).val done) (applyOps a₀ (past ++ old))
  log : W.log = new.reverse
  /-- the array that preprocessing made for the log -/
  ring : W.ring.size = W₀.ring.size
  /-- and nothing in it is older -/
  young : Young W.ring (old ++ new)
  age : W.age = new.length

/-- **What is stored is young, and the ledger counts it.** After the first `s` assignments of the run from the array `a₀` there is a date, `past`,
fewer than `4M` assignments ago, such that everything stored comes from the array of that date and the assignments since (`Stored`), and the ledger
is at least the sum of the steps of all assignments since. -/
def Recent (O : ChainOps γ M R) (E : ChainOps (State γ) M R) (adv : Adversary) (ω : Tape (Shared.Scale M) R) (B : ℕ) (a₀ : Arr) (s : ℕ) : Prop :=
  let W₀ := (E.start B ω a₀).val
  ∃ past old new, past ++ old ++ new = (reached E adv ω s W₀ []).2 ∧ (old ++ new).length < 4 * M ∧
    Stored O ω B a₀ W₀ past old new (reached E adv ω s W₀ []).1 ∧
    ((costs E adv ω s W₀ []).drop past.length).sum ≤ (ledger E adv ω s W₀ [] ⟨0, 0, 0⟩).total

/-- **The memory** after `s` assignments of the run `cubeRun E B a₀ policy T words s`: the steps of preprocessing (with one for every random bit)
and those of the periods in which what is stored was made, with one period more (see the head of this file). -/
def cubeMemory (E : ChainOps (Space.State γ) M R) (B : ℕ) (a₀ : Arr) (policy : List ℕ → ℕ × ℤ) {w : ℕ} (T : ℕ) (words : Fin R → Fin (2 ^ w)) (s : ℕ) :
    ℕ :=
  cubePrep E B a₀ T words +
    (Space.ledger E policy (DynLIS.Headline.ranks T M words) s (E.start B (DynLIS.Headline.ranks T M words) a₀).val [] ⟨0, 0, 0⟩).total

/-- **What is promised of a run of `s` assignments:** what `FineEach` says (all lengths are right, preprocessing takes at most `prep` steps, every
single assignment at most `rate`), and after each of them, and before the first, the memory is at most `space`, and it counts everything that is
stored (`Space.Recent`). `O` is the structure that `E` builds again and again. -/
def FineSpace (O : ChainOps γ M R) (E : ChainOps (Space.State γ) M R) (B : ℕ) (a₀ : Arr) (policy : List ℕ → ℕ × ℤ) (s : ℕ) (prep rate space : ℝ)
    {w : ℕ} (T : ℕ) (words : Fin R → Fin (2 ^ w)) : Prop :=
  FineEach E B a₀ policy s prep rate T words ∧
  ∀ s' ≤ s, (cubeMemory E B a₀ policy T words s' : ℝ) ≤ space ∧ Space.Recent O E policy (DynLIS.Headline.ranks T M words) B a₀ s'
```

## `RangeLIS.Headline.CubeSpace_coins`

`RangeLIS/Headline/CubeSpace.lean`. Algorithm: `DynLIS.CubeOuter.cubeSpace`, `DynLIS.CubeOuter.cubeSlow`.

```lean
/-- The first half for an adversary with coins: it draws `g` from the finite set `coins`, uniformly and independently of the random words, and then
plays `policy g`. The probability is over both. -/
theorem CubeSpace_coins :
    ∀ (a e : ℕ) (a₀ : Arr) (n : ℕ), a₀.length = n → 2 ≤ n →
      let C : ℝ := 2 ^ 671 * ((2 * a + 8 + e : ℕ) : ℝ) ^ 2
      let T := side (n + 3)
      let R := repetitions (n + 3) (2 * a + 8 + e)
      let w := Shared.width T (T ^ 2)
      ∀ (Γ : Type) (coins : Finset Γ), coins.Nonempty → ∀ (B : ℕ) (policy : Γ → List ℕ → ℕ × ℤ) (s : ℕ),
        (∀ y, some y ∈ a₀ → |y| ≤ B) → (∀ g seen, |(policy g seen).2| ≤ B) → s ≤ n ^ a →
        1 - 1 / (n : ℝ) ^ e ≤ prob (coins ×ˢ Finset.univ) fun z : Γ × (Fin R → Fin (2 ^ w)) =>
          FineSpace (cubeSlow T (T ^ 2) R) (cubeSpace T (T ^ 2) R) B a₀ (policy z.1) s (n * (C * Real.log (n + B) ^ 46))
            (C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n + B) ^ 46) (n * (C * Real.log (n + B) ^ 46)) T z.2
```

## `RangeLIS.Headline.WholeLower_reduction`

`RangeLIS/Headline/WholeLower.lean`. Algorithm: `RangeLIS.Lower.Whole.rparityAlg`, `RangeLIS.Lower.Whole.RAutoStruct.toRW`.

```lean
theorem WholeLower_reduction (kb : ℕ) (D : RAutoStruct) (hD : D.RCorrectUpTo (· % 2))
    (cP KP a : ℝ) (U : ℕ → ℝ) (hcost : D.RCostA cP KP U) (hU : Rate U a) (ha : 0 ≤ a)
    (h5 : a < 1 / 5) :
    ∃ (x y H cP' : ℕ) (KP' cU' a' : ℚ), TileExps x y H ∧ 0 ≤ KP' ∧ 0 ≤ cU' ∧ 0 ≤ a' ∧
      ROMvCorrect (rparityAlg kb x y H D.toRW cP' KP' cU' a') ∧
      ∃ ε : ℝ, 0 < ε ∧ ROMvFast ε (rparityAlg kb x y H D.toRW cP' KP' cU' a')
```

From `RangeLIS/Lower/InferHKNS.lean`:

```lean
/-- An online algorithm for OMv: preprocessing of `(n, M)`, one step per vector returning the
`n` output bits; both return their cost. -/
structure OMvAlg where
  /-- the states -/
  State : Type
  /-- preprocessing: initial state and cost -/
  pre : ℕ → (ℕ → ℕ → Bool) → State × ℕ
  /-- one vector: (output bits, next state) and cost -/
  step : State → (ℕ → Bool) → (List Bool × State) × ℕ

/-- Feed the vectors one by one: outputs and total computation cost. -/
def OMvAlg.runFrom (B : OMvAlg) : B.State → List (ℕ → Bool) → List (List Bool) × ℕ
  | _, [] => ([], 0)
  | s, v :: vs =>
    let r := B.step s v
    let t := B.runFrom r.1.2 vs
    (r.1.1 :: t.1, r.2 + t.2)

/-- The `n` bits of `Mv`. -/
def mv (n : ℕ) (M : ℕ → ℕ → Bool) (v : ℕ → Bool) : List Bool :=
  (List.range n).map (fun i => (List.range n).any (fun j => M i j && v j))
```

From `RangeLIS/LowerSmall/Defs.lean`:

```lean
/-- `y ∈ {1, …, 2N}`. -/
def SmallVal (N : ℕ) (y : ℤ) : Prop := 1 ≤ y ∧ y ≤ 2 * (N : ℤ)

/-- Every entry of `a` is in `{1, …, 2|a|}`. -/
def SmallArr (a : List ℤ) : Prop := ∀ y ∈ a, SmallVal a.length y
```

From `RangeLIS/LowerRand/Defs.lean`:

```lean
open Classical in
/-- The probability of `p` for a uniform element of the finite type `Ω`. -/
noncomputable def pr {Ω : Type*} [Fintype Ω] (p : Ω → Prop) : ℝ :=
  ((Finset.univ.filter p).card : ℝ) / Fintype.card Ω

/-- The expectation of `f` for a uniform element of the finite type `Ω`. -/
noncomputable def ex {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω, f ω) / Fintype.card Ω

/-- Every query of every fixed valid sequence is answered correctly with probability at least
`2/3` (answer `j` compared with answer `j` of the specification `runOps`). -/
def RRLStruct.RCorrect (D : RRLStruct) : Prop :=
  ∀ (h : ℕ) (a : List ℤ) (ops : List Op), a.length ≤ h → ops.length ≤ h →
    ValidOps a.length ops → ∀ j, j < numQuery ops →
    2 / 3 ≤ pr (fun ω : D.Coin h =>
      ((D.inst h ω).exec ((D.inst h ω).build a).1 ops).2.1[j]? = (runOps (a.map some) ops).2[j]?)

/-- A randomised online OMv algorithm: at dimension `n`, a uniform seed from a finite type, and
for each seed a deterministic online algorithm (used at dimension `n`). -/
structure ROMvAlg where
  /-- seeds at dimension `n` -/
  Seed : ℕ → Type
  /-- finitely many -/
  seedFin : ∀ n, Fintype (Seed n)
  /-- at least one -/
  seedNe : ∀ n, Nonempty (Seed n)
  /-- the algorithm for seed `ω` -/
  alg : (n : ℕ) → Seed n → OMvAlg

/-- Error probability at most `1/3` on every input (`n ≥ 1`, any matrix, `n` vectors). -/
def ROMvCorrect (B : ROMvAlg) : Prop :=
  ∀ n M (vs : List (ℕ → Bool)), 1 ≤ n → vs.length = n →
    2 / 3 ≤ pr (fun ω : B.Seed n =>
      ((B.alg n ω).runFrom ((B.alg n ω).pre n M).1 vs).1 = vs.map (mv n M))

/-- Total cost at most `K·n^{3−ε}` on every input and every seed. -/
def ROMvFast (ε : ℝ) (B : ROMvAlg) : Prop :=
  ∃ K : ℝ, ∀ n M (vs : List (ℕ → Bool)) (ω : B.Seed n), 1 ≤ n → vs.length = n →
    (((B.alg n ω).pre n M).2 : ℝ) + (((B.alg n ω).runFrom ((B.alg n ω).pre n M).1 vs).2 : ℝ) ≤
      K * (n : ℝ) ^ (3 - ε)
```

From `RangeLIS/LowerWhole/Band/Script.lean`:

```lean
abbrev Writes := List (ℕ × ℤ)
```

From `RangeLIS/LowerWhole/Defs.lean`:

```lean
/-- `U(N) ≤ N^(a + o(1))` up to a constant factor: for every `a' > a` there is `c` with
`U(N) ≤ c·N^a'` for all `N ≥ 1`. -/
def Rate (U : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ a' : ℝ, a < a' → ∃ c : ℝ, ∀ N : ℕ, 1 ≤ N → U N ≤ c * (N : ℝ) ^ a'

/-- The exponents that the reductions choose. With them `c² ≤ b` and a tile has at most `n`
columns. For `2x ≤ y` every run stays inside the hypotheses about the structure, also inside the
size bound that a randomised structure is given (`runs_inside`, `RGood.lean`). -/
def TileExps (x y H : ℕ) : Prop := 1 ≤ x ∧ 2 * x ≤ y ∧ x + y ≤ H
```

From `RangeLIS/LowerWhole/Auto.lean`:

```lean
/-- A structure that returns a number after every assignment. -/
structure AutoStruct where
  /-- the states -/
  State : Type
  /-- preprocessing: initial state and cost -/
  build : List ℤ → State × ℕ
  /-- `A[p] := y`: (answer for the new array, next state) and cost -/
  assign : State → ℕ → ℤ → (ℕ × State) × ℕ

/-- Run a list of assignments `(position, value)`: the answers and the total cost. -/
def AutoStruct.exec (D : AutoStruct) : D.State → Writes → List ℕ × ℕ
  | _, [] => ([], 0)
  | s, (p, y) :: ws =>
    let r := D.assign s p y
    let t := D.exec r.1.2 ws
    (r.1.1 :: t.1, r.2 + t.2)

/-- The right lengths: `lis` of the whole array after each assignment. -/
def lengthsA : List ℤ → Writes → List ℕ
  | _, [] => []
  | a, (p, y) :: ws => lis (a.set p y) :: lengthsA (a.set p y) ws

/-- Every assignment is inside an array of length `N` and has a value in `{1, …, 2N}`. -/
def SmallWrites (N : ℕ) (ws : Writes) : Prop := ∀ p y, (p, y) ∈ ws → p < N ∧ SmallVal N y

/-- The randomised version; `Coin h` as in `RWLStruct`. -/
structure RAutoStruct where
  /-- the states -/
  State : Type
  /-- the coin outcomes for size bound `h` -/
  Coin : ℕ → Type
  /-- finitely many -/
  coinFin : ∀ h, Fintype (Coin h)
  /-- at least one -/
  coinNe : ∀ h, Nonempty (Coin h)
  /-- preprocessing with size bound `h` and coins `ω`: initial state and cost -/
  build : (h : ℕ) → Coin h → List ℤ → State × ℕ
  /-- `A[p] := y`: (answer for the new array, next state) and cost -/
  assign : State → ℕ → ℤ → (ℕ × State) × ℕ

/-- The deterministic structure for the coins `ω`. -/
def RAutoStruct.inst (D : RAutoStruct) (h : ℕ) (ω : D.Coin h) : AutoStruct :=
  ⟨D.State, D.build h ω, D.assign⟩

/-- Each answer in a fixed sequence of assignments is right up to `f` with probability at least
`2/3`. -/
def RAutoStruct.RCorrectUpTo (D : RAutoStruct) (f : ℕ → ℕ) : Prop :=
  ∀ (h : ℕ) (a : List ℤ) (ws : Writes), a ≠ [] → SmallArr a → a.length ≤ h → ws.length ≤ h →
    SmallWrites a.length ws → ∀ j < ws.length,
    2 / 3 ≤ pr (fun ω : D.Coin h =>
      (((D.inst h ω).exec (D.build h ω a).1 ws).1[j]?).map f = ((lengthsA a ws)[j]?).map f)

/-- Preprocessing and `t` fixed assignments with their answers cost at most `KP·N^cP + t·U(N)` in
expectation. -/
def RAutoStruct.RCostA (D : RAutoStruct) (cP KP : ℝ) (U : ℕ → ℝ) : Prop :=
  ∀ (h : ℕ) (a : List ℤ) (ws : Writes), a ≠ [] → SmallArr a → a.length ≤ h → ws.length ≤ h →
    SmallWrites a.length ws →
    ex (fun ω : D.Coin h => ((D.build h ω a).2 : ℝ) +
        (((D.inst h ω).exec (D.build h ω a).1 ws).2 : ℝ)) ≤
      KP * (a.length : ℝ) ^ cP + ws.length * U a.length
```

## `RangeLIS.Headline.WholeLower`

`RangeLIS/Headline/WholeLower.lean`. Algorithm: `RangeLIS.Lower.Whole.rparityAlg`, `RangeLIS.Lower.Whole.RAutoStruct.toRW`.

```lean
theorem WholeLower (𝒜' : ROMvAlg → Prop) (kb : ℕ) (D : RAutoStruct)
    (hclass : ∀ (x y H cP' : ℕ) (KP' cU' a' : ℚ), TileExps x y H → 0 ≤ KP' → 0 ≤ cU' → 0 ≤ a' →
      𝒜' (rparityAlg kb x y H D.toRW cP' KP' cU' a'))
    (hOMv : ROMvConj 𝒜') (hD : D.RCorrectUpTo (· % 2)) (cP KP c a : ℝ) (η : ℕ → ℝ)
    (hη : Filter.Tendsto η Filter.atTop (nhds 0))
    (hcost : D.RCostA cP KP (fun N => c * (N : ℝ) ^ (a + η N))) (ha : 0 ≤ a) : 1 / 5 ≤ a
```

From `RangeLIS/LowerRand/Defs.lean`:

```lean
/-- The OMv conjecture for randomised algorithms of the class `𝒜'`. -/
def ROMvConj (𝒜' : ROMvAlg → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B, 𝒜' B → ¬ (ROMvCorrect B ∧ ROMvFast ε B)
```

## `RangeLIS.Headline.WholeLowerDet_reduction`

`RangeLIS/Headline/WholeLower.lean`. Algorithm: `RangeLIS.Lower.Whole.parityAlg`, `RangeLIS.Lower.Whole.AutoStruct.toW`.

```lean
theorem WholeLowerDet_reduction (kb : ℕ) (D : AutoStruct) (hD : D.CorrectUpTo (· % 2))
    (cP KP a : ℝ) (U : ℕ → ℝ) (hcost : D.CostA cP KP U) (hU : Rate U a) (ha : 0 ≤ a)
    (h5 : a < 1 / 5) :
    ∃ x y H : ℕ, TileExps x y H ∧ OMvCorrect (parityAlg kb x y H D.toW) ∧
      ∃ ε : ℝ, 0 < ε ∧ OMvFast ε (parityAlg kb x y H D.toW)
```

From `RangeLIS/Lower/InferHKNS.lean`:

```lean
/-- Correct on every instance: `n ≥ 1`, any matrix, exactly `n` vectors. -/
def OMvCorrect (B : OMvAlg) : Prop :=
  ∀ n M (vs : List (ℕ → Bool)), 1 ≤ n → vs.length = n →
    (B.runFrom (B.pre n M).1 vs).1 = vs.map (mv n M)

/-- Total declared cost (preprocessing plus computation) at most `K·n^{3−ε}` on every instance. -/
def OMvFast (ε : ℝ) (B : OMvAlg) : Prop :=
  ∃ K : ℝ, ∀ n M (vs : List (ℕ → Bool)), 1 ≤ n → vs.length = n →
    ((B.pre n M).2 : ℝ) + ((B.runFrom (B.pre n M).1 vs).2 : ℝ) ≤ K * (n : ℝ) ^ (3 - ε)
```

From `RangeLIS/LowerWhole/Auto.lean`:

```lean
/-- All answers are right up to `f` (non-empty arrays, values in `{1, …, 2N}`). -/
def AutoStruct.CorrectUpTo (D : AutoStruct) (f : ℕ → ℕ) : Prop :=
  ∀ (a : List ℤ) (ws : Writes), a ≠ [] → SmallArr a → SmallWrites a.length ws →
    (D.exec (D.build a).1 ws).1.map f = (lengthsA a ws).map f

/-- Preprocessing and `t` assignments with their answers cost at most `KP·N^cP + t·U(N)`. -/
def AutoStruct.CostA (D : AutoStruct) (cP KP : ℝ) (U : ℕ → ℝ) : Prop :=
  ∀ (a : List ℤ) (ws : Writes), a ≠ [] → SmallArr a → SmallWrites a.length ws →
    ((D.build a).2 : ℝ) + ((D.exec (D.build a).1 ws).2 : ℝ) ≤
      KP * (a.length : ℝ) ^ cP + ws.length * U a.length
```

## `RangeLIS.Headline.WholeLowerDet`

`RangeLIS/Headline/WholeLower.lean`. Algorithm: `RangeLIS.Lower.Whole.parityAlg`, `RangeLIS.Lower.Whole.AutoStruct.toW`.

```lean
theorem WholeLowerDet (𝒜' : OMvAlg → Prop) (kb : ℕ) (D : AutoStruct)
    (hclass : ∀ x y H : ℕ, TileExps x y H → 𝒜' (parityAlg kb x y H D.toW))
    (hOMv : OMvConj 𝒜')
    (hD : D.CorrectUpTo (· % 2)) (cP KP c a : ℝ) (η : ℕ → ℝ)
    (hη : Filter.Tendsto η Filter.atTop (nhds 0))
    (hcost : D.CostA cP KP (fun N => c * (N : ℝ) ^ (a + η N))) (ha : 0 ≤ a) : 1 / 5 ≤ a
```

From `RangeLIS/Lower/InferHKNS.lean`:

```lean
/-- The OMv conjecture for the class `𝒜'` (deterministic algorithms). -/
def OMvConj (𝒜' : OMvAlg → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B, 𝒜' B → ¬ (OMvCorrect B ∧ OMvFast ε B)
```

## `RangeLIS.Headline.WholeLowerPaid_reduction`

`RangeLIS/Headline/WholeLower.lean`. Algorithm: `RangeLIS.Lower.Whole.wholeAlg`.

```lean
theorem WholeLowerPaid_reduction (kb : ℕ) (D : WLStruct) (hD : D.CorrectW) (cP KP a b : ℝ)
    (U Q : ℕ → ℝ) (hcost : D.CostW cP KP U Q) (hU : Rate U a) (hQ : Rate Q b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h5 : a < 1 / 5) (hab : 2 * a + b < 1) :
    ∃ x y H : ℕ, TileExps x y H ∧ OMvCorrect (wholeAlg kb x y H D) ∧
      ∃ ε : ℝ, 0 < ε ∧ OMvFast ε (wholeAlg kb x y H D)
```

From `RangeLIS/LowerWhole/Defs.lean`:

```lean
/-- An operation: the assignment `A[p] := y`, or a report of the length for the whole array. -/
inductive WOp where
  /-- `A[p] := y` -/
  | assign (p : ℕ) (y : ℤ)
  /-- the length of a longest strictly increasing subsequence of the whole array -/
  | report

/-- A dynamic structure for the LIS of the whole array; every operation returns its cost. -/
structure WLStruct where
  /-- the states -/
  State : Type
  /-- preprocessing of an array of integers: initial state and cost -/
  build : List ℤ → State × ℕ
  /-- `A[p] := y`: next state and cost -/
  assign : State → ℕ → ℤ → State × ℕ
  /-- the length for the whole array: (answer, next state) and cost -/
  report : State → (ℕ × State) × ℕ

/-- Run a sequence of operations: final state, answers in order, total cost. -/
def WLStruct.exec (D : WLStruct) : D.State → List WOp → D.State × List ℕ × ℕ
  | s, [] => (s, [], 0)
  | s, WOp.assign p y :: ops =>
    let r := D.assign s p y
    let t := D.exec r.1 ops
    (t.1, t.2.1, r.2 + t.2.2)
  | s, WOp.report :: ops =>
    let q := D.report s
    let t := D.exec q.1.2 ops
    (t.1, q.1.1 :: t.2.1, q.2 + t.2.2)

/-- The array after a sequence of operations. -/
def after : List ℤ → List WOp → List ℤ
  | a, [] => a
  | a, WOp.assign p y :: ops => after (a.set p y) ops
  | a, WOp.report :: ops => after a ops

/-- The right answers: `lis` of the whole array at every report. -/
def lengths : List ℤ → List WOp → List ℕ
  | _, [] => []
  | a, WOp.assign p y :: ops => lengths (a.set p y) ops
  | a, WOp.report :: ops => lis a :: lengths a ops

/-- Number of assignments. -/
def nAssign : List WOp → ℕ
  | [] => 0
  | WOp.assign _ _ :: ops => nAssign ops + 1
  | WOp.report :: ops => nAssign ops

/-- Number of reports. -/
def nReport : List WOp → ℕ
  | [] => 0
  | WOp.assign _ _ :: ops => nReport ops
  | WOp.report :: ops => nReport ops + 1

/-- Every assignment is inside an array of length `N` and has a value in `{1, …, 2N}`. -/
def WholeOps (N : ℕ) (ops : List WOp) : Prop :=
  ∀ p y, WOp.assign p y ∈ ops → p < N ∧ SmallVal N y

/-- **Correct**: every report is the length of a longest strictly increasing subsequence of the
whole array (non-empty arrays with values in `{1, …, 2N}`, sequences with `WholeOps`). -/
def WLStruct.CorrectW (D : WLStruct) : Prop :=
  ∀ (a : List ℤ) (ops : List WOp), a ≠ [] → SmallArr a → WholeOps a.length ops →
    (D.exec (D.build a).1 ops).2.1 = lengths a ops

/-- **Amortised cost**: preprocessing, `t_u` assignments and `t_q` reports together cost at most
`KP·N^cP + t_u·U(N) + t_q·Q(N)`. -/
def WLStruct.CostW (D : WLStruct) (cP KP : ℝ) (U Q : ℕ → ℝ) : Prop :=
  ∀ (a : List ℤ) (ops : List WOp), a ≠ [] → SmallArr a → WholeOps a.length ops →
    ((D.build a).2 : ℝ) + ((D.exec (D.build a).1 ops).2.2 : ℝ) ≤
      KP * (a.length : ℝ) ^ cP + nAssign ops * U a.length + nReport ops * Q a.length
```

## `RangeLIS.Headline.WholeLowerPaid`

`RangeLIS/Headline/WholeLower.lean`. Algorithm: `RangeLIS.Lower.Whole.wholeAlg`.

```lean
theorem WholeLowerPaid (𝒜' : OMvAlg → Prop) (kb : ℕ) (D : WLStruct)
    (hclass : ∀ x y H : ℕ, TileExps x y H → 𝒜' (wholeAlg kb x y H D)) (hOMv : OMvConj 𝒜')
    (hD : D.CorrectW) (cP KP a b : ℝ) (U Q : ℕ → ℝ) (hcost : D.CostW cP KP U Q)
    (hU : Rate U a) (hQ : Rate Q b) (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 / 5 ≤ a ∨ 1 ≤ 2 * a + b
```

## `RangeLIS.Headline.WholeLowerPaidRand_reduction`

`RangeLIS/Headline/WholeLower.lean`. Algorithm: `RangeLIS.Lower.Whole.rwholeAlg`.

```lean
theorem WholeLowerPaidRand_reduction (kb : ℕ) (D : RWLStruct) (hD : D.RCorrectW) (cP KP a b : ℝ)
    (U Q : ℕ → ℝ) (hcost : D.RCostW cP KP U Q) (hU : Rate U a) (hQ : Rate Q b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h5 : a < 1 / 5) (hab : 2 * a + b < 1) :
    ∃ (x y H cP' : ℕ) (KP' cU' a' b' : ℚ),
      TileExps x y H ∧ 0 ≤ KP' ∧ 0 ≤ cU' ∧ 0 ≤ a' ∧ 0 ≤ b' ∧
      ROMvCorrect (rwholeAlg kb x y H D cP' KP' cU' a' b') ∧
      ∃ ε : ℝ, 0 < ε ∧ ROMvFast ε (rwholeAlg kb x y H D cP' KP' cU' a' b')
```

From `RangeLIS/LowerWhole/RDefs.lean`:

```lean
/-- A randomised dynamic structure for the LIS of the whole array. -/
structure RWLStruct where
  /-- the states -/
  State : Type
  /-- the coin outcomes for size bound `h` -/
  Coin : ℕ → Type
  /-- finitely many -/
  coinFin : ∀ h, Fintype (Coin h)
  /-- at least one -/
  coinNe : ∀ h, Nonempty (Coin h)
  /-- preprocessing with size bound `h` and coins `ω`: initial state and cost -/
  build : (h : ℕ) → Coin h → List ℤ → State × ℕ
  /-- `A[p] := y`: next state and cost -/
  assign : State → ℕ → ℤ → State × ℕ
  /-- the length for the whole array: (answer, next state) and cost -/
  report : State → (ℕ × State) × ℕ

/-- The deterministic structure for size bound `h` and coins `ω`. -/
def RWLStruct.inst (D : RWLStruct) (h : ℕ) (ω : D.Coin h) : WLStruct :=
  ⟨D.State, D.build h ω, D.assign, D.report⟩

/-- Each report of a fixed sequence is right up to `f` with probability at least `2/3`. -/
def RWLStruct.RCorrectUpTo (D : RWLStruct) (f : ℕ → ℕ) : Prop :=
  ∀ (h : ℕ) (a : List ℤ) (ops : List WOp), a ≠ [] → SmallArr a → a.length ≤ h → ops.length ≤ h →
    WholeOps a.length ops → ∀ j, j < nReport ops →
    2 / 3 ≤ pr (fun ω : D.Coin h =>
      (((D.inst h ω).exec ((D.inst h ω).build a).1 ops).2.1[j]?).map f =
        ((lengths a ops)[j]?).map f)

/-- **Correct**: each report of a fixed sequence is right with probability at least `2/3`. -/
def RWLStruct.RCorrectW (D : RWLStruct) : Prop :=
  ∀ (h : ℕ) (a : List ℤ) (ops : List WOp), a ≠ [] → SmallArr a → a.length ≤ h → ops.length ≤ h →
    WholeOps a.length ops → ∀ j, j < nReport ops →
    2 / 3 ≤ pr (fun ω : D.Coin h =>
      ((D.inst h ω).exec ((D.inst h ω).build a).1 ops).2.1[j]? = (lengths a ops)[j]?)

/-- **Amortised expected cost**: preprocessing and a fixed sequence with `t_u` assignments and `t_q`
reports together cost at most `KP·N^cP + t_u·U(N) + t_q·Q(N)` in expectation. -/
def RWLStruct.RCostW (D : RWLStruct) (cP KP : ℝ) (U Q : ℕ → ℝ) : Prop :=
  ∀ (h : ℕ) (a : List ℤ) (ops : List WOp), a ≠ [] → SmallArr a → a.length ≤ h → ops.length ≤ h →
    WholeOps a.length ops →
    ex (fun ω : D.Coin h => ((D.build h ω a).2 : ℝ) +
        (((D.inst h ω).exec ((D.inst h ω).build a).1 ops).2.2 : ℝ)) ≤
      KP * (a.length : ℝ) ^ cP + nAssign ops * U a.length + nReport ops * Q a.length
```

## `RangeLIS.Headline.WholeLowerPaidRand`

`RangeLIS/Headline/WholeLower.lean`. Algorithm: `RangeLIS.Lower.Whole.rwholeAlg`.

```lean
theorem WholeLowerPaidRand (𝒜' : ROMvAlg → Prop) (kb : ℕ) (D : RWLStruct)
    (hclass : ∀ (x y H cP' : ℕ) (KP' cU' a' b' : ℚ), TileExps x y H → 0 ≤ KP' → 0 ≤ cU' →
      0 ≤ a' → 0 ≤ b' → 𝒜' (rwholeAlg kb x y H D cP' KP' cU' a' b'))
    (hOMv : ROMvConj 𝒜') (hD : D.RCorrectW) (cP KP a b : ℝ) (U Q : ℕ → ℝ)
    (hcost : D.RCostW cP KP U Q) (hU : Rate U a) (hQ : Rate Q b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 / 5 ≤ a ∨ 1 ≤ 2 * a + b
```

## `RangeLIS.Headline.L1_reduction`

`RangeLIS/Headline/L1.lean`. Algorithm: `RangeLIS.Lower.Infer.asmL1`, `RangeLIS.Lower.Infer.omvChain`.

```lean
theorem L1_reduction (kb kc : ℕ) (D : RLStruct) (hD : D.Correct) (cP KP cU a b : ℝ)
    (hpre : D.PreBound cP KP)
    (hcost : D.AmortBound (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 2 * a + b < 1) :
    ∃ θ : ℝ, 0 < θ ∧ OMvCorrect (omvChain kc (l1Gamma a b) θ (asmL1 kb D)) ∧
      ∃ ε : ℝ, 0 < ε ∧ OMvFast ε (omvChain kc (l1Gamma a b) θ (asmL1 kb D))
```

From `RangeLIS/Lower/Reduction.lean`:

```lean
/-- An operation of the dynamic problem: a point assignment `A[p] := y`, or a range query
`LIS(A[l..r])` (both ends inclusive, as `rangeLis`). -/
inductive Op where
  | assign (p : ℕ) (y : ℤ)
  | query (l r : ℕ)
  deriving Repr, DecidableEq

/-- Run a transcript against the specification: the final array and the answers, in order. -/
def runOps : Arr → List Op → Arr × List ℕ
  | a, [] => (a, [])
  | a, Op.assign p y :: ops => runOps (a.set p (some y)) ops
  | a, Op.query l r :: ops => ((runOps a ops).1, rangeLis a l r :: (runOps a ops).2)

/-- Number of assignments in a transcript. -/
def numAssign (ops : List Op) : ℕ :=
  ops.countP (fun o => match o with | Op.assign _ _ => true | Op.query _ _ => false)

/-- Number of queries in a transcript. -/
def numQuery (ops : List Op) : ℕ :=
  ops.countP (fun o => match o with | Op.assign _ _ => false | Op.query _ _ => true)
```

From `RangeLIS/Lower/InferDefs.lean`:

```lean
/-- A dynamic range-LIS structure as an abstract data type; every operation returns its cost. -/
structure RLStruct where
  /-- the states -/
  State : Type
  /-- preprocessing of an array of integers: initial state and cost -/
  build : List ℤ → State × ℕ
  /-- `A[p] := y`: next state and cost -/
  assign : State → ℕ → ℤ → State × ℕ
  /-- `LIS(A[l..r])`: (answer, next state) and cost -/
  query : State → ℕ → ℕ → (ℕ × State) × ℕ

/-- Run an operation sequence: final state, answers in order, total cost. -/
def RLStruct.exec (D : RLStruct) : D.State → List Op → D.State × List ℕ × ℕ
  | s, [] => (s, [], 0)
  | s, Op.assign p y :: ops =>
    let r := D.assign s p y
    let t := D.exec r.1 ops
    (t.1, t.2.1, r.2 + t.2.2)
  | s, Op.query l r :: ops =>
    let q := D.query s l r
    let t := D.exec q.1.2 ops
    (t.1, q.1.1 :: t.2.1, q.2 + t.2.2)

/-- Every assignment of the sequence is inside an array of length `N`. -/
def ValidOps (N : ℕ) (ops : List Op) : Prop :=
  ∀ o ∈ ops, ∀ p y, o = Op.assign p y → p < N

/-- Correctness: from `build a`, the answers on every valid sequence are the specification's. -/
def RLStruct.Correct (D : RLStruct) : Prop :=
  ∀ (a : List ℤ) (ops : List Op), ValidOps a.length ops →
    (D.exec (D.build a).1 ops).2.1 = (runOps (a.map some) ops).2

/-- Polynomial preprocessing: building an array of length `N` costs at most `KP·(N+1)^cP`. -/
def RLStruct.PreBound (D : RLStruct) (cP KP : ℝ) : Prop :=
  ∀ a : List ℤ, ((D.build a).2 : ℝ) ≤ KP * ((a.length : ℝ) + 1) ^ cP

/-- Amortised bound: total cost of any valid sequence with `t_u` assignments and
`t_q` queries, from `build a` (`N = |a|`), is at most `(N + t_u)·U(N) + (N + t_q)·Q(N)`.
Non-empty arrays only: at `N = 0` the bounds `cU·N^b` with `b > 0` are `0`, and would force every
query on the empty array to be free. -/
def RLStruct.AmortBound (D : RLStruct) (U Q : ℕ → ℝ) : Prop :=
  ∀ (a : List ℤ) (ops : List Op), a ≠ [] → ValidOps a.length ops →
    ((D.exec (D.build a).1 ops).2.2 : ℝ) ≤
      ((a.length : ℝ) + numAssign ops) * U a.length + ((a.length : ℝ) + numQuery ops) * Q a.length

/-- L1: `δ = (1−2a−b)/4`, `α = a+δ`, `β = 1−2α`, `γ = α/β`. -/
noncomputable def l1Gamma (a b : ℝ) : ℝ :=
  (a + (1 - 2 * a - b) / 4) / (1 - 2 * (a + (1 - 2 * a - b) / 4))
```

## `RangeLIS.Headline.L1`

`RangeLIS/Headline/L1.lean`. Algorithm: `RangeLIS.Lower.Infer.asmL1`, `RangeLIS.Lower.Infer.omvChain`.

```lean
theorem L1 (𝒜' : OMvAlg → Prop) (kb kc : ℕ) (D : RLStruct) (a b : ℝ)
    (hclass : ∀ θ : ℝ, 𝒜' (omvChain kc (l1Gamma a b) θ (asmL1 kb D))) (hOMv : OMvConj 𝒜')
    (hD : D.Correct) (cP KP cU : ℝ) (hpre : D.PreBound cP KP)
    (hcost : D.AmortBound (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 ≤ 2 * a + b
```

## `RangeLIS.Headline.L2_reduction`

`RangeLIS/Headline/L2.lean`. Algorithm: `RangeLIS.Lower.Infer.asmL2`, `RangeLIS.Lower.Infer.omvChain`.

```lean
theorem L2_reduction (kb kc : ℕ) (D : RLStruct) (hD : D.Correct) (cP KP cU a b : ℝ)
    (hpre : D.PreBound cP KP)
    (hcost : D.AmortBound (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + 2 * b < 1) :
    ∃ θ : ℝ, 0 < θ ∧ OMvCorrect (omvChain kc (l2Gamma a b) θ (asmL2 kb D)) ∧
      ∃ ε : ℝ, 0 < ε ∧ OMvFast ε (omvChain kc (l2Gamma a b) θ (asmL2 kb D))
```

From `RangeLIS/Lower/InferDefs.lean`:

```lean
/-- L2: `δ = (1−a−2b)/4`, `ρ = b+δ`, `γ = (1−2ρ)/ρ`. -/
noncomputable def l2Gamma (a b : ℝ) : ℝ :=
  (1 - 2 * (b + (1 - a - 2 * b) / 4)) / (b + (1 - a - 2 * b) / 4)
```

## `RangeLIS.Headline.L2`

`RangeLIS/Headline/L2.lean`. Algorithm: `RangeLIS.Lower.Infer.asmL2`, `RangeLIS.Lower.Infer.omvChain`.

```lean
theorem L2 (𝒜' : OMvAlg → Prop) (kb kc : ℕ) (D : RLStruct) (a b : ℝ)
    (hclass : ∀ θ : ℝ, 𝒜' (omvChain kc (l2Gamma a b) θ (asmL2 kb D))) (hOMv : OMvConj 𝒜')
    (hD : D.Correct) (cP KP cU : ℝ) (hpre : D.PreBound cP KP)
    (hcost : D.AmortBound (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 ≤ a + 2 * b
```

## `RangeLIS.Headline.WholeLowerPaidParity_reduction`

`RangeLIS/Headline/WholeLowerMore.lean`. Algorithm: `RangeLIS.Lower.Whole.rmasksAlg`.

```lean
/-- Paid parity, without any OMv assumption. -/
theorem WholeLowerPaidParity_reduction (kb : ℕ) (D : RWLStruct)
    (hD : D.RCorrectUpTo (· % 2)) (cP KP a b : ℝ) (U Q : ℕ → ℝ)
    (hcost : D.RCostW cP KP U Q) (hU : Rate U a) (hQ : Rate Q b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h5 : a < 1 / 5) (hab : 2 * a + b < 1) :
    ∃ (x y H cP' : ℕ) (KP' cU' a' b' : ℚ),
      TileExps x y H ∧ 0 ≤ KP' ∧ 0 ≤ cU' ∧ 0 ≤ a' ∧ 0 ≤ b' ∧
      ROMvCorrect (rmasksAlg kb x y H D cP' KP' cU' a' b') ∧
      ∃ ε : ℝ, 0 < ε ∧ ROMvFast ε (rmasksAlg kb x y H D cP' KP' cU' a' b')
```

## `RangeLIS.Headline.WholeLowerPaidParity`

`RangeLIS/Headline/WholeLowerMore.lean`. Algorithm: `RangeLIS.Lower.Whole.rmasksAlg`.

```lean
/-- The paid parity tradeoff of Remark 11.4 of paper 1 in the finite-seed, declared-cost model. -/
theorem WholeLowerPaidParity (𝒜' : ROMvAlg → Prop) (kb : ℕ) (D : RWLStruct)
    (hclass : ∀ (x y H cP' : ℕ) (KP' cU' a' b' : ℚ), TileExps x y H → 0 ≤ KP' → 0 ≤ cU' →
      0 ≤ a' → 0 ≤ b' → 𝒜' (rmasksAlg kb x y H D cP' KP' cU' a' b'))
    (hOMv : ROMvConj 𝒜') (hD : D.RCorrectUpTo (· % 2)) (cP KP a b : ℝ) (U Q : ℕ → ℝ)
    (hcost : D.RCostW cP KP U Q) (hU : Rate U a) (hQ : Rate Q b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 / 5 ≤ a ∨ 1 ≤ 2 * a + b
```

## `RangeLIS.Headline.WholeLowerThreshold_reduction`

`RangeLIS/Headline/WholeLowerMore.lean`. Algorithm: `RangeLIS.Lower.Whole.rthresholdAlg`.

```lean
/-- One threshold and two possible lengths, without an OMv assumption. The exponents
satisfy `y = 2 * x`, giving the scale of `Block.threshold_scale`. -/
theorem WholeLowerThreshold_reduction (kb : ℕ) (D : RThreshold) (hD : D.RCorrect)
    (cP KP a : ℝ) (U : ℕ → ℝ) (hcost : D.RCost cP KP U) (hU : Rate U a) (ha : 0 ≤ a)
    (h5 : a < 1 / 5) :
    ∃ (x y H cP' : ℕ) (KP' cU' a' : ℚ),
      TileExps x y H ∧ y = 2 * x ∧ 0 ≤ KP' ∧ 0 ≤ cU' ∧ 0 ≤ a' ∧
      ROMvCorrect (rthresholdAlg kb x y H D cP' KP' cU' a') ∧
      ∃ ε : ℝ, 0 < ε ∧ ROMvFast ε (rthresholdAlg kb x y H D cP' KP' cU' a')
```

From `RangeLIS/LowerWhole/ThresholdDefs.lean`:

```lean
/-- All lengths including the initial one lie in the two-element promise. -/
def TwoLengths (K : ℕ) (a : List ℤ) (ws : Writes) : Prop :=
  1 ≤ K ∧ K ≤ a.length ∧ ∀ l ∈ lis a :: lengthsA a ws, l = K - 1 ∨ l = K

/-- The bit returned after an assignment. -/
def indicatorK (K l : ℕ) : ℕ := if K ≤ l then 1 else 0

/-- The threshold is the first argument of `build`. The bound and seed have the same meaning
as for `RAutoStruct`. -/
structure RThreshold where
  State : Type
  Coin : ℕ → Type
  coinFin : ∀ h, Fintype (Coin h)
  coinNe : ∀ h, Nonempty (Coin h)
  build : ℕ → (h : ℕ) → Coin h → List ℤ → State × ℕ
  assign : State → ℕ → ℤ → (ℕ × State) × ℕ

def inst (D : RThreshold) (K h : ℕ) (ω : D.Coin h) : AutoStruct :=
  ⟨D.State, D.build K h ω, D.assign⟩

/-- Per-answer success on every fixed promised stream. -/
def RCorrect (D : RThreshold) : Prop :=
  ∀ (K h : ℕ) (a : List ℤ) (ws : Writes), TwoLengths K a ws → SmallArr a →
    a.length ≤ h → ws.length ≤ h → SmallWrites a.length ws → ∀ j < ws.length,
    2 / 3 ≤ pr (fun ω : D.Coin h =>
      ((D.inst K h ω).exec (D.build K h ω a).1 ws).1[j]? =
        ((lengthsA a ws)[j]?).map (indicatorK K))

/-- The cost bound also needs to hold only under the promise. -/
def RCost (D : RThreshold) (cP KP : ℝ) (U : ℕ → ℝ) : Prop :=
  ∀ (K h : ℕ) (a : List ℤ) (ws : Writes), TwoLengths K a ws → SmallArr a →
    a.length ≤ h → ws.length ≤ h → SmallWrites a.length ws →
    ex (fun ω : D.Coin h => ((D.build K h ω a).2 : ℝ) +
      (((D.inst K h ω).exec (D.build K h ω a).1 ws).2 : ℝ)) ≤
        KP * (a.length : ℝ) ^ cP + ws.length * U a.length
```

## `RangeLIS.Headline.WholeLowerThreshold`

`RangeLIS/Headline/WholeLowerMore.lean`. Algorithm: `RangeLIS.Lower.Whole.rthresholdAlg`.

```lean
/-- The fixed threshold variant of Remark 11.3 of paper 1, including intermediate writes. -/
theorem WholeLowerThreshold (𝒜' : ROMvAlg → Prop) (kb : ℕ) (D : RThreshold)
    (hclass : ∀ (x y H cP' : ℕ) (KP' cU' a' : ℚ), TileExps x y H → y = 2 * x →
      0 ≤ KP' → 0 ≤ cU' → 0 ≤ a' → 𝒜' (rthresholdAlg kb x y H D cP' KP' cU' a'))
    (hOMv : ROMvConj 𝒜') (hD : D.RCorrect) (cP KP a : ℝ) (U : ℕ → ℝ)
    (hcost : D.RCost cP KP U) (hU : Rate U a) (ha : 0 ≤ a) :
    1 / 5 ≤ a
```

## `RangeLIS.Headline.WholeLowerTapes_reduction`

`RangeLIS/Headline/WholeLowerMore.lean`. Algorithm: `RangeLIS.Lower.Whole.rparityAlg`.

```lean
/-- Automatic parity with unbounded fair bits, without an OMv assumption. -/
theorem WholeLowerTapes_reduction (kb : ℕ) (D : Tapes.Machine) (hD : D.AutoCorrect)
    (cP KP a : ℝ) (U : ℕ → ℝ) (hcost : D.AutoCost cP KP U) (hU : Rate U a) (ha : 0 ≤ a)
    (h5 : a < 1 / 5) :
    ∃ (W d x y H cP' : ℕ) (KP' cU' a' : ℚ),
      TileExps x y H ∧ 0 ≤ KP' ∧ 0 ≤ cU' ∧ 0 ≤ a' ∧
      ROMvCorrect (rparityAlg kb x y H (D.auto W d).toRW cP' KP' cU' a') ∧
      ∃ ε : ℝ, 0 < ε ∧ ROMvFast ε (rparityAlg kb x y H (D.auto W d).toRW cP' KP' cU' a')
```

From `RangeLIS/LowerWhole/Defs.lean`:

```lean
/-- A list of assignments as operations. -/
def writeOps (ws : Writes) : List WOp := ws.map (fun w => WOp.assign w.1 w.2)
```

From `RangeLIS/LowerWhole/Auto.lean`:

```lean
/-- As a structure with separate reports. -/
def AutoStruct.toW (D : AutoStruct) : WLStruct where
  State := ℕ × D.State
  build a :=
    let b := D.build a
    let r := D.assign b.1 0 (a.headD 1)
    (r.1, b.2 + r.2)
  assign s p y := D.assign s.2 p y
  report s := ((s.1, s), 0)

/-- The randomised structure with separate reports. The size bound is one larger, for the
assignment in the build. -/
def RAutoStruct.toRW (D : RAutoStruct) : RWLStruct where
  State := ℕ × D.State
  Coin h := D.Coin (h + 1)
  coinFin h := D.coinFin (h + 1)
  coinNe h := D.coinNe (h + 1)
  build h ω := (D.inst (h + 1) ω).toW.build
  assign s p y := D.assign s.2 p y
  report s := ((s.1, s), 0)
```

From `RangeLIS/LowerWhole/TapesDefs.lean`:

```lean
abbrev Bits (m : ℕ) := Fin m → Bool

abbrev Reply (S : Type) := (ℕ × S) × ℕ

abbrev Result := List ℕ × ℕ

/-- The parameter of `start` is the fixed threshold, or zero for parity.
`tick` returns the next internal configuration or completes the current request. The
bit at the end of preprocessing or a silent assignment is ignored. -/
structure Machine where
  State : Type
  Work : Type
  start : ℕ → List ℤ → Work
  request : State → WOp → Work
  tick : Work → Bool → Work ⊕ (Bool × State)

/-- Automatic replies include every write. Paid replies include only explicit reports. -/
def emits (automatic : Bool) : WOp → Bool
  | WOp.assign _ _ => automatic
  | WOp.report => true

def play {S : Type} (act : S → WOp → Reply S) (automatic : Bool) :
    S → List WOp → Result
  | _, [] => ([], 0)
  | s, o :: os =>
    let r := act s o
    let l := play act automatic r.1.2 os
    (if emits automatic o then r.1.1 :: l.1 else l.1, r.2 + l.2)

def run {S : Type} (pre : Reply S) (act : S → WOp → Reply S) (automatic : Bool)
    (ops : List WOp) : Result :=
  let l := play act automatic pre.1.2 ops
  (l.1, pre.2 + l.2)

/-- The reference construction finishes strictly before the end of this prefix and answer `j` is correct. -/
def Cert (f : List Bool → Result) (j r : ℕ) (u : List Bool) : Prop :=
  (f u).2 < u.length ∧ (f u).1[j]? = some r

/-- Per-answer success, as a lower bound on the supremum of finite cylinder masses. -/
def Answers (f : List Bool → Result) (out : List ℕ) : Prop :=
  ∀ (j : ℕ) (hj : j < out.length), ∀ ε : ℝ, 0 < ε → ∃ m : ℕ,
    2 / 3 - ε ≤ pr (fun w : Bits m => Cert f j out[j] (List.ofFn w))

/-- Uniform upper bound on the expectations of time truncated at each natural number. -/
def Expected (f : List Bool → Result) (E : ℝ) : Prop :=
  ∀ m : ℕ, ex (fun w : Bits m => ((f (List.ofFn w)).2 : ℝ)) ≤ E

/-- After timeout the state is `none`. Otherwise it includes the unused bits. -/
abbrev Live := Option (D.State × List Bool)

def simulate : D.Work → List Bool → Reply D.Live
  | _, [] => ((0, none), 0)
  | q, b :: u =>
    match D.tick q b with
    | .inr (y, s) => ((y.toNat, some (s, u)), 1)
    | .inl q' =>
      let r := simulate q' u
      (r.1, r.2 + 1)

def next : D.Live → WOp → Reply D.Live
  | none, _ => ((0, none), 0)
  | some (s, u), o => D.simulate (D.request s o) u

/-- Read exactly as many bits as the computation needs, or stop when the prefix ends.
For automatic reports we use only `writeOps` streams. -/
def trace (K : ℕ) (a : List ℤ) (automatic : Bool) (ops : List WOp) (u : List Bool) : Result :=
  run (D.simulate (D.start K a) u) D.next automatic ops

def AutoCorrect : Prop :=
  ∀ (a : List ℤ) (ws : Writes), a ≠ [] → SmallArr a → SmallWrites a.length ws →
    Answers (D.trace 0 a true (writeOps ws)) ((lengthsA a ws).map (· % 2))

def AutoCost (cP KP : ℝ) (U : ℕ → ℝ) : Prop :=
  ∀ (a : List ℤ) (ws : Writes), a ≠ [] → SmallArr a → SmallWrites a.length ws →
    Expected (D.trace 0 a true (writeOps ws))
      (KP * (a.length : ℝ) ^ cP + ws.length * U a.length)
```

From `RangeLIS/LowerWhole/TapesCut.lean`:

```lean
abbrev Three (α : Type) := α × α × α

def majority3 {α : Type} [DecidableEq α] (x y z : α) := if x = y then x else z

/-- Combine three independent simulations, keeping each one's own state. -/
def vote3 {S : Type} (x y z : Reply S) : Reply (Three S) :=
  ((majority3 x.1.1 y.1.1 z.1.1, x.1.2, y.1.2, z.1.2), x.2 + y.2 + z.2 + 1)

/-- Time limit per copy, including the build. -/
def fuel (W d h : ℕ) := 24 * (W * (h + 1) ^ d) + 1

abbrev Coin (W d h : ℕ) := Three (Bits (fuel W d h))

def open3 (K : ℕ) (a : List ℤ) {m : ℕ} (w : Three (Bits m)) : Reply (Three D.Live) :=
  let f := fun u => D.simulate (D.start K a) (List.ofFn u)
  vote3 (f w.1) (f w.2.1) (f w.2.2)

def ask3 (s : Three D.Live) (o : WOp) : Reply (Three D.Live) :=
  vote3 (D.next s.1 o) (D.next s.2.1 o) (D.next s.2.2 o)

def start3 (K : ℕ) (a : List ℤ) {m : ℕ} (w : Three (Bits m)) : Three D.Live × ℕ :=
  let r := D.open3 K a w
  (r.1.2, r.2)

def auto (W d : ℕ) : RAutoStruct where
  State := Three D.Live
  Coin := Coin W d
  coinFin _ := inferInstance
  coinNe _ := inferInstance
  build _ w a := D.start3 0 a w
  assign s p y := D.ask3 s (.assign p y)
```

## `RangeLIS.Headline.WholeLowerTapes`

`RangeLIS/Headline/WholeLowerMore.lean`. Algorithm: `RangeLIS.Lower.Whole.rparityAlg`.

```lean
/-- The automatic parity lower bound for unbounded fair bits. -/
theorem WholeLowerTapes (𝒜' : ROMvAlg → Prop) (kb : ℕ) (D : Tapes.Machine)
    (hclass : ∀ (W d x y H cP' : ℕ) (KP' cU' a' : ℚ), TileExps x y H →
      0 ≤ KP' → 0 ≤ cU' → 0 ≤ a' → 𝒜' (rparityAlg kb x y H (D.auto W d).toRW cP' KP' cU' a'))
    (hOMv : ROMvConj 𝒜') (hD : D.AutoCorrect) (cP KP a : ℝ) (U : ℕ → ℝ)
    (hcost : D.AutoCost cP KP U) (hU : Rate U a) (ha : 0 ≤ a) :
    1 / 5 ≤ a
```

## `RangeLIS.Headline.WholeLowerPaidParityTapes_reduction`

`RangeLIS/Headline/WholeLowerMore.lean`. Algorithm: `RangeLIS.Lower.Whole.rmasksAlg`.

```lean
/-- Paid parity with unbounded fair bits, without an OMv assumption. -/
theorem WholeLowerPaidParityTapes_reduction (kb : ℕ) (D : Tapes.Machine)
    (hD : D.PaidCorrect) (cP KP a b : ℝ) (U Q : ℕ → ℝ)
    (hcost : D.PaidCost cP KP U Q) (hU : Rate U a) (hQ : Rate Q b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h5 : a < 1 / 5) (hab : 2 * a + b < 1) :
    ∃ (W d x y H cP' : ℕ) (KP' cU' a' b' : ℚ),
      TileExps x y H ∧ 0 ≤ KP' ∧ 0 ≤ cU' ∧ 0 ≤ a' ∧ 0 ≤ b' ∧
      ROMvCorrect (rmasksAlg kb x y H (D.paid W d) cP' KP' cU' a' b') ∧
      ∃ ε : ℝ, 0 < ε ∧ ROMvFast ε (rmasksAlg kb x y H (D.paid W d) cP' KP' cU' a' b')
```

From `RangeLIS/LowerWhole/TapesDefs.lean`:

```lean
def PaidCorrect : Prop :=
  ∀ (a : List ℤ) (ops : List WOp), a ≠ [] → SmallArr a → WholeOps a.length ops →
    Answers (D.trace 0 a false ops) ((lengths a ops).map (· % 2))

def PaidCost (cP KP : ℝ) (U Q : ℕ → ℝ) : Prop :=
  ∀ (a : List ℤ) (ops : List WOp), a ≠ [] → SmallArr a → WholeOps a.length ops →
    Expected (D.trace 0 a false ops)
      (KP * (a.length : ℝ) ^ cP + nAssign ops * U a.length + nReport ops * Q a.length)
```

From `RangeLIS/LowerWhole/TapesCut.lean`:

```lean
def paid (W d : ℕ) : RWLStruct where
  State := Three D.Live
  Coin := Coin W d
  coinFin _ := inferInstance
  coinNe _ := inferInstance
  build _ w a := D.start3 0 a w
  assign s p y :=
    let r := D.ask3 s (.assign p y)
    (r.1.2, r.2)
  report s := D.ask3 s .report
```

## `RangeLIS.Headline.WholeLowerPaidParityTapes`

`RangeLIS/Headline/WholeLowerMore.lean`. Algorithm: `RangeLIS.Lower.Whole.rmasksAlg`.

```lean
/-- The paid parity tradeoff for unbounded fair bits. -/
theorem WholeLowerPaidParityTapes (𝒜' : ROMvAlg → Prop) (kb : ℕ) (D : Tapes.Machine)
    (hclass : ∀ (W d x y H cP' : ℕ) (KP' cU' a' b' : ℚ), TileExps x y H → 0 ≤ KP' → 0 ≤ cU' →
      0 ≤ a' → 0 ≤ b' → 𝒜' (rmasksAlg kb x y H (D.paid W d) cP' KP' cU' a' b'))
    (hOMv : ROMvConj 𝒜') (hD : D.PaidCorrect) (cP KP a b : ℝ) (U Q : ℕ → ℝ)
    (hcost : D.PaidCost cP KP U Q) (hU : Rate U a) (hQ : Rate Q b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 / 5 ≤ a ∨ 1 ≤ 2 * a + b
```

## `RangeLIS.Headline.WholeLowerThresholdTapes_reduction`

`RangeLIS/Headline/WholeLowerMore.lean`. Algorithm: `RangeLIS.Lower.Whole.rthresholdAlg`.

```lean
/-- One fixed threshold with unbounded fair bits, without an OMv assumption. -/
theorem WholeLowerThresholdTapes_reduction (kb : ℕ) (D : Tapes.Machine) (hD : D.FixedCorrect)
    (cP KP a : ℝ) (U : ℕ → ℝ) (hcost : D.FixedCost cP KP U) (hU : Rate U a) (ha : 0 ≤ a)
    (h5 : a < 1 / 5) :
    ∃ (W d x y H cP' : ℕ) (KP' cU' a' : ℚ),
      TileExps x y H ∧ y = 2 * x ∧ 0 ≤ KP' ∧ 0 ≤ cU' ∧ 0 ≤ a' ∧
      ROMvCorrect (rthresholdAlg kb x y H (D.fixed W d) cP' KP' cU' a') ∧
      ∃ ε : ℝ, 0 < ε ∧ ROMvFast ε (rthresholdAlg kb x y H (D.fixed W d) cP' KP' cU' a')
```

From `RangeLIS/LowerWhole/TapesDefs.lean`:

```lean
def FixedCorrect : Prop :=
  ∀ (K : ℕ) (a : List ℤ) (ws : Writes), TwoLengths K a ws → SmallArr a →
    SmallWrites a.length ws →
      Answers (D.trace K a true (writeOps ws)) ((lengthsA a ws).map (indicatorK K))

def FixedCost (cP KP : ℝ) (U : ℕ → ℝ) : Prop :=
  ∀ (K : ℕ) (a : List ℤ) (ws : Writes), TwoLengths K a ws → SmallArr a →
    SmallWrites a.length ws →
      Expected (D.trace K a true (writeOps ws))
        (KP * (a.length : ℝ) ^ cP + ws.length * U a.length)
```

From `RangeLIS/LowerWhole/TapesCut.lean`:

```lean
def fixed (W d : ℕ) : RThreshold where
  State := Three D.Live
  Coin := Coin W d
  coinFin _ := inferInstance
  coinNe _ := inferInstance
  build K _ w a := D.start3 K a w
  assign s p y := D.ask3 s (.assign p y)
```

## `RangeLIS.Headline.WholeLowerThresholdTapes`

`RangeLIS/Headline/WholeLowerMore.lean`. Algorithm: `RangeLIS.Lower.Whole.rthresholdAlg`.

```lean
/-- The promised threshold lower bound for unbounded fair bits. -/
theorem WholeLowerThresholdTapes (𝒜' : ROMvAlg → Prop) (kb : ℕ) (D : Tapes.Machine)
    (hclass : ∀ (W d x y H cP' : ℕ) (KP' cU' a' : ℚ), TileExps x y H → y = 2 * x →
      0 ≤ KP' → 0 ≤ cU' → 0 ≤ a' → 𝒜' (rthresholdAlg kb x y H (D.fixed W d) cP' KP' cU' a'))
    (hOMv : ROMvConj 𝒜') (hD : D.FixedCorrect) (cP KP a : ℝ) (U : ℕ → ℝ)
    (hcost : D.FixedCost cP KP U) (hU : Rate U a) (ha : 0 ≤ a) :
    1 / 5 ≤ a
```

## `RangeLIS.Headline.BelowHalf`

`RangeLIS/Headline/BelowHalf.lean`. Algorithm: `RangeLIS.BelowHalf.Frame.rangeLisS`, `RangeLIS.BelowHalf.Frame.epochS`, `RangeLIS.BelowHalf.Frame.index`, `RangeLIS.BelowHalf.Frame.startF`, `RangeLIS.BelowHalf.buildS`.

```lean
/-- **Exact range LIS with both operations below `√n`**: one explicit program for each `a`, `c`, for all `n`. -/
theorem BelowHalf (a c : ℕ) : ∃ K e : ℕ, BelowHalfFor a c (rangeLisS K e a c) (Stores epochS K e a c)
```

From `RangeLIS/CostModel.lean`:

```lean
/-- Reads the first list only. -/
def appendL (l l' : List α) : Steps (List α) := ⟨l ++ l', l.length + 1⟩

def takeL (k : ℕ) (l : List α) : Steps (List α) := ⟨l.take k, k + 1⟩

def dropL (k : ℕ) (l : List α) : Steps (List α) := ⟨l.drop k, k + 1⟩
```

From `RangeLIS/BelowHalf/Grid.lean`:

```lean
/-- One point is erased (`fill = false`) or filled in: slot (from 0) and index. -/
structure Phase where
  slot : ℕ
  idx : ℕ
  fill : Bool
deriving DecidableEq, Repr

/-- The point of a phase. -/
def Phase.head (z : Phase) : Point := (2 * (z.slot : ℤ) + 2, 2 * (z.idx : ℤ) + 2)
```

From `RangeLIS/BelowHalf/Service.lean`:

```lean
inductive Req where
  | assign (p : ℕ) (v : ℤ)
  | ask (l r : ℕ)
deriving DecidableEq, Repr

inductive Reply where
  | ack
  | len (k : ℕ)
deriving DecidableEq, Repr

def Req.isAsk : Req → Bool
  | .assign _ _ => false
  | .ask _ _ => true

/-- In range, for an array of `n` cells. -/
def Req.Valid (n : ℕ) : Req → Prop
  | .assign p _ => p < n
  | .ask l r => l ≤ n ∧ r < n

/-- The array after a request. -/
def Req.after (A : List ℤ) : Req → List ℤ
  | .assign p v => A.set p v
  | .ask _ _ => A

/-- The right reply. -/
def Req.truth (A : List ℤ) : Req → Reply
  | .assign _ _ => .ack
  | .ask l r => .len (rangeLis (A.map some) l r)

/-- The next request from the replies so far, the newest first; `none` stops. -/
abbrev Policy := List Reply → Option Req

/-- Every request that the policy can make is in range. -/
def Policy.Valid (n : ℕ) (π : Policy) : Prop := ∀ seen, ∀ q ∈ π seen, q.Valid n

/-- **The specification of a run**: at most `s` requests to an interpreter that knows the array `A`, with its replies. -/
def ideal (π : Policy) : ℕ → List ℤ → List Reply → List (Req × Reply)
  | 0, _, _ => []
  | s + 1, A, seen =>
    match π seen with
    | none => []
    | some q => (q, q.truth A) :: ideal π s (q.after A) (q.truth A :: seen)

/-- A counted data structure; `τ` is the type of private tapes, read by `start` only (it may be stored in the state). -/
structure Service (τ : Type) where
  State : Type
  start : τ → List ℤ → Steps State
  assign : State → ℕ → ℤ → Steps State
  ask : State → ℕ → ℕ → Steps ℕ

/-- One request: the next state and the reply. -/
def Service.serve (S : Service τ) (σ : S.State) : Req → Steps (S.State × Reply)
  | .assign p v => do
    let σ' ← S.assign σ p v
    return (σ', .ack)
  | .ask l r => do
    let k ← S.ask σ l r
    return (σ, .len k)

/-- What happened at one request. -/
structure Event where
  req : Req
  reply : Reply
  steps : ℕ
deriving DecidableEq, Repr

/-- What can be seen from outside. -/
def Event.said (e : Event) : Req × Reply := (e.req, e.reply)

/-- **A run** of at most `s` requests against a policy, from the state `σ`. -/
def Service.run (S : Service τ) (π : Policy) : ℕ → S.State → List Reply → List Event
  | 0, _, _ => []
  | s + 1, σ, seen =>
    match π seen with
    | none => []
    | some q =>
      let R := S.serve σ q
      ⟨q, R.val.2, R.cost⟩ :: S.run π s R.val.1 (R.val.2 :: seen)

/-- The run from the start, on the tape `ω`. -/
def Service.play (S : Service τ) (ω : τ) (A : List ℤ) (π : Policy) (s : ℕ) : List Event := S.run π s (S.start ω A).val []

/-- The number of assignments. -/
def numUpd (L : List Event) : ℕ := (L.filter fun e => !e.req.isAsk).length

/-- The steps of all assignments together. -/
def updSteps (L : List Event) : ℕ := ((L.filter fun e => !e.req.isAsk).map Event.steps).sum

/-- The steps of each query. -/
def askSteps (L : List Event) : List ℕ := (L.filter fun e => e.req.isAsk).map Event.steps

/-- **All replies are right** (and so the policy asked and stopped as against the ideal interpreter). -/
def Exact (A : List ℤ) (π : Policy) (s : ℕ) (L : List Event) : Prop := L.map Event.said = ideal π s A []
```

From `RangeLIS/TreeAlgDefs.lean`:

```lean
/-- The least `i` in `[lo, hi)` that passes the test `P`, if `P` stays true once it is true; `hi` if none passes. -/
def searchS (P : ℕ → Steps Bool) (lo hi : ℕ) : Steps ℕ := do
  tick
  if h : lo < hi then
    let e ← P ((lo + hi) / 2)
    if e then searchS P lo ((lo + hi) / 2) else searchS P ((lo + hi) / 2 + 1) hi
  else return hi
termination_by hi - lo
```

From `RangeLIS/SqrtIndelDefs.lean`:

```lean
/-- An operation: insert the value `y` in front of the element with number `i` (at the end for `i = n`), or delete the
element with number `i`. Elements are numbered from 0. -/
inductive Op where
  | ins (i : ℕ) (y : ℤ)
  | del (i : ℕ)

/-- Insert `y` in front of the element with number `i` of a list. -/
def insL (y : ℤ) : ℕ → List ℤ → Steps (List ℤ)
  | _, [] => do tick; return [y]
  | 0, z :: l => do tick; return y :: z :: l
  | i + 1, z :: l => do tick; let r ← insL y i l; return z :: r

/-- Delete the element with number `i` of a list; the element is returned too. -/
def delL : ℕ → List ℤ → Steps (Option ℤ × List ℤ)
  | _, [] => do tick; return (none, [])
  | 0, z :: l => do tick; return (some z, l)
  | i + 1, z :: l => do tick; let r ← delL i l; return (r.1, z :: r.2)
```

From `RangeLIS/GapDefs.lean`:

```lean
/-- An operation on a list that may have at most `n` elements. An insertion into a list with `n` elements, and an operation at a
position that does not exist, have no effect. Elements are numbered from 0. -/
def applyOp (n : ℕ) (l : List ℤ) : Op → List ℤ
  | .ins i y => if l.length < n then l.insertIdx i y else l
  | .del i => l.eraseIdx i

/-- The tree over the slots; `m` is the number of elements. -/
inductive Lay where
  | leaf (m : ℕ) (xs : List ℤ)
  | node (m : ℕ) (l r : Lay)

def Lay.cnt : Lay → ℕ
  | .leaf m _ => m
  | .node m _ _ => m

/-- Assignments to cells of the array. -/
abbrev Moves := List (ℕ × Option ℤ)

/-- The tree of height `j` for the first `m` elements of a list, evenly distributed; the rest of the list is returned too. -/
def mkLay : ℕ → ℕ → List ℤ → Steps (Lay × List ℤ)
  | 0, m, xs => do
    tick
    let a ← takeL m xs
    let b ← dropL m xs
    return (.leaf m a, b)
  | j + 1, m, xs => do
    tick
    let A ← mkLay j (m / 2) xs
    let B ← mkLay j (m - m / 2) A.2
    return (.node m A.1 B.1, B.2)

/-- The elements of a tree, in front of `acc`. -/
def flatLay : Lay → List ℤ → Steps (List ℤ)
  | .leaf _ xs, acc => do tick; appendL xs acc
  | .node _ l r, acc => do
    tick
    let A ← flatLay r acc
    flatLay l A

/-- Empty the `k` slots from `off` on; in front of `acc`. -/
def blankS : ℕ → ℕ → Moves → Steps Moves
  | _, 0, acc => do tick; return acc
  | off, k + 1, acc => do
    tick
    let r ← blankS (off + 1) k acc
    return (off, none) :: r

/-- Write the elements `xs` into the `k` slots from `off` on and empty the rest; in front of `acc`. -/
def leafS : ℕ → ℕ → List ℤ → Moves → Steps Moves
  | off, k, [], acc => do tick; blankS off k acc
  | off, k, x :: xs, acc => do
    tick
    let r ← leafS (off + 1) (k - 1) xs acc
    return (off, some x) :: r

/-- Write all slots of a tree with `w` leaves, the first slot being `off`; in front of `acc`. -/
def writeLay (s : ℕ) : ℕ → ℕ → Lay → Moves → Steps Moves
  | _, off, .leaf _ xs, acc => do tick; leafS off s xs acc
  | w, off, .node _ l r, acc => do
    tick
    let B ← writeLay s (w / 2) (off + s * (w / 2)) r acc
    writeLay s (w / 2) off l B

/-- Spread the elements of the tree `t` of height `j`, with `w` leaves and `m` elements, evenly, with `y` inserted in front of the
element with number `i`. -/
def spread (s j w off m i : ℕ) (y : ℤ) (t : Lay) : Steps (Lay × Moves) := do
  tick
  let L ← flatLay t []
  let L' ← insL y i L
  let A ← mkLay j (m + 1) L'
  let ws ← writeLay s w off A.1 []
  return (A.1, ws)

/-- Insert `y` in front of the element with number `i` of a tree of height `j` with `w = 2^j` leaves that has room for it. Returns
the new tree and the assignments. -/
def insLay (s : ℕ) (y : ℤ) : ℕ → ℕ → ℕ → ℕ → Lay → Steps (Lay × Moves)
  | _, _, off, i, .leaf m xs => do
    tick
    let xs' ← insL y i xs
    let ws ← leafS off s xs' []
    return (.leaf (m + 1) xs', ws)
  | j, w, off, i, .node m l r => do
    tick
    if i ≤ l.cnt then
      if l.cnt < w / 2 * (s - (j - 1)) then
        let A ← insLay s y (j - 1) (w / 2) off i l
        return (.node (m + 1) A.1 r, A.2)
      else spread s j w off m i y (.node m l r)
    else
      if r.cnt < w / 2 * (s - (j - 1)) then
        let A ← insLay s y (j - 1) (w / 2) (off + s * (w / 2)) (i - l.cnt) r
        return (.node (m + 1) l A.1, A.2)
      else spread s j w off m i y (.node m l r)

/-- Delete the element with number `i`. -/
def delLay (s : ℕ) : ℕ → ℕ → ℕ → Lay → Steps (Lay × Moves)
  | _, off, i, .leaf m xs => do
    tick
    let d ← delL i xs
    let ws ← leafS off s d.2 []
    return (.leaf (m - 1) d.2, ws)
  | w, off, i, .node m l r => do
    tick
    if i < l.cnt then
      let A ← delLay s (w / 2) off i l
      return (.node (m - 1) A.1 r, A.2)
    else
      let A ← delLay s (w / 2) (off + s * (w / 2)) (i - l.cnt) r
      return (.node (m - 1) l A.1, A.2)

/-- The slot of the element with number `i`. -/
def findLay (s : ℕ) : ℕ → ℕ → ℕ → Lay → Steps ℕ
  | _, off, i, .leaf _ _ => do tick; return off + i
  | w, off, i, .node _ l r => do
    tick
    if i < l.cnt then findLay s (w / 2) off i l
    else findLay s (w / 2) (off + s * (w / 2)) (i - l.cnt) r

/-- The list in its slots: the greatest length `n`, the slots `s` of a leaf, the height `H`, `w = 2^H`, and the tree. -/
structure GapSt where
  n : ℕ
  s : ℕ
  H : ℕ
  w : ℕ
  lay : Lay

/-- One operation: the new state, and the assignments it means for the array. -/
def gapStep (G : GapSt) : Op → Steps (GapSt × Moves)
  | .ins i y => do
    tick
    if G.lay.cnt < G.n ∧ i ≤ G.lay.cnt then
      let A ← insLay G.s y G.H G.w 0 i G.lay
      return (⟨G.n, G.s, G.H, G.w, A.1⟩, A.2)
    else return (G, [])
  | .del i => do
    tick
    if i < G.lay.cnt then
      let A ← delLay G.s G.w 0 i G.lay
      return (⟨G.n, G.s, G.H, G.w, A.1⟩, A.2)
    else return (G, [])

/-- The cells of the tree over the slots: at most 4 for a node and 3 for a leaf besides its elements. -/
def Lay.cells : Lay → ℕ
  | .leaf _ xs => 3 + xs.length
  | .node _ l r => 4 + l.cells + r.cells
```

From `RangeLIS/BelowHalf/FileDefs.lean`:

```lean
/-- The sorted file. -/
structure File where
  gap : GapSt
  own : Array (Option ℕ)
  keys : Array ℤ

/-- Is the key of the element with number `m` of the file at least the key `(v, −p)`? -/
def probeS (F : File) (v : ℤ) (p m : ℕ) : Steps Bool := do
  tick
  let k ← findLay F.gap.s F.gap.w 0 m F.gap.lay
  let q := (F.own.getD k none).getD 0
  let u := F.keys.getD q 0
  return decide (v < u ∨ (v = u ∧ q ≤ p))

/-- How many elements of the file have a key below `(v, −p)`. -/
def rankS (F : File) (v : ℤ) (p : ℕ) : Steps ℕ := do
  tick
  TreeAlg.searchS (probeS F v p) 0 F.gap.lay.cnt

/-- What a cell of the tree over the slots stands for. -/
def decode (c : Option ℤ) : Option ℕ := c.map Int.toNat

/-- The slots that lose their index, in front of `acc`. -/
def clearsS (own : Array (Option ℕ)) : Moves → List Phase → Steps (List Phase)
  | [], acc => do tick; return acc
  | m :: ws, acc => do
    tick
    let r ← clearsS own ws acc
    return match own.getD m.1 none, decode m.2 with
      | none, _ => r
      | some q, none => ⟨m.1, q, false⟩ :: r
      | some q, some q' => if q = q' then r else ⟨m.1, q, false⟩ :: r

/-- The slots that get an index that they did not have, in front of `acc`. -/
def fillsS (own : Array (Option ℕ)) : Moves → List Phase → Steps (List Phase)
  | [], acc => do tick; return acc
  | m :: ws, acc => do
    tick
    let r ← fillsS own ws acc
    return match decode m.2, own.getD m.1 none with
      | none, _ => r
      | some q, none => ⟨m.1, q, true⟩ :: r
      | some q, some q' => if q = q' then r else ⟨m.1, q, true⟩ :: r

/-- Write the rewritten slots into the array. -/
def ownS : Array (Option ℕ) → Moves → Steps (Array (Option ℕ))
  | a, [] => do tick; return a
  | a, m :: ws => do
    tick
    let a' ← writeA a m.1 (decode m.2)
    ownS a' ws

/-- One insertion or deletion in the tree: the new file, and its phases. -/
def rewriteS (F : File) (o : SqrtIndel.Op) : Steps (File × List Phase) := do
  tick
  let R ← gapStep F.gap o
  let B ← fillsS F.own R.2 []
  let C ← clearsS F.own R.2 B
  let a ← ownS F.own R.2
  return (⟨R.1, a, F.keys⟩, C)

/-- **`A[p] := v`**: the new file, and the phases in their order. -/
def assignS (F : File) (p : ℕ) (v : ℤ) : Steps (File × List Phase) := do
  tick
  let k ← rankS F (F.keys.getD p 0) p
  let D ← rewriteS F (.del k)
  let ks ← writeA D.1.keys p v
  let k' ← rankS ⟨D.1.gap, D.1.own, ks⟩ v p
  let I ← rewriteS ⟨D.1.gap, D.1.own, ks⟩ (.ins k' p)
  let zs ← appendL D.2 I.2
  return (I.1, zs)

/-- One phase in the mirror. -/
def mirS (M : Array (Option ℕ)) (z : Phase) : Steps (Array (Option ℕ)) :=
  writeA M z.slot (if z.fill then some z.idx else none)

/-- The points in the first `k` slots, in front of `acc`. -/
def pointsS (M : Array (Option ℕ)) : ℕ → List Point → Steps (List Point)
  | 0, acc => do tick; return acc
  | k + 1, acc => do
    tick
    match M.getD k none with
    | none => pointsS M k acc
    | some p => pointsS M k ((2 * (k : ℤ) + 2, 2 * (p : ℤ) + 2) :: acc)

/-- The file after the assignments `as` (index, value). -/
def fileRun (F : File) (as : List (ℕ × ℤ)) : File := as.foldl (fun F a => (assignS F a.1 a.2).val.1) F

/-- All phases of the assignments `as`, in order. -/
def filePhases : File → List (ℕ × ℤ) → List Phase
  | _, [] => []
  | F, a :: as => (assignS F a.1 a.2).val.2 ++ filePhases (assignS F a.1 a.2).val.1 as

/-- The cells of the file: the tree over the slots, and the two arrays. -/
def File.cells (F : File) : ℕ := F.gap.lay.cells + F.own.size + F.keys.size
```

From `RangeLIS/BelowHalf/FileService.lean`:

```lean
/-- A structure for the grid. `build` gets the tape, `n`, and what is in the slots; `ask` gets two rows. -/
structure Index (τ : Type) where
  State : Type
  build : τ → ℕ → Array (Option ℕ) → Steps State
  push : State → Phase → Steps State
  ask : State → ℕ → ℕ → Steps ℕ

/-- Tell the index all phases, in order. -/
def Index.pushS (I : Index τ) : I.State → List Phase → Steps I.State
  | s, [] => do tick; return s
  | s, z :: zs => do
    tick
    let s' ← I.push s z
    I.pushS s' zs

/-- **The service**: the sorted file and an index. -/
def service (I : Index τ) : Service τ where
  State := File × I.State
  start ω A := do
    let F ← buildS A
    let s ← I.build ω F.keys.size F.own
    return (F, s)
  assign σ p v := do
    let R ← assignS σ.1 p v
    let s ← I.pushS σ.2 R.2
    return (R.1, s)
  ask σ l r := do
    tick
    if r < l then return 0 else I.ask σ.2 (2 * l) (2 * r + 2)
```

From `RangeLIS/Corridor/Later.lean`:

```lean
/-- Start `m`; nothing is paid yet. -/
def defer (m : Steps α) : Later α := ⟨m.val, m.cost⟩

/-- Go on for at most `k` steps, which are paid now, with one for stopping and resuming. -/
def work (k : ℕ) (d : Later α) : Steps (Later α) := ⟨⟨d.result, d.unpaid - k⟩, min k d.unpaid + 1⟩

/-- The result, if every step is paid. -/
def take? (d : Later α) : Option α := if d.unpaid = 0 then some d.result else none
```

From `RangeLIS/BelowHalf/Guard.lean`:

```lean
/-- Run `m` for at most `k` steps. -/
def stopS (k : ℕ) (m : Steps α) : Steps (Option α) := do
  let d ← (Later.defer m).work k
  return d.take?

/-- Go on with `d` step by step, for at most `k` steps; `u` were made before. -/
def goS : ℕ → ℕ → Later α → Steps (Option (α × ℕ))
  | 0, u, d => do
    tick
    match d.take? with
    | some a => return some (a, u)
    | none => return none
  | k + 1, u, d => do
    tick
    match d.take? with
    | some a => return some (a, u)
    | none =>
      let d' ← d.work 1
      goS k (u + 1) d'

/-- Run `m` for at most `k` steps; also the number of its steps. -/
def meterS (k : ℕ) (m : Steps α) : Steps (Option (α × ℕ)) := goS k 0 (Later.defer m)
```

From `RangeLIS/BelowHalf/OddsTape.lean`:

```lean
/-- `N`: more than any coordinate of the grid, and than any number of points. -/
def gridN (n : ℕ) : ℕ := 64 * (n + 2)

/-- `b`: the bits of a word. -/
def wordBits (n : ℕ) : ℕ := Nat.clog 2 (gridN n)

/-- `d`: the number of words. `n ^ a` bounds the number of operations, `n ^ (-c)` the error. -/
def numDraws (a c n : ℕ) : ℕ := 8 * ((2 * a + c + 12) * wordBits n)

/-- The number of fair bits. -/
def numBits (a c n : ℕ) : ℕ := numDraws a c n * wordBits n

/-- All tapes of `k` bits. -/
def tapes (k : ℕ) : Finset (List Bool) := (Finset.univ : Finset (Fin k → Bool)).map ⟨List.ofFn, List.ofFn_injective⟩
```

From `RangeLIS/BelowHalf/FrameDefs.lean`:

```lean
/-- What every operation is told: cells `n`, side `R`, last column `X`, the random words, and the outer partition: bins `B`, scale `S`, cutoff `P`; `E` phases in an epoch. -/
structure Env where
  n : ℕ
  R : ℕ
  X : ℕ
  ws : List ℕ
  B : ℕ
  S : ℕ
  P : ℕ
  E : ℕ

/-- A structure that is built from the points at one date and lives for `E` phases. -/
structure EpochOps where
  State : Type
  opn : Env → List Point → Steps State
  push : Env → State → Point → Bool → Steps State
  ask : Env → State → ℤ → ℤ → Steps ℤ

/-- `U`: the deposit of a phase. `Q`: the limit of a query. `credit`: what the phases of this epoch have deposited and not used. -/
structure Frame (ε : Type) where
  env : Env
  U : ℕ
  Q : ℕ
  mirror : Array (Option ℕ)
  age : ℕ
  credit : ℕ
  live : Option ε

/-- The next epoch, from the mirror alone. -/
def renewS (O : EpochOps) (env : Env) (M : Array (Option ℕ)) : Steps O.State := do
  let Z ← pointsS M M.size []
  O.opn env Z

/-- Without an epoch: the mirror only. -/
def Frame.off (F : Frame ε) (M : Array (Option ℕ)) : Frame ε := ⟨F.env, F.U, F.Q, M, 0, 0, none⟩

/-- **One phase.** -/
def pushF (O : EpochOps) (F : Frame O.State) (z : Phase) : Steps (Frame O.State) := do
  tick
  let M ← mirS F.mirror z
  match F.live with
  | none => return F.off M
  | some e =>
    let r ← meterS (F.credit + F.U) (O.push F.env e z.head z.fill)
    match r with
    | none => return F.off M
    | some (e', u) =>
      if F.age + 1 < F.env.E then return ⟨F.env, F.U, F.Q, M, F.age + 1, F.credit + F.U - u, some e'⟩
      else
        let r' ← stopS (F.credit + F.U - u) (renewS O F.env M)
        return ⟨F.env, F.U, F.Q, M, 0, 0, r'⟩
```

From `RangeLIS/BelowHalf/FrameSpace.lean`:

```lean
/-- The steps of the present epoch and of the one before. -/
structure Ledger where
  now : ℕ
  last : ℕ

/-- One phase of `cost` steps, after which the frame is `F`; `age = 0` says that the epoch has changed. -/
def Ledger.add {ε : Type} (m : Ledger) (cost : ℕ) (F : Frame ε) : Ledger := if F.age = 0 then ⟨cost, m.now + cost⟩ else ⟨m.now + cost, m.last⟩

/-- The frame and the ledger after some phases. -/
def goF : List Phase → Frame O.State → Ledger → Frame O.State × Ledger
  | [], F, m => (F, m)
  | z :: zs, F, m => goF zs (pushF O F z).val (m.add (pushF O F z).cost (pushF O F z).val)

/-- The mirror after some phases. -/
def mirrorAt (M : Array (Option ℕ)) (zs : List Phase) : Array (Option ℕ) := zs.foldl (fun M z => (mirS M z).val) M

/-- The structure that is built from the mirror `M` and given the phases `zs`. -/
def epochAt (env : Env) (M : Array (Option ℕ)) (zs : List Phase) : O.State := zs.foldl (fun x z => (O.push env x z.head z.fill).val) (renewS O env M).val

/-- The steps of just that. -/
def epochWork (env : Env) (M : Array (Option ℕ)) : List Phase → ℕ → O.State → ℕ
  | [], w, _ => w
  | z :: zs, w, x => epochWork env M zs (w + (O.push env x z.head z.fill).cost) (O.push env x z.head z.fill).val

/-- **What the frame `F` holds**, if it began with the mirror `M₀` and the parameters `env` and was given the phases `past ++ new`. -/
structure Stored (env : Env) (M₀ : Array (Option ℕ)) (past new : List Phase) (F : Frame O.State) (m : Ledger) : Prop where
  told : F.env = env
  mirror : F.mirror = mirrorAt M₀ (past ++ new)
  age : new.length = F.age
  young : F.age ≤ env.E
  live : ∀ x, F.live = some x → x = epochAt O env (mirrorAt M₀ past) new
  work : ∀ x, F.live = some x → epochWork O env (mirrorAt M₀ past) new (renewS O env (mirrorAt M₀ past)).cost (renewS O env (mirrorAt M₀ past)).val ≤ m.now
```

From `RangeLIS/BelowHalf/FrameReach.lean`:

```lean
/-- An assignment, as a list. -/
def Req.edits : Req → List (ℕ × ℤ)
  | .assign p v => [(p, v)]
  | .ask _ _ => []

/-- The state after the run `run π s σ seen`, and its assignments, the first one first. -/
def Service.reach (S : Service τ) (π : Policy) : ℕ → S.State → List Reply → S.State × List (ℕ × ℤ)
  | 0, σ, _ => (σ, [])
  | s + 1, σ, seen =>
    match π seen with
    | none => (σ, [])
    | some q =>
      let R := S.serve σ q
      let r := S.reach π s R.val.1 (R.val.2 :: seen)
      (r.1, q.edits ++ r.2)

/-- The cells of the file and of the mirror, and the words. -/
def arrays {ε : Type} (F : File) (f : Frame ε) : ℕ := F.cells + f.mirror.size + f.env.ws.length

/-- **At most `M` words at every moment of the next request**, whichever it is, from the state `σ` with the ledger `m`. Everything that an operation makes is counted with its steps, also what
is given back at once: scratch, lists, new nodes, an epoch under construction. The arrays are written in place. -/
structure During (O : EpochOps) (K e a c n : ℕ) (σ : File × Frame O.State) (m : Ledger) (M : ℕ) : Prop where
  /-- a query: what is stored, and the steps of the query -/
  ask : ∀ l r, arrays σ.1 σ.2 + (m.now + m.last) + ((service (index O K e a c)).ask σ l r).cost ≤ M
  /-- an assignment while the file is rewritten: what is stored, and the steps of the file -/
  file : ∀ p v, p < n → arrays σ.1 σ.2 + (m.now + m.last) + (assignS σ.1 p v).cost ≤ M
  /-- then the index gets the phases which the file has made. It has got `zs` and works on `z`: the ledger after `zs`, the steps of `z`, and still all steps of the file. If `z` ends an epoch,
  the old epoch, the one before it and the new one are all in the sum -/
  phase : ∀ p v, p < n → ∀ zs z, zs ++ [z] <+: (assignS σ.1 p v).val.2 → let h := goF O zs σ.2 m
    arrays σ.1 h.1 + (h.2.now + h.2.last) + (assignS σ.1 p v).cost + (pushF O h.1 z).cost ≤ M

/-- **All that the service holds** at a moment of a run on the tape `bits`; `as` are the assignments so far, `F₀` and `f₀` are what preprocessing made, and `g` is the frame with its ledger. -/
structure Remembers (O : EpochOps) (K e a c : ℕ) (bits : List Bool) (A : List ℤ) (σ : File × Frame O.State) (as : List (ℕ × ℤ)) (F₀ : File) (f₀ : Steps (Frame O.State)) (g : Frame O.State × Ledger)
    (M : ℕ) : Prop where
  file : σ.1 = fileRun F₀ as
  frame : σ.2 = g.1
  first : F₀ = (buildS A).val ∧ f₀ = startF O K e a c bits A.length F₀.own
  led : g = goF O (filePhases F₀ as) f₀.val ⟨f₀.cost, 0⟩
  /-- the sampled structure comes from the mirror after `past` and from `new`, and the ledger counts it -/
  epoch : ∃ past new, past ++ new = filePhases F₀ as ∧ Stored O f₀.val.env F₀.own past new g.1 g.2
  /-- file, mirror, words and the ledger -/
  size : arrays σ.1 σ.2 + (g.2.now + g.2.last) ≤ M
  /-- and at every moment of the next request -/
  during : During O K e a c A.length σ g.2 M
```

From `RangeLIS/Headline/BelowHalf.lean`:

```lean
/-- In the run `L` the assignments of every prefix take at most `U` steps on average, and every single query takes at most `U`. -/
def Below (U : ℝ) (L : List Event) : Prop :=
  (∀ i, (updSteps (L.take i) : ℝ) ≤ numUpd (L.take i) * U) ∧ ∀ x ∈ askSteps L, (x : ℝ) ≤ U

/-- **What is claimed of the program `S`**, for at most `n ^ a` operations and error `(64 (n + 2)) ^ (-(c + 1))`.
`stores bits A π s M`: at most `M` words are stored after `s` requests, and at every moment of the next one. -/
def BelowHalfFor (a c : ℕ) (S : Service (List Bool)) (stores : List Bool → List ℤ → Policy → ℕ → ℕ → Prop) : Prop :=
  ∃ C p : ℕ, ∀ (n : ℕ) (A : List ℤ), 1 ≤ n → A.length = n →
    let Λ := C * (Nat.log 2 (n + 2) + 1) ^ p
    let tape := tapes (numBits a c n)
    numBits a c n ≤ Λ ∧
    (∀ bits : List Bool, (S.start bits A).cost ≤ Λ * n ∧
      ∀ π : Policy, π.Valid n → ∀ s : ℕ,
        Below (Λ * (n : ℝ) ^ (4 / 9 : ℝ)) (S.play bits A π s) ∧ Below (C * (n : ℝ) ^ (17 / 36 : ℝ)) (S.play bits A π s) ∧ stores bits A π s (Λ * n)) ∧
    (∀ π : Policy, π.Valid n → 1 - 1 / (64 * ((n : ℝ) + 2)) ^ (c + 1) ≤ prob tape fun bits => ∀ s ≤ n ^ a, Exact A π s (S.play bits A π s)) ∧
    ∀ (Γ : Type) (coins : Finset Γ), coins.Nonempty → ∀ π : Γ → Policy, (∀ g ∈ coins, (π g).Valid n) →
      1 - 1 / (64 * ((n : ℝ) + 2)) ^ (c + 1) ≤ prob (coins ×ˢ tape) fun z => ∀ s ≤ n ^ a, Exact A (π z.1) s (S.play z.2 A (π z.1) s)

/-- **The memory** after `s` requests on the tape `bits`, for the file with the index of `O`: `Remembers` describes all that is stored, by equations, and
bounds its size by `M`, now and (`During`) at every moment of the next request. -/
def Stores (O : EpochOps) (K e a c : ℕ) (bits : List Bool) (A : List ℤ) (π : Policy) (s M : ℕ) : Prop :=
  let S := service (index O K e a c)
  let r := S.reach π s (S.start bits A).val []
  ∃ g, Remembers O K e a c bits A r.1 r.2 (buildS A).val (startF O K e a c bits A.length (buildS A).val.own) g M
```

# Paper 1: programs that compute their parameters

Theorems with counted steps, too. They stand in full in two files, so they are not copied here; all are in the namespace `RangeLIS.PaperText.The`. The programs follow the text, and get at most three natural numbers besides the input and the random bits.

* `RangeLIS/PaperText/UniformThe.lean`: `cube`, `cube_amortised`, `cube_list`, `grow_cube`, `grow_space`, `space_list`, `space`, `line`, `line_half`, `indel`, `grow_ranges`.
* `RangeLIS/PaperText/SingleThe.lean`: `single_line`, `single_cube`, `single_space`.

# Paper 2

The theorems of `RangeLIS/Short/`, with the definitions that say what is claimed: those of that folder, and the bounds that it shares with `RangeLIS/Curve/`. Not here are the programs and the definitions of other folders; `Checks/Short/short.ref` has the names of all of them. **These theorems are about steps that the programs count, and do not say that a program counts all its work**: `cheat_curve_uniform` in `Tests/Short/UniCheat.lean` proves the same for one that does not.

## Theorem 1.1 (`thm:main`): `the_plain_uniform`

`RangeLIS/Short/ShortUniformThe.lean`.

```lean
/-- **thm:main in elementary words**, for one program. -/
theorem the_plain_uniform : PlainUniform theOuter
```

From `RangeLIS/Short/ShortUniformMore.lean`:

```lean
/-- The clauses that say which structure is used. -/
def Chosen (N : UConsts) (a : ℝ) : Prop := (a ≤ 1 / 2 → ∀ n : ℕ, 2 ≤ n → N.n₀ ≤ n → N.S n ^ 2 ≤ n) ∧ (1 / 2 < a → ∀ n : ℕ, 2 ≤ n → N.n₀ ≤ n → n < N.S n ^ 2)
```

From `RangeLIS/Short/ShortUniformMore.lean`:

```lean
open Classical in
/-- **thm:main, written out, for one program.**  For all real numbers `0 < a ≤ 1`, `ε > 0`, `B ≥ 1` there is **one program**, with natural constants `N`, a number `R n ≤ D (log₂ n)^6` of fair bits and a constant `D`, so that for every `n ≥ 2`, every array `A[1..n]` of integers, every adversary that chooses each operation from the answers so far, and every number `t` of operations:
* if `t ≤ n^B`: for at least the part `1 - n^(-B)` of all `2^(R n)` bit strings all answers are right;
* for **every** bit string: preprocessing takes at most `D n^(1+ε)` steps, each query at most `D n^(max(1-2a, (1-a)/2) + ε)`, and the first `m` assignments together at most `D m n^a`, for every `m`. -/
def PlainUniform (O : Nums → Outer) : Prop := ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B →
    ∃ (program : Service (List Bool)) (R : ℕ → ℕ) (D : ℝ),
      (∃ N : UConsts, Chosen N a ∧ program = curveU O N ∧ ∀ n, R n = uBits N n (N.S n)) ∧
      ∀ n : ℕ, 2 ≤ n → (R n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
        ∀ (A : ℕ → ℤ) (adversary : Adversary), (∀ seen, match adversary seen with | .assign h _ => 1 ≤ h ∧ h ≤ n | .report l r => 1 ≤ l ∧ l ≤ r ∧ r ≤ n) → ∀ t : ℕ,
          let start := fun w : Fin (R n) → Bool => program.start (List.ofFn w) ((List.range n).map fun i => A (i + 1))
          let run := fun w => play program adversary t (start w).val A []
          ((t : ℝ) ≤ (n : ℝ) ^ B → (1 - (n : ℝ) ^ (-B)) * 2 ^ (R n) ≤ (Finset.univ.filter fun w => ∀ e ∈ run w, ∀ l r, e.op = .report l r → e.ans = some (lisT e.arr l r)).card) ∧
          ∀ w, ((start w).cost : ℝ) ≤ D * (n : ℝ) ^ (1 + ε) ∧
            (∀ e ∈ run w, ∀ l r, e.op = .report l r → (e.steps : ℝ) ≤ D * (n : ℝ) ^ (max (1 - 2 * a) ((1 - a) / 2) + ε)) ∧
            ∀ m : ℕ, (((((run w).filter fun e => e.op.isAssign).map fun e => e.steps).take m).sum : ℕ) ≤ (D : ℝ) * (m * (n : ℝ) ^ a)
```

## Theorem 1.1 (`thm:main`): `the_curve_uniform`

`RangeLIS/Short/ShortUniformThe.lean`.

```lean
theorem the_curve_uniform : CurveUniform theOuter
```

From `RangeLIS/Curve/ETopStatements.lean`:

```lean
/-- **One run of the theorem**: `X` bounds preprocessing and space, `U` an assignment, `V` a query, up to the constant `D`. -/
def CurveBounds (S : Service (List Bool)) (St : Stored) (B D : ℝ) (nbits n : ℕ) (X U V : ℝ) : Prop :=
  ∀ (A : ℕ → ℤ) (adv : Adversary), (∀ seen, (adv seen).In n) →
    let run := fun w t => PaperText.E.play S adv t (S.start w (arr n A)).val A []
    (∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B → 1 - (n : ℝ) ^ (-B) ≤ prob (tapes nbits) fun w => PaperText.E.AllRight (run w t)) ∧
    ∀ w ∈ tapes nbits, ((S.start w (arr n A)).cost : ℝ) ≤ D * X ∧
      ∀ t : ℕ, (∃ M : ℕ, (M : ℝ) ≤ D * X ∧ St w (arr n A) (policy adv) t M) ∧
        (∀ x ∈ run w t, ∀ l r, x.op = .report l r → (x.steps : ℝ) ≤ D * V) ∧
        ∀ m : ℕ, (((assignTimes (run w t)).take m).sum : ℝ) ≤ D * (X + m * U)
```

From `RangeLIS/Short/ShortFramePrompt.lean`:

```lean
/-- **The first `m` assignments take at most `D m U` steps together**, for every `m`, on every tape and against every adversary. -/
def Prompt (S : Service (List Bool)) (D : ℝ) (nb n : ℕ) (U : ℝ) : Prop := ∀ (A : ℕ → ℤ) (adv : Adversary), (∀ seen, (adv seen).In n) → ∀ w ∈ tapes nb, ∀ t m : ℕ,
  (((assignTimes (PaperText.E.play S adv t (S.start w (arr n A)).val A [])).take m).sum : ℝ) ≤ D * (m * U)
```

From `RangeLIS/Short/ShortSharp.lean`:

```lean
/-- **The bounds of a theorem**: `X` for preprocessing and space, `U` for an assignment, `V` for a query, up to the constant `D`.  (In `CurveBounds` the first `m` assignments get `D (X + m U)`; the second half says `D m U`.) -/
def SharpBounds (S : Service (List Bool)) (St : Stored) (B D : ℝ) (nb n : ℕ) (X U V : ℝ) : Prop := CurveBounds S St B D nb n X U V ∧ Prompt S D nb n U
```

From `RangeLIS/Short/ShortUniformCurve.lean`:

```lean
/-- **thm:main for one program that computes all its numbers.** -/
def CurveUniform (O : Nums → Outer) : Prop := ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B → ∃ (N : UConsts) (D : ℝ),
  (a ≤ 1 / 2 → ∀ n : ℕ, 2 ≤ n → N.n₀ ≤ n → N.S n ^ 2 ≤ n) ∧ (1 / 2 < a → ∀ n : ℕ, 2 ≤ n → N.n₀ ≤ n → n < N.S n ^ 2) ∧ ∀ n : ℕ, 2 ≤ n →
    (uBits N n (N.S n) : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
      SharpBounds (curveU O N) (curveStores O N) B D (uBits N n (N.S n)) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε))
```

## Corollary 1.2 (`cor:third`): `the_third_uniform`

`RangeLIS/Short/ShortUniformThe.lean`.

```lean
theorem the_third_uniform : ThirdUniform theOuter
```

From `RangeLIS/Short/ShortUniformMore.lean`:

```lean
/-- **cor:third.** -/
def ThirdUniform (O : Nums → Outer) : Prop := ∀ ε B : ℝ, 0 < ε → 1 ≤ B → ∃ (N : UConsts) (D : ℝ), ∀ n : ℕ, 2 ≤ n → (uBits N n (N.S n) : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
  SharpBounds (curveU O N) (curveStores O N) B D (uBits N n (N.S n)) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ (1 / 3 : ℝ)) ((n : ℝ) ^ (1 / 3 + ε : ℝ))
```

## Theorem 1.3 (`thm:one-level`): `one_level`

`RangeLIS/Short/ShortMore.lean`.

```lean
theorem one_level {B : ℝ} (hB : 1 ≤ B) : OneLevel B
```

From `RangeLIS/Short/ShortMore.lean`:

```lean
/-- **thm:one-level**, word for word: `κ`, `D` depend on `B` only; the first `t` assignments take `D t S log^κ n`. -/
def OneLevel (B : ℝ) : Prop := ∃ (K x κ : ℕ) (D : ℝ), ∀ n S : ℕ, 2 ≤ n → √(n : ℝ) ≤ S → S ≤ n → (numBits ⌈B⌉₊ ⌈B⌉₊ n : ℝ) ≤ D * Real.logb 2 n ^ 2 ∧
  PaperText.Below.Trade.Bounds (tradeText K x ⌈B⌉₊ ⌈B⌉₊ S) (TradeStores K x ⌈B⌉₊ ⌈B⌉₊ S) B D κ ⌈B⌉₊ n S (√((n : ℝ) / S))
```

## Theorem 16.3 (`thm:below`): `the_below_uniform`

`RangeLIS/Short/ShortUniformThe.lean`.

```lean
theorem the_below_uniform : BelowUniform theOuter
```

From `RangeLIS/Short/ShortUniformAbove.lean`:

```lean
/-- **thm:below** for a program that computes its numbers. -/
def BelowUniform (O : Nums → Outer) : Prop := ∀ B : ℝ, 1 ≤ B → ∃ (b κB : ℕ), ∀ c : ℝ, 0 < c → c ≤ 1 / 16 → ∃ (N : UConsts) (κ : ℕ) (D : ℝ), N.b = b ∧ (κ : ℝ) ≤ κB / c ∧
  ∀ n S : ℕ, 2 ≤ n → (n : ℝ) ^ (3 * c) ≤ S → S ^ 2 ≤ n → let L := Real.logb 2 n ^ κ
    (uBits N n S : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
      SharpBounds (givenU O N S) (givenStores O N S) B D (uBits N n S) n (n * L) (S * L) ((√((n : ℝ) / S) + (n : ℝ) ^ (4 * c) * ((n : ℝ) / (S : ℝ) ^ 2)) * L)
```

## Theorem 16.4 (`thm:above-third`): `the_above_uniform`

`RangeLIS/Short/ShortUniformThe.lean`.

```lean
theorem the_above_uniform : AboveUniform theOuter
```

From `RangeLIS/Short/ShortUniformAbove.lean`:

```lean
/-- **thm:above-third** for a program that computes its numbers. -/
def AboveUniform (O : Nums → Outer) : Prop := ∀ B : ℝ, 1 ≤ B → ∃ (b κB : ℕ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 6 → ∃ (N : UConsts) (κ : ℕ) (D : ℝ), N.b = b ∧ (κ : ℝ) ≤ κB / ε ∧
  ∀ n S : ℕ, 2 ≤ n → (n : ℝ) ^ (1 / 3 + ε) ≤ S → S ≤ n → let L := Real.logb 2 n ^ κ
    (uBits N n S : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
      SharpBounds (givenU O N S) (givenStores O N S) B D (uBits N n S) n (n * L) (S * L) (√((n : ℝ) / S) * L)
```

## Corollary 17.2 (`cor:lists`): `the_lists_uniform`

`RangeLIS/Short/ShortUniformThe.lean`.

```lean
theorem the_lists_uniform : ListsUniform theOuter
```

From `RangeLIS/Curve/AGrowStatements.lean`:

```lean
/-- `CurveBounds` for lists with at most `n` places. -/
def ListsBounds (V : Dyn (List Bool) Arr Edit) (mem : Mem (List Bool) Arr Edit) (z : ℤ) (B D : ℝ) (nbits n : ℕ) (X U Q : ℝ) : Prop :=
  ∀ xs : Arr, xs.length ≤ n → Vals (z < ·) xs → ∀ adv : Adv Edit, (∀ seen, ListOk (z < ·) (adv seen)) →
    let run := fun w t => play V (listW n) adv t (V.start w xs).val xs []
    (∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B → 1 - (n : ℝ) ^ (-B) ≤ prob (tapes nbits) fun w => AllRight (listW n) (run w t)) ∧
    ∀ w ∈ tapes nbits, ((V.start w xs).cost : ℝ) ≤ D * X ∧
      ∀ t : ℕ, (∃ M : ℕ, (M : ℝ) ≤ D * X ∧ mem w xs ((run w t).map Done.op) M) ∧ (∀ x ∈ run w t, ∀ l r, x.op = .ask l r → (x.steps : ℝ) ≤ D * Q) ∧
        ∀ m : ℕ, (((editTimes (run w t)).take m).sum : ℝ) ≤ D * (X + m * U)
```

From `RangeLIS/Short/ShortListsPrompt.lean`:

```lean
/-- **The first `m` updates of a list take at most `D m U` steps together**, for every `m`, on every tape and against every adversary. -/
def ListsPrompt (V : Dyn (List Bool) Arr Edit) (z : ℤ) (D : ℝ) (nb n : ℕ) (U : ℝ) : Prop :=
  ∀ xs : Arr, xs.length ≤ n → Vals (z < ·) xs → ∀ adv : Adv Edit, (∀ seen, ListOk (z < ·) (adv seen)) → ∀ w ∈ tapes nb, ∀ t m : ℕ,
    (((editTimes (play V (listW n) adv t (V.start w xs).val xs [])).take m).sum : ℝ) ≤ D * (m * U)
```

From `RangeLIS/Short/ShortUniformMore.lean`:

```lean
/-- **cor:lists for thm:main.** -/
def ListsUniform (O : Nums → Outer) : Prop := ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B → ∃ (N : UConsts) (D : ℝ), let bits := fun n => tapeBits (N.b + N.q) (2 * slotN n)
  Chosen N (lessA a ε) ∧ ∀ n : ℕ, 2 ≤ n → (bits n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧ ∀ z : ℤ,
    ListsBounds (listOf (fun _ => padU O N) n z) (listMem (fun _ => padStoresU O N) n z) z B D (bits n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε)) ∧
    ListsPrompt (listOf (fun _ => padU O N) n z) z D (bits n) n ((n : ℝ) ^ a)
```

## Corollary 17.2 (`cor:lists`): `the_third_lists_uniform`

`RangeLIS/Short/ShortUniformThe.lean`.

```lean
theorem the_third_lists_uniform : ThirdListsUniform theOuter
```

From `RangeLIS/Short/ShortUniformMore.lean`:

```lean
/-- **cor:lists for cor:third.** -/
def ThirdListsUniform (O : Nums → Outer) : Prop := ∀ ε B : ℝ, 0 < ε → 1 ≤ B → ∃ (N : UConsts) (D : ℝ), let bits := fun n => tapeBits (N.b + N.q) (2 * slotN n)
  ∀ n : ℕ, 2 ≤ n → (bits n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧ ∀ z : ℤ,
    ListsBounds (listOf (fun _ => padU O N) n z) (listMem (fun _ => padStoresU O N) n z) z B D (bits n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ (1 / 3 : ℝ)) ((n : ℝ) ^ (1 / 3 + ε : ℝ)) ∧
    ListsPrompt (listOf (fun _ => padU O N) n z) z D (bits n) n ((n : ℝ) ^ (1 / 3 : ℝ))
```

## Corollary 17.2 (`cor:lists`): `the_above_lists_uniform`

`RangeLIS/Short/ShortUniformThe.lean`.

```lean
theorem the_above_lists_uniform : AboveListsUniform theOuter
```

From `RangeLIS/Short/ShortUniformMore.lean`:

```lean
/-- **cor:lists for thm:above-third**, `S` is an input. -/
def AboveListsUniform (O : Nums → Outer) : Prop := ∀ B : ℝ, 1 ≤ B → ∃ (b κB : ℕ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 6 → ∃ (N : UConsts) (κ : ℕ) (D : ℝ), N.b = b ∧ (κ : ℝ) ≤ κB / ε ∧
  ∀ n S : ℕ, 2 ≤ n → (n : ℝ) ^ (1 / 3 + ε) ≤ S → S ≤ n → let L := Real.logb 2 n ^ κ; let bits := uBits N (2 * slotN n) (lessS S (2 * slotN n))
    (bits : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧ ∀ z : ℤ,
      ListsBounds (listOf (fun m => givenU O N (lessS S m)) n z) (listMem (fun m => givenStores O N (lessS S m)) n z) z B D bits n (n * L) (S * L) (√((n : ℝ) / S) * L) ∧
      ListsPrompt (listOf (fun m => givenU O N (lessS S m)) n z) z D bits n (S * L)
```

## Corollary 17.3 (`cor:growth`): `the_grow_uniform`

`RangeLIS/Short/ShortUniformThe.lean`.

```lean
theorem the_grow_uniform : GrowUniform theOuter
```

From `RangeLIS/Curve/AGrowStatements.lean`:

```lean
/-- **The steps of a run on a list of any length**: every query keeps the bound for the number of places at its moment, and all updates together take at most `X` more than the sum of the bounds for the number of places at their moments. -/
structure Paid (X : ℝ) (FU FQ : ℕ → ℝ) (L : List (Done Arr Edit)) : Prop where
  asks : ∀ d ∈ L, ∀ l r, d.op = .ask l r → (d.steps : ℝ) ≤ FQ d.arr.length
  sum : psum (fun _ => true) (fun d => (d.steps : ℝ)) L ≤ X + psum (fun _ => true) (fun d => FU d.arr.length) L
```

From `RangeLIS/Curve/AGrowStatements.lean`:

```lean
/-- For lists with at most `n` places at the start and no bound later; `x`, `u`, `q` are the exponents of the bounds.  `M` random bits are at hand for `t` operations.  (Every first part of a run is a run with a smaller `t`.) -/
def GrowBounds (V : Dyn (List Bool) Arr Edit) (mem : Mem (List Bool) Arr Edit) (z : ℤ) (B D : ℝ) (n : ℕ) (x u q : ℝ) : Prop :=
  ∀ xs : Arr, xs.length ≤ n → Vals (z < ·) xs → ∀ adv : Adv Edit, (∀ seen, ListOk (z < ·) (adv seen)) → ∀ t M : ℕ, (t + 1) * (D * Real.logb 2 ((n + t : ℕ) : ℝ) ^ 6) ≤ M →
    let run := fun w => play V freeW adv t (V.start w xs).val xs []; let bound := fun (e : ℝ) (m : ℕ) => D * ((max n m : ℕ) : ℝ) ^ e
    ((t : ℝ) ≤ (n : ℝ) ^ B → 1 - (n : ℝ) ^ (-B) ≤ prob (tapes M) fun w => AllRight freeW (run w)) ∧
      ∀ w ∈ tapes M, ((V.start w xs).cost : ℝ) ≤ D * (n : ℝ) ^ x ∧ Paid (D * (n : ℝ) ^ x) (bound u) (bound q) (run w) ∧
        let qs := (run w).map Done.op; ∃ Z : ℕ, (Z : ℝ) ≤ bound x (dataOn freeW xs qs).length ∧ mem w xs qs Z
```

From `RangeLIS/Short/ShortUniformMore.lean`:

```lean
/-- **cor:growth.** -/
def GrowUniform (O : Nums → Outer) : Prop := ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B → ∃ (N : UConsts) (D : ℝ), Chosen N (lessA a ε) ∧
  ∀ n : ℕ, 2 ≤ n → ∀ z : ℤ, GrowBounds (growOf (fun _ => padU O N) (N.b + N.q) n z) (growMem (fun _ => padU O N) (fun _ => padStoresU O N) (N.b + N.q) n z) z B D n (1 + ε) a (Rates.curve a + ε)
```

## Section 18 (`sec:formal`): `the_cells_uniform`

`RangeLIS/Short/ShortUniformThe.lean`.

```lean
theorem the_cells_uniform : CellsUniform theOuter
```

From `RangeLIS/Curve/ETopStatements.lean`:

```lean
/-- `CurveBounds` for an array of `n` cells, each an integer or empty: the update `(p, c)` puts `c` into the cell `p` (`none` empties it); positions count from 0; all values that occur are above `b`.  `holds σ M`: at most `M` words in the state `σ` and at every moment of the next request (one word more for the reduction). -/
def CellBounds (V : Dyn (List Bool) Arr (ℕ × Option ℤ)) (holds : V.State → ℕ → Prop) (b : ℤ) (B D : ℝ) (nbits n : ℕ) (X U Q : ℝ) : Prop :=
  ∀ xs : Arr, xs.length = n → Vals (b < ·) xs → ∀ adv : Adv (ℕ × Option ℤ), (∀ seen, CellsOk (b < ·) n (adv seen)) →
    let run := fun w t => play V cellsW adv t (V.start w xs).val xs []
    (∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B → 1 - (n : ℝ) ^ (-B) ≤ prob (tapes nbits) fun w => AllRight cellsW (run w t)) ∧
    ∀ w ∈ tapes nbits, ((V.start w xs).cost : ℝ) ≤ D * X ∧
      ∀ t : ℕ, (∃ M : ℕ, (M : ℝ) ≤ D * X ∧ holds (cellState V adv t (V.start w xs).val xs []) M) ∧ (∀ x ∈ run w t, ∀ l r, x.op = .ask l r → (x.steps : ℝ) ≤ D * Q) ∧ ∀ m : ℕ, (((editTimes (run w t)).take m).sum : ℝ) ≤ D * (X + m * U)
```

From `RangeLIS/Short/ShortMoreCells.lean`:

```lean
/-- At every date at most `D X` words are stored, on every tape. -/
def CellMemory (St : Stored) (z : ℤ) (D : ℝ) (nbits n : ℕ) (X : ℝ) : Prop :=
  ∀ xs : Arr, xs.length = n → Vals (z < ·) xs → ∀ adv : Adv (ℕ × Option ℤ), (∀ seen, PaperText.XGap.CellsOk (z < ·) n (adv seen)) → ∀ w ∈ tapes nbits, ∀ t : ℕ,
    ∃ M : ℕ, (M : ℝ) ≤ D * X ∧ St w (arr (2 * n) (Curve.Top.flat z xs)) (PaperText.E.policy (downAdv z adv)) t M
```

From `RangeLIS/Short/ShortUniformMore.lean`:

```lean
/-- **Arrays with empty positions.** -/
def CellsUniform (O : Nums → Outer) : Prop := ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B → ∃ (N : UConsts) (D : ℝ), Chosen N a ∧ ∀ n : ℕ, 2 ≤ n →
  (uBits N (2 * n) (N.S (2 * n)) : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧ ∀ z : ℤ,
    CellBounds (botV (ofService (curveU O N)) z) (fun _ _ => True) z B D (uBits N (2 * n) (N.S (2 * n))) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε)) ∧
    CellMemory (curveStores O N) z D (uBits N (2 * n) (N.S (2 * n))) n ((n : ℝ) ^ (1 + ε))
```

## Section 18 (`sec:formal`): `the_sized_uniform`

`RangeLIS/Short/ShortSizeFinal.lean`.

```lean
/-- **thm:main with all sizes, for the one program `theCurve N`.**  What one step is: see `theCurve`; `L n` and `bins n` are logarithms and powers that count as one step wherever they are used (`COST_MODEL.md`, "The programs for the whole curve", last point). -/
theorem the_sized_uniform : CurveUniformSized theOuter allNum
```

From `RangeLIS/Short/ShortSize.lean`:

```lean
/-- The sizes for `a > 1/2`: `trade_sized` of paper 2 for one `n`. -/
def TradeSizes (K x a S n e : ℕ) : Prop := ∀ A : List ℤ, A.length = n → ∀ (bits : List Bool) (π : BelowHalf.Policy), π.Valid n → ∀ s : ℕ,
  let r := (tradeText K x a a S).reach π s ((tradeText K x a a S).start bits A).val []
  PaperText.Below.Trade.stateQ (PaperText.Below.Trade.leafN PaperText.Below.Trade.rowWords) PaperText.Below.Trade.lowWords PaperText.Below.Trade.highWords (((n : ℤ) + 2) ^ e) (2 ^ 9 * (K * PivotAlg.lg n ^ x * n)) r.1
```

From `RangeLIS/Short/ShortSizeRun.lean`:

```lean
/-- **What is said about the sizes**, for one `n` and the numbers `N`: (1) for **every** tape, all numbers of the file and of the frame; (2) with high probability all answers are right and `Live` holds after each operation. -/
def OuterSizes (O : Nums → Outer) (Live : OuterProp O) (N : Nums) (b n : ℕ) (cap : Caps) (B : ℝ) (e : ℕ) : Prop :=
  let S := frameService (O N).maker b cap
  ∀ (A : ℕ → ℤ) (adv : Adversary), (∀ seen, (adv seen).In n) →
    let after := fun w t => (S.reach (policy adv) t (S.start w (arr n A)).val []).1
    (∀ w t, Size.FrameIn ((n + t + 2) ^ e) (after w t)) ∧
    ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B → 1 - (n : ℝ) ^ (-B) ≤ prob (tapes (tapeBits b n)) fun w =>
      AllRight (PaperText.E.play S adv t (S.start w (arr n A)).val A []) ∧ ∀ s ≤ t, ∃ σ : (O N).State, (after w s).2.live = some σ ∧ Live N n ((n + s + 2) ^ e) σ
```

From `RangeLIS/Short/ShortSizeUniform.lean`:

```lean
/-- The numbers of the start. -/
def SetupIn (M : ℕ) (κ : Setup) : Prop := (κ.n ≤ M ∧ κ.S ≤ M ∧ κ.g ≤ M) ∧ capsN M κ.cap
```

From `RangeLIS/Short/ShortSizeUniform.lean`:

```lean
/-- **The sizes for `curveU`**, for one `n ≥ n₀`. -/
def UniformSizes (O : Nums → Outer) (Live : OuterProp O) (N : UConsts) (a B : ℝ) (n e : ℕ) : Prop :=
  let κ := (curveT N n).val
  let S := N.S n
  SetupIn ((n + 2) ^ (N.C + N.k + 7)) κ ∧
  (∀ (w : List Bool) (A : ℕ → ℤ) (π : BelowHalf.Policy) (t : ℕ), ((curveU O N).reach π t ((curveU O N).start w (arr n A)).val []).1 = ⟨κ, ((runU O N κ).reach π t ((runU O N κ).start w (arr n A)).val []).1⟩) ∧
  (a ≤ 1 / 2 → κ.g = gOf (1 / N.r) n ∧ runU O N κ = frameService (O ⟨S, κ.g, 2 * N.r⟩).maker N.b κ.cap ∧ OuterSizes O Live ⟨S, κ.g, 2 * N.r⟩ N.b n κ.cap B e) ∧
  (1 / 2 < a → runU O N κ = tradeText N.K N.x N.q N.q S ∧ TradeSizes N.K N.x N.q S n e)
```

From `RangeLIS/Short/ShortSizeUniform.lean`:

```lean
/-- **thm:main for one program, with the sizes.** -/
def CurveUniformSized (O : Nums → Outer) (Live : OuterProp O) : Prop := ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B → ∃ (N : UConsts) (D : ℝ) (e : ℕ),
  (a ≤ 1 / 2 → ∀ n : ℕ, 2 ≤ n → N.n₀ ≤ n → N.S n ^ 2 ≤ n) ∧ (1 / 2 < a → ∀ n : ℕ, 2 ≤ n → N.n₀ ≤ n → n < N.S n ^ 2) ∧ ∀ n : ℕ, 2 ≤ n →
    ((uBits N n (N.S n) : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
      SharpBounds (curveU O N) (curveStores O N) B D (uBits N n (N.S n)) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε))) ∧
    (N.n₀ ≤ n → UniformSizes O Live N a B n e)
```
