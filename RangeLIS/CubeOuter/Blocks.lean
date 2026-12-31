module

public import RangeLIS.CubeBlock.Programs
public import DynLIS.Cube.Model

/-!
# Outer half of the `Õ(n^(1/3))` algorithm: contracts of the windows, of a block, and of the chain of blocks

Continues `CubeOuter/Programs.lean`; the same remarks hold. **This file is not a result.**

**One number `n` bounds everything**: the cells of the array, the width of a block, and the absolute value of every value ever stored. All
costs are polylogarithmic in it. The records of operations and the invariants may depend on `n`, `T`, `M`, `R`, `c`, `l`, `r`; the `Price` may
not. So a part proves `∃ P, ∀ T n l r …, SomethingGood (ops …) (inv …) P …`. The hypotheses `Small` (values and width at most `n`), `Low`
(height of a window) and `Fit` (one value) are those of `CubeBlock/Programs.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS CubeBlock

/-- What a stored part of a window is about: the window, its row values, the profile that enters, the points now, the pivots. -/
structure Sit where
  w : Win
  V : Finset ℤ
  D : ℤ → ℤ
  X : Grid
  ps : List Point
  age : ℕ

/-- The profile changes from `D` to `D'`, up or down, on the interval `I`; `hi` is the larger one. -/
def Moves (D D' hi : ℤ → ℤ) (I : Jump) : Prop :=
  IsProfile D ∧ IsProfile D' ∧ ((Raised D D' (some I) ∧ hi = D') ∨ (Raised D' D (some I) ∧ hi = D))

/-- A point appears (`add`) or disappears; `lo` and `hi` are the points without and with it. -/
def Step (add : Bool) (X X' lo hi : Grid) (z : Point) (l r : ℤ) : Prop :=
  Grew lo hi z l r ∧ lo = (if add then X else X') ∧ hi = (if add then X' else X)

/-! ### Parts 3 and 4: one kept layer, and one short window -/

/-- `ρ` is what a local event reports, `α` what a probe returns. -/
structure PartOps (π ρ α : Type) where
  build : (ℤ → Run ℤ) → Win → List Point → List ℤ → List Point → Run π
  probe : (ℤ → Run ℤ) → π → ℤ → Run α
  /-- reads the larger profile and the new one -/
  shift : (ℤ → Run ℤ) → (ℤ → Run ℤ) → Jump → π → Run π
  admit : (ℤ → Run ℤ) → ℤ → π → Run π
  event : (ℤ → Run ℤ) → Point → Bool → π → Run (π × π × ρ)

/-- The common part of both contracts. The state depends on the points of its window only: apply `Face*.lean` to `w.pts X`, not to `X`. -/
def PartGood {π ρ α : Type} (O : PartOps π ρ α) (inv : π → Sit → Prop) (Pre : Win → Grid → List Point → Prop)
    (Probe : Sit → ℤ → α → Prop) (Report : Sit → Grid → Grid → ρ → Prop) (P : Price) (T n : ℕ) (l r : ℤ) : Prop := 1 ≤ T →
  (∀ (w : Win) (Y : Grid) (D : ℤ → ℤ) (d : ℤ → Run ℤ) (κ : ℕ) (vals : List ℤ) (ps : List Point),
    Sorted Y → Small n l r Y → Low T w Y l r → IsProfile D → Reads D d κ → Pre w Y ps → (w.pts Y l r).length ≤ n → vals.Pairwise (· < ·) →
    (∀ v, v ∈ vals ↔ v ∈ (w.pts Y l r).map Prod.snd) → let out := O.build d w (w.pts Y l r) vals ps
    inv out.val ⟨w, vals.toFinset, D, Y, ps, 0⟩ ∧
      out.cost ≤ P.unit n κ * ((w.pts Y l r).length + T + (ps.length + 1) * (1 + 2 ^ w.k))) ∧
  ∀ (s : π) (σ : Sit) (κ : ℕ), inv s σ →
    (∀ X', Sorted X' → σ.w.pts X' l r = σ.w.pts σ.X l r → inv s { σ with X := X' }) ∧
    (∀ d j, Reads σ.D d κ → σ.w.Covers j j → Probe σ j (O.probe d s j).val ∧ (O.probe d s j).cost ≤ P.unit n κ) ∧
    (∀ D' hi I, Moves σ.D D' hi I →
      (¬ σ.w.Holds I.first → (∀ b ∈ I.stop, ¬ σ.w.Holds b) → inv s { σ with D := D' }) ∧
      ∀ dhi dnew, Reads hi dhi κ → Reads D' dnew κ → let out := O.shift dhi dnew I s
        inv out.val { σ with D := D' } ∧ out.cost ≤ P.unit n κ) ∧
    (∀ d y, Reads σ.D d κ → σ.age < T → σ.w.Holds y → Fit n y → let out := O.admit d y s
      inv out.val { σ with V := insert y σ.V, age := σ.age + 1 } ∧ out.cost ≤ P.unit n κ * (T + 1)) ∧
    ∀ d X' lo hi z add, Reads σ.D d κ → σ.age < T → σ.w.Holds z.2 → Fit n z.2 → z.2 ∈ σ.V → Step add σ.X X' lo hi z l r →
      let out := O.event d z add s
      inv out.val.1 σ ∧ inv out.val.2.1 { σ with X := X', age := σ.age + 1 } ∧ Report σ lo hi out.val.2.2 ∧
      out.cost ≤ P.unit n κ * (T + (σ.ps.length + 1) * (1 + 2 ^ σ.w.k))

/-- A probe of a layer: the best term over its pivots and rows, both extreme rows of the best terms, and one best pivot with its
weight. It is a true lower bound, and it is not below any threshold `i` that has a best chain through a pivot of the layer.
(The threshold `i = j` is left to the caller.) -/
def LayerProbe (l r : ℤ) (σ : Sit) (j : ℤ) (o : Option (Found × ℕ × ℤ)) : Prop :=
  (∀ f t W, o = some (f, t, W) → f.lo ≤ f.hi ∧ f.hi ≤ j ∧ f.value ≤ entry σ.D σ.X l f.lo (r, j) ∧
    f.value ≤ entry σ.D σ.X l f.hi (r, j) ∧
    ∃ p, σ.ps[t]? = some p ∧ p.2 ≤ j ∧ IsBest σ.w.a σ.D σ.X l p W ∧ W + score σ.X p (r, j) = f.value) ∧
  ∀ i, σ.w.Covers i j → (∃ p ∈ σ.ps, i ≤ p.2 ∧ p.2 ≤ j ∧ route σ.X (l, i) (r, j) p = score σ.X (l, i) (r, j)) →
    ∃ f t W, o = some (f, t, W) ∧ entry σ.D σ.X l i (r, j) ≤ f.value ∧
      (entry σ.D σ.X l i (r, j) = f.value → i ≤ f.hi ∧ ∀ v ∈ σ.V, i < v → f.lo < v)

/-- Part 3. `half` reads the second half of a pivot; the report has the columns at which each second half grew. -/
def LongGood {π : Type} (O : PartOps π (Array (Option Jump)) (Option (Found × ℕ × ℤ))) (half : π → ℕ → ℤ → Run ℤ)
    (inv : π → Sit → Prop) (P : Price) (T n : ℕ) (l r : ℤ) : Prop :=
  PartGood O inv (fun w Y ps => Stairs ps ∧ ∀ p ∈ ps, p ∈ w.pts Y l r) (LayerProbe l r)
    (fun σ lo hi gs => gs.size = σ.ps.length ∧ ∀ (t : ℕ) p o, σ.ps[t]? = some p → gs[t]? = some o →
      ∀ j ≥ p.2, σ.w.Covers p.2 j → score hi p (r, j) = score lo p (r, j) + bump o j) P T n l r ∧
  ∀ s σ, inv s σ → HasRows σ.V (σ.w.pts σ.X l r) l r ∧ ∀ (t : ℕ) p, σ.ps[t]? = some p → ∀ j ≥ p.2, σ.w.Covers p.2 j →
    (half s t j).val = score σ.X p (r, j) ∧ (half s t j).cost ≤ P.unit n 0

/-- Part 3: a layer also gives the points of its pivots; the probe of a block needs them for its `Tip` (`Calm*.lean`). -/
def PivotReads {π : Type} (pivot : π → ℕ → Run Point) (inv : π → Sit → Prop) (P : Price) (n : ℕ) : Prop :=
  ∀ s σ, inv s σ → ∀ (t : ℕ) p, σ.ps[t]? = some p → (pivot s t).val = p ∧ (pivot s t).cost ≤ P.unit n 0

/-- Part 4. -/
def ShortPartGood {π : Type} (O : PartOps π (List Band) Found) (inv : π → Sit → Prop) (P : Price) (T n : ℕ) (l r : ℤ) : Prop :=
  PartGood O inv (fun w _ ps => w.k = 0 ∧ ps = [])
    (fun σ j f => Ends σ.w.a σ.V σ.D σ.X l (r, j) f)
    (fun σ lo hi bs => IsBands σ.w lo hi l r bs ∧ bs.length ≤ P.unit n 0 * T) P T n l r

/-! ### Parts 5 and 6: a block -/

/-- Search in the set `S` of the values that are present: the first one with a property that stays true. -/
abbrev Finder := (ℤ → Run Bool) → Run (Option ℤ)

def Finds (S : Finset ℤ) (find : Finder) (κ : ℕ) : Prop :=
  ∀ (p : ℤ → Prop) (d : ℤ → Run Bool) (q : ℕ), (∀ s ∈ S, ((d s).val = true ↔ p s) ∧ (d s).cost ≤ q) →
    (∀ s ∈ S, ∀ s' ∈ S, s ≤ s' → p s → p s') → (find d).cost ≤ κ * (q + 1) ∧
    match (find d).val with
    | none => ∀ s ∈ S, ¬ p s
    | some s => s ∈ S ∧ p s ∧ ∀ s' ∈ S, p s' → s ≤ s'

/-- What a block stores for one window: the short window if `k = 0`, and one layer for each repetition. -/
structure Room (π τ : Type) where
  win : Win
  short : Option τ
  layers : List π

/-- The rooms of a block, found by a column and replaced one at a time. -/
structure TableOps (β π τ : Type) where
  build : List (Room π τ) → Run β
  near : β → ℤ → Run (List (Room π τ))
  put : β → Room π τ → Run β

def TableGood {β π τ : Type} (O : TableOps β π τ) (inv : β → List (Room π τ) → Prop) (P : Price) (T M : ℕ) (l r : ℤ) : Prop :=
  ∀ (Y : Grid) (rs : List (Room π τ)), Sorted Y → 1 ≤ T → T ≤ M → l ≤ r → (r - l).toNat ≤ M → (rs.map Room.win).Nodup →
    (rs.map Room.win).toFinset = winsOf T M Y l r →
    (inv (O.build rs).val rs ∧ (O.build rs).cost ≤ P.unit M 0 * (rs.length + 1)) ∧ ∀ s, inv s rs →
      (∀ j, (O.near s j).val.Nodup ∧ (∀ ρ, ρ ∈ (O.near s j).val ↔ ρ ∈ rs ∧ ρ.win.Covers j j) ∧
        (O.near s j).val.length ≤ 3 * lg M ∧ (O.near s j).cost ≤ P.unit M 0) ∧
      ∀ ρ' : Room π τ, ρ'.win ∈ rs.map Room.win →
        inv (O.put s ρ').val (rs.map fun ρ => if ρ.win = ρ'.win then ρ' else ρ) ∧ (O.put s ρ').cost ≤ P.unit M 0

/-- `ps` is layer `q` of the window, sorted by `(value, −position)`; this determines the list. -/
def Listed {M R : ℕ} (w : Win) (Y : Grid) (l r : ℤ) (T c : ℕ) (ω : Tape (Shared.Scale M) R) (q : Fin R) (ps : List Point) : Prop :=
  ps.Nodup ∧ (∀ p, p ∈ ps ↔ p ∈ w.pivots Y l r T c ω q) ∧ ps.Pairwise fun p p' => p.2 < p'.2 ∨ (p.2 = p'.2 ∧ p'.1 < p.1)

/-- All rooms are right. Parts 5 and 6 share this invariant, so it is fixed here. -/
def Rooms {π τ : Type} {M R : ℕ} (long : π → Sit → Prop) (short : τ → Sit → Prop) (T c : ℕ) (l r : ℤ) (ω : Tape (Shared.Scale M) R)
    (rs : List (Room π τ)) (Y : Grid) (V : Finset ℤ) (D : ℤ → ℤ) (X : Grid) (age : ℕ) : Prop :=
  (Sorted Y ∧ Sorted X ∧ IsProfile D ∧ HasRows V X l r ∧ HasRows V Y l r) ∧
  (rs.map Room.win).Nodup ∧ (rs.map Room.win).toFinset = winsOf T M Y l r ∧ ∀ ρ ∈ rs, let U := V.filter fun v => ρ.win.Holds v
    (ρ.win.k = 0 → ∃ s ∈ ρ.short, ∃ a ≤ age, short s ⟨ρ.win, U, D, X, [], a⟩) ∧ ρ.layers.length = R ∧
    ∀ (q : Fin R) s, ρ.layers[q.val]? = some s → ∃ ps, Listed ρ.win Y l r T c ω q ps ∧ ∃ a ≤ age, long s ⟨ρ.win, U, D, X, ps, a⟩

/-- A pivot on a best chain: number `t` of the layer `q` of `win`, with its point and its weight. -/
structure Tip where
  win : Win
  q : ℕ
  t : ℕ
  p : Point
  W : ℤ

/-- The tip is right; and if there is none, then no pivot is on a best chain (so a short window is responsible). -/
def TipOk {M R : ℕ} (T c : ℕ) (l r : ℤ) (ω : Tape (Shared.Scale M) R) (Y : Grid) (D : ℤ → ℤ) (X : Grid) (j v : ℤ) (o : Option Tip) : Prop :=
  (∀ u ∈ o, u.win ∈ winsOf T M Y l r ∧ u.win.Covers u.p.2 j ∧ u.p.2 ≤ j ∧
    (∃ (q : Fin R) (ps : List Point), u.q = q ∧ Listed u.win Y l r T c ω q ps ∧ ps[u.t]? = some u.p) ∧
    IsBest none D X l u.p u.W ∧ u.W + score X u.p (r, j) = v) ∧
  (o = none → ∀ i, Winner none D X l (r, j) i → ∀ w ∈ winsOf T M Y l r, w.Covers i j → ∀ q, ∀ p ∈ w.pivots Y l r T c ω q,
    i ≤ p.2 → p.2 ≤ j → route X (l, i) (r, j) p ≠ score X (l, i) (r, j))

structure BlockOps (β : Type) (M R : ℕ) where
  build : Tape (Shared.Scale M) R → (ℤ → Run ℤ) → List Point → Run β
  probe : β → (ℤ → Run ℤ) → ℤ → Run (Found × Option Tip)
  /-- the larger and the new profile -/
  external : β → Finder → (ℤ → Run ℤ) → (ℤ → Run ℤ) → Jump → Run (β × Option Jump)
  event : β → Finder → (ℤ → Run ℤ) → Point → Bool → Run (β × Option Jump)

/-- `inv ω s Y V D X age`: the block was built from the points `Y`, and is right for the profile `D` and the points `X`. -/
abbrev BlockInv (β : Type) (M R : ℕ) := Tape (Shared.Scale M) R → β → Grid → Finset ℤ → (ℤ → ℤ) → Grid → ℕ → Prop

/-- The invariant for which parts 5 and 6 prove their contracts; `table`, `long`, `short` come from `TableGood`, `LongGood`, `ShortPartGood`. -/
def blockInv {β π τ : Type} {M R : ℕ} (table : β → List (Room π τ) → Prop) (long : π → Sit → Prop) (short : τ → Sit → Prop) (T c : ℕ)
    (l r : ℤ) : BlockInv β M R := fun ω s Y V D X age => ∃ rs, table s rs ∧ Rooms long short T c l r ω rs Y V D X age

/-- Part 5: build, probe, and a change of the profile that enters. What leaves goes up or down by one on the reported interval.
The factor `κ + 1` more is for the searches: `find` pays `κ` for each test, and a test reads `D` (`Event*.lean`). -/
def BlockCalm {β : Type} {M R : ℕ} (O : BlockOps β M R) (inv : BlockInv β M R) (P : Price) (T c n : ℕ) (l r : ℤ) : Prop :=
  1 ≤ T → T ≤ M → M ≤ n → l ≤ r → (r - l).toNat ≤ M → ∀ (ω : Tape (Shared.Scale M) R) (κ : ℕ),
  (∀ (Y : Grid) (D : ℤ → ℤ) d, Sorted Y → Small n l r Y → IsProfile D → Reads D d κ →
    let out := O.build ω d (Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r))
    (∃ V, inv ω out.val Y V D Y 0) ∧ out.cost ≤ P.unit n κ * (R + 1) * (c + 1) * (M + 1)) ∧
  ∀ s Y V D X age, inv ω s Y V D X age →
    (∀ X', Sorted X' → (∀ z, l < z.1 → z.1 ≤ r → (z ∈ X' ↔ z ∈ X)) → inv ω s Y V D X' age) ∧
    (∀ d j, Reads D d κ → Covered T M c X Y l r ω → let out := O.probe s d j
      Ends none V D X l (r, j) out.val.1 ∧ TipOk T c l r ω Y D X j out.val.1.value out.val.2 ∧ out.cost ≤ P.unit n κ * (R + 1)) ∧
    ∀ D' hi I S find dhi dnew, Moves D D' hi I → Reads hi dhi κ → Reads D' dnew κ → Keys S D D' X X l r → Finds S find κ →
      Covered T M c X Y l r ω → let out := O.external s find dhi dnew I
      inv ω out.val.1 Y V D' X age ∧ out.cost ≤ P.unit n κ * (κ + 1) * (R + 1) ∧
      ∀ g g' : ℤ → ℤ, (∀ j, IsBest none D X l (r, j) (g j) ∧ IsBest none D' X l (r, j) (g' j)) →
        (hi = D' → Raised g g' out.val.2) ∧ (hi = D → Raised g' g out.val.2)

/-- Part 6: a point of the strip appears or disappears. -/
def BlockEvent {β : Type} {M R : ℕ} (O : BlockOps β M R) (inv : BlockInv β M R) (P : Price) (T c n : ℕ) (l r : ℤ) : Prop :=
  1 ≤ T → T ≤ M → M ≤ n → l ≤ r → (r - l).toNat ≤ M → ∀ (ω : Tape (Shared.Scale M) R) (κ : ℕ) s Y V D X age, inv ω s Y V D X age →
    ∀ X' lo up z add S find d, Step add X X' lo up z l r → Fit n z.2 → Reads D d κ → Keys S D D X X' l r → Finds S find κ → age + 2 ≤ T →
      Covered T M c X Y l r ω → Covered T M c X' Y l r ω → let out := O.event s find d z add
      (∃ V', V ⊆ V' ∧ inv ω out.val.1 Y V' D X' (age + 2)) ∧ out.cost ≤ P.unit n κ * (κ + 1) * (R + 1) ^ 2 * (c + 1) * (T + M / T) ∧
      ∀ g g' : ℤ → ℤ, (∀ j, IsBest none D lo l (r, j) (g j) ∧ IsBest none D up l (r, j) (g' j)) → Raised g g' out.val.2

/-! ### Parts 7 and 8: the chain of blocks, and the final theorem -/

/-- All values of the array and of all assignments that the adversary may ever choose are between `-B` and `B`. -/
def Within (B : ℕ) (adv : Adversary) (a₀ : Arr) : Prop := (∀ v ∈ vals a₀, |v| ≤ B) ∧ ∀ h, |(adv h).2| ≤ B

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

/-- Part 7. On every tape that supports the history all answers are right, and the steps are bounded for every number of assignments. -/
def ChainGood {γ : Type} {M R : ℕ} (O : ChainOps γ M R) (P : Price) (T c : ℕ) : Prop :=
  ∀ (adv : Adversary) (a₀ : Arr) (s B : ℕ) (ω : Tape (Shared.Scale M) R), 5 ≤ T → T ≤ M → 1 ≤ c → Within B adv a₀ →
    Fixed.Supports T c a₀.length (Fixed.history adv a₀ [] s) ω → let N := a₀.length; let n := N + M + B + 3
    (O.start B ω a₀).cost ≤ P.unit n 0 * (R + 1) * (c + 1) * (N + M) ∧
    (play O adv ω s (O.start B ω a₀).val []).1 = truth adv a₀ [] s ∧
    (play O adv ω s (O.start B ω a₀).val []).2 ≤ P.unit n 0 * (R + 1) ^ 2 * (c + 1) * (s * (T + N / M + M / T + 1))

/-- About the cube root. -/
def side (n : ℕ) : ℕ := max 5 (Nat.findGreatest (fun t => t ^ 3 ≤ n) n + 1)

end DynLIS.CubeOuter
