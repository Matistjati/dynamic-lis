import RangeLIS.PaperText.ASwitch
import RangeLIS.PaperText.CLayer

/-! # Time, 1: one stored switch tree

`Tab` says what a tree is about: a finite set of rows with keys, the first feasible column of each row, the number of columns, the values. `Tr` is what is
stored: the rows in an array, sorted by their keys, the first feasible columns in an array, and the switch tree of `lem:switch` (`A*.lean`). `IsTr` is the
invariant "the stored tree is the one of the present values". The programs are counted (`Steps`, `RangeLIS/CostModel.lean`): `buildT`, `askT` (one column), and
`repairT`: a list of keys is given such that every seam has one of them between its rows; each key is looked up by binary search, and then the tree
is repaired by the program of `lem:switch`. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {ι : Type}

/-- Rows `Rs` in the order of `κ`; row `x` is feasible for the columns `j` with `jo x ≤ j < N`; its value there is `v x j`. -/
structure Tab (ι : Type) where
  Rs : Finset ι
  κ : ι → ℕ
  jo : ι → ℕ
  N : ℕ
  v : ι → ℕ → ℤ

/-- The same with other values. -/
def Tab.upd (A : Tab ι) (v' : ι → ℕ → ℤ) : Tab ι := { A with v := v' }

/-- The setting of `lem:switch`: the first feasible column does not decrease, and (eq:crossing). -/
structure Tab.Ok (A : Tab ι) : Prop where
  inj : ∀ x ∈ A.Rs, ∀ y ∈ A.Rs, A.κ x = A.κ y → x = y
  mono : ∀ x ∈ A.Rs, ∀ y ∈ A.Rs, A.κ x ≤ A.κ y → A.jo x ≤ A.jo y
  cross : ∀ x ∈ A.Rs, ∀ y ∈ A.Rs, A.κ x < A.κ y → ∀ j j', j < j' → j' < A.N → A.jo y ≤ j → A.v x j' + A.v y j ≤ A.v x j + A.v y j'

/-- A stored tree: the rows, their first feasible columns, the switches. -/
structure Tr (ι : Type) where
  R : Array ι
  J : Array ℕ
  t : Switch.SwT

variable [Inhabited ι]

/-- The two arrays are those of the table. -/
structure Rows (A : Tab ι) (R : Array ι) (J : Array ℕ) : Prop where
  sorted : ∀ i j, i < j → j < R.size → A.κ R[i]! < A.κ R[j]!
  set : ∀ x, x ∈ A.Rs ↔ ∃ i < R.size, R[i]! = x
  J : ∀ i < R.size, J[i]! = A.jo R[i]!

/-- **The invariant: the stored tree is a switch tree for the values of the table.** -/
structure IsTr (A : Tab ι) (lam : ℕ) (T : Tr ι) : Prop where
  rows : Rows A T.R T.J
  sw : Switch.IsTree T.R.size A.N (fun i => T.J[i]!) (fun i j => A.v T.R[i]! j) (fun _ => 0) lam T.t

/-- `ev i j` computes the value of row number `i` at column `j` in at most `τ` steps, if it is feasible. -/
def EvOk (A : Tab ι) (R : Array ι) (ev : ℕ → ℕ → Steps ℤ) (τ : ℕ) : Prop :=
  ∀ i < R.size, ∀ j < A.N, A.jo R[i]! ≤ j → (ev i j).val = A.v R[i]! j ∧ (ev i j).cost ≤ τ

variable {A : Tab ι} {R : Array ι} {J : Array ℕ} {T : Tr ι} {ev : ℕ → ℕ → Steps ℤ} {τ lam : ℕ}

theorem Rows.mem (h : Rows A R J) {i : ℕ} (hi : i < R.size) : R[i]! ∈ A.Rs := (h.set _).2 ⟨i, hi, rfl⟩

theorem Rows.le (h : Rows A R J) {i j : ℕ} (hij : i ≤ j) (hj : j < R.size) : A.κ R[i]! ≤ A.κ R[j]! := by
  rcases hij.eq_or_lt with e | e
  · rw [e]
  · exact (h.sorted i j e hj).le

theorem Rows.lt_iff (h : Rows A R J) {i j : ℕ} (hi : i < R.size) (hj : j < R.size) : A.κ R[i]! < A.κ R[j]! ↔ i < j :=
  ⟨fun h1 => by by_contra h2; exact absurd (h.le (not_lt.1 h2) hi) (by omega), fun h1 => h.sorted i j h1 hj⟩

/-- The rows numbered `0, …, m-1` are in the setting of `lem:switch`. -/
theorem Rows.data (h : Rows A R J) (ok : A.Ok) (hev : EvOk A R ev τ) :
    Switch.Data R.size A.N (fun i => J[i]!) (fun i j => A.v R[i]! j) (fun _ => 0) ev τ where
  mono i i' h1 h2 := by
    rw [h.J i (by omega), h.J i' h2]
    exact ok.mono _ (h.mem (by omega)) _ (h.mem h2) (h.le h1 h2)
  cross := by
    refine ⟨fun i i' j j' h1 h2 h3 h4 => ⟨⟨h3.1, ?_, h4.2.2⟩, h4.1, h4.2.1.trans h2.le, h3.2.2⟩, fun i i' j j' h1 h2 h3 h4 => ?_⟩
    · have := h4.2.1
      rw [h.J i' h4.1] at this; rw [h.J i h3.1]
      exact (ok.mono _ (h.mem h3.1) _ (h.mem h4.1) (h.le h1.le h4.1)).trans this
    · have := h4.2.1; rw [h.J i' h4.1] at this
      exact ok.cross _ (h.mem h3.1) _ (h.mem h4.1) (h.sorted i i' h1 h4.1) j j' h2 h3.2.2 this
  value i j h1 h2 h3 := by
    rw [h.J i h1] at h2
    simpa using hev i h1 j h3 h2

/-! ## Build -/

/-- "The tree is built from the leaves upwards." -/
def buildT (N : ℕ) (ev : ℕ → ℕ → Steps ℤ) (R : Array ι) (J : Array ℕ) : Steps (Tr ι) := do
  tick
  let t ← Switch.build (fun i => J[i]!) N ev 0 (R.size - 1)
  return ⟨R, J, t⟩

/-- `lem:switch`, the build, for a table. -/
theorem buildT_spec (h : Rows A R J) (ok : A.Ok) (hev : EvOk A R ev τ) (hl : 1 ≤ lam) (h1 : R.size ≤ 2 ^ lam) (h2 : A.N ≤ 2 ^ lam) :
    (buildT A.N ev R J).val.R = R ∧ IsTr A lam (buildT A.N ev R J).val ∧ (buildT A.N ev R J).cost ≤ 41 * (R.size * (lam * (lam + τ))) + 2 := by
  refine ⟨rfl, ?_⟩
  rcases Nat.eq_zero_or_pos R.size with h0 | h0
  · have e : Switch.build (fun i => J[i]!) A.N ev 0 (R.size - 1) = (do tick; return Switch.SwT.leaf) := by
      rw [h0, Switch.build]; simp
    constructor
    · refine ⟨h, ?_⟩
      simp only [buildT, val_bind, val_pure, e]
      exact ⟨by simp [Switch.SwT.Good, h0], Nat.zero_le _⟩
    · simp only [buildT, cost_bind, cost_tick, cost_pure, e]; omega
  · obtain ⟨c1, c2⟩ := lem_switch_build (h.data ok hev) h0 hl h1 h2
    refine ⟨⟨h, c1⟩, ?_⟩
    simp only [buildT, cost_bind, cost_tick, cost_pure]; omega

/-! ## One column -/

/-- The best feasible rows of the table at column `j`. -/
def Tab.Best (A : Tab ι) (j : ℕ) (x : ι) : Prop := BestIn (A.Rs.filter fun x => A.jo x ≤ j) (fun x => A.v x j) x

/-- What a search at column `j` returns: nothing, if no row is feasible, otherwise the largest value and the least (`st = true`) or the greatest best row. -/
def IsAns (A : Tab ι) (st : Bool) (j : ℕ) : Option (ℤ × ι) → Prop
  | none => ∀ x ∈ A.Rs, ¬ A.jo x ≤ j
  | some (v, x) => A.Best j x ∧ v = A.v x j ∧ ∀ y, A.Best j y → if st then A.κ x ≤ A.κ y else A.κ y ≤ A.κ x

/-- Two tests one after the other are one test. A cell is read only after its number has been compared with the size. -/
theorem ite_nest {α : Sort*} {p q : Prop} [Decidable p] [Decidable q] (x y : α) : (if p then (if q then x else y) else y) = if p ∧ q then x else y := by
  by_cases h1 : p <;> by_cases h2 : q <;> simp [h1, h2]

/-- The search in a stored tree at column `j`: the value and the number of the row. -/
def askT (ev : ℕ → ℕ → Steps ℤ) (st : Bool) (T : Tr ι) (j : ℕ) : Steps (Option (ℤ × ℕ)) := do
  tick
  if 0 < T.R.size then
    if T.J[0]! ≤ j then
      let x ← Switch.ask ev st T.t 0 (T.R.size - 1) j
      return some x
    else return none
  else return none

/-- The row that belongs to a number. -/
def rowOf (R : Array ι) : Option (ℤ × ℕ) → Option (ℤ × ι) := Option.map fun x => (x.1, R[x.2]!)

/-- `lem:switch`, one column, for a table. -/
theorem askT_spec (h : IsTr A lam T) (ok : A.Ok) (hev : EvOk A T.R ev τ) (hl : 1 ≤ lam) {j : ℕ} (hj : j < A.N) (st : Bool) :
    IsAns A st j (rowOf T.R (askT ev st T j).val) ∧ (∀ x ∈ (askT ev st T j).val, x.2 < T.R.size) ∧ (askT ev st T j).cost ≤ 3 * (lam + τ) + 1 := by
  have r := h.rows
  by_cases h0 : 0 < T.R.size ∧ T.J[0]! ≤ j
  · obtain ⟨c1, c2, c3⟩ := lem_switch_column (r.data ok hev) hl h.sw j ⟨0, h0.1, h0.2, hj⟩
    have ev' : (askT ev st T j).val = some (Switch.ask ev st T.t 0 (T.R.size - 1) j).val := by unfold askT; rw [ite_nest]; simp [h0]
    have ec : (askT ev st T j).cost = 1 + (Switch.ask ev st T.t 0 (T.R.size - 1) j).cost := by unfold askT; rw [ite_nest]; simp [h0]
    -- best rows by numbers and by names
    have b : ∀ i, RangeLIS.PaperText.IsBest (feas T.R.size A.N fun i => T.J[i]!) (fun i j => A.v T.R[i]! j) (fun _ => 0) j i → i < T.R.size ∧ A.Best j T.R[i]! := by
      rintro i ⟨⟨b1, b2, -⟩, b3⟩
      dsimp only at b2; rw [r.J i b1] at b2
      refine ⟨b1, mem_filter.2 ⟨r.mem b1, b2⟩, fun y hy => ?_⟩
      obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
      obtain ⟨k, hk, rfl⟩ := (r.set y).1 hy1
      have := b3 k ⟨hk, by dsimp only; rw [r.J k hk]; exact hy2, hj⟩
      simpa using this
    have b' : ∀ y, A.Best j y → ∃ k, T.R[k]! = y ∧ k < T.R.size ∧
        RangeLIS.PaperText.IsBest (feas T.R.size A.N fun i => T.J[i]!) (fun i j => A.v T.R[i]! j) (fun _ => 0) j k := by
      rintro y ⟨hy, hy'⟩
      obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
      obtain ⟨k, hk, rfl⟩ := (r.set y).1 hy1
      refine ⟨k, rfl, hk, ⟨hk, by dsimp only; rw [r.J k hk]; exact hy2, hj⟩, ?_⟩
      rintro i ⟨b1, b2, -⟩
      dsimp only at b2; rw [r.J i b1] at b2
      have := hy' _ (mem_filter.2 ⟨r.mem b1, b2⟩)
      simpa using this
    have key : RangeLIS.PaperText.IsBest (feas T.R.size A.N fun i => T.J[i]!) (fun i j => A.v T.R[i]! j) (fun _ => 0) j (Switch.ask ev st T.t 0 (T.R.size - 1) j).val.2 := by
      cases st <;> [exact c2.1; exact c1.1]
    refine ⟨?_, ?_, by rw [ec]; have := (c3 st).2; omega⟩
    · rw [ev']
      refine ⟨(b _ key).2, ?_, fun y hy => ?_⟩
      · rw [(c3 st).1, key.maxAt_eq]; simp
      · obtain ⟨k, rfl, k1, k2⟩ := b' y hy
        cases st
        · exact r.le (c2.2 k2) (b _ c2.1).1
        · exact r.le (c1.2 k2) k1
    · rw [ev']; intro x hx; rw [Option.mem_some_iff] at hx; subst hx; exact (b _ key).1
  · have ev' : (askT ev st T j).val = none := by unfold askT; rw [ite_nest]; simp [h0]
    have ec : (askT ev st T j).cost = 1 := by unfold askT; rw [ite_nest]; simp [h0]
    refine ⟨?_, by rw [ev']; simp, by omega⟩
    rw [ev']
    intro x hx hxj
    obtain ⟨k, hk, rfl⟩ := (r.set x).1 hx
    refine h0 ⟨by omega, ?_⟩
    rw [r.J 0 (by omega)]
    exact (ok.mono _ (r.mem (by omega)) _ (r.mem hk) (r.le (Nat.zero_le _) hk)).trans hxj

/-! ## Repair -/

/-- The seam that belongs to the key `c`: the number `i` such that `c` lies behind row `i` and not behind row `i+1`. -/
def cutIdx (κ : ι → ℕ) (R : Array ι) (c : ℕ) : Steps ℕ := do
  let i ← TreeAlg.searchS (fun i => do tick; return decide (c ≤ κ R[i]!)) 0 R.size
  return i - 1

/-- The repair at the seams that belong to the keys in `cuts`. -/
def repairT (κ : ι → ℕ) (N : ℕ) (ev : ℕ → ℕ → Steps ℤ) (T : Tr ι) (cuts : List ℕ) : Steps (Tr ι) := do
  let S ← traverseL (cutIdx κ T.R) cuts
  let t ← Switch.repair (fun i => T.J[i]!) N ev T.t 0 (T.R.size - 1) S
  return ⟨T.R, T.J, t⟩

theorem cutIdx_spec (h : Rows A R J) (h1 : R.size ≤ 2 ^ lam) (c : ℕ) :
    (∀ i, i + 1 < R.size → A.κ R[i]! < c → c ≤ A.κ R[i+1]! → (cutIdx A.κ R c).val = i) ∧ (cutIdx A.κ R c).cost ≤ 2 * lam + 3 := by
  obtain ⟨s1, s2⟩ := TreeAlg.searchS_spec (fun i => do tick; return decide (c ≤ A.κ R[i]!)) 0 R.size 1 R.size (fun _ _ _ => by simp) (by omega)
  have hlog : Nat.log 2 R.size ≤ lam := (Nat.log_mono_right h1).trans (Nat.log_pow (by norm_num) lam).le
  constructor
  · intro i hi h2 h3
    simp only [cutIdx, val_bind, val_pure]
    rw [s1, bsearch_eq_of_iff (v := i + 1) _ (Nat.zero_le _) hi.le, Nat.add_sub_cancel]
    intro x _ hx
    simp only [val_bind, val_pure, decide_eq_true_iff]
    exact ⟨fun h4 => by by_contra h5; exact absurd (h.le (show x ≤ i by omega) (by omega)) (by omega), fun h4 => h3.trans (h.le h4 hx)⟩
  · simp only [cutIdx, cost_bind, cost_pure, add_zero]
    refine s2.trans ?_
    have := Nat.mul_le_mul_right (1 + 1) (Nat.add_le_add_right hlog 1); omega

/-- **`lem:switch`, the repair, for a table.** The values change from `A.v` to `v'`, and (eq:crossing) holds before and after. `cuts` is a list of keys such that
each pair of rows whose difference changes somewhere has one of them between its rows. Then the repaired tree is the one for the new values. -/
theorem repairT_spec {v' : ι → ℕ → ℤ} (h : IsTr A lam T) (ok : A.Ok) (ok' : (A.upd v').Ok) (hev : EvOk (A.upd v') T.R ev τ) (hl : 1 ≤ lam)
    (h1 : T.R.size ≤ 2 ^ lam) (h2 : A.N ≤ 2 ^ lam) {cuts : List ℕ}
    (hc : ∀ x ∈ A.Rs, ∀ y ∈ A.Rs, A.κ x < A.κ y → ∀ j < A.N, A.jo y ≤ j → v' y j - v' x j ≠ A.v y j - A.v x j → ∃ c ∈ cuts, A.κ x < c ∧ c ≤ A.κ y) :
    (repairT A.κ A.N ev T cuts).val.R = T.R ∧ IsTr (A.upd v') lam (repairT A.κ A.N ev T cuts).val ∧
      (repairT A.κ A.N ev T cuts).cost ≤ cuts.length * (50 * (lam ^ 2 * (lam + τ))) + 2 := by
  refine ⟨rfl, ?_⟩
  have r := h.rows
  have r' : Rows (A.upd v') T.R T.J := ⟨r.sorted, r.set, r.J⟩
  have c0 : (traverseL (cutIdx A.κ T.R) cuts).cost ≤ (2 * lam + 4) * cuts.length + 1 := cost_traverseL_le _ _ _ fun c _ => (cutIdx_spec r h1 c).2
  have p1 : 1 * 1 ≤ lam ^ 2 * (lam + τ) := Nat.mul_le_mul (Nat.pow_pos hl) (by omega)
  have p2 : lam ≤ lam ^ 2 * (lam + τ) := by
    calc lam = lam * 1 * 1 := by ring
      _ ≤ lam * lam * (lam + τ) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hl) (by omega)
      _ = _ := by ring
  have cost : ∀ X, X ≤ cuts.length * (44 * (lam ^ 2 * (lam + τ))) + 1 →
      (traverseL (cutIdx A.κ T.R) cuts).cost + X ≤ cuts.length * (50 * (lam ^ 2 * (lam + τ))) + 2 := fun X hX => by
    have a := Nat.mul_le_mul_left cuts.length (show 2 * lam + 4 ≤ 6 * (lam ^ 2 * (lam + τ)) by omega)
    rw [mul_comm] at c0
    have e : cuts.length * (50 * (lam ^ 2 * (lam + τ))) = cuts.length * (6 * (lam ^ 2 * (lam + τ))) + cuts.length * (44 * (lam ^ 2 * (lam + τ))) := by ring
    omega
  rcases Nat.eq_zero_or_pos T.R.size with h0 | h0
  · have g := h.sw.good
    rcases ht : T.t with _ | ⟨s, s', l, u⟩
    · constructor
      · refine ⟨r', ?_⟩
        simp only [repairT, val_bind, val_pure, ht, Switch.repair]
        exact ⟨by simp [Switch.SwT.Good, h0], Nat.zero_le _⟩
      · simp only [repairT, cost_bind, cost_pure, ht, Switch.repair, cost_tick, add_zero]
        exact cost 1 (by omega)
    · rw [ht, h0] at g; exact absurd g.1 (by simp)
  · let ev0 : ℕ → ℕ → Steps ℤ := fun i j => pure (A.v T.R[i]! j)
    have d0 := r.data (τ := 0) (ev := ev0) ok fun i _ j _ _ => ⟨rfl, le_rfl⟩
    obtain ⟨c1, c2⟩ := lem_switch_repair d0 (r'.data ok' hev) h0 hl h2 h.sw (traverseL (cutIdx A.κ T.R) cuts).val fun i hi ⟨j, j1, j2, j3, j4⟩ => by
      dsimp only at j3; rw [r.J _ hi] at j3
      obtain ⟨c, hc1, hc2, hc3⟩ := hc _ (r.mem (show i < T.R.size by omega)) _ (r.mem hi) (r.sorted i (i+1) (by omega) hi) j j1 j3
        (fun e => j4 (by dsimp only [Tab.upd]; omega))
      rw [val_traverseL]
      exact List.mem_map.2 ⟨c, hc1, (cutIdx_spec r h1 c).1 i hi hc2 hc3⟩
    refine ⟨⟨r', c1⟩, ?_⟩
    simp only [repairT, cost_bind, cost_pure, add_zero]
    refine cost _ (c2.trans ?_)
    rw [val_traverseL, List.length_map]

end RangeLIS.PaperText.Cube
