module

public import RangeLIS.LowerWhole.Script

/-!
# Whole-array lower bound: the parity of the length is enough

The construction of the paper with a marker, as a program for a tile. Trusted: `changes`,
`Block.at'`, `Block.setVec`, `setRow`, `setLine`, `parProg`.

* `at' v j ℓ`: the array for the vector `v`, row `j` and line `ℓ` (`Block.data`,
  `Band/Product.lean`).
* `changes`: the positions at which two reference arrays differ, with new values. `setVec v` writes
  all real candidates, `setRow j k` moves both end lists from row `j` to row `k`, `setLine ℓ` writes the
  marker. The positions do not depend on the vector: they are tables made in preprocessing.
* `parProg`: write the real candidates, for each row move the end lists, and for each of the
  `w = B + AC` lines write the marker and read the length. Only its parity is used: a bit of the
  product is one iff for some line the length and `target` differ in parity.
* `parProg_good`: `Prog.Good`.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final

/-! ### Changes between two arrays -/

/-- For each position (from `i` on) at which `xs` and `ys` differ: the position and the entry of
`zs`. -/
def changes : ℕ → List ℤ → List ℤ → List ℤ → Writes
  | i, x :: xs, y :: ys, z :: zs =>
    if x = y then changes (i + 1) xs ys zs else (i, z) :: changes (i + 1) xs ys zs
  | _, _, _, _ => []

theorem changes_succ : ∀ (xs ys zs : List ℤ) (i : ℕ),
    changes (i + 1) xs ys zs = (changes i xs ys zs).map shift
  | x :: xs, y :: ys, z :: zs, i => by
    unfold changes
    split
    · exact changes_succ xs ys zs (i + 1)
    · rw [List.map_cons, changes_succ xs ys zs (i + 1)]; rfl
  | [], _, _, _ => by simp [changes]
  | _ :: _, [], _, _ => by simp [changes]
  | _ :: _, _ :: _, [], _ => by simp [changes]

theorem mem_changes : ∀ {xs ys zs : List ℤ} {i p : ℕ} {y : ℤ}, (p, y) ∈ changes i xs ys zs →
    p < i + zs.length ∧ y ∈ zs
  | x :: xs, y :: ys, z :: zs, i, p, u, h => by
    unfold changes at h
    split at h
    · have := mem_changes h
      exact ⟨by rw [List.length_cons]; omega, List.mem_cons_of_mem _ this.2⟩
    · rcases List.mem_cons.mp h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ h
        exact ⟨by rw [List.length_cons]; omega, List.mem_cons_self⟩
      · have := mem_changes h
        exact ⟨by rw [List.length_cons]; omega, List.mem_cons_of_mem _ this.2⟩
  | [], _, _, _, _, _, h => by simp [changes] at h
  | _ :: _, [], _, _, _, _, h => by simp [changes] at h
  | _ :: _, _ :: _, [], _, _, _, h => by simp [changes] at h

theorem changes_count {xs ys : List ℤ} {k : ℤ} (h : Patch xs ys k) : ∀ (zs : List ℤ) (i : ℕ),
    ((changes i xs ys zs).length : ℤ) ≤ k := by
  induction h with
  | nil h => intro zs i; simpa [changes] using h
  | @keep xs ys k x h ih =>
    intro zs i
    cases zs with
    | nil => simpa [changes] using ih [] i |>.trans' (by simp)
    | cons z zs => simpa [changes] using ih zs (i + 1)
  | @edit xs ys k x y h ih =>
    intro zs i
    have h0 := (Int.natCast_nonneg _).trans (ih [] i)
    cases zs with
    | nil => simp only [changes, List.length_nil]; omega
    | cons z zs =>
      have := ih zs (i + 1)
      unfold changes
      split
      · omega
      · rw [List.length_cons]; push_cast; omega

/-- The effect of `changes` on arrays given by the same cells. -/
theorem fill_changes {α : Type} {f g h m₀ m₁ : α → ℤ} : ∀ (T : List α),
    (∀ c ∈ T, (m₀ c = m₁ c → f c = h c) ∧ (m₀ c ≠ m₁ c → g c = h c)) →
    fill (T.map f) (changes 0 (T.map m₀) (T.map m₁) (T.map g)) = T.map h
  | [], _ => rfl
  | c :: T, H => by
    have ih := fill_changes T (fun c hc => H c (List.mem_cons_of_mem _ hc))
    obtain ⟨h1, h2⟩ := H c List.mem_cons_self
    simp only [List.map_cons]
    unfold changes
    split
    next e => rw [changes_succ, fill_cons, ih, h1 e]
    next e =>
      rw [fill, List.set_cons_zero, changes_succ, fill_cons, ih, h2 e]

/-! ### The array in cells -/

/-- The cells of the array with a marker. -/
inductive Cell
  | fixed (k : ℤ)
  | slot (i k cap : ℤ)
  | input (a z lo step : ℤ)
  | mark

namespace Block

variable (b : Block) (v v' : Vector) {j k ℓ : ℤ}

/-- The array for the vector `v`, row `j` and line `ℓ` (empty for numbers out of range). -/
def at' (v : Vector) (j ℓ : ℤ) : List ℤ :=
  if h : (1 ≤ j ∧ j ≤ b.C) ∧ (1 ≤ ℓ ∧ ℓ ≤ b.w) then (b.data v (j := j) (ℓ := ℓ) h.1 h.2).array
  else []

/-- The vector of ones. -/
def full : Vector := fun _ _ => true

theorem at_eq (hj : b.row j) (hl : b.group ℓ) : b.at' v j ℓ = (b.data v hj hl).array :=
  dite_eq_left ⟨hj, hl⟩

theorem lastLine : b.group b.w := ⟨by have := b.w_ge; omega, le_rfl⟩

/-- The value of a cell. -/
def cellVal (v : Vector) (j ℓ : ℤ) : Cell → ℤ
  | .fixed k => k
  | .slot i k c => if i ≤ 8 * j + 4 + 0 then k else c
  | .input a z lo step => lo + step * b.get v a z
  | .mark => 20 * width b.C * ℓ

/-- The configuration from which the cells are made. -/
def base : Data := b.data zeros b.first b.first_group

def stopCells (f : ℤ → ℤ → ℤ) :=
  (ints 1 b.base.Z).flatMap (fun z =>
    (ints 1 b.base.capacity).map (fun i => Cell.slot i (f z i) b.base.cap))
def runCells (a : ℤ) := (b.base.bodyArr a).map Cell.fixed
def stageCells (a : ℤ) := (b.base.gateBins a).map
  (fun z => Cell.input a z (b.base.num z 0) b.base.q) ++ b.runCells a
def cells := b.stopCells b.base.leftKeys ++
  (Cell.mark :: (b.runCells 0 ++ (ints 1 b.A).flatMap b.stageCells)) ++
  b.stopCells b.base.rightKeys ++ [Cell.fixed b.base.cap]

theorem at_cells (hj : b.row j) (hl : b.group ℓ) :
    b.at' v j ℓ = b.cells.map (b.cellVal v j ℓ) := by
  rw [b.at_eq v hj hl]
  set d := b.data v hj hl
  have h (a : ℤ) (ha : 1 ≤ a) : (b.stageCells a).map (b.cellVal v j ℓ) = d.stageArr a := by
    simp only [stageCells, runCells, List.map_append, List.map_map,
      Function.comp_def, cellVal, List.map_id', Data.stageArr, Data.high, Data.bit,
      show a ≠ 0 by omega, ite_false, Data.num, add_zero]
    rfl
  have g : ((ints 1 b.A).flatMap b.stageCells).map (b.cellVal v j ℓ) = d.restArr := by
    rw [List.map_flatMap]
    apply congrArg List.flatten
    exact List.map_congr_left (fun a ha => h a (mem_ints.mp ha).1)
  have m : b.cellVal v j ℓ .mark = d.num (2 * d.ell) 0 := by
    change 20 * width b.C * ℓ = 10 * width b.C * (2 * ℓ) + 0
    ring
  rw [Data.arr_split, cells]
  simp only [List.map_append, List.map_cons, g, m]
  simp only [runCells, stopCells, List.map_flatMap, List.map_map, Function.comp_def, cellVal,
    List.map_id', List.map_nil, Data.center]
  rfl

/-! ### The assignments -/

/-- All real candidates, for the vector `v`. -/
def setVec (v : Vector) : Writes :=
  changes 0 (b.at' zeros b.C b.w) (b.at' full b.C b.w) (b.at' v b.C b.w)

/-- Both end lists, from row `j` to row `k`. -/
def setRow (j k : ℤ) : Writes := changes 0 (b.at' zeros j 1) (b.at' zeros k 1) (b.at' zeros k 1)

/-- The marker, for the line `ℓ`. -/
def setLine (ℓ : ℤ) : Writes := changes 0 (b.at' zeros 1 1) (b.at' zeros 1 b.w) (b.at' zeros 1 ℓ)

theorem fill_vec : fill (b.at' v b.C b.w) (b.setVec v') = b.at' v' b.C b.w := by
  unfold setVec
  simp only [b.at_cells _ b.last b.lastLine]
  refine fill_changes _ (fun c _ => ?_)
  cases c with
  | input a z lo step =>
    refine ⟨fun h => ?_, fun _ => rfl⟩
    simp only [cellVal, get, zeros, full, asInt] at h ⊢
    by_cases hr : b.real a (b.col a z)
    · simp only [hr, ite_true, Bool.false_eq_true, ite_false, mul_zero, mul_one] at h
      have : step = 0 := by omega
      rw [this, zero_mul, zero_mul]
    · simp only [hr, ite_false]
  | _ => exact ⟨fun _ => rfl, fun h => absurd rfl h⟩

theorem fill_row (hj : b.row j) (hk : b.row k) (hl : b.group ℓ) :
    fill (b.at' v j ℓ) (b.setRow j k) = b.at' v k ℓ := by
  unfold setRow
  rw [b.at_cells _ hj hl, b.at_cells _ hk hl, b.at_cells _ hj b.first_group,
    b.at_cells _ hk b.first_group]
  refine fill_changes _ (fun c _ => ?_)
  cases c with
  | slot i x c => exact ⟨fun h => h, fun _ => rfl⟩
  | _ => exact ⟨fun _ => rfl, fun h => absurd rfl h⟩

theorem fill_line {ℓ' : ℤ} (hj : b.row j) (hl' : b.group ℓ') (hl : b.group ℓ) :
    fill (b.at' v j ℓ') (b.setLine ℓ) = b.at' v j ℓ := by
  unfold setLine
  rw [b.at_cells _ hj hl', b.at_cells _ hj hl, b.at_cells _ b.first b.first_group,
    b.at_cells _ b.first b.lastLine, b.at_cells _ b.first hl]
  refine fill_changes _ (fun c _ => ?_)
  cases c with
  | mark =>
    refine ⟨fun h => ?_, fun _ => rfl⟩
    simp only [cellVal] at h
    have h2 := b.w_ge
    have h3 : 0 < 20 * width b.C := by have := b.cp; unfold width; omega
    have := Int.eq_of_mul_eq_mul_left (by omega) h
    omega
  | _ => exact ⟨fun _ => rfl, fun h => absurd rfl h⟩

theorem at_length (hj : b.row j) (hl : b.group ℓ) :
    (b.at' v j ℓ).length = (b.at' zeros b.C b.w).length := by
  rw [b.at_cells _ hj hl, b.at_cells _ b.last b.lastLine, List.length_map, List.length_map]

theorem at_small (hj : b.row j) (hl : b.group ℓ) {y : ℤ} (h : y ∈ b.at' v j ℓ) :
    SmallVal (b.at' zeros b.C b.w).length y := by
  rw [← b.at_length v hj hl]
  rw [b.at_eq v hj hl] at h ⊢
  have h1 := (b.data v hj hl).array_range h
  have h2 := (b.data v hj hl).cap_le b.w_ge
  have h3 := (b.data v hj hl).paid_length
  exact ⟨h1.1, by omega⟩

theorem changes_small {xs ys zs : List ℤ} {N : ℕ} (hl : zs.length = N)
    (h : ∀ y ∈ zs, SmallVal N y) : WholeOps N (writeOps (changes 0 xs ys zs)) := by
  intro p y hp
  have := mem_changes (mem_writes.mp hp)
  exact ⟨by omega, h y this.2⟩

theorem setVec_count : ((b.setVec v).length : ℤ) ≤ b.A * b.bins := by
  unfold setVec
  rw [b.at_eq zeros b.last b.lastLine, b.at_eq full b.last b.lastLine]
  exact changes_count (b.edit_vector zeros full b.last b.lastLine) _ _

theorem setRow_count (hj : b.row j) (hk : b.row k) : ((b.setRow j k).length : ℤ) ≤
    2 * b.bins * (max (8 * j + 4) (8 * k + 4) - min (8 * j + 4) (8 * k + 4)) := by
  unfold setRow
  rw [b.at_eq zeros hj b.first_group, b.at_eq zeros hk b.first_group]
  exact changes_count (b.edit_row zeros hj hk b.first_group) _ _

theorem setLine_count (ℓ : ℤ) : (b.setLine ℓ).length ≤ 1 := by
  have h : ((b.setLine ℓ).length : ℤ) ≤ 1 := by
    unfold setLine
    rw [b.at_eq zeros b.first b.first_group, b.at_eq zeros b.first b.lastLine]
    exact changes_count (b.edit_marker zeros b.first b.first_group b.lastLine) _ _
  exact_mod_cast h

end Block

end RangeLIS.Lower.Whole
