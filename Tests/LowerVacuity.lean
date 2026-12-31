module

public import DynLIS.Patience
public import RangeLIS.LowerWhole.Main
public meta import DynLIS.Patience
public meta import RangeLIS.LowerWhole.Main

/-!
# Vacuity checks for the whole-array lower bound (deterministic part)

* `plain`: keeps the array and answers by patience sorting (`fast_eq`: this is `lis`, the
  specification by brute force). Declared costs `N` for the build and 1 for an operation.
  `plain_hyps`: it satisfies `CorrectW` and `CostW 1 1` with one step for each operation, so the
  hypotheses of `whole_reduction` are satisfiable; the `example` applies the theorem to it.
* `not_conj_all`: so `OMvConj` for the class of **all** algorithms is false: costs are declared.
  The hypothesis about the class is needed.
* `scan`: the same with the honest cost `N²` of an answer: rates `a = 0`, `b = 2`, which satisfy
  the tradeoff.
* The `#guard`s run the construction and compare it with the product computed directly: single
  tiles, up to the shape `A = C`, `C² ≤ B` of the proof, and the whole algorithm for `n × n`
  matrices with several tiles. Both values of a bit occur, and a program with a threshold that is
  wrong by one (`offProg`) fails.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final

/-! ### Patience sorting on a list -/

/-- Put `z` in the place of the first element that is at least `z`, or at the end. -/
def put (z : ℤ) : List ℤ → List ℤ
  | [] => [z]
  | t :: ts => if z ≤ t then z :: ts else t :: put z ts

/-- The length of a longest strictly increasing subsequence, by patience sorting. -/
def fast (l : List ℤ) : ℕ := (l.foldl (fun T z => put z T) []).length

theorem mem_put {z x : ℤ} : ∀ {T : List ℤ}, x ∈ put z T → x = z ∨ x ∈ T
  | [], h => by simpa [put] using h
  | t :: ts, h => by
    unfold put at h
    split at h
    · rcases List.mem_cons.mp h with h | h
      · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp h with h | h
      · exact .inr (h ▸ List.mem_cons_self)
      · rcases mem_put h with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)

theorem put_sorted {z : ℤ} : ∀ {T : List ℤ}, T.Pairwise (· < ·) → (put z T).Pairwise (· < ·)
  | [], _ => by simp [put]
  | t :: ts, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    unfold put
    split
    · exact List.pairwise_cons.mpr ⟨fun x hx => by have := h1 x hx; omega, h2⟩
    · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, put_sorted h2⟩
      rcases mem_put hx with rfl | hx
      · omega
      · exact h1 x hx

theorem count_zero {T : List ℤ} {v : ℤ} (h : ∀ x ∈ T, v < x) :
    T.countP (fun x => decide (x ≤ v)) = 0 :=
  List.countP_eq_zero.mpr (fun x hx => by have := h x hx; simpa using this)

theorem put_count {z v : ℤ} : ∀ {T : List ℤ}, T.Pairwise (· < ·) →
    (put z T).countP (fun x => decide (x ≤ v)) =
      if v < z then T.countP (fun x => decide (x ≤ v))
      else max (T.countP (fun x => decide (x ≤ v))) (T.countP (fun x => decide (x ≤ z - 1)) + 1)
  | [], _ => by
    by_cases h : v < z
    · simp [put, h]
    · simp [put, h, not_lt.mp h]
  | t :: ts, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    unfold put
    by_cases hz : z ≤ t
    · have e : ts.countP (fun x => decide (x ≤ z - 1)) = 0 :=
        count_zero (fun x hx => by have := h1 x hx; omega)
      rw [ite_eq_left hz]
      simp only [List.countP_cons, decide_eq_true_eq, e]
      by_cases hv : v < z
      · have e2 : ts.countP (fun x => decide (x ≤ v)) = 0 :=
          count_zero (fun x hx => by have := h1 x hx; omega)
        simp only [e2]
        split_ifs <;> omega
      · by_cases ht : t ≤ v
        · split_ifs <;> omega
        · have e2 : ts.countP (fun x => decide (x ≤ v)) = 0 :=
            count_zero (fun x hx => by have := h1 x hx; omega)
          simp only [e2]
          split_ifs <;> omega
    · rw [ite_eq_right hz]
      simp only [List.countP_cons, decide_eq_true_eq, put_count h2]
      split_ifs <;> omega

theorem fast_profile (l : List ℤ) : (l.foldl (fun T z => put z T) []).Pairwise (· < ·) ∧
    ∀ v, DynLIS.profile l v =
      (l.foldl (fun T z => put z T) []).countP (fun x => decide (x ≤ v)) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨List.Pairwise.nil, fun _ => rfl⟩
  | append_singleton l z ih =>
    rw [List.foldl_append]
    refine ⟨put_sorted ih.1, fun v => ?_⟩
    rw [DynLIS.profile_append_singleton, ih.2, ih.2]
    exact (put_count ih.1).symm

/-- `fast` is the specification. -/
theorem fast_eq (l : List ℤ) : fast l = lis l := by
  obtain ⟨H, hH⟩ : ∃ H : ℤ, (∀ x ∈ l, x ≤ H) ∧ ∀ x ∈ l.foldl (fun T z => put z T) [], x ≤ H := by
    obtain ⟨H, hH⟩ := (l.toFinset ∪ (l.foldl (fun T z => put z T) []).toFinset).bddAbove
    exact ⟨H, fun x hx => hH (by simp [hx]), fun x hx => hH (by simp [hx])⟩
  have h := (fast_profile l).2 H
  rw [List.countP_eq_length.mpr (fun x hx => by simpa using hH.2 x hx)] at h
  have e : DynLIS.profile l H = lis l := by
    unfold DynLIS.profile
    rw [List.filter_eq_self.mpr (fun x hx => by simpa using hH.1 x hx)]
    rfl
  exact h.symm.trans e

/-! ### Structures that satisfy the hypotheses -/

/-- Keeps the array; every operation has the declared cost 1. -/
def plain : WLStruct where
  State := List ℤ
  build a := (a, a.length)
  assign s p y := (s.set p y, 1)
  report s := ((fast s, s), 1)

theorem plain_exec : ∀ (ops : List WOp) (s : List ℤ),
    (plain.exec s ops).2.1 = lengths s ops ∧ (plain.exec s ops).2.2 = nAssign ops + nReport ops
  | [], _ => ⟨rfl, rfl⟩
  | WOp.assign p y :: ops, s => by
    obtain ⟨h1, h2⟩ := plain_exec ops (s.set p y)
    refine ⟨h1, ?_⟩
    change 1 + (plain.exec (s.set p y) ops).2.2 = _
    rw [h2, nAssign, nReport]; omega
  | WOp.report :: ops, s => by
    obtain ⟨h1, h2⟩ := plain_exec ops s
    refine ⟨?_, ?_⟩
    · change fast s :: (plain.exec s ops).2.1 = _
      rw [h1, fast_eq]; rfl
    · change 1 + (plain.exec s ops).2.2 = _
      rw [h2, nAssign, nReport]; omega

theorem rate_one : Rate (fun _ => 1) 0 := by
  have h := rate_rpow 1 0
  simpa only [Real.rpow_zero, mul_one] using h

theorem plain_hyps : plain.CorrectW ∧ plain.CostW 1 1 (fun _ => 1) (fun _ => 1) := by
  refine ⟨fun a ops _ _ _ => (plain_exec ops a).1, fun a ops _ _ _ => ?_⟩
  change (a.length : ℝ) + ((plain.exec a ops).2.2 : ℝ) ≤ _
  rw [(plain_exec ops a).2, Real.rpow_one]
  push_cast
  linarith

/-- The hypotheses of `whole_reduction` hold for `plain`. -/
example (kb : ℕ) : ∃ x y H : ℕ, TileExps x y H ∧ OMvCorrect (wholeAlg kb x y H plain) ∧
    ∃ ε : ℝ, 0 < ε ∧ OMvFast ε (wholeAlg kb x y H plain) :=
  whole_reduction kb plain plain_hyps.1 1 1 0 0 _ _ plain_hyps.2 rate_one rate_one le_rfl le_rfl
    (by norm_num) (by norm_num)

/-- The OMv conjecture for the class of all algorithms is false (declared costs). -/
theorem not_conj_all : ¬ OMvConj (fun _ => True) := by
  intro h
  have := whole_lower (fun _ => True) 0 plain (fun _ _ _ _ => trivial) h plain_hyps.1 1 1 0 _
    plain_hyps.2 rate_one le_rfl
  norm_num at this

/-- The same structure with the cost `N²` for an answer (patience sorting on a list). -/
def scan : WLStruct where
  State := List ℤ
  build a := (a, a.length)
  assign s p y := (s.set p y, 1)
  report s := ((fast s, s), s.length ^ 2)

theorem scan_exec : ∀ (ops : List WOp) (s : List ℤ),
    (scan.exec s ops).2.1 = lengths s ops ∧
      (scan.exec s ops).2.2 = nAssign ops + nReport ops * s.length ^ 2
  | [], _ => ⟨rfl, by simp [WLStruct.exec, nAssign, nReport]⟩
  | WOp.assign p y :: ops, s => by
    obtain ⟨h1, h2⟩ := scan_exec ops (s.set p y)
    refine ⟨h1, ?_⟩
    change 1 + (scan.exec (s.set p y) ops).2.2 = _
    rw [h2, nAssign, nReport, List.length_set]; ring
  | WOp.report :: ops, s => by
    obtain ⟨h1, h2⟩ := scan_exec ops s
    refine ⟨?_, ?_⟩
    · change fast s :: (scan.exec s ops).2.1 = _
      rw [h1, fast_eq]; rfl
    · change s.length ^ 2 + (scan.exec s ops).2.2 = _
      rw [h2, nAssign, nReport]; ring

theorem scan_hyps : scan.CorrectW ∧ scan.CostW 1 1 (fun _ => 1) (fun N => 1 * (N : ℝ) ^ (2 : ℝ)) ∧
    Rate (fun N => 1 * (N : ℝ) ^ (2 : ℝ)) 2 := by
  refine ⟨fun a ops _ _ _ => (scan_exec ops a).1, fun a ops _ _ _ => ?_, rate_rpow 1 2⟩
  change (a.length : ℝ) + ((scan.exec a ops).2.2 : ℝ) ≤ _
  have e : (a.length : ℝ) ^ (2 : ℝ) = (a.length : ℝ) ^ 2 := by norm_cast
  rw [(scan_exec ops a).2, Real.rpow_one]
  simp only [e]
  push_cast
  linarith

/-! ### The construction on small matrices -/

/-- Bit `i` of the number `k`. -/
def bitOf (k i : ℕ) : Bool := decide (k / 2 ^ i % 2 = 1)

/-- The block with `c` rows and columns `(a, r)`, `a ≤ a₀`, `r ≤ b`, entries from the bits of
`k`. -/
def blockOf (c a₀ b k : ℕ) (h : 1 ≤ c ∧ 1 ≤ a₀ ∧ 1 ≤ b) : Block where
  C := c
  A := a₀
  B := b
  M j a r := bitOf k ((((j - 1) * a₀ + (a - 1)) * b + (r - 1)).toNat)
  cp := by omega
  ap := by omega
  bp := by omega

/-- The vector from the bits of `k`. -/
def vecOf (b k : ℕ) : Vector := fun a r => bitOf k (((a - 1) * b + (r - 1)).toNat)

/-- The bits of the product, directly. -/
def direct (B : Block) (v : Vector) : List Bool :=
  (ints 1 B.C).map (fun j => (ints 1 B.A).any (fun a => (ints 1 B.B).any (fun r =>
    B.M j a r && v a r)))

/-- One tile with `plain`, for the matrix `k` and the vectors `vs`: is the output the product? -/
def tileOk (P : Prog) (c a₀ b k : ℕ) (vs : List ℕ) (h : 1 ≤ c ∧ 1 ≤ a₀ ∧ 1 ≤ b) : Bool :=
  let B := blockOf c a₀ b k h
  let T := detTile 1 P plain
  (T.runFrom (T.pre B).1 (vs.map (vecOf b))).1 == vs.map (fun v => direct B (vecOf b v))

/-- A mutant: the threshold is wrong by one. -/
def offProg : Prog where
  __ := lenProg
  read b ans := List.zipWith (fun (r : Frame) (l : ℕ) => decide (r.threshold < (l : ℤ)))
    (b.sweep b.C.toNat) ans

set_option linter.hashCommand false

-- one row, one list, two columns: all 4 matrices, all 4 vectors in one run (`N = 1060`)
#guard (List.range 4).all (fun k => tileOk lenProg 1 1 2 k [0, 1, 2, 3, 1, 0, 2] (by decide))
-- one row, two lists, two columns (`N = 2049`)
#guard [0, 3, 6, 9, 15].all (fun k => tileOk lenProg 1 2 2 k [15, 5, 10, 0, 6] (by decide))
-- two rows, one list, two columns (`N = 3606`)
#guard [1, 6, 9, 13].all (fun k => tileOk lenProg 2 1 2 k [3, 1, 2, 0] (by decide))
-- two rows, two lists, four columns (`N = 8700`), the shape of the proof (`A = C`, `C² ≤ B`)
#guard [0x9b41, 0x8001].all (fun k => tileOk lenProg 2 2 4 k [0xa5, 0x80, 0x01] (by decide))
-- both values of a bit occur in the last test, and the mutant is caught
#guard [0xa5, 0x80, 0x01].map (fun v => direct (blockOf 2 2 4 0x9b41 (by decide)) (vecOf 4 v)) ==
  [[true, true], [false, true], [true, true]]
#guard !tileOk offProg 1 1 2 3 [3] (by decide)

/-- Tiles with `c = 1` and `b = 2` for every `n`. -/
def twoWide : ℕ → Sizes := fun _ => ⟨1, 2, le_rfl, by omega⟩

/-- The whole algorithm for the `n × n` matrix with the bits of `k`. -/
def squareOk (A : OMvAlg) (n k : ℕ) (vs : List ℕ) : Bool :=
  let M : ℕ → ℕ → Bool := fun i j => bitOf k (i * n + j)
  (A.runFrom (A.pre n M).1 (vs.map bitOf)).1 == vs.map (fun v => mv n M (bitOf v))

-- `3 × 3` in tiles of `1 × 2`: 6 tiles, 3 of them stick out of the matrix
#guard [0x1ac, 0x111, 0x0ff].all
  (fun k => squareOk (tiled 1 twoWide (detTile 1 lenProg plain)) 3 k [5, 2, 7])
-- `wholeAlg`: `2 × 2` with `t = 1` (tiles `1 × 1`)
#guard (List.range 16).all (fun k => squareOk (wholeAlg 1 1 3 7 plain) 2 k [1, 2])

end RangeLIS.Lower.Whole
