module

public import RangeLIS.LowerWhole.Marker
public import RangeLIS.LowerWhole.RMain

/-!
# Whole-array lower bound: structures that report only the parity

`parProg` (definition: the program of the paper, with a marker), `parProg_good`, and the theorems
for structures whose reports are right modulo 2 (`CorrectUpTo (· % 2)`, `RCorrectUpTo (· % 2)`).
* `parity_reduction`, `rparity_reduction`: assignments and reports with rate `a < 1/5`.
* There is no tradeoff here: a row needs `w = B + AC` reports.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand

/-- The operations for row `i + 1`: move the end lists from the row before (from the last row if
`i = 0`), then for each line write the marker and read the length. -/
def Block.rowOps (b : Block) (i : ℕ) : List WOp :=
  writeOps (b.setRow (if i = 0 then b.C else i) (i + 1)) ++
    (List.range b.w.toNat).flatMap (fun l : ℕ => writeOps (b.setLine (l + 1)) ++ [WOp.report])

/-- **The program with a marker**; only the parity of a length is used. -/
def parProg : Prog where
  init b := b.at' Block.zeros b.C b.w
  ops b v := writeOps (b.setVec v) ++ (List.range b.C.toNat).flatMap b.rowOps
  mod l := l % 2
  read b ans := (List.range b.C.toNat).map (fun i =>
    ((ans.drop (i * b.w.toNat)).take b.w.toNat).any
      (fun r => decide ((r : ℤ) ≠ b.target (i + 1) % 2)))
  sz c b := 2200 * c ^ 3 * b
  nA c b := 332 * c * b
  nR c b := c * (b + c * c)

namespace Block

variable (b : Block) (v : Vector) {j ℓ : ℤ}

theorem lines_run (hj : b.row j) : ∀ (m : ℕ) (ℓ₀ : ℤ), (m : ℤ) ≤ b.w → b.group ℓ₀ →
    let ops := (List.range m).flatMap (fun l : ℕ => writeOps (b.setLine (l + 1)) ++ [WOp.report])
    after (b.at' v j ℓ₀) ops = b.at' v j (if m = 0 then ℓ₀ else m) ∧
      lengths (b.at' v j ℓ₀) ops = (List.range m).map (fun l : ℕ => lis (b.at' v j (l + 1)))
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | m + 1, ℓ₀, hm, h₀ => by
    have ih := lines_run hj m ℓ₀ (by omega) h₀
    dsimp only at ih ⊢
    have hg : b.group (if m = 0 then ℓ₀ else (m : ℤ)) := by
      split
      · exact h₀
      · exact ⟨by omega, by push_cast at hm; omega⟩
    have hg' : b.group ((m : ℤ) + 1) := ⟨by omega, by push_cast at hm; omega⟩
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, after_append, lengths_append,
      ih.1, ih.2, after_append, lengths_append, after_writes, lengths_writes,
      b.fill_line v hj hg hg', List.map_append]
    simp only [after, lengths, List.nil_append, List.map_cons, List.map_nil, Nat.succ_ne_zero,
      ite_false, Nat.cast_add, Nat.cast_one, and_self]

theorem rows_run : ∀ m : ℕ, (m : ℤ) ≤ b.C →
    after (b.at' v b.C b.w) ((List.range m).flatMap b.rowOps) =
        b.at' v (if m = 0 then b.C else m) b.w ∧
      lengths (b.at' v b.C b.w) ((List.range m).flatMap b.rowOps) =
        (List.range m).flatMap (fun i : ℕ =>
          (List.range b.w.toNat).map (fun l : ℕ => lis (b.at' v (i + 1) (l + 1))))
  | 0, _ => ⟨rfl, rfl⟩
  | m + 1, hm => by
    have ih := rows_run m (by omega)
    have hw := b.w_ge
    have hr : b.row (if m = 0 then b.C else (m : ℤ)) := by
      split
      · exact b.last
      · exact ⟨by omega, by push_cast at hm; omega⟩
    have hr' : b.row ((m : ℤ) + 1) := ⟨by omega, by push_cast at hm; omega⟩
    have hl := b.lines_run v hr' b.w.toNat b.w (by omega) b.lastLine
    dsimp only at hl
    have e : (if b.w.toNat = 0 then b.w else (b.w.toNat : ℤ)) = b.w := by split <;> omega
    rw [e] at hl
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, after_append, lengths_append,
      ih.1, ih.2, rowOps, after_append, lengths_append, after_writes, lengths_writes,
      b.fill_row v hr hr' b.lastLine, hl.1, hl.2, List.flatMap_append, List.flatMap_singleton]
    simp only [List.nil_append, Nat.succ_ne_zero, ite_false, Nat.cast_add, Nat.cast_one, and_self]

end Block

/-- A piece of a list of blocks of equal length. -/
theorem piece {α : Type} (f : ℕ → List α) (w : ℕ) (hf : ∀ i, (f i).length = w) :
    ∀ m i : ℕ, i < m → (((List.range m).flatMap f).drop (i * w)).take w = f i
  | 0, _, h => absurd h (by omega)
  | m + 1, i, h => by
    have hl : ((List.range m).flatMap f).length = m * w := by
      rw [List.length_flatMap]; simp [hf]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · have h1 : i * w + w ≤ m * w := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by
        rw [List.length_drop, hl]; omega)]
      exact piece f w hf m i h
    · rw [← hl, List.drop_left, ← hf i, List.take_length]

namespace Block

variable (b : Block) (v : Vector)

theorem rows_bits : (List.range b.C.toNat).map (fun i : ℕ =>
      (((((List.range b.C.toNat).flatMap (fun i : ℕ => (List.range b.w.toNat).map
        (fun l : ℕ => lis (b.at' v (i + 1) (l + 1))))).map (fun r : ℕ => r % 2)).drop
          (i * b.w.toNat)).take b.w.toNat).any (fun r => decide ((r : ℤ) ≠ b.target (i + 1) % 2))) =
    b.answers v b.C.toNat := by
  refine List.map_congr_left (fun i hi => ?_)
  have hi := List.mem_range.mp hi
  have hw := b.w_ge
  have hj : b.row ((i : ℤ) + 1) := ⟨by omega, by omega⟩
  rw [List.map_flatMap, piece _ b.w.toNat (fun i => by simp) _ _ hi]
  apply Bool.eq_iff_iff.mpr
  rw [b.bitAnswer_iff, b.product_iff v hj]
  simp only [List.map_map, List.any_map, List.any_eq_true, List.mem_range, Function.comp_def,
    decide_eq_true_eq]
  constructor
  · rintro ⟨l, hl, h⟩
    have hg : b.group ((l : ℤ) + 1) := ⟨by omega, by omega⟩
    refine ⟨(l : ℤ) + 1, hg, ?_⟩
    rw [b.at_eq v hj hg] at h
    push_cast at h
    exact h
  · rintro ⟨ℓ, hg, h⟩
    have e : ((ℓ - 1).toNat : ℤ) + 1 = ℓ := by have := hg.1; omega
    refine ⟨(ℓ - 1).toNat, by have := hg.1; have := hg.2; omega, ?_⟩
    rw [e, b.at_eq v hj hg]
    push_cast
    exact h

theorem lines_small (m : ℕ) (hm : (m : ℤ) ≤ b.w) : WholeOps (b.at' zeros b.C b.w).length
    ((List.range m).flatMap (fun l : ℕ => writeOps (b.setLine (l + 1)) ++ [WOp.report])) := by
  intro p y h
  obtain ⟨l, hl, h⟩ := List.mem_flatMap.mp h
  have hl := List.mem_range.mp hl
  have hg : b.group ((l : ℤ) + 1) := ⟨by omega, by omega⟩
  rcases List.mem_append.mp h with h | h
  · exact Block.changes_small (b.at_length zeros b.first hg)
      (fun y hy => b.at_small zeros b.first hg hy) p y h
  · simp at h

theorem rows_small (m : ℕ) (hm : (m : ℤ) ≤ b.C) :
    WholeOps (b.at' zeros b.C b.w).length ((List.range m).flatMap b.rowOps) := by
  intro p y h
  obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
  have hi := List.mem_range.mp hi
  have hr : b.row ((i : ℤ) + 1) := ⟨by omega, by omega⟩
  have hw := b.w_ge
  rcases List.mem_append.mp h with h | h
  · exact Block.changes_small (b.at_length zeros hr b.first_group)
      (fun y hy => b.at_small zeros hr b.first_group hy) p y h
  · exact b.lines_small b.w.toNat (by omega) p y h

theorem lines_nums : ∀ m : ℕ,
    nAssign ((List.range m).flatMap
      (fun l : ℕ => writeOps (b.setLine (l + 1)) ++ [WOp.report])) ≤ m ∧
    nReport ((List.range m).flatMap
      (fun l : ℕ => writeOps (b.setLine (l + 1)) ++ [WOp.report])) = m
  | 0 => ⟨le_rfl, rfl⟩
  | m + 1 => by
    obtain ⟨h1, h2⟩ := lines_nums m
    have h := b.setLine_count ((m : ℤ) + 1)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, nAssign_append,
      nReport_append, nAssign_append, nReport_append, nAssign_writes, nReport_writes, h2]
    exact ⟨Nat.add_le_add h1 h, rfl⟩

theorem rows_nums : ∀ m : ℕ, (m : ℤ) ≤ b.C →
    (nAssign ((List.range m).flatMap b.rowOps) : ℤ) ≤ 16 * b.bins * (b.C + m) + m * b.w ∧
      (nReport ((List.range m).flatMap b.rowOps) : ℤ) = m * b.w
  | 0, _ => by
    have h1 : 1 ≤ b.bins := b.config.zp
    have h2 := b.cp
    have := Int.mul_nonneg (show 0 ≤ b.bins by omega) (show 0 ≤ b.C by omega)
    simp only [List.range_zero, List.flatMap_nil, nAssign, nReport, Nat.cast_zero, zero_mul,
      add_zero, and_true]
    linarith
  | m + 1, hm => by
    obtain ⟨h1, h2⟩ := rows_nums m (by omega)
    obtain ⟨h3, h4⟩ := b.lines_nums b.w.toNat
    have hw := b.w_ge
    have hz : 1 ≤ b.bins := b.config.zp
    have hcp := b.cp
    have hr' : b.row ((m : ℤ) + 1) := ⟨by omega, by push_cast at hm; omega⟩
    -- the move to this row; the first one is paid by the term with `C`
    have hs : ((b.setRow (if m = 0 then b.C else m) (m + 1)).length : ℤ) +
        (nAssign ((List.range m).flatMap b.rowOps) : ℤ) ≤
        16 * b.bins * (b.C + (m + 1)) + m * b.w := by
      rcases Nat.eq_zero_or_pos m with rfl | h0
      · have := b.setRow_count b.last hr'
        simp only [ite_true, List.range_zero, List.flatMap_nil, nAssign, Nat.cast_zero, zero_add,
          zero_mul, add_zero] at this ⊢
        have h8 : max (8 * b.C + 4) (8 * 1 + 4) - min (8 * b.C + 4) (8 * 1 + 4) ≤ 8 * b.C := by
          omega
        have := this.trans (Int.mul_le_mul_of_nonneg_left h8 (show 0 ≤ 2 * b.bins by omega))
        linarith
      · have hr : b.row (m : ℤ) := ⟨by omega, by push_cast at hm; omega⟩
        have := b.setRow_count hr hr'
        rw [show max (8 * (m : ℤ) + 4) (8 * (m + 1) + 4) - min (8 * (m : ℤ) + 4)
          (8 * (m + 1) + 4) = 8 by omega] at this
        rw [ite_eq_right (by omega)]
        linarith
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, nAssign_append,
      nReport_append, rowOps, nAssign_append, nReport_append, nAssign_writes, nReport_writes, h4]
    have h3' : (nAssign ((List.range b.w.toNat).flatMap
      (fun l : ℕ => writeOps (b.setLine (l + 1)) ++ [WOp.report])) : ℤ) ≤ b.w := by omega
    have ew : ((b.w.toNat : ℕ) : ℤ) = b.w := by omega
    push_cast
    rw [h2, ew]
    constructor <;> linarith

end Block

theorem parProg_good : parProg.Good (fun b v => b.at' v b.C b.w) where
  init _ := rfl
  ne b := by
    intro h
    change b.at' Block.zeros b.C b.w = [] at h
    rw [b.at_eq _ b.last b.lastLine] at h
    simp [Data.array] at h
  small b := fun y hy => b.at_small Block.zeros b.last b.lastLine hy
  len b v := b.at_length v b.last b.lastLine
  ops_small b v := by
    have hc := b.cp
    refine wholeOps_append.mpr ⟨?_, b.rows_small b.C.toNat (by omega)⟩
    exact Block.changes_small (b.at_length v b.last b.lastLine)
      (fun y hy => b.at_small v b.last b.lastLine hy)
  final b v₀ v := by
    have hc := b.cp
    change after _ (writeOps (b.setVec v) ++ (List.range b.C.toNat).flatMap b.rowOps) = _
    rw [after_append, after_writes, b.fill_vec, (b.rows_run v b.C.toNat (by omega)).1]
    congr 1
    split <;> omega
  bits b v₀ v := by
    have hc := b.cp
    change parProg.read b ((lengths _ (writeOps (b.setVec v) ++
      (List.range b.C.toNat).flatMap b.rowOps)).map (fun r : ℕ => r % 2)) = _
    rw [lengths_append, lengths_writes, after_writes, b.fill_vec, List.nil_append,
      (b.rows_run v b.C.toNat (by omega)).2]
    exact b.rows_bits v
  size b h1 h2 := by
    have hc := b.cp
    have hb := b.bp
    have zp : 1 ≤ b.bins := b.config.zp
    have p := b.bins_bound h1 h2
    have c := Int.mul_le_mul_of_nonneg_right hc (by omega : 0 ≤ b.B)
    have c1 := Int.mul_le_mul_of_nonneg_left c (by omega : 0 ≤ b.C)
    have c2 := Int.mul_le_mul_of_nonneg_left c1 (by omega : 0 ≤ b.C)
    have e : b.bins * (8 * b.C + 4) ≤ 120 * b.C * b.B := by
      have := mul_le_mul p (show 8 * b.C + 4 ≤ 12 * b.C by omega) (by omega) (by omega)
      linarith
    have f : (2 * b.C) * (b.bins * (3 * (8 * b.C + 8))) ≤ 960 * b.C ^ 2 * b.B := by
      have g := mul_le_mul p (show 3 * (8 * b.C + 8) ≤ 48 * b.C by omega) (by omega) (by omega)
      have := Int.mul_le_mul_of_nonneg_left g (by omega : 0 ≤ 2 * b.C)
      linarith
    have m := Int.mul_le_mul_of_nonneg_left (add_le_add p f) (by omega : 0 ≤ b.C)
    have size := (b.data Block.zeros b.last b.lastLine).len_array
    rw [← b.at_eq] at size
    change _ ≤ 2 * (b.bins * (8 * b.C + 4)) + 2 + (2 * b.C) * (b.bins * (3 * (8 * b.C + 8))) +
      b.A * (b.bins + (2 * b.C) * (b.bins * (3 * (8 * b.C + 8)))) at size
    rw [h1] at size
    change (b.at' Block.zeros b.C b.w).length ≤ 2200 * b.C.toNat ^ 3 * b.B.toNat
    zify
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    linarith
  assigns b v h1 h2 := by
    have hc := b.cp
    have hb := b.bp
    have hr := (b.rows_nums b.C.toNat (by omega)).1
    have hv := b.setVec_count v
    have p := Int.mul_le_mul_of_nonneg_left (b.bins_bound h1 h2) (by omega : 0 ≤ b.C)
    have hw : b.w ≤ 2 * b.B := by unfold Block.w; rw [h1]; omega
    have q := Int.mul_le_mul_of_nonneg_left hw (by omega : 0 ≤ b.C)
    change nAssign (writeOps (b.setVec v) ++ (List.range b.C.toNat).flatMap b.rowOps) ≤
      332 * b.C.toNat * b.B.toNat
    rw [nAssign_append, nAssign_writes]
    rw [h1] at hv
    have eC : ((b.C.toNat : ℕ) : ℤ) = b.C := by omega
    rw [eC] at hr
    zify
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ b.C), Int.toNat_of_nonneg (by omega : 0 ≤ b.B)]
    linarith
  reports b v h1 _ := by
    have hc := b.cp
    have hb := b.bp
    have hr := (b.rows_nums b.C.toNat (by omega)).2
    change nReport (writeOps (b.setVec v) ++ (List.range b.C.toNat).flatMap b.rowOps) ≤
      b.C.toNat * (b.B.toNat + b.C.toNat * b.C.toNat)
    rw [nReport_append, nReport_writes, zero_add]
    zify
    rw [hr, Int.toNat_of_nonneg (by omega : 0 ≤ b.C), Int.toNat_of_nonneg (by omega : 0 ≤ b.B)]
    unfold Block.w
    rw [h1]

theorem parProg_within {x y : ℕ} (hxy : 2 * x ≤ y) :
    parProg.Within 2200 x y ((x + y : ℕ) : ℝ) where
  sz := (lenProg_within x y).sz
  nA := (lenProg_within x y).nA
  nR t ht := by
    rw [Real.rpow_natCast]
    have h1 : t ^ x * t ^ x ≤ t ^ y := by
      rw [← pow_add]; exact Nat.pow_le_pow_right ht (by omega)
    have h2 : parProg.nR (t ^ x) (t ^ y) ≤ 2200 * t ^ (x + y) := by
      change t ^ x * (t ^ y + t ^ x * t ^ x) ≤ _
      calc t ^ x * (t ^ y + t ^ x * t ^ x) ≤ t ^ x * (t ^ y + t ^ y) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_left h1 _)
        _ = 2 * t ^ (x + y) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)
    exact_mod_cast h2

theorem parity_shape {cP a : ℝ} (ha : 0 ≤ a) (h5 : a < 1 / 5) :
    ∃ x y H : ℕ, ∃ δ : ℝ, Shape x y H cP a a ((x + y : ℕ) : ℝ) δ := by
  obtain ⟨x, y, hx, hy, h1, -⟩ := exists_params (b := a) ha h5 (by linarith)
  obtain ⟨H, hH⟩ := exists_nat_ge (max cP 2 * (3 * x + y : ℝ))
  refine ⟨x, y, H, min 1 (x - a * (3 * x + y)), ha, ha, Nat.cast_nonneg _,
    le_of_eq (by push_cast; rfl), lt_min one_pos (by linarith), min_le_left _ _, hx, hy,
    min_le_right _ _, ?_, hH⟩
  refine (min_le_right _ _).trans (le_of_eq ?_)
  push_cast; ring

/-! ### The theorems -/

/-- The deterministic algorithm with the program `parProg`. -/
def parityAlg (kb x y H : ℕ) (D : WLStruct) : OMvAlg :=
  tiled kb (sizes x y H) (detTile kb parProg D)

/-- The randomised algorithm with the program `parProg`. -/
def rparityAlg (kb x y H : ℕ) (D : RWLStruct) (cP : ℕ) (KP cU a : ℚ) : ROMvAlg :=
  rprogAlg kb x y H parProg D cP KP cU a a

/-- **The reduction for parities**, deterministic. -/
theorem parity_reduction (kb : ℕ) (D : WLStruct) (hD : D.CorrectUpTo (· % 2)) (cP KP a : ℝ)
    (U Q : ℕ → ℝ) (hcost : D.CostW cP KP U Q) (hU : Rate U a) (hQ : Rate Q a) (ha : 0 ≤ a)
    (h5 : a < 1 / 5) :
    ∃ x y H : ℕ, TileExps x y H ∧ OMvCorrect (parityAlg kb x y H D) ∧
      ∃ ε : ℝ, 0 < ε ∧ OMvFast ε (parityAlg kb x y H D) := by
  obtain ⟨a', ha1, ha2⟩ := exists_between h5
  obtain ⟨cU, -, hU', hQ'⟩ := rates hU hQ ha1 ha1
  obtain ⟨x, y, H, δ, s⟩ := parity_shape (cP := cP) (ha.trans ha1.le) ha2
  exact ⟨x, y, H, s.exps, prog_correct parProg_good kb D hD _,
    prog_fast parProg_good kb D s (by norm_num) (parProg_within s.hy) (costW_mono hcost hU' hQ')⟩

/-- **The reduction for parities**, randomised. -/
theorem rparity_reduction (kb : ℕ) (D : RWLStruct) (hD : D.RCorrectUpTo (· % 2)) (cP KP a : ℝ)
    (U Q : ℕ → ℝ) (hcost : D.RCostW cP KP U Q) (hU : Rate U a) (hQ : Rate Q a) (ha : 0 ≤ a)
    (h5 : a < 1 / 5) :
    ∃ (x y H cP' : ℕ) (KP' cU' a' : ℚ), TileExps x y H ∧ 0 ≤ KP' ∧ 0 ≤ cU' ∧ 0 ≤ a' ∧
      ROMvCorrect (rparityAlg kb x y H D cP' KP' cU' a') ∧
      ∃ ε : ℝ, 0 < ε ∧ ROMvFast ε (rparityAlg kb x y H D cP' KP' cU' a') := by
  obtain ⟨a', ha1, ha2⟩ := exists_rat_btwn h5
  obtain ⟨KP', cU', qK, qc, hcost'⟩ := rround hcost hU hQ ha1 ha1
  have ha' : (0 : ℝ) ≤ a' := ha.trans ha1.le
  have qa : 0 ≤ a' := by exact_mod_cast ha'
  obtain ⟨x, y, H, δ, s⟩ := parity_shape (cP := ((⌈cP⌉₊ : ℕ) : ℝ)) ha' ha2
  refine ⟨x, y, H, ⌈cP⌉₊, KP', cU', a', s.exps, qK, qc, qa, ?_, ?_⟩
  · refine prog_rcorrect parProg_good kb D s.hy s.H_ge.2 s.H_ge.1 ?_ qc qa qa hD hcost'
    intro c b _ hcb
    change c * (b + c * c) ≤ _
    calc c * (b + c * c) ≤ c * (b + b) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hcb _)
      _ = 2 * (c * b) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)
  · exact prog_rfast parProg_good kb D s (by norm_num) (parProg_within s.hy) qK qc qa qa

/-- **`N^(1/5)` for the parity of the length**, randomised. -/
theorem rparity_lower (𝒜' : ROMvAlg → Prop) (kb : ℕ) (D : RWLStruct)
    (hclass : ∀ (x y H cP' : ℕ) (KP' cU' a' : ℚ), TileExps x y H → 0 ≤ KP' → 0 ≤ cU' → 0 ≤ a' →
      𝒜' (rparityAlg kb x y H D cP' KP' cU' a'))
    (hOMv : ROMvConj 𝒜') (hD : D.RCorrectUpTo (· % 2)) (cP KP a : ℝ) (U Q : ℕ → ℝ)
    (hcost : D.RCostW cP KP U Q) (hU : Rate U a) (hQ : Rate Q a) (ha : 0 ≤ a) : 1 / 5 ≤ a := by
  by_contra h
  obtain ⟨x, y, H, cP', KP', cU', a', h0, h1, h2, h3, hC, ε, hε, hF⟩ :=
    rparity_reduction kb D hD cP KP a U Q hcost hU hQ ha (not_le.mp h)
  exact hOMv ε hε _ (hclass x y H cP' KP' cU' a' h0 h1 h2 h3) ⟨hC, hF⟩

end RangeLIS.Lower.Whole
