import RangeLIS.PaperText.UniformNums
import RangeLIS.PaperText.YGrowSpaceMain

/-!
# The program for `thm:space` with computed numbers

`cubeSpace T M R` contains two things that are computed without a step: `O6.fuelOf`, the limit for the rounds of the walk, in which there is `log₂ M`, and in `Headline.ranks` the powers of two `2^⌈log₂(800 T 2^j)⌉` by which a random word is reduced. Here preprocessing computes both once, with counted steps, and stores them.

| text | Lean |
|---|---|
| `S = ⌈n^{1/3}⌉` (here `side (n+3)`), `Q`, the bits of a random number, the limit for the walk, the ranges of the random ranks | `spaceN`, `spaceN_spec` |
| the program that reads these numbers | `spaceK`, `tapeK`; `runK`, `prepK`, `costsK`, `memK` for a whole run |
| it does what `cubeSpace` does | `spaceK_eq`, `tapeK_eq`, `runs_eq` |
| the number of slots for a list of at most `N` places | `slotT` |
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace RangeLIS.PaperText.Cube.Uniform

open RangeLIS.PaperText Steps DynLIS.CubeOuter DynLIS.Headline DirectLIS RangeLIS.PaperText.Uni

-- Without this Lean unfolds the numbers in the proofs by `rfl` below.
attribute [local irreducible] Shared.width side repetitions O6.fuelOf

/-- What preprocessing computes: `T` (the text's `S`; `M = T²`), `R` (the text's `Q`), the bits of a random word, the limit for the walk, and for each scale `j ≤ log₂ M` the range of the random ranks. -/
structure SpaceNums where
  T : ℕ
  R : ℕ
  w : ℕ
  fuel : ℕ
  pows : Array ℕ

/-- The words that they take. -/
def SpaceNums.cells (k : SpaceNums) : ℕ := 4 + k.pows.size

/-- `[p, 2p, 4p, …]`, `m` numbers. -/
def doubS (p : ℕ) : ℕ → Steps (List ℕ)
  | 0 => do tick; return []
  | m + 1 => do
    tick
    let l ← doubS (2 * p) m
    return p :: l

theorem doubS_spec : ∀ m p : ℕ, (doubS p m).val = (List.range m).map (fun j => p * 2 ^ j) ∧ (doubS p m).cost = m + 1
  | 0, _ => ⟨rfl, rfl⟩
  | m + 1, p => by
    obtain ⟨h1, h2⟩ := doubS_spec m (2 * p)
    refine ⟨?_, by simp only [doubS, cost_bind, cost_tick, cost_pure, h2]; omega⟩
    simp only [doubS, val_bind, val_pure, h1, List.range_succ_eq_map, List.map_cons, List.map_map, pow_zero, mul_one]
    congr 1
    exact List.map_congr_left fun j _ => by simp only [Function.comp, pow_succ]; ring

/-- **All numbers** from `n` and `q`. -/
def spaceN (q n : ℕ) : Steps SpaceNums := do
  tick
  let l ← lgT (n + 4)
  let x ← rootT (n + 4) 3 1 l
  let T := max 5 x
  let a ← logT (n + 3) (n + 3)
  let m ← logT (T ^ 2) (T ^ 2)
  let p ← powT 2 m
  let w ← clogT (800 * (T * p))
  let c ← clogT (800 * T)
  let p₀ ← powT 2 c
  let L ← doubS p₀ (m + 1)
  let A ← toArrayL L
  let R := 32 * ((a + 1) * q)
  return ⟨T, R, w, R * (1 * (2 * T ^ 2 * (m + 1)) / T) + 3, A⟩

/-- The right ones. -/
def stdK (q n : ℕ) : SpaceNums :=
  let T := side (n + 3)
  let R := repetitions (n + 3) q
  ⟨T, R, Shared.width T (T ^ 2), O6.fuelOf T (T ^ 2) R 1, ((List.range (Nat.log 2 (T ^ 2) + 1)).map fun j => 2 ^ Nat.clog 2 (800 * T) * 2 ^ j).toArray⟩

/-- `side n = max 5 (⌊n^{1/3}⌋ + 1)`, and `⌊n^{1/3}⌋ + 1` is the smallest `x` with `x³ ≥ n + 1`. -/
theorem side_root (n : ℕ) : max 5 (rootT (n + 1) 3 1 (lg (n + 1))).val = side n := by
  obtain ⟨⟨-, -, h1, h2⟩, -⟩ := rootT_spec (n := n + 1) (by omega) (by norm_num : 1 ≤ 3) le_rfl
  unfold side
  congr 1
  set x := (rootT (n + 1) 3 1 (lg (n + 1))).val
  set g := Nat.findGreatest (fun t => t ^ 3 ≤ n) n
  have g1 : g ^ 3 ≤ n := Nat.findGreatest_spec (P := fun t => t ^ 3 ≤ n) (Nat.zero_le n) (by norm_num)
  have g2 : ¬ (g + 1) ^ 3 ≤ n := fun h => by
    have : g + 1 ≤ g := Nat.le_findGreatest (P := fun t => t ^ 3 ≤ n) ((Nat.le_self_pow (by norm_num) _).trans h) h
    omega
  rw [one_mul] at h1 h2
  have a1 : x ≤ g + 1 := by
    by_contra h
    have : (g + 1) ^ 3 ≤ (x - 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have a2 : g < x := by
    by_contra h
    have : x ^ 3 ≤ g ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  omega

set_option maxHeartbeats 1000000 in
theorem spaceN_spec (q n : ℕ) : (spaceN q n).val = stdK q n ∧ (spaceN q n).cost ≤ 40 * n + 500 ∧ (stdK q n).cells ≤ (spaceN q n).cost := by
  obtain ⟨l1, l2⟩ := lgT_spec (n + 4)
  have s := side_root (n + 3)
  obtain ⟨⟨-, r1, -⟩, r4⟩ := rootT_spec (n := n + 4) (by omega) (by norm_num : 1 ≤ 3) le_rfl
  have hT : (stdK q n).cells = 4 + (Nat.log 2 (side (n + 3) ^ 2) + 1) := by simp [SpaceNums.cells, stdK]
  set T := side (n + 3) with hT'
  have T5 : 5 ≤ T := by rw [hT', side]; exact le_max_left _ _
  obtain ⟨a1, a2⟩ := logT_spec (n + 3) (n + 3) (by omega)
  obtain ⟨m1, m2⟩ := logT_spec (T ^ 2) (T ^ 2) (by omega)
  obtain ⟨p1, p2⟩ := powT_spec 2 (Nat.log 2 (T ^ 2))
  have T1 : 1 ≤ T * 2 ^ Nat.log 2 (T ^ 2) := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  obtain ⟨w1, w2⟩ := clogT_spec (m := 800 * (T * 2 ^ Nat.log 2 (T ^ 2))) (by omega)
  obtain ⟨c1, c2⟩ := clogT_spec (m := 800 * T) (by omega)
  obtain ⟨q1, q2⟩ := powT_spec 2 (Nat.clog 2 (800 * T))
  obtain ⟨d1, d2⟩ := doubS_spec (Nat.log 2 (T ^ 2) + 1) (2 ^ Nat.clog 2 (800 * T))
  have cost : (spaceN q n).cost = 1 + ((lgT (n + 4)).cost + ((rootT (n + 4) 3 1 (lg (n + 4))).cost + ((logT (n + 3) (n + 3)).cost + ((logT (T ^ 2) (T ^ 2)).cost + (Nat.log 2 (T ^ 2) + 1 + ((clogT (800 * (T * 2 ^ Nat.log 2 (T ^ 2)))).cost + ((clogT (800 * T)).cost +
      (Nat.clog 2 (800 * T) + 1 + (Nat.log 2 (T ^ 2) + 1 + 1 + (Nat.log 2 (T ^ 2) + 1 + 1)))))))))) := by
    simp only [spaceN, cost_bind, cost_tick, cost_pure, l1, s, m1, p1, p2, c1, q1, q2, d1, d2, toArrayL, List.length_map, List.length_range, Nat.add_zero]
  refine ⟨?_, ?_, by rw [cost, hT]; omega⟩
  · simp only [spaceN, val_bind, val_pure, l1, s, a1, m1, p1, w1, c1, q1, d1, toArrayL]
    have hw : Shared.width T (T ^ 2) = Nat.clog 2 (800 * (T * 2 ^ Nat.log 2 (T ^ 2))) := by rw [Shared.width]
    have hr : repetitions (n + 3) q = 32 * ((Nat.log 2 (n + 3) + 1) * q) := by rw [repetitions]
    simp only [stdK, ← hT']
    rw [O6.fuelOf, hw, hr]
  · rw [cost]
    have x1 : lg (n + 4) ≤ n + 6 := by have := Nat.log_lt_self 2 (x := n + 4 + 2) (by omega); rw [lg_eq]; omega
    have x2 : T ≤ 2 ^ (lg (n + 4) + 3) := by
      rw [← s, pow_add]
      refine max_le (le_trans (by norm_num) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))) (r1.trans ((lt_two_lg (n + 4)).le.trans (Nat.le_mul_of_pos_right _ (by norm_num))))
    have x3 : Nat.log 2 (T ^ 2) ≤ 2 * lg (n + 4) + 6 := by
      refine (Nat.log_mono_right (b := 2) (Nat.pow_le_pow_left x2 2)).trans ?_
      rw [← pow_mul, Nat.log_pow (by norm_num)]; omega
    have x4 : Nat.clog 2 (800 * (T * 2 ^ Nat.log 2 (T ^ 2))) ≤ 3 * lg (n + 4) + 19 := by
      refine Nat.clog_le_of_le_pow ?_
      calc 800 * (T * 2 ^ Nat.log 2 (T ^ 2)) ≤ 2 ^ 10 * (2 ^ (lg (n + 4) + 3) * 2 ^ (2 * lg (n + 4) + 6)) :=
            Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul x2 (Nat.pow_le_pow_right (by norm_num) x3))
        _ = _ := by rw [← pow_add, ← pow_add]; exact congrArg (2 ^ ·) (by omega)
    have x6 : Nat.clog 2 (800 * T) ≤ lg (n + 4) + 13 := by
      refine Nat.clog_le_of_le_pow ?_
      calc 800 * T ≤ 2 ^ 10 * 2 ^ (lg (n + 4) + 3) := Nat.mul_le_mul (by norm_num) x2
        _ = _ := by rw [← pow_add]; exact congrArg (2 ^ ·) (by omega)
    have x5 : Nat.log 2 (n + 3) ≤ n + 3 := Nat.log_le_self 2 _
    omega

/-! ## The program -/

/-- `kitAt`, with the limit `fuel`. -/
def kitK (M R T fuel n : ℕ) (l r : ℤ) :=
  O6.Kit.mk (quietAt M R T 1 n l r) (tableOps M _ _) (longAt T n l r) (O3.half (legsAt T n l r)) (shortAt n l r) fuel

/-- **`cubeSpace`, with the stored numbers.** -/
def spaceK (k : SpaceNums) : ChainOps (Space.State (Slow.Chain Words.BlockT)) (k.T ^ 2) k.R :=
  spaceOps (slowOps (O7.Blocks.of fun n l r => O6.eventOps (kitK (k.T ^ 2) k.R k.T k.fuel n l r)) cubePrice k.T 1) startPrice 1

/-- What the program reads of the random words: at scale `j`, word `r` gives the rank `1 + (word mod p)`, where `p` is the stored power of two. Two array cells and `O(1)` operations. -/
def tapeK (k : SpaceNums) (words : Fin k.R → Fin (2 ^ k.w)) : Tape (Shared.Scale (k.T ^ 2)) k.R := fun j r => (words r : ℕ) % k.pows.getD j 1 + 1

/-- The limit and the table belong to `T` and `R`. -/
structure SpaceNums.Fits (k : SpaceNums) : Prop where
  T : 1 ≤ k.T
  fuel : k.fuel = O6.fuelOf k.T (k.T ^ 2) k.R 1
  pows : k.pows = ((List.range (Nat.log 2 (k.T ^ 2) + 1)).map fun j => 2 ^ Nat.clog 2 (800 * k.T) * 2 ^ j).toArray

theorem stdK_fits (q n : ℕ) : (stdK q n).Fits :=
  ⟨by have : 5 ≤ side (n + 3) := by rw [side]; exact le_max_left _ _
      exact (by omega : 1 ≤ side (n + 3)), rfl, rfl⟩

theorem spaceK_eq {k : SpaceNums} (h : k.Fits) : spaceK k = cubeSpace k.T (k.T ^ 2) k.R := by
  obtain ⟨T, R, w, f, p⟩ := k
  obtain ⟨-, h, -⟩ := h
  dsimp only at h; subst h
  rfl

theorem clog_double (x j : ℕ) (hx : 1 ≤ x) : Nat.clog 2 (x * 2 ^ j) = Nat.clog 2 x + j := by
  refine le_antisymm (Nat.clog_le_of_le_pow ?_) ?_
  · rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.le_pow_clog one_lt_two x)
  · have h := Nat.le_pow_clog one_lt_two (x * 2 ^ j)
    have h1 : j ≤ Nat.clog 2 (x * 2 ^ j) := (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ hx).trans h)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' h1
    rw [hd, pow_add] at h
    rw [hd]
    exact Nat.add_le_add_right (Nat.clog_le_of_le_pow (Nat.le_of_mul_le_mul_right h (Nat.two_pow_pos j))) j

theorem tapeK_eq {k : SpaceNums} (h : k.Fits) (words : Fin k.R → Fin (2 ^ k.w)) : tapeK k words = ranks k.T (k.T ^ 2) words := by
  obtain ⟨T, R, w, f, p⟩ := k
  obtain ⟨h1, -, h⟩ := h
  dsimp only at h1 h; subst h
  funext j r
  have e : (((List.range (Nat.log 2 (T ^ 2) + 1)).map fun j => 2 ^ Nat.clog 2 (800 * T) * 2 ^ j).toArray).getD j 1 = 2 ^ Nat.clog 2 (800 * (T * 2 ^ (j : ℕ))) := by
    have hj : (j : ℕ) < Nat.log 2 (T ^ 2) + 1 := j.2
    rw [← mul_assoc, clog_double _ _ (by omega), pow_add]
    simp [hj]
  exact congrArg (fun x => (words r : ℕ) % x + 1) e

/-! ## A run of `s` assignments: `cubeRun`, `cubePrep`, `cubeCosts`, `cubeMemory` with the stored numbers -/

section
variable (k : SpaceNums) (words : Fin k.R → Fin (2 ^ k.w)) (U : ℕ) (a₀ : DynLIS.Arr) (policy : List ℕ → ℕ × ℤ) (s : ℕ)

/-- The state after `start`, with its steps. -/
def startOf : Steps (Space.State (Slow.Chain Words.BlockT)) := (spaceK k).start U (tapeK k words) a₀

/-- The lengths reported, in order, and all steps of the assignments. -/
def runK : List ℕ × ℕ := play (spaceK k) policy (tapeK k words) s (startOf k words U a₀).val []

/-- The steps of `start`, and one for each random bit. -/
def prepK : ℕ := k.w * k.R + (startOf k words U a₀).cost

/-- The steps of each assignment. -/
def costsK : List ℕ := costs (spaceK k) policy (tapeK k words) s (startOf k words U a₀).val []

/-- The memory after `s` assignments. -/
def memK : ℕ := prepK k words U a₀ + (Space.ledger (spaceK k) policy (tapeK k words) s (startOf k words U a₀).val [] ⟨0, 0, 0⟩).total
end

theorem prep_eq {k : SpaceNums} (h : k.Fits) (words : Fin k.R → Fin (2 ^ k.w)) (U : ℕ) (a₀ : DynLIS.Arr) : prepK k words U a₀ = RangeLIS.Headline.cubePrep (cubeSpace k.T (k.T ^ 2) k.R) U a₀ k.T words := by
  unfold prepK startOf RangeLIS.Headline.cubePrep
  rw [tapeK_eq h, spaceK_eq h]

theorem runs_eq {k : SpaceNums} (h : k.Fits) (words : Fin k.R → Fin (2 ^ k.w)) (U : ℕ) (a₀ : DynLIS.Arr) (policy : List ℕ → ℕ × ℤ) (s : ℕ) : let E := cubeSpace k.T (k.T ^ 2) k.R
    runK k words U a₀ policy s = RangeLIS.Headline.cubeRun E U a₀ policy k.T words s ∧ prepK k words U a₀ = RangeLIS.Headline.cubePrep E U a₀ k.T words ∧
    costsK k words U a₀ policy s = RangeLIS.Headline.cubeCosts E U a₀ policy k.T words s ∧ memK k words U a₀ policy s = RangeLIS.Headline.cubeMemory E U a₀ policy k.T words s := by
  intro E
  unfold memK runK costsK prepK startOf RangeLIS.Headline.cubeMemory RangeLIS.Headline.cubeRun RangeLIS.Headline.cubeCosts RangeLIS.Headline.cubePrep
  rw [tapeK_eq h, spaceK_eq h]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## The number of slots -/

/-- `slotN N` from `N`. -/
def slotT (N : ℕ) : Steps ℕ := do
  let p ← Gap.slotNums N
  let w ← powT 2 p.2
  return p.1 * w

theorem slotT_spec (N : ℕ) : (slotT N).val = Gap.slotN N ∧ (slotT N).cost ≤ 3 * PivotAlg.lg N + 8 := by
  obtain ⟨h1, h2⟩ := Gap.slotNums_spec N
  obtain ⟨p1, p2⟩ := powT_spec 2 (Gap.slotH N)
  refine ⟨by simp only [slotT, val_bind, val_pure, h1, p1]; rfl, ?_⟩
  have h : Gap.slotH N ≤ PivotAlg.lg N := by
    have := Nat.log_mono_right (b := 2) ((Nat.div_le_self N (PivotAlg.lg N)).trans (Nat.le_add_right N 2))
    rw [Gap.slotH]; conv_rhs => rw [PivotAlg.lg]
    omega
  simp only [slotT, cost_bind, cost_pure, h1, p2]
  omega

end RangeLIS.PaperText.Cube.Uniform
