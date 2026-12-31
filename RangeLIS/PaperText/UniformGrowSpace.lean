import RangeLIS.PaperText.UniformSpaceRun
import RangeLIS.PaperText.UniformCube

/-!
# `cor:growth` for `thm:space`, for one program that computes its numbers

`thm_space_grow` speaks of `spaceFam U q`, where `T`, `R` and the number of bits of a random word are given for each `N`. Here every build computes them for its own `N` with counted steps (`spaceN`), with the limit for the walk and the powers of two that reduce the random words, stores these numbers, and the operations read them.

| text | Lean |
|---|---|
| the structures that are built | `spaceFamU`; `startS_eq`, `stepS_eq`: they do what those of `spaceFam` do |
| `cor:growth`, whole array, bounded space | `thm_space_grow_uniform` |

As in `UniformGrowCube.lean`, `buildS` computes `need N` a second time, to move on in the stream of random bits; `start` pays for it.
-/

set_option linter.style.longLine false
set_option autoImplicit false

open Finset

namespace RangeLIS.PaperText.Cube.Uniform

open RangeLIS.PaperText RangeLIS.PaperText.Cube Steps RangeLIS.Gap
open RangeLIS.PaperText.XGap (Edit startG)
open RangeLIS.PaperText.Cube.GapList (IsAdvL)
open RangeLIS.PaperText.Cube.GrowList
open DynLIS.CubeOuter DirectLIS DynLIS.Headline
open RangeLIS.Headline (cubeMemory prob)
open RangeLIS.PaperText.Uni

-- Without this Lean unfolds the numbers in the proofs by `rfl` below.
attribute [local irreducible] Shared.width side repetitions O6.fuelOf spaceN slotT

/-- The numbers for lists of at most `N` places: first the number of slots. -/
def spaceNL (q N : ℕ) : Steps SpaceNums := do
  let s ← slotT N
  spaceN q (s + 1)

/-- The right ones. -/
def stdL (q N : ℕ) : SpaceNums :=
  ⟨spT N, spR q N, spW N, O6.fuelOf (spT N) (spT N ^ 2) (spR q N) 1, ((List.range (Nat.log 2 (spT N ^ 2) + 1)).map fun j => 2 ^ Nat.clog 2 (800 * spT N) * 2 ^ j).toArray⟩

theorem stdL_eq (q N : ℕ) : stdK q (slotN N + 1) = stdL q N := rfl

theorem stdL_fits (q N : ℕ) : (stdL q N).Fits := stdL_eq q N ▸ stdK_fits _ _

theorem spaceNL_spec (q N : ℕ) : (spaceNL q N).val = stdL q N ∧ (spaceNL q N).cost ≤ 520 * N + 1100 ∧ (stdL q N).cells ≤ (spaceNL q N).cost := by
  obtain ⟨h1, h2⟩ := slotT_spec N
  obtain ⟨g1, g2, g3⟩ := spaceN_spec q (slotN N + 1)
  have e : (spaceNL q N).cost = (slotT N).cost + (spaceN q (slotN N + 1)).cost := by simp only [spaceNL, cost_bind, h1]
  have hs : slotN N ≤ 12 * N + 12 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; decide
    · exact (slotN_le' h).trans (by omega)
  have hl : PivotAlg.lg N ≤ N + 2 := by have := Nat.log_lt_self 2 (x := N + 2) (by omega); rw [PivotAlg.lg]; omega
  refine ⟨by simp only [spaceNL, val_bind, h1]; exact g1.trans (stdL_eq q N), by rw [e]; omega, by rw [e, ← stdL_eq]; exact g3.trans (Nat.le_add_left _ _)⟩

attribute [local irreducible] spaceNL

/-- The numbers, with the proof that they are the right ones. -/
abbrev Tri (q N : ℕ) : Type := {k : SpaceNums // k = stdL q N}

theorem Tri.words {q N : ℕ} (k : Tri q N) : SpMem q N = (Fin k.1.R → Fin (2 ^ k.1.w)) := by
  obtain ⟨_, h⟩ := k; subst h; rfl

/-- The random words from the stream, for the computed numbers. -/
def wordsK (k : SpaceNums) (w : Bits) : Fin k.R → Fin (2 ^ k.w) := fun i => finFunctionFinEquiv (GrowList.rows k.R k.w (fun j => w j) i)

/-- Preprocessing with the numbers `k`. -/
def startK (k : SpaceNums) (w : Bits) (N U : ℕ) (xs : List (Option ℤ)) : Steps ((Fin k.R → Fin (2 ^ k.w)) × GapSt × Space.State (Slow.Chain Words.BlockT)) := do
  readBits (k.R * k.w)
  let words := wordsK k w
  let p ← GapSpace.preL (spaceK k) (tapeK k words) N U xs
  return (words, p)

/-- One assignment to a cell, with the numbers `k`. -/
def stepK (k : SpaceNums) (words : Fin k.R → Fin (2 ^ k.w)) : ℕ × ℤ → Space.State (Slow.Chain Words.BlockT) → Steps (Space.State (Slow.Chain Words.BlockT) × ℕ) :=
  GapSpace.stepB (spaceK k) (tapeK k words)

/-- The numbers of `start`. -/
def twiceS (q N : ℕ) : Steps (Tri q N) := proved (do let _ ← spaceNL q N; spaceNL q N) (spaceNL_spec q N).1

/-- **The structures of `thm_space_list`** for each `N`; they compute their numbers. `start` computes them twice: the second time is the computation of `need N`, by which `buildS` moves on in the stream of bits. -/
def spaceFamU (U q : ℕ) : Fam where
  Mem N := Tri q N × SpMem q N
  St _ := Space.State (Slow.Chain Words.BlockT)
  need N := let k := (spaceNL q N).val; k.R * k.w
  start N u xs := do
    let k ← twiceS q N
    let p ← startK k.1 (stream u) N U xs
    return ((k, cast (Tri.words k).symm p.1), p.2)
  step _ m := stepK m.1.1 (cast (Tri.words m.1) m.2)

variable {U q N : ℕ}

theorem need_eq : (spaceFamU U q).need N = (spaceFam U q).need N := by
  change (spaceNL q N).val.R * (spaceNL q N).val.w = _
  rw [(spaceNL_spec q N).1]; exact congrArg (spR q N * ·) rfl

/-- Equal numbers, equal steps. -/
theorem stepK_cast {k k' : SpaceNums} (h : k = k') (e : (Fin k'.R → Fin (2 ^ k'.w)) = (Fin k.R → Fin (2 ^ k.w))) (words : Fin k'.R → Fin (2 ^ k'.w)) : stepK k (cast e words) = stepK k' words := by
  subst h; rfl

theorem stepK_fits {k : SpaceNums} (h : k.Fits) (words : Fin k.R → Fin (2 ^ k.w)) : stepK k words = GapSpace.stepB (cubeSpace k.T (k.T ^ 2) k.R) (ranks k.T (k.T ^ 2) words) := by
  unfold stepK; rw [tapeK_eq h, spaceK_eq h]

theorem startK_fits {k : SpaceNums} (h : k.Fits) (w : Bits) (xs : List (Option ℤ)) : startK k w N U xs = (do
    readBits (k.R * k.w)
    let p ← GapSpace.preL (cubeSpace k.T (k.T ^ 2) k.R) (ranks k.T (k.T ^ 2) (wordsK k w)) N U xs
    return (wordsK k w, p)) := by
  unfold startK; simp only [tapeK_eq h, spaceK_eq h]

theorem stepS_eq (k : Tri q N) (words : SpMem q N) : (spaceFamU U q).step N (k, words) = (spaceFam U q).step N words :=
  (stepK_cast k.2 (Tri.words k) words).trans (stepK_fits (stdL_fits _ _) words)

theorem startK_eq (w : Bits) (xs : List (Option ℤ)) : startK (stdL q N) w N U xs = (spaceFam U q).start N (fun i => w i) xs := startK_fits (stdL_fits _ _) w xs

/-- First some numbers, then a program that uses them. -/
theorem first_nums {κ α β : Type} {σ : κ → Type} (S : Steps κ) (F : (k : κ) → Steps (σ k × β)) (g : (k : κ) → σ k → α) (o : Steps (α × β)) (h : ∀ k, g k (F k).val.1 = o.val.1 ∧ (F k).val.2 = o.val.2 ∧ (F k).cost = o.cost) :
    let s : Steps ((κ × α) × β) := do
      let k ← S
      let p ← F k
      return ((k, g k p.1), p.2)
    s.val.1.2 = o.val.1 ∧ s.val.2 = o.val.2 ∧ s.cost = S.cost + o.cost :=
  ⟨(h S.val).1, (h S.val).2.1, congrArg (S.cost + ·) (h S.val).2.2⟩

theorem startK_old (w : Bits) (xs : List (Option ℤ)) (k : Tri q N) : cast (Tri.words k).symm (startK k.1 w N U xs).val.1 = ((spaceFam U q).start N (fun i => w i) xs).val.1 ∧
    (startK k.1 w N U xs).val.2 = ((spaceFam U q).start N (fun i => w i) xs).val.2 ∧ (startK k.1 w N U xs).cost = ((spaceFam U q).start N (fun i => w i) xs).cost := by
  have e := startK_eq (U := U) (q := q) (N := N) w xs
  obtain ⟨_, rfl⟩ := k
  exact ⟨(cast_eq _ _).trans (congrArg (fun s => s.val.1) e), congrArg (fun s => s.val.2) e, congrArg (fun s => s.cost) e⟩

theorem twiceS_cost : (twiceS q N).cost = (spaceNL q N).cost + (spaceNL q N).cost := rfl

theorem startS_eq (u : Fin ((spaceFamU U q).need N) → Fin 2) (xs : List (Option ℤ)) : let old := (spaceFam U q).start N (fun i => stream u i) xs
    ((spaceFamU U q).start N u xs).val.1.2 = old.val.1 ∧ ((spaceFamU U q).start N u xs).val.2 = old.val.2 ∧ ((spaceFamU U q).start N u xs).cost = (spaceNL q N).cost + (spaceNL q N).cost + old.cost := by
  have h := first_nums (twiceS q N) (fun k => startK k.1 (stream u) N U xs) (fun k => cast (Tri.words k).symm) ((spaceFam U q).start N (fun i => stream u i) xs) (startK_old (stream u) xs)
  exact ⟨h.1, h.2.1, h.2.2.trans (congrArg (· + _) twiceS_cost)⟩

/-- What is known of `spaceFam` holds for `spaceFamU`, with the steps of `spaceNL`. -/
theorem fineS {J₁ J₁' : SpMem q N → GapSt × Space.State (Slow.Chain Words.BlockT) → Prop} {J₂ J₂' : SpMem q N → GapSt × Space.State (Slow.Chain Words.BlockT) → Edit → Prop} {P P' X X' : ℝ} {xs : List (Option ℤ)} {adv : List ℕ → Edit} {t : ℕ}
    {u : Fin ((spaceFamU U q).need N) → Fin 2} (h : Fine (spaceFam U q) U N J₁ J₂ P X xs adv t fun i => stream u i)
    (hP : ((spaceNL q N).cost + (spaceNL q N).cost : ℕ) + P ≤ P') (hX : X ≤ X') (h1 : ∀ m S, J₁ m S → J₁' m S) (h2 : ∀ m S e, J₂ m S e → J₂' m S e) :
    Fine (spaceFamU U q) U N (fun m => J₁' m.2) (fun m => J₂' m.2) P' X' xs adv t u := by
  obtain ⟨e1, e2, e3⟩ := startS_eq (U := U) u xs
  have st : (spaceFamU U q).step N ((spaceFamU U q).start N u xs).val.1 = (spaceFam U q).step N ((spaceFam U q).start N (fun i => stream u i) xs).val.1 := by
    rw [← e1]; exact stepS_eq _ _
  constructor
  · rw [st, e2]; exact h.rep
  · rw [e3, Nat.cast_add]; exact (add_le_add le_rfl h.start).trans hP
  · rw [st, e2]; exact fun i hi hs => (h.set i hi hs).trans hX
  · rw [st, e2]; exact fun k hk => (h.sum k hk).trans (mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _))
  · rw [st, e2]
    intro i hi
    change _
    rw [e1]; exact h1 _ _ (h.st i hi)
  · rw [st, e2]
    intro i hi
    change _
    rw [e1]; exact h2 _ _ _ (h.op i hi)

/-- The numbers for `N` places cost less than the rest, and they take less room. -/
theorem spaceNL_le (hN : 2 ≤ N) (U : ℕ) : (((spaceNL q N).cost + (spaceNL q N).cost : ℕ) : ℝ) ≤ 2200 * 2 ^ 48 * N * Real.log (N + U) ^ 48 ∧ ((stdL q N).cells : ℝ) ≤ 2200 * 2 ^ 48 * N * Real.log (N + U) ^ 48 := by
  obtain ⟨-, h, c⟩ := spaceNL_spec q N
  have L1 : 1 ≤ 2 * Real.log ((N : ℝ) + U) := by
    have := Real.log_two_gt_d9
    have : (0 : ℝ) ≤ U := Nat.cast_nonneg _
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ N + U by linarith)
    linarith
  have L48 : (1 : ℝ) ≤ 2 ^ 48 * Real.log ((N : ℝ) + U) ^ 48 := by rw [← mul_pow]; exact one_le_pow₀ L1
  have key : (2200 : ℝ) * N ≤ 2200 * 2 ^ 48 * N * Real.log (N + U) ^ 48 := by
    calc _ = 2200 * (N : ℝ) * 1 := (mul_one _).symm
      _ ≤ 2200 * (N : ℝ) * (2 ^ 48 * Real.log ((N : ℝ) + U) ^ 48) := mul_le_mul_of_nonneg_left L48 (by positivity)
      _ = _ := by ring
  exact ⟨le_trans (by exact_mod_cast (by omega : (spaceNL q N).cost + (spaceNL q N).cost ≤ 2200 * N)) key, le_trans (by exact_mod_cast (by omega : (stdL q N).cells ≤ 2200 * N)) key⟩

theorem lay_eq (u : Fin ((spaceFamU U q).need N) → Fin 2) (xs : List (Option ℤ)) : ((spaceFamU U q).start N u xs).val.2.1 = (startG N xs).val := by
  rw [(startS_eq u xs).2.1]
  change (GapSpace.preL (spE q N) (spO (wordsOf q N _)) N U xs).val.1 = _
  simp only [GapSpace.preL, val_bind, val_pure]

theorem SpAt.mono {Z Z' : ℕ → ℝ} (h : Z N ≤ Z' N) (m : SpMem q N) (S : GapSt × Space.State (Slow.Chain Words.BlockT)) : SpAt U q Z N m S → SpAt U q Z' N m S
  | ⟨⟨y, y1, y2⟩, r⟩ => ⟨⟨y, y1, y2.trans h⟩, r⟩

theorem SpIn.mono {Z Z' : ℕ → ℝ} (h : Z N ≤ Z' N) (m : SpMem q N) (S : GapSt × Space.State (Slow.Chain Words.BlockT)) (e : Edit) (H : SpIn U q Z N m S e) : SpIn U q Z' N m S e := fun z k hk => by
  obtain ⟨y, y1, y2⟩ := H z k hk
  exact ⟨y, y1, y2.trans (add_le_add h le_rfl)⟩

/-- The state between the operations, and inside them, for `spaceFamU`: the numbers that are stored are taken off the bound for the memory. -/
abbrev AtU (U q : ℕ) (K : ℝ) (N : ℕ) (m : (spaceFamU U q).Mem N) : GapSt × Space.State (Slow.Chain Words.BlockT) → Prop := SpAt U q (fun N => K * N * Real.log (N + U) ^ 48 - (stdL q N).cells) N m.2
@[inherit_doc AtU] abbrev InU (U q : ℕ) (K : ℝ) (N : ℕ) (m : (spaceFamU U q).Mem N) : GapSt × Space.State (Slow.Chain Words.BlockT) → Edit → Prop := SpIn U q (fun N => K * N * Real.log (N + U) ^ 48 - (stdL q N).cells) N m.2

/-- **`thm_space_list` for `spaceFamU`**, for one length `N`. -/
theorem space_fineU (a e : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ N U : ℕ, 2 ≤ N → let q := 2 * (a + 1) + 8 + (a + e + 1); let F := spaceFamU U q
    (F.need N : ℝ) ≤ K * Real.log N ^ 2 ∧ ∀ xs : List (Option ℤ), xs.length ≤ N → (∀ v, some v ∈ xs → |v| ≤ U) → ∀ adv, IsAdvL U adv → ∀ t ≤ N ^ a,
      1 - 1 / (N : ℝ) ^ (a + e + 1) ≤ Pr fun u => Fine F U N (AtU U q K N) (InU U q K N) (K * N * Real.log (N + U) ^ 48) (K * (N : ℝ) ^ (1/3 : ℝ) * Real.log (N + U) ^ 48) xs adv t u := by
  obtain ⟨K₁, h⟩ := thm_space_list a (a + e + 1)
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = |K₁| + 2200 * 2 ^ 48 := ⟨_, rfl⟩
  have k0 : (0 : ℝ) ≤ 2200 * 2 ^ 48 := by positivity
  have hK1 : |K₁| ≤ K₂ := by rw [hK₂]; exact le_add_of_nonneg_right k0
  refine ⟨K₂, (abs_nonneg _).trans hK1, fun N U hN2 => ?_⟩
  intro q F
  refine ⟨?_, fun xs hx hU adv hadv t ht => ((h N U hN2).2 xs hx hU adv hadv t ht).trans ?_⟩
  · have e1 : F.need N = spW N * spR q N := (need_eq (U := U)).trans (Nat.mul_comm _ _)
    rw [e1]
    exact (h N U hN2).1.trans (mul_le_mul_of_nonneg_right ((le_abs_self K₁).trans hK1) (sq_nonneg _))
  rw [prob_eq_Pr]
  refine (Pr_equiv (wordsOf q N) _).symm.le.trans (Pr_row (need_eq (U := U)).ge (Pr_mono fun u hu => space_fine hN2 hx hU hadv hu) |>.trans (Pr_mono fun u hu => ?_))
  have x0 : 0 ≤ Real.log ((N : ℝ) + U) ^ 48 := pow_nonneg (by have := Real.log_natCast_nonneg (N + U); rwa [Nat.cast_add] at this) _
  obtain ⟨c1, c2⟩ := spaceNL_le (q := q) hN2 U
  have x3 : |K₁| * (N : ℝ) * Real.log (N + U) ^ 48 ≤ K₂ * N * Real.log (N + U) ^ 48 - (stdL q N).cells := by rw [hK₂]; linarith
  exact fineS hu ((add_le_add c1 le_rfl).trans_eq (by rw [hK₂]; ring)) (by gcongr) (SpAt.mono x3) (SpIn.mono x3)

end RangeLIS.PaperText.Cube.Uniform

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube Steps RangeLIS.Gap Cube.Uniform Cube.GrowList
open RangeLIS.PaperText.XGap (Edit)

/-- **`cor:growth` for `thm:space`, for one program that computes its numbers.** The statement is that of `thm_space_grow` (what it says is written there), for the structures `spaceFamU U q`. **The program gets** `n`, `U`, the list, the random bits, and the natural number `q`, which depends on `a` and `e` only. For each build it
computes its numbers (`SpaceNums`) for the length of the list at this moment. `(state i).mem.2` are the random words. The numbers in `(state i).mem.1` are more words, `cells` of them: `MemAt` and `MemIn` count what `spaceFam` stores, and here they are at most the bound **minus `cells`**, so with the numbers the memory has the bound of `thm_space_grow`. -/
theorem thm_space_grow_uniform (a e : ℕ) : ∃ K : ℝ, ∀ U : ℕ, let q := 2 * (a + 1) + 8 + (a + e + 1); let F := spaceFamU U q
    (∀ N, 2 ≤ N → 4 * (F.need N : ℝ) ≤ K * Real.log N ^ 2) ∧
    ∀ n, 2 ≤ n → ∀ xs : List (Option ℤ), xs.length ≤ n → (∀ v, some v ∈ xs → |v| ≤ U) → ∀ adv, GapList.IsAdvL U adv → ∀ t ≤ n ^ a, ∀ m : ℕ, (t + 1) * (K * Real.log (n + t) ^ 2) ≤ m →
      1 - 1 / (n : ℝ) ^ e ≤ Pr fun ω : Fin m → Fin 2 =>
        let pre := buildS F n (stream ω) xs
        let reports := (runG F U n pre.val adv t).val.2
        let state := gst F U n pre.val adv
        let len := fun i => (freeAt xs adv reports i).length
        (reports.length = t ∧ ∀ i < t, reports[i]? = some (lis (vals (freeAt xs adv reports (i+1))))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ 48 ∧
        (∀ i < t, GapList.isSet (ged F U n pre.val adv i) → (gct F U n pre.val adv i : ℝ) ≤ opB K 48 U n (len i)) ∧
        (∀ t' ≤ t, ∑ i ∈ movesG F U n pre.val adv t', (gct F U n pre.val adv i : ℝ) ≤ ∑ i ∈ movesG F U n pre.val adv t', opB K 48 U n (len i)) ∧
        (∀ i ≤ t, (state i).size ≤ 2 * max n (len i) ∧ MemAt U q (2 * (state i).size) (state i).mem.2 ((state i).lay, (state i).st) (memB K 48 U n (len i) - (state i).mem.1.1.cells)) ∧
        (∀ i < t, MemIn U q (2 * (state i).size) (state i).mem.2 ((state i).lay, (state i).st) (ged F U n pre.val adv i) (gtn F U n pre.val adv i) (memB K 48 U n (len i) - (state i).mem.1.1.cells)) ∧
        ∀ i ≤ t, GapList.GapNums (max (12 * (2 * (state i).size)) (U + 1)) (state i).lay ∧ GapSpace.Sized (slotN (2 * (state i).size) + 1) (U + 1) q (state i).st := by
  obtain ⟨K₂, hK, h⟩ := space_fineU a e
  have g1 : (1 : ℝ) ≤ 4 ^ 48 := one_le_pow₀ (by norm_num)
  have g2 : 10 * K₂ + 247 ≤ growK K₂ 48 := le_mul_of_one_le_right (by linarith) g1
  have g3 : growK K₂ 48 ≤ 2 * growK K₂ 48 := by linarith
  refine ⟨2 * growK K₂ 48, fun U => ?_⟩
  intro q F
  have need : ∀ N, 2 ≤ N → (F.need N : ℝ) ≤ K₂ * Real.log N ^ 2 := fun N hN => (h N U hN).1
  refine ⟨fun N hN => (mul_le_mul_of_nonneg_left (need N hN) zero_le_four).trans ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))), fun n hn xs hx hU adv hadv t ht m hm => ?_⟩
  have L := laws (F := F) (U := U) (n := n) (J₁ := AtU U q K₂) (J₂ := InU U q K₂) (K₀ := K₂) (δ := 1 / ((2 * n : ℕ) : ℝ) ^ (a + e + 1)) (C := 48) (T := t) hn hK
    (fun N u xs _ => lay_eq u xs) (fun N hN xs hx hU adv hadv t' ht' => ?_) need
  · have z := grow_good L (by positivity) t le_rfl xs hU (by rw [max_eq_left hx]) adv hadv m ?_
    · have b := builds_prob_pow (e := e) hn ht
      refine (by linarith : (1 : ℝ) - 1 / (n : ℝ) ^ e ≤ _).trans (z.trans (Pr_mono fun ω hω => ?_))
      obtain ⟨o1, o2, o3, o4⟩ := good_out hω
      have o5 := hω.start
      rw [max_eq_left hx] at o5
      have n0 : 0 ≤ (n : ℝ) * Real.log (n + U) ^ 48 := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by have := Real.log_natCast_nonneg (n + U); rwa [Nat.cast_add] at this) _)
      have up : ∀ k, opB (growK K₂ 48) 48 U n k ≤ opB (2 * growK K₂ 48) 48 U n k := fun k => by
        have : 0 ≤ Real.log ((max n k : ℕ) + U) ^ 48 := pow_nonneg (by have := Real.log_natCast_nonneg (max n k + U); rwa [Nat.cast_add] at this) _
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right g3 (Real.rpow_nonneg (Nat.cast_nonneg _) _)) this
      have fit := fun i (hi : i ≤ t) => (Nat.lt_or_eq_of_le hi).elim (fun g => hω.run.fits i g) (fun g => g ▸ hω.last)
      refine ⟨o1, o5.trans ((start_bound hK hn 48 U).trans ?_), fun i hi hs => (o2 i hi hs).trans (up _), fun t' h' => (o3 t' h').trans (sum_le_sum fun i _ => up _), fun i hi => ?_, fun i hi => ?_, fun i hi => (fit i hi).2.2⟩
      · rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right g3 n0
      · obtain ⟨f1, ⟨y, f2, f3⟩, -⟩ := fit i hi
        dsimp only
        rw [← o4 i hi]
        rw [congrArg SpaceNums.cells (gst F U n (buildS F n (stream ω) xs).val adv i).mem.1.2]
        refine ⟨f1.2, y, f2, f3.trans (sub_le_sub_right (le_trans ?_ (mem_bound hK hn 48 U f1)) _)⟩
        exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (L.R0 _))
      · obtain ⟨f1, -⟩ := fit i hi.le
        obtain ⟨f2, f3⟩ := hω.run.op i hi
        dsimp only
        rw [← o4 i hi.le, congrArg SpaceNums.cells (gst F U n (buildS F n (stream ω) xs).val adv i).mem.1.2]
        intro k hk
        obtain ⟨y, y1, y2⟩ := f2 (gtn F U n (buildS F n (stream ω) xs).val adv i) k hk
        exact ⟨y, y1, y2.trans ((add_le_add le_rfl f3).trans (by have := mem_bound hK hn 48 U f1; linarith))⟩
    · have b0 : 0 ≤ 4 * K₂ * Real.log (n + t) ^ 2 := by positivity
      have b1 := Nat.floor_le b0
      have : (((t + 1) * ⌊4 * K₂ * Real.log (n + t) ^ 2⌋₊ : ℕ) : ℝ) ≤ m := by
        push_cast
        refine le_trans ?_ hm
        refine mul_le_mul_of_nonneg_left (b1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))) (by positivity)
      exact_mod_cast this
  · -- the structure for `N` places
    have p := (h N U (by omega)).2 xs hx hU adv hadv t' (ht'.trans (ht.trans (Nat.pow_le_pow_left (by omega) a)))
    have n0 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
    exact (sub_le_sub_left (one_div_le_one_div_of_le (pow_pos n0 _) (pow_le_pow_left₀ n0.le (by exact_mod_cast hN) _)) 1).trans p

end RangeLIS.PaperText

#print axioms RangeLIS.PaperText.thm_space_grow_uniform
