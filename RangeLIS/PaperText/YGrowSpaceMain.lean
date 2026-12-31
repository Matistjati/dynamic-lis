import RangeLIS.PaperText.YGrowSpace
import RangeLIS.PaperText.CCube

/-!
# `cor:growth` for the whole array with bounded memory: the theorem
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube Steps RangeLIS.Gap
open RangeLIS.PaperText.XGap (Edit Near cellsOf startG editG)
open DynLIS.CubeOuter DirectLIS
open RangeLIS.Headline (cubeMemory prob)

namespace Cube.GrowList

/-- What we say of the states between the operations: memory at most `Z`, and the size of the numbers. -/
def SpAt (U q : ℕ) (Z : ℕ → ℝ) (N : ℕ) (words : SpMem q N) (S : GapSt × Space.State (Slow.Chain Words.BlockT)) : Prop :=
  MemAt U q N words S (Z N) ∧ GapList.GapNums (max (12 * N) (U + 1)) S.1 ∧ GapSpace.Sized (slotN N + 1) (U + 1) q S.2

/-- What we say of a state with an operation. -/
def SpIn (U q : ℕ) (Z : ℕ → ℝ) (N : ℕ) (words : SpMem q N) (S : GapSt × Space.State (Slow.Chain Words.BlockT)) (e : Edit) : Prop := ∀ z : ℕ, MemIn U q N words S e z (Z N + z)

/-- All `t + 1` builds together. -/
theorem builds_prob_pow {n t a e : ℕ} (hn : 2 ≤ n) (ht : t ≤ n ^ a) : ((t : ℝ) + 1) * (1 / ((2 * n : ℕ) : ℝ) ^ (a + e + 1)) ≤ 1 / (n : ℝ) ^ e := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : (t : ℝ) + 1 ≤ 2 * (n : ℝ) ^ a := by
    have : t + 1 ≤ 2 * n ^ a := by have := Nat.one_le_pow a n (by omega); omega
    exact_mod_cast this
  have h2 : 2 * (n : ℝ) ^ a * (n : ℝ) ^ e ≤ ((2 * n : ℕ) : ℝ) ^ (a + e + 1) := by
    have g : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have g1 : (n : ℝ) ^ (a + e) ≤ ((2 * n : ℕ) : ℝ) ^ (a + e) := pow_le_pow_left₀ h0.le (by push_cast; linarith) _
    have g2 : (2 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by push_cast; linarith
    calc 2 * (n : ℝ) ^ a * (n : ℝ) ^ e = (n : ℝ) ^ (a + e) * 2 := by rw [pow_add]; ring
      _ ≤ ((2 * n : ℕ) : ℝ) ^ (a + e) * ((2 * n : ℕ) : ℝ) := mul_le_mul g1 g2 (by norm_num) (by positivity)
      _ = _ := (pow_succ _ _).symm
  have h3 : 0 < ((2 * n : ℕ) : ℝ) ^ (a + e + 1) := by positivity
  rw [mul_one_div, div_le_div_iff₀ h3 (pow_pos h0 e), one_mul]
  exact (mul_le_mul_of_nonneg_right h1 (pow_pos h0 e).le).trans h2

/-- What `thm_space_list` says is what `Fine` asks for. -/
theorem space_fine {a e U N t : ℕ} (hN : 2 ≤ N) {K₁ : ℝ} {xs : List (Option ℤ)} (hx : xs.length ≤ N) (hU : ∀ v, some v ∈ xs → |v| ≤ (U : ℤ)) {adv : List ℕ → Edit} (hadv : GapList.IsAdvL U adv)
    {u : Fin (spR (2 * (a + 1) + 8 + (a + e + 1)) N * spW N) → Fin 2}
    (h : let q := 2 * (a + 1) + 8 + (a + e + 1); let words := wordsOf q N u; let ω := spO words; let E := spE q N
        let pre := GapSpace.preL E ω N U xs
        let B := GapSpace.stepB E ω
        let reports := (GapList.runS U B pre.val adv t).val.2
        let c' := some (Gap.bot U) :: (cellsOf pre.val.1).map fun o => some (Gap.fill U o)
        let pol := GapSpace.polOf (Gap.advB U (GapList.advL pre.val.1 adv))
        (reports.length = t ∧ ∀ i < t, reports[i]? = some (lis (vals (GapList.listAt N xs adv reports (i+1))))) ∧
        ((spW N * spR q N + pre.cost : ℕ) : ℝ) ≤ K₁ * N * Real.log (N + U) ^ 48 ∧
        (∀ i < t, GapList.isSet (GapList.ed U B pre.val adv i) → (GapList.ct U B pre.val adv i : ℝ) ≤ K₁ * (N : ℝ) ^ (1/3 : ℝ) * Real.log (N + U) ^ 48) ∧
        (∀ t' ≤ t, ((∑ i ∈ GapList.movesTo U B pre.val adv t', GapList.ct U B pre.val adv i : ℕ) : ℝ) ≤ #(GapList.movesTo U B pre.val adv t') * (K₁ * (N : ℝ) ^ (1/3 : ℝ) * Real.log (N + U) ^ 48)) ∧
        let state := fun i => (GapList.runS U B pre.val adv i).val.1
        let as := fun i => Gap.inner U ((XGap.editG (state i).1 (GapList.ed U B pre.val adv i)).val.2.map GapList.up)
        let mem := fun W (extra : ℕ) => ∃ s' ≤ t * slotN N, W = (Space.reached E pol ω s' (E.start (U + 1) ω c').val []).1 ∧
          ((cubeMemory E (U + 1) c' pol (spT N) words s' + (slotN N + 2) + extra : ℕ) : ℝ) ≤ K₁ * N * Real.log (N + U) ^ 48 ∧ Space.Recent (cubeSlow (spT N) (spT N ^ 2) (spR q N)) E pol ω (U + 1) c' s'
        (∀ i ≤ t, mem (state i).2 (state i).1.lay.cells) ∧
        ∀ i < t, ∀ k ≤ (as i).length, mem (Gap.seqS B ((as i).take k) (state i).2 0).val.1 ((state i).1.lay.cells + (XGap.editG (state i).1 (GapList.ed U B pre.val adv i)).cost + (2 * (as i).length + 2))) :
    Fine (spaceFam U (2 * (a + 1) + 8 + (a + e + 1))) U N (SpAt U _ (fun N => |K₁| * N * Real.log (N + U) ^ 48) N) (SpIn U _ (fun N => |K₁| * N * Real.log (N + U) ^ 48) N)
      (|K₁| * N * Real.log (N + U) ^ 48) (|K₁| * (N : ℝ) ^ (1/3 : ℝ) * Real.log (N + U) ^ 48) xs adv t u := by
  have sz := fun i => space_list_stored a (a + e + 1) N U hN xs hx hU adv hadv i (wordsOf _ N u)
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := h
  have hK1 := le_abs_self K₁
  have l0 : 0 ≤ Real.log ((N : ℝ) + U) ^ 48 := by
    have : (0 : ℝ) ≤ U := Nat.cast_nonneg _
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact pow_nonneg (Real.log_nonneg (by linarith)) 48
  have x1 : K₁ * (N : ℝ) ^ (1/3 : ℝ) * Real.log (N + U) ^ 48 ≤ |K₁| * (N : ℝ) ^ (1/3 : ℝ) * Real.log (N + U) ^ 48 := by gcongr
  have x2 : K₁ * (N : ℝ) * Real.log (N + U) ^ 48 ≤ |K₁| * (N : ℝ) * Real.log (N + U) ^ 48 := by gcongr
  generalize hq : 2 * (a + 1) + 8 + (a + e + 1) = q at *
  have sv : ((spaceFam U q).start N u xs).val = (wordsOf q N u, (GapSpace.preL (spE q N) (spO (wordsOf q N u)) N U xs).val) := rfl
  have sc : ((spaceFam U q).start N u xs).cost = spW N * spR q N + (GapSpace.preL (spE q N) (spO (wordsOf q N u)) N U xs).cost := by
    have e : ((spaceFam U q).start N u xs).cost = (readBits (spR q N * spW N)).cost + ((GapSpace.preL (spE q N) (spO (wordsOf q N u)) N U xs).cost + 0) := rfl
    rw [e, readBits_cost, Nat.add_zero, Nat.mul_comm (spW N)]
  constructor
  · rw [sv]; exact u1
  · rw [sc]; exact u2.trans x2
  · rw [sv]; exact fun i hi hs => (u3 i hi hs).trans x1
  · rw [sv]; exact fun k hk => (u4 k hk).trans (mul_le_mul_of_nonneg_left x1 (Nat.cast_nonneg _))
  · rw [sv]
    intro i hi
    obtain ⟨s', -, m1, m2, m3⟩ := u5 i hi
    exact ⟨⟨_, ⟨_, _, s', m1, le_rfl, m3⟩, m2.trans x2⟩, sz i⟩
  · rw [sv]
    intro i hi z k hk
    obtain ⟨s', -, m1, m2, m3⟩ := u6 i hi k hk
    refine ⟨_, ⟨_, _, s', m1, le_rfl, m3⟩, ?_⟩
    rw [Nat.cast_add]
    exact add_le_add (m2.trans x2) le_rfl

end Cube.GrowList

open Cube.GrowList

/-- **`cor:growth` for `thm:space`**: lists without a greatest length, with bounded memory. The list has at most `n` places at the start. Let `mᵢ` be the number of places before the operation number `i` (after all, for `i = t`), and `Mᵢ = max(n, mᵢ)`. The adversary chooses every operation from the reports so far. There are `t ≤ n^a` operations.
The random bits are one row of `m` bits, which the builds read in turn, every build new ones; `m` is any number of at least `(t+1) K log²(n+t)`. That is enough: there are at most `t+1` builds, each for `N ≤ 2(n+t)` places, and such a build reads `need N ≤ (K/4) log² N ≤ K log²(n+t)` bits.
With probability at least `1 - n^{-e}` over this row **all of the following holds together, over all builds**:

* all reports are right (`lis` of the values of the list, brute force);
* preprocessing takes at most `K n log^48(n+U)` steps, with one step for every random bit;
* **every single** operation that assigns to a place or empties it takes at most `K Mᵢ^{1/3} log^48(Mᵢ+U)` steps;
* for every `t' ≤ t` the insertions and deletions among the first `t'` operations take together at most the **sum of their bounds** `K Mᵢ^{1/3} log^48(Mᵢ+U)`, all builds included;
* **memory between the operations**, before the first and after every one: at most `K Mᵢ log^48(Mᵢ+U)` (`MemAt`: the structure, the new array, the layout). The structure is one for `2ℓ` places, and `ℓ = size ≤ 2 Mᵢ`;
* **memory inside every operation**, after each of its assignments: at most `K Mᵢ log^48(Mᵢ+U)` (`MemIn`), and here **all steps of the build are added** if this operation builds (`gtn`), so also while the old structure and the new one exist;
* the numbers that are stored between the operations: those of the layout are at most `max (24ℓ) (U+1)`, those of the structure have the bounds of `Words.stored_valid` (`GapSpace.Sized`).

The stream of the random bits that were not read yet is not stored. -/
theorem thm_space_grow (a e : ℕ) : ∃ K : ℝ, ∀ U : ℕ, let q := 2 * (a + 1) + 8 + (a + e + 1); let F := spaceFam U q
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
        (∀ i ≤ t, (state i).size ≤ 2 * max n (len i) ∧ MemAt U q (2 * (state i).size) (state i).mem ((state i).lay, (state i).st) (memB K 48 U n (len i))) ∧
        (∀ i < t, MemIn U q (2 * (state i).size) (state i).mem ((state i).lay, (state i).st) (ged F U n pre.val adv i) (gtn F U n pre.val adv i) (memB K 48 U n (len i))) ∧
        ∀ i ≤ t, GapList.GapNums (max (12 * (2 * (state i).size)) (U + 1)) (state i).lay ∧ GapSpace.Sized (slotN (2 * (state i).size) + 1) (U + 1) q (state i).st := by
  obtain ⟨K₁, h⟩ := thm_space_list a (a + e + 1)
  have hK : 0 ≤ |K₁| := abs_nonneg K₁
  have hK1 := le_abs_self K₁
  have g1 : (1 : ℝ) ≤ 4 ^ 48 := one_le_pow₀ (by norm_num)
  have g2 : 10 * |K₁| + 247 ≤ growK |K₁| 48 := le_mul_of_one_le_right (by linarith) g1
  have g3 : growK |K₁| 48 ≤ 2 * growK |K₁| 48 := by linarith
  refine ⟨2 * growK |K₁| 48, fun U => ?_⟩
  intro q F
  have need : ∀ N, 2 ≤ N → (F.need N : ℝ) ≤ |K₁| * Real.log N ^ 2 := fun N hN => by
    have e1 : F.need N = spW N * spR q N := Nat.mul_comm _ _
    rw [e1]
    exact (h N U hN).1.trans (mul_le_mul_of_nonneg_right hK1 (sq_nonneg _))
  refine ⟨fun N hN => (mul_le_mul_of_nonneg_left (need N hN) zero_le_four).trans ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))), fun n hn xs hx hU adv hadv t ht m hm => ?_⟩
  have L := laws (F := F) (U := U) (n := n) (J₁ := SpAt U q fun N => |K₁| * N * Real.log (N + U) ^ 48) (J₂ := SpIn U q fun N => |K₁| * N * Real.log (N + U) ^ 48) (K₀ := |K₁|) (δ := 1 / ((2 * n : ℕ) : ℝ) ^ (a + e + 1)) (C := 48) (T := t) hn hK
    (fun N u xs _ => by
      change (GapSpace.preL (spE q N) (spO (wordsOf q N u)) N U xs).val.1 = _
      simp only [GapSpace.preL, val_bind, val_pure])
    (fun N hN xs hx hU adv hadv t' ht' => ?_) need
  · have z := grow_good L (by positivity) t le_rfl xs hU (by rw [max_eq_left hx]) adv hadv m ?_
    · have b := builds_prob_pow (e := e) hn ht
      refine (by linarith : (1 : ℝ) - 1 / (n : ℝ) ^ e ≤ _).trans (z.trans (Pr_mono fun ω hω => ?_))
      obtain ⟨o1, o2, o3, o4⟩ := good_out hω
      have o5 := hω.start
      rw [max_eq_left hx] at o5
      have n0 : 0 ≤ (n : ℝ) * Real.log (n + U) ^ 48 := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by have := Real.log_natCast_nonneg (n + U); rwa [Nat.cast_add] at this) _)
      have up : ∀ k, opB (growK |K₁| 48) 48 U n k ≤ opB (2 * growK |K₁| 48) 48 U n k := fun k => by
        have : 0 ≤ Real.log ((max n k : ℕ) + U) ^ 48 := pow_nonneg (by have := Real.log_natCast_nonneg (max n k + U); rwa [Nat.cast_add] at this) _
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right g3 (Real.rpow_nonneg (Nat.cast_nonneg _) _)) this
      have fit : ∀ i ≤ t, Fits F n (SpAt U q fun N => |K₁| * N * Real.log (N + U) ^ 48) (gls F U n (buildS F n (stream ω) xs).val xs adv i).length (gst F U n (buildS F n (stream ω) xs).val adv i) := fun i hi => by
        rcases Nat.lt_or_eq_of_le hi with g | rfl
        · exact hω.run.fits i g
        · exact hω.last
      refine ⟨o1, o5.trans ((start_bound hK hn 48 U).trans ?_), fun i hi hs => (o2 i hi hs).trans (up _), fun t' h' => (o3 t' h').trans (sum_le_sum fun i _ => up _), fun i hi => ?_, fun i hi => ?_, fun i hi => (fit i hi).2.2⟩
      · rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right g3 n0
      · obtain ⟨f1, ⟨y, f2, f3⟩, -⟩ := fit i hi
        dsimp only
        rw [← o4 i hi]
        refine ⟨f1.2, y, f2, f3.trans (le_trans ?_ (mem_bound hK hn 48 U f1))⟩
        exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (L.R0 _))
      · obtain ⟨f1, -⟩ := fit i hi.le
        obtain ⟨f2, f3⟩ := hω.run.op i hi
        dsimp only
        rw [← o4 i hi.le]
        intro k hk
        obtain ⟨y, y1, y2⟩ := f2 (gtn F U n (buildS F n (stream ω) xs).val adv i) k hk
        exact ⟨y, y1, y2.trans ((add_le_add le_rfl f3).trans (mem_bound hK hn 48 U f1))⟩
    · have b0 : 0 ≤ 4 * |K₁| * Real.log (n + t) ^ 2 := by positivity
      have b1 := Nat.floor_le b0
      have : (((t + 1) * ⌊4 * |K₁| * Real.log (n + t) ^ 2⌋₊ : ℕ) : ℝ) ≤ m := by
        push_cast
        refine le_trans ?_ hm
        refine mul_le_mul_of_nonneg_left (b1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))) (by positivity)
      exact_mod_cast this
  · -- the structure for `N` places
    have hN2 : 2 ≤ N := by omega
    have p := (h N U hN2).2 xs hx hU adv hadv t' (ht'.trans (ht.trans (Nat.pow_le_pow_left (by omega) a)))
    have pr : 1 - 1 / ((2 * n : ℕ) : ℝ) ^ (a + e + 1) ≤ 1 - 1 / (N : ℝ) ^ (a + e + 1) := by
      have n0 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
      exact sub_le_sub_left (one_div_le_one_div_of_le (pow_pos n0 _) (pow_le_pow_left₀ n0.le (by exact_mod_cast hN) _)) 1
    refine pr.trans (p.trans ?_)
    rw [prob_eq_Pr]
    refine (Pr_equiv (wordsOf q N) _).symm.le.trans ?_
    exact Pr_mono fun u hu => space_fine hN2 hx hU hadv hu

end RangeLIS.PaperText
