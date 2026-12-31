module

public import RangeLIS.BelowHalf.FrameMain

/-!
# Range LIS with both operations below `√n`: the error is `(64 (n + 2)) ^ (-(c + 1))`, for all runs of at most `n ^ a` requests together

The number of random words is chosen for `gridN n = 64 (n + 2)` and `2 a + c + 12` (`Odds.room`), and `OddsGood.lean`, `OddsPolicy.lean` then weaken the bound for the error to `n ^ (-c)`,
which says nothing for `n = 1` or `c = 0`. Here is the same argument without this last step and with `c + 1`, for the same program and the same number of words.

* `few_bad_grid`: the tapes that are bad for a fixed list of phases.
* **`coins_grid`, `policy_grid`**: with this probability the answers are right in **every** run of `s ≤ n ^ a` requests, for one tape. A shorter run is the beginning of a longer one
  (`exact_prefix`), so this is no more than the longest run. Used in `RangeLIS/Headline/BelowHalf.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Odds

open Steps Gap
open RangeLIS.Headline (prob)

open Classical in
/-- `few_bad_draws` with `gridN n` in place of `n`, and `c + 1` in place of `c`. -/
theorem few_bad_grid {n a c : ℕ} {f : Slots} {zs : List Phase} (hf : Proper n f) (hz : Legal n f zs) (hT : zs.length ≤ n ^ a * (4 * n)) :
    ((tapes (numBits a c n)).filter fun bits => ¬ Good 256 n f zs (drawS a c n bits).val).card * gridN n ^ (c + 1) ≤ (tapes (numBits a c n)).card := by
  simp only [drawS_val]
  set m := (2 * a + c + 12) * wordBits n with hm
  change ((tapes (8 * m * wordBits n)).filter fun bits => ¬ Good 256 n f zs (wordsS (wordBits n) (8 * m) bits).val).card * gridN n ^ (c + 1) ≤ (tapes (8 * m * wordBits n)).card
  have hn : n ≤ gridN n := by unfold gridN; omega
  have all := union (tapes (8 * m * wordBits n)) (tests n zs.length) (fun q bits => Breaks 256 n f zs (wordsS (wordBits n) (8 * m) bits).val q)
    fun q _ => breaks_few (b := wordBits n) (m := m) le_rfl hf hz (hn.trans (le_word n)) q
  have sub : ((tapes (8 * m * wordBits n)).filter fun bits => ¬ Good 256 n f zs (wordsS (wordBits n) (8 * m) bits).val) ⊆
      (tapes (8 * m * wordBits n)).filter fun bits => ∃ q ∈ tests n zs.length, Breaks 256 n f zs (wordsS (wordBits n) (8 * m) bits).val q := fun bits hb =>
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hb).1, not_good (Finset.mem_filter.1 hb).2⟩
  have le := (Nat.mul_le_mul_right (8 ^ m) (Finset.card_le_card sub)).trans (all.trans (Nat.mul_le_mul_right _ (card_tests hT)))
  have r : gridN n ^ (2 * a + 11) * gridN n ^ (c + 1) ≤ 8 ^ m := room ((Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_mul_of_pos_left _ (by norm_num)))
  have pos : 0 < gridN n ^ (2 * a + 11) := Nat.pow_pos (by unfold gridN; omega)
  generalize ((tapes (8 * m * wordBits n)).filter fun bits => ¬ Good 256 n f zs (wordsS (wordBits n) (8 * m) bits).val).card = X at le ⊢
  generalize (tapes (8 * m * wordBits n)).card = V at le ⊢
  refine Nat.le_of_mul_le_mul_left (c := gridN n ^ (2 * a + 11)) ?_ pos
  calc _ = X * (gridN n ^ (2 * a + 11) * gridN n ^ (c + 1)) := by ring
    _ ≤ X * 8 ^ m := Nat.mul_le_mul_left _ r
    _ ≤ _ := le

variable (S : Service (List Bool)) {a c : ℕ} (A : List ℤ)

theorem grid_real (n c : ℕ) : ((gridN n ^ c : ℕ) : ℝ) = (64 * ((n : ℝ) + 2)) ^ c := by unfold gridN; push_cast; ring

theorem exact_prefix {π : Policy} {b : List Bool} {s i : ℕ} (h : Exact A π s (S.play b A π s)) (hi : i ≤ s) : Exact A π i (S.play b A π i) := by
  unfold Exact Service.play at h ⊢
  rw [run_take S π hi, List.map_take, h, ← ideal_take π hi]

theorem coins_grid (right : RightIfGood S A a c) {Γ : Type} {coins : Finset Γ} (ne : coins.Nonempty) (π : Γ → Policy) (hπ : ∀ g ∈ coins, (π g).Valid A.length) :
    1 - 1 / (64 * ((A.length : ℝ) + 2)) ^ (c + 1) ≤
      prob (coins ×ˢ tapes (numBits a c A.length)) fun z => ∀ s ≤ A.length ^ a, Exact A (π z.1) s (S.play z.2 A (π z.1) s) := by
  classical
  rw [← grid_real]
  refine prob_of_few (Nat.pow_pos (by unfold gridN; omega)) (ne.product (tapes_nonempty _)) ?_
  have few := few_wrong S (tapes (numBits a c A.length)) A (A.length ^ a) (gridN A.length ^ (c + 1)) (fun qs hl hv => ?_) coins π hπ
  · have all : ((coins ×ˢ tapes (numBits a c A.length)).filter fun z => ¬ ∀ s ≤ A.length ^ a, Exact A (π z.1) s (S.play z.2 A (π z.1) s)).card * gridN A.length ^ (c + 1) ≤
        (coins ×ˢ tapes (numBits a c A.length)).card := by
      refine (Nat.mul_le_mul_right _ (Finset.card_le_card fun z hz => ?_)).trans few
      obtain ⟨m, wrong⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨m, fun h => wrong fun _ hi => exact_prefix S A h hi⟩
    convert all
  obtain ⟨h1, h2, -, h4⟩ := file_ok A (updates qs) (valid_updates hv)
  have len : (filePhases (buildS A).val (updates qs)).length ≤ A.length ^ a * (4 * A.length) :=
    h4.trans (Nat.mul_le_mul_right _ ((List.length_filterMap_le _ _).trans hl))
  refine (Nat.mul_le_mul_right _ (Finset.card_le_card fun bits hb => ?_)).trans (few_bad_grid (a := a) (c := c) h1 h2 len)
  obtain ⟨m, wrong⟩ := Finset.mem_filter.1 hb
  exact Finset.mem_filter.2 ⟨m, fun g => wrong (right bits m qs hl hv g)⟩

theorem policy_grid (right : RightIfGood S A a c) {π : Policy} (hπ : π.Valid A.length) :
    1 - 1 / (64 * ((A.length : ℝ) + 2)) ^ (c + 1) ≤ prob (tapes (numBits a c A.length)) fun bits => ∀ s ≤ A.length ^ a, Exact A π s (S.play bits A π s) := by
  classical
  refine (coins_grid S A right (Finset.singleton_nonempty ()) (fun _ => π) (fun _ _ => hπ)).trans_eq ?_
  have e : ∀ (V : Finset (List Bool)) (q : List Bool → Prop), prob (({()} : Finset Unit) ×ˢ V) (fun z => q z.2) = prob V q := fun V q => by
    unfold prob
    have h : (({()} : Finset Unit) ×ˢ V).filter (fun z => q z.2) = (V.filter q).map ⟨fun b => ((), b), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨⟨⟩, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, true_and, Finset.mem_map]
      exact ⟨fun h => ⟨b, h, rfl⟩, fun ⟨a, h, e⟩ => by obtain rfl := (Prod.mk.inj e).2; exact h⟩
    rw [Finset.card_product, Finset.card_singleton, Nat.one_mul]
    congr 2
    · refine Eq.trans ?_ (Finset.card_map ⟨fun b => ((), b), fun _ _ h => (Prod.mk.inj h).2⟩)
      convert congrArg Finset.card h
  exact e _ fun bits => ∀ s ≤ A.length ^ a, Exact A π s (S.play bits A π s)

/-- The tape is short: at most a constant times `lg n ^ 2` bits. -/
theorem numBits_le (a c n : ℕ) : numBits a c n ≤ 128 * (2 * a + c + 12) * PivotAlg.lg n ^ 2 := by
  have L := Account.two_le_lg n
  have h1 := numDraws_le a c n
  have h2 := wordBits_le n
  calc _ ≤ (8 * (2 * a + c + 12) * (4 * PivotAlg.lg n)) * (4 * PivotAlg.lg n) :=
        Nat.mul_le_mul (h1.trans (Nat.mul_le_mul_left _ (by omega))) (by omega)
    _ = _ := by ring

end RangeLIS.BelowHalf.Odds
