import RangeLIS.PaperText.FRanks
import RangeLIS.BelowHalf.OddsTail

/-!
# Lemma "One pair" (a section of an earlier version of the text)

An outcome is a tuple of `Q` numbers with `b` bits, all equally likely; `Pr A` is the part of the outcomes in `A`.
The dates, the slab and the heights are variables outside of the probability: they are fixed before the draw.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.BelowHalf

variable {P₀ P : Finset Pt} {a b x₁ z₂ x z : ℤ}

/-- `Pr` of a decidable event is a count. -/
theorem Pr_eq {Q b : ℕ} (p : Omega Q b → Prop) [DecidablePred p] :
    Pr {χ | p χ} = ((univ.filter p).card : ℝ) / ((2 ^ b) ^ Q : ℕ) := by
  unfold Pr
  congr 2
  · rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]; rfl
  · simp [Omega]

theorem Pr_mono {Q b : ℕ} {A B : Set (Omega Q b)} (h : A ⊆ B) : Pr A ≤ Pr B := by
  unfold Pr
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Nat.card_mono (Set.toFinite _) h

theorem Pr_compl {Q b : ℕ} (A : Set (Omega Q b)) : Pr A = 1 - Pr Aᶜ := by
  classical
  have h1 : A = {χ | χ ∈ A} := rfl
  have h2 : Aᶜ = {χ | ¬ χ ∈ A} := rfl
  rw [h2, Pr_eq, h1, Pr_eq]
  simp only [Set.mem_ofPred_eq]
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Omega Q b))) (fun χ => χ ∈ A)
  have h4 : (univ : Finset (Omega Q b)).card = (2 ^ b) ^ Q := by simp [Omega]
  rw [h4] at h3
  have hp : (0 : ℝ) < ((2 ^ b) ^ Q : ℕ) := by positivity
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hp.ne']
  exact_mod_cast h3

/-- A transfer is at most the number of heights in the window. -/
theorem tr_le_heights (h : x ≤ z) : (tr P a b x z : ℤ) ≤ z - x := by
  obtain ⟨k, rfl⟩ := Int.le.dest h
  induction k with
  | zero => simp [tr_self]
  | succ k ih =>
    have h1 := tr_unit_end (P := P) (a := a) (b := b) (x := x) (z := x + (k : ℤ))
    have h2 := ih (by omega)
    push_cast
    rw [← add_assoc]
    omega

theorem two_pow_bits (n : ℕ) : NN n ≤ 2 ^ bits n := Nat.le_pow_clog (by norm_num) _

theorem QQ_eq (B n : ℕ) : QQ B n = 8 * ((3 * B + 12) * bits n) := by unfold QQ; ring

/-- "So one layer fails with probability at most `(2/Λ)·(5/256)Λ = 10/256`": counted in random numbers. -/
theorem one_layer {M : ℕ} (hab : a ≤ b) (hx : x₁ < z₂) (es : List Ev)
    (h0 : OneEach P₀) (hr : OkRun P₀ es) (hΛ1 : 1 ≤ tr P₀ a b x₁ z₂) (hM : tr P₀ a b x₁ z₂ ≤ M)
    (hes : 256 * (es.filter fun e => decide (e.InBox a b x₁ z₂)).length ≤ tr P₀ a b x₁ z₂)
    (h1 : x₁ ≤ x) (h2 : x ≤ z) (h3 : z ≤ z₂) (hloss : 254 * tr P₀ a b x₁ z₂ ≤ 256 * tr P₀ a b x z) :
    256 * ((univ : Finset (Fin M)).filter fun v : Fin M =>
      ¬ Hits (runEv P₀ es) a b (layer P₀ a b x₁ z₂ v) x z).card ≤ 10 * M := by
  have hb := bad_ranks_nat hab hx es h0 hr hΛ1 hes h1 h2 h3 hloss
  set Λ := tr P₀ a b x₁ z₂
  set F := (Icc 1 Λ).filter fun ρ => ¬ Hits (runEv P₀ es) a b (layerAt P₀ a b x₁ z₂ ρ) x z
  have k1 := Odds.bias (H := Λ) (M := M) (by omega) hM F
  have k2 : ((univ : Finset (Fin M)).filter fun v : Fin M =>
      ¬ Hits (runEv P₀ es) a b (layer P₀ a b x₁ z₂ v) x z) ⊆
      (univ : Finset (Fin M)).filter fun v : Fin M => 1 + (v : ℕ) % Λ ∈ F := by
    intro v hv
    rw [mem_filter] at hv ⊢
    refine ⟨hv.1, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, ?_⟩, hv.2⟩⟩
    have := Nat.mod_lt (v : ℕ) (show Λ > 0 by omega)
    omega
  have k3 := card_le_card k2
  set c := ((univ : Finset (Fin M)).filter fun v : Fin M =>
      ¬ Hits (runEv P₀ es) a b (layer P₀ a b x₁ z₂ v) x z).card
  set d := ((univ : Finset (Fin M)).filter fun v : Fin M => 1 + (v : ℕ) % Λ ∈ F).card
  have k4 : Λ * (256 * c) ≤ Λ * (10 * M) := by
    calc Λ * (256 * c) ≤ Λ * (256 * d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ k3)
      _ = 256 * (Λ * d) := by ring
      _ ≤ 256 * (2 * (F.card * M)) := Nat.mul_le_mul_left _ k1
      _ = 2 * ((256 * F.card) * M) := by ring
      _ ≤ 2 * ((4 * Λ) * M) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb.le)
      _ = Λ * (8 * M) := by ring
      _ ≤ Λ * (10 * M) := Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_left k4 (by omega)

/-- The count of the outcomes in which at least a quarter of the layers fail. -/
theorem one_pair_count (B n : ℕ) (hab : a ≤ b) (hx : x₁ < z₂) (hx0 : 0 ≤ x₁) (hzn : z₂ ≤ n) (es : List Ev)
    (h0 : OneEach P₀) (hr : OkRun P₀ es) (hΛ1 : 1 ≤ tr P₀ a b x₁ z₂)
    (hes : 256 * (es.filter fun e => decide (e.InBox a b x₁ z₂)).length ≤ tr P₀ a b x₁ z₂)
    (h1 : x₁ ≤ x) (h2 : x ≤ z) (h3 : z ≤ z₂) (hloss : 254 * tr P₀ a b x₁ z₂ ≤ 256 * tr P₀ a b x z) :
    ((univ : Finset (Omega (QQ B n) (bits n))).filter fun χ =>
        QQ B n ≤ 4 * misses (num χ) P₀ (runEv P₀ es) a b x₁ z₂ x z).card * 8 ^ ((3 * B + 12) * bits n)
      ≤ (2 ^ bits n) ^ QQ B n := by
  have hM : tr P₀ a b x₁ z₂ ≤ 2 ^ bits n := by
    have := tr_le_heights (P := P₀) (a := a) (b := b) hx.le
    have := two_pow_bits n
    unfold NN at this
    omega
  have k := one_layer hab hx es h0 hr hΛ1 hM hes h1 h2 h3 hloss
  have t := Odds.tail (m := (3 * B + 12) * bits n) (fun v : Fin (2 ^ bits n) =>
    ¬ Hits (runEv P₀ es) a b (layer P₀ a b x₁ z₂ v) x z) k
  have e := QQ_eq B n
  unfold misses num Omega
  rw [e]
  exact t

/-- **Lemma "One pair".**  "In Lemma "Bad ranks" let the dates, the slab and the four heights be fixed before the
random numbers are drawn.  Then the probability that at least `Q/4` of the `Q` layers do not hit `(x,z)` is at most
`2^(-Q/8)`."  Here `b = ⌈log₂ 64(n+2)⌉` and `Q = 8(3B+12)b` as in the text, and the heights are between `0` and `n`.
Difference: none.  (From `BelowHalf.Odds.tail`, whose bound is `8^(-Q/8)`.) -/
theorem lem_one_pair (B n : ℕ) (a b x₁ z₂ : ℤ) (hab : a ≤ b) (hx : x₁ < z₂) (hx0 : 0 ≤ x₁) (hzn : z₂ ≤ n)
    (P₀ : Finset Pt) (es : List Ev) (h0 : OneEach P₀) (hr : OkRun P₀ es)
    (Λ : ℕ) (hΛ : Λ = tr P₀ a b x₁ z₂) (hΛ1 : 1 ≤ Λ)
    (hes : ((es.filter fun e => decide (e.InBox a b x₁ z₂)).length : ℝ) ≤ (Λ : ℝ) / 256)
    (x z : ℤ) (h1 : x₁ ≤ x) (h2 : x ≤ z) (h3 : z ≤ z₂) (hloss : (Λ : ℝ) - 2 / 256 * Λ ≤ tr P₀ a b x z) :
    Pr {χ : Omega (QQ B n) (bits n) |
        (1 / 4 : ℝ) * QQ B n ≤ misses (num χ) P₀ (runEv P₀ es) a b x₁ z₂ x z}
      ≤ (2 : ℝ) ^ (-((QQ B n : ℝ) / 8)) := by
  classical
  subst hΛ
  have e1 : 256 * (es.filter fun e => decide (e.InBox a b x₁ z₂)).length ≤ tr P₀ a b x₁ z₂ := by
    have : (256 : ℝ) * (es.filter fun e => decide (e.InBox a b x₁ z₂)).length ≤ tr P₀ a b x₁ z₂ := by linarith
    exact_mod_cast this
  have e2 : 254 * tr P₀ a b x₁ z₂ ≤ 256 * tr P₀ a b x z := by
    have : (254 : ℝ) * tr P₀ a b x₁ z₂ ≤ 256 * tr P₀ a b x z := by linarith
    exact_mod_cast this
  have k := one_pair_count B n hab hx hx0 hzn es h0 hr hΛ1 e1 h1 h2 h3 e2
  set m := (3 * B + 12) * bits n
  have hset : {χ : Omega (QQ B n) (bits n) | (1 / 4 : ℝ) * QQ B n ≤
      misses (num χ) P₀ (runEv P₀ es) a b x₁ z₂ x z} = {χ | QQ B n ≤
      4 * misses (num χ) P₀ (runEv P₀ es) a b x₁ z₂ x z} := by
    ext χ
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      have : (QQ B n : ℝ) ≤ 4 * (misses (num χ) P₀ (runEv P₀ es) a b x₁ z₂ x z : ℝ) := by linarith
      exact_mod_cast this
    · intro h
      have : (QQ B n : ℝ) ≤ 4 * (misses (num χ) P₀ (runEv P₀ es) a b x₁ z₂ x z : ℝ) := by exact_mod_cast h
      linarith
  rw [hset, Pr_eq]
  have hexp : (QQ B n : ℝ) / 8 = (m : ℕ) := by
    have h8 : QQ B n = 8 * m := QQ_eq B n
    rw [h8]; push_cast; ring
  rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast, div_le_iff₀ (by positivity),
    inv_mul_eq_div, le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (b := (2 : ℝ) ^ m) (c := (8 : ℝ) ^ m) ?_ (Nat.cast_nonneg _)) ?_
  · exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
  · exact_mod_cast k

end RangeLIS.PaperText.Below
