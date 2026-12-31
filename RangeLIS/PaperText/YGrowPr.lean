import RangeLIS.PaperText.YGrowGood
import RangeLIS.PaperText.CCoins

/-!
# Lists of any length: the probability

"Fix everything that happened before a build. Then its list is fixed, and the operations that follow come from an adversary that sees only the reported lengths. So this structure fails with probability at most" `δ`. "There are at most `t + 1` builds" (`grow_good`).

The proof goes by the first build: its random bits decide whether its structure is fine, and when the next build comes, for which list, and against which adversary. For the operations after it the claim holds for every list and every adversary, with the random bits that are left (`Pr_then`).
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube.GrowList

open RangeLIS.PaperText Steps RangeLIS.Gap
open RangeLIS.PaperText.XGap (Edit Holds Near startG startG_spec)
open RangeLIS.PaperText.Cube.GapList (isSet EditOk IsAdvL movesTo)

/-! ## Two parts of the random bits -/

theorem Pr_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ Pr E := by
  classical
  rw [Pr_eq]; positivity

theorem Pr_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : Pr E ≤ 1 := by
  classical
  rw [Pr_eq]
  exact div_le_one_of_le₀ (by exact_mod_cast card_le_univ _) (Nat.cast_nonneg _)

/-- The second part has its probability for **every** good outcome of the first. -/
theorem Pr_then {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁] {E : Ω₁ → Prop} {G : Ω₁ → Ω₂ → Prop} {a b : ℝ} (h1 : 1 - a ≤ Pr E) (hb : 0 ≤ b) (h2 : ∀ u, E u → 1 - b ≤ Pr (G u)) :
    1 - (a + b) ≤ Pr fun ω : Ω₁ × Ω₂ => G ω.1 ω.2 := by
  classical
  have ha : 0 ≤ a := by linarith [Pr_le_one E]
  rcases le_or_gt 1 b with g | g
  · linarith [Pr_nonneg fun ω : Ω₁ × Ω₂ => G ω.1 ω.2]
  have h0 : (0 : ℝ) < Fintype.card Ω₁ := Nat.cast_pos.2 Fintype.card_pos
  have key : Pr E * (1 - b) ≤ Pr fun ω : Ω₁ × Ω₂ => G ω.1 ω.2 := by
    have e : (#(univ.filter fun ω : Ω₁ × Ω₂ => G ω.1 ω.2) : ℝ) / Fintype.card (Ω₁ × Ω₂) = (∑ u, Pr (G u)) / Fintype.card Ω₁ := by
      have e1 : #(univ.filter fun ω : Ω₁ × Ω₂ => G ω.1 ω.2) = ∑ u : Ω₁, #(univ.filter fun v => G u v) := by
        simp only [card_filter]
        rw [Fintype.sum_prod_type]
      rw [e1, Fintype.card_prod]
      simp only [Pr_eq]
      rw [← sum_div]; push_cast
      rw [div_div, mul_comm (Fintype.card Ω₂ : ℝ)]
    rw [Pr_eq (fun ω : Ω₁ × Ω₂ => G ω.1 ω.2), e, Pr_eq E, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ h0.le
    calc (#(univ.filter E) : ℝ) * (1 - b) = ∑ u ∈ univ.filter E, (1 - b) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ univ.filter E, Pr (G u) := sum_le_sum fun u hu => h2 u (mem_filter.1 hu).2
      _ ≤ ∑ u, Pr (G u) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u _ _ => Pr_nonneg _
  have : (1 - a) * (1 - b) ≤ Pr E * (1 - b) := mul_le_mul_of_nonneg_right h1 (by linarith)
  nlinarith [mul_nonneg ha hb]

theorem stream_left {k r : ℕ} (u : Fin k → Fin 2) (v : Fin r → Fin 2) : (fun i : Fin k => stream (Fin.append u v) i) = u := by
  funext i
  rw [stream, dif_pos (by omega : (i : ℕ) < k + r)]
  exact Fin.append_left u v i

theorem stream_right {k r : ℕ} (u : Fin k → Fin 2) (v : Fin r → Fin 2) : (fun i => stream (Fin.append u v) (i + k)) = stream v := by
  funext i
  unfold stream
  by_cases h : i < r
  · rw [dif_pos h, dif_pos (by omega : i + k < k + r)]
    have : (⟨i + k, by omega⟩ : Fin (k + r)) = Fin.natAdd k ⟨i, h⟩ := Fin.ext (Nat.add_comm i k)
    rw [this]; exact Fin.append_right u v _
  · rw [dif_neg h, dif_neg (by omega)]

/-! ## The general theorem -/

/-- **What is asked of the structures** for at most `2ℓ` places, `n ≤ ℓ ≤ L`, for up to `T` operations: with probability at least `1 - δ` they are fine; they need at most `β` random bits; and the bounds: `R ℓ` is what every insertion and deletion since a build pays for the next one. -/
structure Laws (F : Fam) (U n : ℕ) (J₁ : (N : ℕ) → F.Mem N → GapSt × F.St N → Prop) (J₂ : (N : ℕ) → F.Mem N → GapSt × F.St N → Edit → Prop) (L T β : ℕ) (δ : ℝ) (P X R FU : ℕ → ℝ) : Prop where
  pos : 1 ≤ n
  lay : ∀ N u xs, xs.length ≤ N → (F.start N u xs).val.2.1 = (startG N xs).val
  fine : ∀ ℓ, n ≤ ℓ → ℓ ≤ L → ∀ xs : List (Option ℤ), xs.length ≤ 2 * ℓ → (∀ v, some v ∈ xs → |v| ≤ (U : ℤ)) → ∀ adv, IsAdvL U adv → ∀ t ≤ T, 1 - δ ≤ Pr fun u => Fine F U (2 * ℓ) (J₁ _) (J₂ _) (P ℓ) (X ℓ) xs adv t u
  bits : ∀ ℓ, n ≤ ℓ → ℓ ≤ L → F.need (2 * ℓ) ≤ β
  R0 : ∀ ℓ, 0 ≤ R ℓ
  pay : ∀ ℓ ℓ', n ≤ ℓ → n ≤ ℓ' → ℓ' ≤ 2 * ℓ → 120 * ℓ + (P ℓ' + ℓ' + 2) ≤ ((ℓ / 2 + 1 : ℕ) : ℝ) * R ℓ
  upd : ∀ ℓ m, Near n ℓ m → X ℓ + 1 + R ℓ ≤ FU m

/-- **All that we want** for `t` operations from the start, for the stream `w` of random bits. -/
structure Good (F : Fam) (U n : ℕ) (J₁ : (N : ℕ) → F.Mem N → GapSt × F.St N → Prop) (J₂ : (N : ℕ) → F.Mem N → GapSt × F.St N → Edit → Prop) (P R FU : ℕ → ℝ) (xs : List (Option ℤ)) (adv : List ℕ → Edit) (t : ℕ) (w : Bits) : Prop where
  start : ((buildS F n w xs).cost : ℝ) ≤ P (max n xs.length) + (max n xs.length : ℕ) + 2
  run : GoodRun F U n J₁ J₂ R FU (buildS F n w xs).val xs adv t
  last : Fits F n J₁ (gls F U n (buildS F n w xs).val xs adv t).length (gst F U n (buildS F n w xs).val adv t)

variable {F : Fam} {U n : ℕ} {J₁ : (N : ℕ) → F.Mem N → GapSt × F.St N → Prop} {J₂ : (N : ℕ) → F.Mem N → GapSt × F.St N → Edit → Prop} {L T β : ℕ} {δ : ℝ} {P X R FU : ℕ → ℝ}

/-- The first moment when `j` insertions and deletions are exceeded. -/
theorem first_turn {σ : Type} {B : ℕ × ℤ → σ → Steps (σ × ℕ)} (S0 : GapSt × σ) (adv : List ℕ → Edit) (j : ℕ) : ∀ t, #(movesTo U B S0 adv t) ≤ j ∨ ∃ a ≤ t, 1 ≤ a ∧ j < #(movesTo U B S0 adv a) ∧ ∀ i < a, #(movesTo U B S0 adv i) ≤ j
  | 0 => Or.inl (Nat.zero_le _)
  | t+1 => by
    rcases first_turn S0 adv j t with h | ⟨a, h1, h2⟩
    · rcases Nat.lt_or_ge j #(movesTo U B S0 adv (t+1)) with g | g
      · exact Or.inr ⟨t+1, le_rfl, by omega, g, fun i hi => (card_le_card (filter_subset_filter _ (range_mono (by omega)))).trans h⟩
      · exact Or.inl g
    · exact Or.inr ⟨a, by omega, h2⟩

/-- **Lists of any length.** `m` random bits are at hand: enough for `t + 1` builds with at most `β` each. -/
theorem grow_good (H : Laws F U n J₁ J₂ L T β δ P X R FU) (hδ : 0 ≤ δ) : ∀ (t : ℕ), t ≤ T → ∀ (xs : List (Option ℤ)), (∀ v, some v ∈ xs → |v| ≤ (U : ℤ)) → max n xs.length + t ≤ L → ∀ adv, IsAdvL U adv → ∀ m, (t + 1) * β ≤ m →
    1 - (t + 1) * δ ≤ Pr fun ω : Fin m → Fin 2 => Good F U n J₁ J₂ P R FU xs adv t (stream ω) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro hT xs hx hL adv ha m hm
  have l0 : n ≤ max n xs.length := le_max_left _ _
  have l1 : xs.length ≤ 2 * max n xs.length := by omega
  have hb := H.bits _ l0 (by omega : max n xs.length ≤ L)
  have hm' : t * β + β ≤ m := by rwa [Nat.succ_mul] at hm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (hb.trans (by omega : β ≤ m))
  have h1 := H.fine _ l0 (by omega) xs l1 hx adv ha t hT
  have eq := Pr_equiv (Fin.appendEquiv (α := Fin 2) (F.need (2 * max n xs.length)) r) fun ω => Good F U n J₁ J₂ P R FU xs adv t (stream ω)
  refine le_trans (b := 1 - (δ + t * δ)) (le_of_eq (by ring)) (le_trans ?_ eq.le)
  refine Pr_then (E := fun u => Fine F U (2 * max n xs.length) (J₁ _) (J₂ _) (P (max n xs.length)) (X (max n xs.length)) xs adv t u) (G := fun u v => Good F U n J₁ J₂ P R FU xs adv t (stream (Fin.append u v))) h1
    (mul_nonneg (Nat.cast_nonneg t) hδ) fun u hu => ?_
  -- the first structure is fine
  have lay : Holds (2 * max n xs.length) xs (F.start (2 * max n xs.length) u xs).val.2.1 := by
    rw [H.lay _ _ _ l1]; exact (startG_spec (by have := H.pos; omega) l1).1
  have st : ∀ v : Fin r → Fin 2, ((buildS F n (stream (Fin.append u v)) xs).cost : ℝ) ≤ P (max n xs.length) + (max n xs.length : ℕ) + 2 := fun v => by
    have := (build_facts (F := F) (n := n) (stream (Fin.append u v)) xs).2
    rw [stream_left] at this
    rw [this]
    have h2 := hu.start
    have h3 : (xs.length : ℝ) ≤ (max n xs.length : ℕ) := by exact_mod_cast le_max_right n xs.length
    push_cast at h3 ⊢; linarith
  have ep := fun (v : Fin r → Fin 2) (a : ℕ) => epoch (F := F) (U := U) (n := n) (J₁ := J₁) (J₂ := J₂) (R := R) (FU := FU) (w := stream (Fin.append u v)) (xs := xs) (adv := adv) (P := P) (X := X) (t := t) H.pos hx ha H.R0 H.upd
    (by rw [stream_left]; exact lay) (by rw [stream_left]; exact hu) (a := a)
  simp only [stream_left, stream_right] at ep
  have one : ∀ p : (Fin r → Fin 2) → Prop, (∀ v, p v) → 1 - (t : ℝ) * δ ≤ Pr p := fun p hp => by
    have : Pr p = 1 := by
      classical
      rw [Pr_eq, filter_true_of_mem fun v _ => hp v, card_univ]
      exact div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    rw [this]
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hδ
    linarith
  rcases first_turn (U := U) (B := F.step _ (F.start (2 * max n xs.length) u xs).val.1) (F.start (2 * max n xs.length) u xs).val.2 adv (max n xs.length / 2) t with q | ⟨a, a1, a2, a3, a4⟩
  · -- no build
    refine one _ fun v => ?_
    obtain ⟨g1, g2, -⟩ := ep v t le_rfl (fun i hi => (card_le_card (filter_subset_filter _ (range_mono hi.le))).trans q) (fun c => absurd q (by omega))
    exact ⟨st v, g1, g2 q⟩
  · -- the next build comes with the operation number `a - 1`
    have el := fun v : Fin r → Fin 2 => epoch_list (F := F) (U := U) (n := n) (w := stream (Fin.append u v)) (xs := xs) (adv := adv) H.pos hx ha (by rw [stream_left]; exact lay) (a := a) (by rw [stream_left]; exact a4)
    simp only [stream_left] at el
    generalize (GapList.runS U (F.step _ (F.start (2 * max n xs.length) u xs).val.1) (F.start (2 * max n xs.length) u xs).val.2 adv a).val.2 = rr at el
    have ls : ∀ v : Fin r → Fin 2, gls F U n (buildS F n (stream (Fin.append u v)) xs).val xs adv a = freeAt xs adv rr a := fun v => by rw [gls, (el v).1]
    obtain ⟨-, y1, y2⟩ := el fun _ => 0
    rw [ls] at y1 y2
    have b1 : (t - a + 1) * β ≤ t * β := Nat.mul_le_mul_right β (by omega)
    have nx := ih (t - a) (by omega) (by omega) (freeAt xs adv rr a) (freeAt_small hx ha rr a) (by omega) (fun s => adv (rr ++ s)) (fun s => ha _) r (by omega)
    refine le_trans ?_ (nx.trans (Pr_mono fun v hv => ?_))
    · have : ((t - a : ℕ) : ℝ) + 1 ≤ t := by exact_mod_cast (by omega : t - a + 1 ≤ t)
      have := mul_le_mul_of_nonneg_right this hδ
      linarith
    · obtain ⟨g1, -, g3⟩ := ep v a a1 a4 fun _ => by
        have h1 := hv.start
        have h2 := H.pay (max n xs.length) (max n (freeAt xs adv rr a).length) l0 (le_max_left _ _) (by omega)
        rw [ls]
        push_cast at h1 h2 ⊢; linarith
      have g3 := g3 a3
      have lt : later F U n (buildS F n (stream (Fin.append u v)) xs).val adv a = fun s => adv (rr ++ s) := by funext s; rw [later, (el v).1]
      have h1 := hv.run
      have h2 := hv.last
      rw [← ls v, ← lt, ← g3] at h1 h2
      have e : a + (t - a) = t := by omega
      refine ⟨st v, ?_, ?_⟩
      · have := g1.append h1
        rwa [e] at this
      · rw [← gls_add, ← (run_add _ _ _ _ _ _ _).1, e] at h2
        exact h2

end RangeLIS.PaperText.Cube.GrowList
