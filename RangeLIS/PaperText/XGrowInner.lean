import RangeLIS.PaperText.XGrowRight
import RangeLIS.PaperText.XGrowSpec
import RangeLIS.PaperText.XGapTradeMain

/-!
# Lists of any length: from the theorems for at most `N` places to `Inner`

A list of requests that is fixed in advance is an adversary that does not look at the answers (`play_fixed`); so `ListTradePowers` gives `Inner` (`inner_of_bounds`).  `bitsT_spec`: how many random bits a build reads is computed.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap SqrtIndel
open RangeLIS.PivotAlg (lg)
open RangeLIS.Headline (prob)
open RangeLIS.BelowHalf.Odds (tapes numBits numDraws wordBits)

theorem play_fixed {τ α ε : Type} (V : Dyn τ α ε) (W : World α ε) (all : List (Op ε)) : ∀ (qs : List (Op ε)) (σ : V.State) (a : α) (seen : List (Option ℕ)), all.drop seen.length = qs →
    play V W (fun s => all.getD s.length (.ask 0 0)) qs.length σ a seen = playOn V W σ a qs
  | [], _, _, _, _ => rfl
  | q :: qs, σ, a, seen, h => by
    have h1 : all.getD seen.length (.ask 0 0) = q := by
      rw [List.getD_eq_getElem?_getD, ← List.head?_drop, h]; rfl
    have h2 : all.drop (seen.length + 1) = qs := by rw [← List.drop_drop, h]; rfl
    rw [List.length_cons, play, playOn_cons]
    simp only [h1]
    exact congrArg (List.cons _) (play_fixed V W all qs _ _ (_ :: seen) h2)

theorem psum_steps (p : Edit → Bool) (L : List (Done Arr Edit)) : psum p (fun d => (d.steps : ℝ)) L = (((L.filter (marked p)).map Done.steps).sum : ℕ) := by
  rw [psum, Nat.cast_list_sum, List.map_map]; rfl

theorem psum_one (p : Edit → Bool) (L : List (Done Arr Edit)) : psum p (fun _ => 1) L = ((L.filter (marked p)).map Done.steps).length := by
  rw [psum, List.map_const', List.sum_replicate, List.length_map, nsmul_eq_mul, mul_one]

theorem marked_all : marked (fun _ => true) = fun d => d.op.isEdit := by
  funext d
  rcases d with ⟨_ | _, _, _, _⟩ <;> rfl

theorem inner_of_bounds {V : Dyn (List Bool) Arr Edit} {mem : Mem (List Bool) Arr Edit} {b : ℤ} {B D : ℝ} {C β N T : ℕ} {U Q : ℝ} (h : ListBounds V mem b B D C β N U Q) (hT : (T : ℝ) ≤ (N : ℝ) ^ B) :
    Inner V (b < ·) (fun _ => true) N β T ((N : ℝ) ^ (-B)) (D * N * Real.logb 2 N ^ C) (D * U * Real.logb 2 N ^ C) (D * Q * Real.logb 2 N ^ C) := by
  have ok : ∀ qs : List (Op Edit), (∀ q ∈ qs, ListOk (b < ·) q) → ∀ seen : List (Option ℕ), ListOk (b < ·) (qs.getD seen.length (.ask 0 0)) := fun qs hq seen => by
    rcases Nat.lt_or_ge seen.length qs.length with c | c
    · rw [List.getD_eq_getElem _ _ c]; exact hq _ (List.getElem_mem c)
    · rw [List.getD_eq_default _ _ c]; trivial
  have run : ∀ (w : List Bool) (xs : Arr) (qs : List (Op Edit)), play V (listW N) (fun s => qs.getD s.length (.ask 0 0)) qs.length (V.start w xs).val xs [] = playOn V (listW N) (V.start w xs).val xs qs := fun w xs qs => play_fixed V (listW N) qs qs _ _ [] rfl
  refine ⟨fun xs hx hv qs hq hl => ?_, fun w hw xs hx hv => ?_, fun w hw xs hx hv qs hq => ?_, fun w hw xs hx hv qs hq d hd e he hp => (by cases hp), fun w hw xs hx hv qs hq => ?_⟩
  · have := (h xs hx hv _ (ok qs hq)).1 qs.length (le_trans (by exact_mod_cast hl) hT)
    simpa only [run] using this
  · exact ((h xs hx hv (fun _ => .ask 0 0) fun _ => trivial).2 w hw).1
  · have := (((h xs hx hv _ (ok qs hq)).2 w hw).2 qs.length).2.1
    beta_reduce at this
    rw [run] at this; exact this
  · intro L
    have := (((h xs hx hv _ (ok qs hq)).2 w hw).2 qs.length).2.2 (editTimes L).length
    beta_reduce at this
    rw [run, List.take_length] at this
    rw [psum_steps, psum_one, marked_all]; exact this

/-- **The number of random bits**, and the steps to compute it. -/
theorem bitsT_spec (a : ℕ) {m : ℕ} (hm : 1 ≤ m) : (bitsT a m).val = numBits a a (2 * slotN m) ∧ (bitsT a m).cost ≤ 2000 * m := by
  obtain ⟨a1, a2⟩ := slotNums_spec m
  obtain ⟨b1, b2⟩ := powS_spec (slotH m)
  obtain ⟨c1, c2⟩ := digitsS_spec (64 * (2 * (slotS m * 2 ^ slotH m)) + 127)
  have e : 2 * (slotS m * 2 ^ slotH m) = 2 * slotN m := rfl
  rw [e, BelowHalf.Odds.size_eq] at c1 c2
  constructor
  · simp only [bitsT, val_bind, val_pure, a1, b1, e, c1]; rfl
  · simp only [bitsT, cost_bind, cost_tick, cost_pure, a1, b1, b2, e, c2]
    have h1 := lg_le m
    have h2 : slotH m < 2 ^ slotH m := Nat.lt_two_pow_self
    have h3 : 2 ^ slotH m ≤ slotN m := Nat.le_mul_of_pos_left _ (by have := two_le_lg m; unfold slotS; omega)
    have h4 := slotN_le' hm
    have h5 : wordBits (2 * slotN m) ≤ 64 * (2 * slotN m + 2) := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    omega

end RangeLIS.PaperText.XGap
