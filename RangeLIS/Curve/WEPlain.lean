import RangeLIS.Curve.WECurve

/-!
# The theorem of the curve in elementary words

**Paper:** `thm:levels`.

`curve_plain`: what `curve_text` says about answers and time, with the bounds written out.  It names only the problem (`lisT`, `Op`), the run (`play`, `Adversary`), the counted program (`Service`, `Steps`) and `theStep`; the memory is left out (`CurveText` has it).
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf (Service)
open RangeLIS.BelowHalf.Odds (tapes)
open RangeLIS.Headline (prob)
open RangeLIS.PaperText.E (Adversary arr play lisT)
open RangeLIS.Curve.Ind.Comp (theStep)

open Classical in
/-- The probability counts strings of `k` bits. -/
theorem prob_bits (k : ℕ) (p : List Bool → Prop) (x : ℝ) (h : x ≤ prob (tapes k) p) : x * 2 ^ k ≤ ((Finset.univ : Finset (Fin k → Bool)).filter fun w => p (List.ofFn w)).card := by
  have c : (tapes k).card = 2 ^ k := by simp [tapes]
  unfold prob at h
  rw [c, le_div_iff₀ (by positivity)] at h
  push_cast at h
  refine h.trans (le_of_eq ?_)
  congr 1
  unfold tapes
  rw [Finset.filter_map, Finset.card_map]
  congr 1

open Classical in
/-- The bounds of the paper's statement, for any structure `S`, written out. -/
theorem bounds_plain {S : Service (List Bool)} {St : PaperText.Below.Trade.Stored} {a ε B D : ℝ} {k n : ℕ} (h : Top.CurveBounds S St B D k n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε))) :
    ∀ (A : ℕ → ℤ) (adversary : Adversary), (∀ seen, match adversary seen with | .assign h _ => 1 ≤ h ∧ h ≤ n | .report l r => 1 ≤ l ∧ l ≤ r ∧ r ≤ n) → ∀ t : ℕ,
      let start := fun w : Fin (k) → Bool => (S).start (List.ofFn w) ((List.range n).map fun i => A (i + 1))
      let run := fun w => play (S) adversary t (start w).val A []
      ((t : ℝ) ≤ (n : ℝ) ^ B → (1 - (n : ℝ) ^ (-B)) * 2 ^ (k) ≤ (Finset.univ.filter fun w => ∀ e ∈ run w, ∀ l r, e.op = .report l r → e.ans = some (lisT e.arr l r)).card) ∧
      ∀ w, ((start w).cost : ℝ) ≤ D * (n : ℝ) ^ (1 + ε) ∧
        (∀ e ∈ run w, ∀ l r, e.op = .report l r → (e.steps : ℝ) ≤ D * (n : ℝ) ^ (max (1 - 2 * a) ((1 - a) / 2) + ε)) ∧
        ∀ m : ℕ, (((((run w).filter fun e => e.op.isAssign).map fun e => e.steps).take m).sum : ℕ) ≤ (D : ℝ) * ((n : ℝ) ^ (1 + ε) + m * (n : ℝ) ^ a) := by
  intro A adv hA t
  have hin : ∀ seen, (adv seen).In n := fun seen => by
    have := hA seen
    cases e : adv seen with
    | assign x y => rw [e] at this; exact this
    | report l r => rw [e] at this; exact this
  obtain ⟨h1, h2⟩ := h A adv hin
  refine ⟨fun ht => (prob_bits _ _ _ (h1 t ht)).trans (Nat.cast_le.2 (Finset.card_le_card fun w hw => ?_)), fun w => ?_⟩
  · rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, hw.2⟩
  · obtain ⟨s1, s2⟩ := h2 (List.ofFn w) (by unfold tapes; exact Finset.mem_map_of_mem _ (Finset.mem_univ w))
    exact ⟨s1, (s2 t).2.1, (s2 t).2.2⟩

open Classical in
/-- **The curve, written out.**  For all real numbers `0 < a ≤ 1`, `ε > 0`, `B ≥ 1` there are a program for each `n`, a number `R n ≤ D (log₂ n)^6` of fair bits and a constant `D`, so that for every `n ≥ 2`, every array `A[1..n]` of integers, every adversary that chooses each operation from the answers so far, and every number `t` of operations:
* if `t ≤ n^B`: for at least the part `1 - n^(-B)` of all `2^(R n)` bit strings all answers are right;
* for **every** bit string: preprocessing takes at most `D n^(1+ε)` steps, each query at most `D n^(max(1-2a, (1-a)/2) + ε)`, and the first `m` assignments together at most `D (n^(1+ε) + m n^a)`. -/
theorem curve_plain (a ε B : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (hε : 0 < ε) (hB : 1 ≤ B) :
    ∃ (program : ℕ → Service (List Bool)) (R : ℕ → ℕ) (D : ℝ),
      (∃ P b c k C n₀, ∀ n, program n = (Top.wholeText theStep P b c k C a ε n₀ n).S ∧ R n = Top.tapeBits b n) ∧
      ∀ n : ℕ, 2 ≤ n → (R n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
        ∀ (A : ℕ → ℤ) (adversary : Adversary), (∀ seen, match adversary seen with | .assign h _ => 1 ≤ h ∧ h ≤ n | .report l r => 1 ≤ l ∧ l ≤ r ∧ r ≤ n) → ∀ t : ℕ,
          let start := fun w : Fin (R n) → Bool => (program n).start (List.ofFn w) ((List.range n).map fun i => A (i + 1))
          let run := fun w => play (program n) adversary t (start w).val A []
          ((t : ℝ) ≤ (n : ℝ) ^ B → (1 - (n : ℝ) ^ (-B)) * 2 ^ (R n) ≤ (Finset.univ.filter fun w => ∀ e ∈ run w, ∀ l r, e.op = .report l r → e.ans = some (lisT e.arr l r)).card) ∧
          ∀ w, ((start w).cost : ℝ) ≤ D * (n : ℝ) ^ (1 + ε) ∧
            (∀ e ∈ run w, ∀ l r, e.op = .report l r → (e.steps : ℝ) ≤ D * (n : ℝ) ^ (max (1 - 2 * a) ((1 - a) / 2) + ε)) ∧
            ∀ m : ℕ, (((((run w).filter fun e => e.op.isAssign).map fun e => e.steps).take m).sum : ℕ) ≤ (D : ℝ) * ((n : ℝ) ^ (1 + ε) + m * (n : ℝ) ^ a) := by
  obtain ⟨P, b, c, k, C, D, n₀, h⟩ := curve_text a ε B ha ha' hε hB
  generalize hp : (fun n => Top.wholeText theStep P b c k C a ε n₀ n) = prog
  have h' : ∀ n : ℕ, 2 ≤ n → (Top.tapeBits b n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧ Top.CurveBounds (prog n).S (prog n).stored B D (Top.tapeBits b n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε)) := by
    rw [← hp]; exact h
  exact ⟨fun n => (prog n).S, fun n => Top.tapeBits b n, D, ⟨P, b, c, k, C, n₀, fun n => ⟨by rw [← hp], rfl⟩⟩, fun n hn => ⟨(h' n hn).1, bounds_plain (h' n hn).2⟩⟩

end RangeLIS.Curve
