module

public import RangeLIS.LowerWhole.MasksProb

/-!
# Voting on a single fixed script

The guarantees here concern just the reference construction being executed and its empty prefix.
This allows their use under the two-length promise. They are unconditional in the
coins of the voter. Markov's inequality is applied before any copies are stopped.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Counting

theorem or_le {Ω : Type} [Fintype Ω] (p q : Ω → Prop) :
    pr (fun x => p x ∨ q x) ≤ pr p + pr q := by
  classical
  have he : univ.filter (fun x => p x ∨ q x) = univ.filter p ∪ univ.filter q := by
    ext x; simp
  rw [pr_eq, pr_eq, pr_eq, he, ← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_union_le _ _)) (Nat.cast_nonneg _)

theorem markov {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → ℕ) {E : ℝ} {B : ℕ}
    (he : ex (fun x => (f x : ℝ)) ≤ E) (hb : 24 * E ≤ B) :
    pr (fun x => B < f x) ≤ 1 / 24 := by
  rw [pr_eq, div_le_iff₀ (pos (Ω := Ω))]
  refine (markov_card _ (fun x => Nat.cast_nonneg _) E he _ ?_).trans (by linarith)
  intro x hx
  exact lt_of_le_of_lt hb (by exact_mod_cast hx)

theorem majority_error {Ω : Type} [Fintype Ω] [Nonempty Ω] (p : Ω → Prop)
    [DecidablePred p] (m : ℕ) (h : pr p ≤ 5 / 12) :
    pr (fun ω : Fin (2 * m) → Ω => m ≤ (univ.filter (fun i => p (ω i))).card) ≤
      (35 / 36) ^ m := by
  rw [pr_eq, div_le_iff₀ (pos (Ω := Ω))] at h
  rw [pr_eq, div_le_iff₀ pos, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact amplify p m h

end Counting

namespace Voting

/-- Two expectations and one probability per report, only on the indicated inputs. -/
structure On (D : RWLStruct) (h : ℕ) (f : ℕ → ℕ) (arr : List ℤ) (O : List WOp)
    (cP KP : ℝ) (U Q : ℕ → ℝ) : Prop where
  build : ex (fun x : D.Coin h => ((D.build h x arr).2 : ℝ)) ≤ KP * (arr.length : ℝ) ^ cP
  total : ex (fun x : D.Coin h => ((D.build h x arr).2 : ℝ) +
    (((D.inst h x).exec (D.build h x arr).1 O).2.2 : ℝ)) ≤
      KP * (arr.length : ℝ) ^ cP + nAssign O * U arr.length + nReport O * Q arr.length
  correct : ∀ g < nReport O, 2 / 3 ≤ pr (fun x : D.Coin h =>
    (((D.inst h x).exec (D.build h x arr).1 O).2.1[g]?).map f = ((lengths arr O)[g]?).map f)

theorem on_of_global {D : RWLStruct} {h : ℕ} {f : ℕ → ℕ} {arr : List ℤ} {O : List WOp}
    {cP KP : ℝ} {U Q : ℕ → ℝ} (hd : D.RCorrectUpTo f) (hc : D.RCostW cP KP U Q)
    (hne : arr ≠ []) (hs : SmallArr arr) (hl : arr.length ≤ h) (ho : O.length ≤ h)
    (hv : WholeOps arr.length O) : On D h f arr O cP KP U Q where
  build := by
    have := hc h arr [] hne hs hl (Nat.zero_le _) (fun p y hp => by cases hp)
    simpa only [WLStruct.exec, nAssign, nReport, Nat.cast_zero, zero_mul, add_zero] using this
  total := hc h arr O hne hs hl ho hv
  correct := hd h arr O hne hs hl ho hv

variable {D : RWLStruct} {h : ℕ} {f : ℕ → ℕ} {arr : List ℤ} {O : List WOp}
  {cP : ℕ} {KP cU a b : ℚ}

theorem fail_bound (hon : On D h f arr O cP KP
      (fun N => (cU : ℝ) * (N : ℝ) ^ (a : ℝ)) (fun N => (cU : ℝ) * (N : ℝ) ^ (b : ℝ)))
    (hc : 0 ≤ cU) (ha : 0 ≤ a) (hb : 0 ≤ b) (n A R : ℕ)
    (hA : nAssign O ≤ n * A) (hR : nReport O ≤ n * R)
    (g : ℕ) (hg : g < nReport O) :
    let N := arr.length
    let Bp := budPreQ cP KP N
    let Br := Bp + budRunQ cU a b n N A R
    pr (Fails D h f Bp Br arr O g) ≤ 5 / 12 := by
  intro N Bp Br
  let build := fun x => (D.build h x arr).2
  let run := fun x => ((D.inst h x).exec (D.build h x arr).1 O).2.2
  let ok := fun x => (((D.inst h x).exec (D.build h x arr).1 O).2.1[g]?).map f =
      ((lengths arr O)[g]?).map f
  have h1 : pr (fun x => Bp < build x) ≤ 1 / 24 :=
    Counting.markov build hon.build (budPreQ_ge _)
  have he := (ex_mono (fun x : D.Coin h => le_add_of_nonneg_left
    (Nat.cast_nonneg (α := ℝ) (build x)))).trans hon.total
  have h2 : pr (fun x => Br < run x) ≤ 1 / 24 := by
    apply Counting.markov run he
    have hpre := budPreQ_ge (cP := cP) (KP := KP) N
    have hrun := budRunQ_ge hc ha hb n N A R
    have hu : 0 ≤ (cU : ℝ) := by exact_mod_cast hc
    have hAa : (nAssign O : ℝ) ≤ (N : ℝ) + n * A := by exact_mod_cast hA.trans (Nat.le_add_left _ _)
    have hRr : (nReport O : ℝ) ≤ (N : ℝ) + n * R := by exact_mod_cast hR.trans (Nat.le_add_left _ _)
    have hu' := mul_le_mul_of_nonneg_right hAa (by positivity : 0 ≤ (cU : ℝ) * (N : ℝ) ^ (a : ℝ))
    have hq' := mul_le_mul_of_nonneg_right hRr (by positivity : 0 ≤ (cU : ℝ) * (N : ℝ) ^ (b : ℝ))
    unfold Br Bp
    rw [Nat.cast_add]
    change 24 * ((KP : ℝ) * (N : ℝ) ^ (cP : ℝ) + nAssign O * ((cU : ℝ) * (N : ℝ) ^ (a : ℝ)) +
      nReport O * ((cU : ℝ) * (N : ℝ) ^ (b : ℝ))) ≤ _
    linarith
  have h3 : pr (fun x => ¬ ok x) ≤ 1 / 3 := by
    rw [Counting.compl]; have : 2 / 3 ≤ pr ok := hon.correct g hg; linarith
  refine (Counting.mono (q := fun x => Bp < build x ∨ Br < run x ∨ ¬ ok x) ?_).trans
    ((Counting.or_le _ _).trans ?_)
  · intro x hx
    simpa only [Fails, not_and_or, not_le, build, run, ok] using hx
  · have := Counting.or_le (fun x => Br < run x) (fun x => ¬ ok x)
    linarith

end Voting
end RangeLIS.Lower.Whole
