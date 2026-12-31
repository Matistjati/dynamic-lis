module

public import RangeLIS.CubeSpace.Inv
public import RangeLIS.CubeOuter.SlowRun

/-!
# Building again in the background: preprocessing, the whole run, and the price

Three prices. `P` is the one in the contract `ChainWorst` of `O`, `F` a bound for `O.start` alone (`ChainStart`), `Q` that of the budget, which the
program computes. For **every** `Q`: all answers are right and every assignment costs at most `rateE + lateE` (`run_ok`).

`spaceWorst`: if `Q` bounds `O.start` itself, then nothing is late (`late_zero`), and `spaceOps O Q c` satisfies `ChainWorst` with the price
`spacePrice P Q`, which is given explicitly and has the power of the logarithm of `Q`. The hypotheses are the two contracts and nothing else about
`O`. `chainStart`: the second one for the chain of `SlowDefs.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps

namespace Space

open RangeLIS.SqrtAlg (log2S_spec)
open RangeLIS.Corridor (Later)
open Slow (powS_ok)

variable {γ : Type} {M R : ℕ} {O : ChainOps γ M R} {ω : Tape (Shared.Scale M) R} {A : Finset Arr} {P F Q : Price} {T c N B : ℕ} {a₀ : Arr}

/-! ### Preprocessing -/

theorem budgetS_ok (Q : Price) (N M B R c : ℕ) :
    (budgetS Q N M B R c).val = share Q N M B R c ∧ (budgetS Q N M B R c).cost = lg (N + M + B + 3) + Q.e + 1 := by
  obtain ⟨h1, h2⟩ := log2S_spec (N + M + B + 3 + 2)
  obtain ⟨h3, h4⟩ := powS_ok (Nat.log 2 (N + M + B + 3 + 2) + 1) Q.e
  simp only [budgetS, val_bind, cost_bind, val_pure, cost_pure, h1, h2, h3, h4]
  exact ⟨by unfold share Price.unit lg; ring, by unfold lg; omega⟩

theorem startS_ok (S : Base O P F T c N B ω A) (h₀ : Fits N B a₀) (ha : a₀ ∈ A) : let r := startS O Q c B ω a₀
    Inv O F Q c N B ω a₀ [] [] [] r.val ∧ r.cost ≤ startE F N M B R c + N + 4 * M + lg (N + M + B + 3) + Q.e + 5 := by
  have hM : 1 ≤ M := by have := S.ht; have := S.tm; omega
  have hs := S.start_ok h₀ ha
  obtain ⟨b1, b2⟩ := budgetS_ok Q N M B R c
  have e : (startS O Q c B ω a₀).val = ⟨B, share Q N M B R c, (O.start B ω a₀).val, .making (.defer (renewS O ω B a₀ [])) a₀ [], [],
      (List.replicate (2 * M) ((0, 0) : Op)).toArray, 0⟩ := by
    simp only [startS, val_bind, val_lenL, h₀.len, b1, val_replicateL, val_toArrayL, val_pure]
  have hv := renewS_val (O := O) (ω := ω) B a₀ []
  have hc := renewS_cost (O := O) (ω := ω) B a₀ []
  refine ⟨?_, ?_⟩
  · rw [e]
    refine ⟨rfl, rfl, rfl, rfl, by simp, fun u hu => absurd hu (Nat.not_lt_zero _), rfl, by simp; omega, by simp,
      fun _ => ⟨_, rfl, ?_⟩, fun le => absurd le (by simp; omega)⟩
    change Later.Within _ ((O.start B ω (applyOps a₀ [])).val, applyOps a₀ []) _
    rw [List.reverse_nil] at hv hc
    rw [← hv]
    refine Later.within_defer _ ?_
    rw [hc, h₀.len, List.length_nil]
    change (O.start B ω a₀).cost + _ + _ + _ ≤ _
    unfold jobE
    omega
  · simp only [startS, cost_bind, cost_tick, val_lenL, cost_lenL, h₀.len, b2, cost_replicateL, val_replicateL, cost_toArrayL,
      List.length_replicate, cost_pure]
    omega

/-! ### The run -/

/-- **For every budget `Q`**: the answers are right, and the bound for every assignment. -/
theorem run_ok (S : Base O P F T c N B ω A) (h₀ : Fits N B a₀) {adv : Adversary} (hB : ∀ h, |(adv h).2| ≤ B) :
    ∀ (s : ℕ) (ops : List Op) (W : State γ) (h : List ℕ), Ok O F Q c N B ω a₀ ops W → (∀ o ∈ ops, |o.2| ≤ B) → Along A a₀ ops →
    Fixed.history adv (applyOps a₀ ops) h s ⊆ A →
    (play (spaceOps O Q c) adv ω s W h).1 = truth adv (applyOps a₀ ops) h s ∧
    ∀ t ∈ costs (spaceOps O Q c) adv ω s W h, t ≤ rateE P Q T N M B R c + lateE F Q N M B R c
  | 0, _, _, _, _, _, _, _ => ⟨rfl, fun t m => absurd m (List.not_mem_nil)⟩
  | s + 1, ops, W, h, hW, hO, hA, hH => by
    rw [Fixed.history] at hH
    have h1 : clear (applyOps a₀ ops) (adv h).1 ∈ A := hH (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have rest : Fixed.history adv (DirectLIS.apply (applyOps a₀ ops) (adv h)) (lis (vals (DirectLIS.apply (applyOps a₀ ops) (adv h))) :: h) s ⊆ A :=
      fun _ m => hH (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m))
    have hA' : Along A a₀ (ops ++ [adv h]) := hA.snoc h1 (rest (Fixed.head_history _ _ _ _))
    have hO' : ∀ o ∈ ops ++ [adv h], |o.2| ≤ B := fun o m => by
      rcases List.mem_append.1 m with m | m
      · exact hO o m
      · rw [List.mem_singleton.1 m]; exact hB h
    obtain ⟨g1, g2, g3⟩ := hW.step S h₀ hO' hA'
    rw [← ops_snoc] at rest
    obtain ⟨i1, i2⟩ := run_ok S h₀ hB s (ops ++ [adv h]) _ _ g1 hO' hA' rest
    have e : (spaceOps O Q c).step ω W (adv h) = stepS O ω W (adv h) := rfl
    rw [ops_snoc] at g2 i1 i2
    simp only [play, truth, costs, e, g2]
    refine ⟨by rw [i1], fun t m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · refine g3.trans (Nat.add_le_add_left ?_ _)
      split_ifs <;> omega
    · exact i2 t m

/-! ### One price -/

/-- If the price of the budget bounds `O.start`, then the first `M` assignments of a period pay for the job, and nothing is done at once. -/
theorem late_zero (hM : 1 ≤ M) (Q : Price) (N B R c : ℕ) : lateE Q Q N M B R c = 0 := ite_eq_left (jobE_le hM Q N B R c)

/-- A larger price is a bound too. -/
theorem ChainStart.mono (h : ChainStart O F T c) (hc : F.c ≤ Q.c) (he : F.e ≤ Q.e) : ChainStart O Q T c := fun a B ω ht tm h1 hB ok => by
  refine (h a B ω ht tm h1 hB ok).trans ?_
  have : F.unit (a.length + M + B + 3) 0 ≤ Q.unit (a.length + M + B + 3) 0 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hc (K3.lg_pow_mono _ he))
  gcongr

end Space

/-- The price of `spaceOps O Q c`, if `P` is that of `O`. -/
def spacePrice (P Q : Price) : Price := ⟨3 * P.c + Q.c + Q.e + 10, Q.e⟩

namespace Space

theorem unit_le (P : Price) {e : ℕ} (h : P.e ≤ e) (n : ℕ) : P.unit n 0 ≤ P.c * lg n ^ e := by
  have := K3.lg_pow_mono n h
  unfold Price.unit
  rw [Nat.zero_add, Nat.mul_one]
  exact Nat.mul_le_mul_left _ this

/-- The bound for one assignment, with the new price. -/
theorem rate_le {P Q : Price} {T N M B R : ℕ} (hP : P.e ≤ Q.e) (c : ℕ) (ht : 5 ≤ T) (hM : 1 ≤ M) :
    rateE P Q T N M B R c + lateE Q Q N M B R c ≤
      (spacePrice P Q).unit (N + M + B + 3) 0 * (R + 1) ^ 2 * (c + 1) * (T + N / M + M / T + 1) := by
  have u1 := unit_le P hP (N + M + B + 3)
  have u3 := unit_le Q le_rfl (N + M + B + 3)
  have u4 : (spacePrice P Q).unit (N + M + B + 3) 0 = (3 * P.c + Q.c + Q.e + 10) * lg (N + M + B + 3) ^ Q.e := by
    unfold spacePrice Price.unit; ring
  have one := K3.one_le_lg_pow (N + M + B + 3) Q.e
  have hY : 1 ≤ (R + 1) ^ 2 * (c + 1) := Nat.mul_pos (by positivity) (by omega)
  have h2 : (R + 1) * (c + 1) ≤ (R + 1) ^ 2 * (c + 1) := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
  rw [late_zero hM, u4]
  unfold rateE stepE share
  generalize P.unit (N + M + B + 3) 0 = u at *
  generalize Q.unit (N + M + B + 3) 0 = q at *
  generalize lg (N + M + B + 3) ^ Q.e = l at *
  generalize N / M = y
  generalize M / T = z
  obtain ⟨L, hL⟩ : ∃ L, T + y + z + 1 = L := ⟨_, rfl⟩
  have h3 : y + 3 ≤ L := by omega
  rw [hL]
  generalize (R + 1) * (c + 1) = Z at *
  have e1 : u * (R + 1) ^ 2 * (c + 1) * L = u * ((R + 1) ^ 2 * (c + 1) * L) := by ring
  have e2 : (3 * P.c + Q.c + Q.e + 10) * l * (R + 1) ^ 2 * (c + 1) * L = ((3 * P.c + Q.c + Q.e + 10) * l) * ((R + 1) ^ 2 * (c + 1) * L) := by ring
  rw [e1, e2]
  generalize (R + 1) ^ 2 * (c + 1) = X at *
  have p1 : (q * Z + 4) * (y + 3) ≤ (Q.c + 4) * l * (X * L) := by
    calc (q * Z + 4) * (y + 3) ≤ (Q.c * l * X + 4 * (l * X)) * L := by
          gcongr
          exact Nat.le_mul_of_pos_right _ (Nat.mul_pos one hY)
      _ = _ := by ring
  have p3 : u * (X * L) ≤ P.c * l * (X * L) := Nat.mul_le_mul_right _ u1
  have e3 : (q * Z + 4) * (y + 3) = (q * Z + 4) * (y + 2) + (q * Z + 4) := by ring
  calc 3 * (u * (X * L)) + (q * Z + 4) * (y + 2) + 3 + 0 ≤ 3 * (P.c * l * (X * L)) + (Q.c + 4) * l * (X * L) := by omega
    _ = ((3 * P.c + (Q.c + 4)) * l) * (X * L) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

end Space

open Space in
/-- **`O` built again in the background satisfies a contract like that of `O`**, if the price `Q` of the budget bounds `O.start`. -/
theorem spaceWorst {γ : Type} {M R : ℕ} {O : ChainOps γ M R} {P Q : Price} {T c : ℕ} (good : ChainWorst O P T c) (first : ChainStart O Q T c)
    (hP : P.e ≤ Q.e) (h1 : 1 ≤ Q.e) : ChainWorst (spaceOps O Q c) (spacePrice P Q) T c := by
  intro adv a₀ s B ω ht tm hc' hB ok N n
  have S : Base O P Q T c N B ω (Fixed.history adv a₀ [] s) := ⟨good, first, ht, tm, hc', ok⟩
  have h₀ : Fits N B a₀ := ⟨rfl, hB.1⟩
  have ha := Fixed.head_history adv a₀ [] s
  obtain ⟨g1, g2⟩ := startS_ok (Q := Q) S h₀ ha
  obtain ⟨p1, p2⟩ := run_ok S h₀ hB.2 s [] _ [] ⟨_, _, _, rfl, g1⟩ (by simp) ha (fun _ m => m)
  refine ⟨g2.trans ?_, p1, fun t m => (p2 t m).trans (rate_le hP c ht (by omega))⟩
  have u2 := unit_le Q le_rfl n
  have u4 : (spacePrice P Q).unit n 0 = (3 * P.c + Q.c + Q.e + 10) * lg n ^ Q.e := by unfold spacePrice Price.unit; ring
  have one := K3.one_le_lg_pow n Q.e
  have l2 : lg n ≤ lg n ^ Q.e := Nat.le_self_pow (by omega) _
  have hY : 1 ≤ (R + 1) * (c + 1) := Nat.mul_pos (by omega) (by omega)
  unfold startE
  rw [u4]
  change Q.unit n 0 * (R + 1) * (c + 1) * (N + M) + N + 4 * M + lg n + Q.e + 5 ≤ _
  generalize Q.unit n 0 = u at *
  generalize lg n = l at *
  have h1 : l + Q.e ≤ (l + Q.e) * (N + M) := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : l + Q.e + 5 ≤ (Q.e + 6) * l ^ Q.e := by
    have := Nat.le_mul_of_pos_right (Q.e + 5) (show 0 < l ^ Q.e from one)
    have e : (Q.e + 6) * l ^ Q.e = (Q.e + 5) * l ^ Q.e + l ^ Q.e := by ring
    omega
  calc u * (R + 1) * (c + 1) * (N + M) + N + 4 * M + l + Q.e + 5
      ≤ u * ((R + 1) * (c + 1)) * (N + M) + (l + Q.e + 5) * (N + M) := by
        have e1 : u * (R + 1) * (c + 1) * (N + M) = u * ((R + 1) * (c + 1)) * (N + M) := by ring
        have e2 : (l + Q.e + 5) * (N + M) = (l + Q.e) * (N + M) + 5 * (N + M) := by ring
        rw [e1, e2]; omega
    _ ≤ u * ((R + 1) * (c + 1)) * (N + M) + (l + Q.e + 5) * ((R + 1) * (c + 1)) * (N + M) := by
        gcongr; exact Nat.le_mul_of_pos_right _ hY
    _ = (u + (l + Q.e + 5)) * ((R + 1) * (c + 1) * (N + M)) := by ring
    _ ≤ (Q.c * l ^ Q.e + (Q.e + 6) * l ^ Q.e) * ((R + 1) * (c + 1) * (N + M)) := Nat.mul_le_mul_right _ (Nat.add_le_add u2 h2)
    _ = ((Q.c + (Q.e + 6)) * l ^ Q.e) * ((R + 1) * (c + 1) * (N + M)) := by ring
    _ ≤ ((3 * P.c + Q.c + Q.e + 10) * l ^ Q.e) * ((R + 1) * (c + 1) * (N + M)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

open Slow O7 in
/-- **Preprocessing of the chain of `SlowDefs.lean`**, with the price `K` for one unit of work of its blocks. -/
theorem chainStart (cover : CoverStmt) {P₁ P₂ K : Price} (hK : Enough K P₁ P₂) (hk : 1 ≤ K.e) (Q : Price) {β : Type} {M R : ℕ} (O : Blocks β M R)
    (inv : ℕ → ℤ → ℤ → BlockInv β M R) (T c : ℕ) (calm : ∀ n l r, BlockCalm (O.ops n l r) (inv n l r) P₁ T c n l r)
    (event : ∀ n l r, BlockEvent (O.ops n l r) (inv n l r) P₂ T c n l r) : Space.ChainStart (slowOps O Q T c) ⟨2 * K.c + 300 + Q.e, K.e⟩ T c := by
  intro a B ω ht tm _ hB ok
  have S : Setting O inv P₁ P₂ T c a.length B ω {a} := ⟨ht, tm, calm, event, cover, ok⟩
  refine (Slow.startS_ok hK Q S ⟨Finset.mem_singleton_self a, rfl, hB⟩).2.trans ?_
  change (a.length / M + 1) * (rowE P₁ (a.length + M + B + 3) M R c + 8 * M + 4) + a.length + 8 + (3 * lg (a.length + M + B + 3) + Q.e + 2) ≤ _
  generalize a.length + M + B + 3 = n
  have h1 : 2 * (P₁.unit n (kap n) + 84 * lg n + 8) + 3 * lg n + Q.e + 19 ≤ (⟨2 * K.c + 300 + Q.e, K.e⟩ : Price).unit n 0 := by
    have k := hK n
    have : P₁.unit n (kap n) ≤ P₁.unit n (kap n) * (kap n + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have l1 := K3.one_le_lg_pow n K.e
    have l2 : lg n ≤ lg n ^ K.e := Nat.le_self_pow (by omega) _
    have l3 : K.unit n 0 = K.c * lg n ^ K.e := by unfold Price.unit; ring
    have l4 : (⟨2 * K.c + 300 + Q.e, K.e⟩ : Price).unit n 0 = 2 * (K.c * lg n ^ K.e) + 300 * lg n ^ K.e + Q.e * lg n ^ K.e := by
      unfold Price.unit; ring
    have l5 : Q.e ≤ Q.e * lg n ^ K.e := Nat.le_mul_of_pos_right _ l1
    omega
  unfold rowE buildE
  rw [Nat.mul_assoc (P₁.unit _ _)]
  refine (Slow.start_price (u := P₁.unit n (kap n)) (l := lg n) (e := Q.e) (N := a.length) (M := M) (X := (R + 1) * (c + 1)) (by omega)
    (Nat.mul_pos (by omega) (by omega))).trans ?_
  rw [Nat.mul_assoc (Price.unit _ _ _)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)

end DynLIS.CubeOuter
