module

public import RangeLIS.CubeOuter.SlowGood

/-!
# The whole run, for every budget, and one price

Proofs. Two prices: `Q` is that of the budget, which the program computes; `K` is enough for one unit of work of the blocks (`Enough`; `enough`
gives one). `startS_ok`: preprocessing makes a right state. `run_ok`: against an adversary who sees the answers, on a tape that supports the true
history, all answers are right and every assignment costs at most `stepE`, for all `Q` and `K`. `chainRight`: so all answers are right for **every**
budget. `chainWorst`: if the budget is itself enough for a unit of work (`Enough Q`), then no job is late (`late_zero`), and one price, given
explicitly, bounds preprocessing and every assignment.

**Hypotheses of `chainRight` and `chainWorst`:** those of `chainGood`: `BlockCalm` and `BlockEvent` for one invariant, for every strip and every
bound `n`, and `CoverStmt`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps

namespace Slow

open O7 (bd Blocks Setting Known TailOk big kap rowE buildE tailOk_nil bd_zero)
open RangeLIS.SqrtAlg (log2S_spec)

variable {β : Type} {M R : ℕ} {O : Blocks β M R} {inv : ℕ → ℤ → ℤ → BlockInv β M R} {P₁ P₂ : Price} {T c N B : ℕ}
  {ω : Tape (Shared.Scale M) R} {A : Finset Arr} {a : Arr}

/-! ### The budget -/

theorem powS_ok (b : ℕ) : ∀ e : ℕ, (powS b e).val = b ^ e ∧ (powS b e).cost = e + 1
  | 0 => ⟨rfl, rfl⟩
  | e + 1 => by
    obtain ⟨h1, h2⟩ := powS_ok b e
    simp only [powS, val_bind, cost_bind, cost_tick, val_pure, cost_pure, h1, h2]
    exact ⟨by rw [pow_succ, Nat.mul_comm], by omega⟩

/-- The budget of a round. -/
def budget (K : Price) (n R c : ℕ) : ℕ := K.unit n 0 * ((R + 1) ^ 2 * (c + 1))

theorem budgetS_ok (K : Price) (n R c : ℕ) : (budgetS K n R c).val = budget K n R c ∧ (budgetS K n R c).cost ≤ lg n + K.e + 1 := by
  obtain ⟨h1, h2⟩ := log2S_spec (n + 2)
  obtain ⟨h3, h4⟩ := powS_ok (Nat.log 2 (n + 2) + 1) K.e
  simp only [budgetS, val_bind, cost_bind, val_pure, cost_pure, h1, h2, h3, h4]
  exact ⟨by unfold budget Price.unit lg; ring, by unfold lg; omega⟩

/-- The height of the trees of cells. -/
def height (M : ℕ) : ℕ := Nat.log 2 M + 1

/-- The price `K` is enough for a unit of work: it is at least the prices of the contracts. -/
def Enough (K P₁ P₂ : Price) : Prop :=
  ∀ n, P₁.unit n (kap n) * (kap n + 1) + P₂.unit n (kap n) * (kap n + 1) + 4 ≤ K.unit n 0

theorem rig {K : Price} (hK : Enough K P₁ P₂) (S : Setting O inv P₁ P₂ T c N B ω A) :
    Rig O inv P₁ P₂ T c N B ω A (budget K (big N M B) R c) (height M) := by
  have hM := S.one_le
  have h := hK (big N M B)
  have hX : 1 ≤ (R + 1) ^ 2 * (c + 1) := Nat.mul_pos (by positivity) (by omega)
  have h1 : R + 1 ≤ (R + 1) ^ 2 * (c + 1) := (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_right _ (by omega))
  have h2 : (R + 1) * (c + 1) ≤ (R + 1) ^ 2 * (c + 1) := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
  have key : ∀ u y : ℕ, u + 4 ≤ K.unit (big N M B) 0 → y ≤ (R + 1) ^ 2 * (c + 1) → u * y + 4 ≤ budget K (big N M B) R c := by
    intro u y hu hy
    unfold budget
    calc u * y + 4 ≤ u * ((R + 1) ^ 2 * (c + 1)) + 4 * ((R + 1) ^ 2 * (c + 1)) := Nat.add_le_add (Nat.mul_le_mul_left _ hy) (by omega)
      _ = (u + 4) * ((R + 1) ^ 2 * (c + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hu
  have k1 := key (P₁.unit (big N M B) (kap (big N M B)) * (kap (big N M B) + 1)) _ (by omega) h1
  have k2 := key (P₂.unit (big N M B) (kap (big N M B)) * (kap (big N M B) + 1)) _ (by omega) le_rfl
  have k3 := key (P₁.unit (big N M B) (kap (big N M B))) _
    (by have := Nat.le_mul_of_pos_right (P₁.unit (big N M B) (kap (big N M B))) (show 0 < kap (big N M B) + 1 by omega); omega) h2
  refine ⟨S, (Nat.lt_pow_succ_log_self (by norm_num) M).le, ?_, ?_, by omega, by omega, ?_, by rw [Nat.mul_assoc]; omega⟩
  · unfold height
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))
  · unfold height lg
    exact Nat.succ_le_succ (Nat.log_mono_right (by unfold big; omega))
  · rw [Nat.mul_assoc _ _ (c + 1)]; omega

/-- There is such a `K`; this is data, so its exponent can be computed. -/
def enough (P₁ P₂ : Price) : {K : Price // Enough K P₁ P₂} := by
  obtain ⟨K, hK⟩ : K3.Cheap fun n _ => P₁.unit n (kap n) * (kap n + 1) + P₂.unit n (kap n) * (kap n + 1) + 4 := by unfold kap; cheap
  exact ⟨K, fun n => hK n 0⟩

/-! ### Preprocessing -/

theorem startS_ok {K : Price} (hK : Enough K P₁ P₂) (Q : Price) (S : Setting O inv P₁ P₂ T c N B ω A) (ha : Known A N B a) :
    let r := startS O Q c B ω a
    Good O inv T N B ω A (budget Q (big N M B) R c) (budget K (big N M B) R c) (height M) a r.val ∧
      r.cost ≤ (N / M + 1) * (rowE P₁ (big N M B) M R c + 8 * M + 4) + N + 8 + (3 * lg (big N M B) + Q.e + 2) := by
  obtain ⟨r1, r2, r3⟩ := (rig hK S).blocksS_ok (E := budget Q (big N M B) R c) ha (N / M + 1) 0 .nil (tailOk_nil (by rw [bd_zero]; omega))
  have hs : a.toArray.size = N := by simpa using ha.len
  have hl : a.length = N := ha.len
  obtain ⟨u1, u2⟩ := budgetS_ok Q (big N M B) R c
  obtain ⟨v1, v2⟩ := log2S_spec M
  have v3 : Nat.log 2 M + 1 ≤ lg (big N M B) := (rig hK S).high
  obtain ⟨w1, w2⟩ := powS_ok 2 (Nat.log 2 M + 1)
  simp only [startS, val_bind, cost_bind, cost_tick, val_toArrayL, cost_toArrayL, val_mapL, cost_mapL, val_pure, cost_pure, hs, hl, v1, v2, w1, w2]
  change Good O inv T N B ω A _ _ _ a ⟨B, (budgetS Q (big N M B) R c).val, _, _, _⟩ ∧ _
  rw [u1]
  simp only [List.length_cons, List.length_map]
  obtain ⟨L, hL⟩ : ∃ L, L = (blocksS O ω B (height M) (2 ^ height M) a.toArray (N / M + 1) 0 .nil).val := ⟨_, rfl⟩
  unfold height at *
  rw [← hL] at r1 r3 ⊢
  rw [r1]
  have slot : ∀ j, (L.map Prod.fst).toArray.getD j none = (L[j]?.map Prod.fst).getD none := fun j => by
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
  have tail : ∀ j, (Ordnode.nil :: L.map Prod.snd).toArray.getD (j + 1) .nil = (L[j]?.map Prod.snd).getD .nil := fun j => by
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_map]
  refine ⟨⟨rfl, rfl, rfl, by simp [r1], by simp [r1], fun j hj => ?_, fun j hj => ?_⟩, ?_⟩
  · rw [ite_self]
    cases j with
    | zero => exact tailOk_nil (by rw [bd_zero]; omega)
    | succ j =>
      obtain ⟨s, t', q1, -, q4⟩ := r3 j (by omega)
      change TailOk a _ ((Ordnode.nil :: L.map Prod.snd).toArray.getD (j + 1) .nil)
      rw [tail, q1]
      simpa using q4
  · obtain ⟨s, t', q1, q2, -⟩ := r3 j (by omega)
    refine ⟨s, ?_, by simpa using q2⟩
    change (L.map Prod.fst).toArray.getD j none = _
    rw [slot, q1]; rfl
  · change 1 + (N + 1 + ((budgetS Q (big N M B) R c).cost + _)) ≤ _
    rw [Nat.mul_add]
    omega

/-! ### The run -/

theorem run_ok {E F d : ℕ} (S : Rig O inv P₁ P₂ T c N B ω A F d) {K : Price} {adv : Adversary} (hB : ∀ h, |(adv h).2| ≤ B) :
    ∀ (s : ℕ) (a : Arr) (g : Chain β) (h : List ℕ), Known A N B a → Good O inv T N B ω A E F d a g → Fixed.history adv a h s ⊆ A →
    (play (slowOps O K T c) adv ω s g h).1 = truth adv a h s ∧ ∀ t ∈ costs (slowOps O K T c) adv ω s g h, t ≤ Rig.stepE (big N M B) T N M E F
  | 0, _, _, _, _, _, _ => ⟨rfl, fun t m => absurd m (List.not_mem_nil)⟩
  | s + 1, a, g, h, ha, hg, hA => by
    rw [Fixed.history] at hA
    have h1 : clear a (adv h).1 ∈ A := hA (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have rest : Fixed.history adv (DirectLIS.apply a (adv h)) (lis (vals (DirectLIS.apply a (adv h))) :: h) s ⊆ A :=
      fun _ m => hA (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m))
    have h2 := rest (Fixed.head_history _ _ _ _)
    obtain ⟨g1, g3, g4⟩ := S.assignS_ok ha hg h1 h2 (hB h)
    obtain ⟨i1, i2⟩ := run_ok S (K := K) hB s (DirectLIS.apply a (adv h)) _ _ (ha.set h2 (by simpa using hB h)) g1 rest
    have e : ((slowOps O K T c).step ω g (adv h)) = assignS O T ω g (adv h) := rfl
    simp only [play, truth, costs, e, g3]
    refine ⟨by rw [i1], fun t m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · exact g4
    · exact i2 t m

/-! ### One price -/

theorem share_le (ht : 5 ≤ T) (M : ℕ) : share T M ≤ T + 8 * (M / T) + 9 := by
  have h1 := Nat.lt_mul_div_succ M (show 0 < T by omega)
  have h2 : T * (M / T + 1) ≤ T / 4 * (7 * (M / T + 1)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (T / 4) 7]; exact Nat.mul_le_mul_right _ (by omega)
  have h3 : M / (T / 4) < 7 * (M / T + 1) := Nat.div_lt_of_lt_mul (h1.trans_le h2)
  unfold share
  omega

/-- With a budget that is enough for a unit of work no job is late, and nothing is built at once. -/
theorem late_zero (M E : ℕ) : Rig.late M E E = 0 := ite_eq_left le_rfl

theorem step_price (ht : 5 ≤ T) (Q : Price) (N B R c : ℕ) :
    Rig.stepE (big N M B) T N M (budget Q (big N M B) R c) (budget Q (big N M B) R c) ≤
      (26 * Q.unit (big N M B) 0 + 110 * lg (big N M B) + 92) * ((R + 1) ^ 2 * (c + 1) * (T + N / M + M / T + 1)) := by
  have hs := share_le ht M
  have hX : 1 ≤ (R + 1) ^ 2 * (c + 1) := Nat.mul_pos (by positivity) (by omega)
  unfold Rig.stepE Rig.eventE Rig.innerE Rig.passE Rig.outerE
  rw [late_zero]
  unfold budget
  generalize (R + 1) ^ 2 * (c + 1) = X at *
  generalize Q.unit (big N M B) 0 = u
  generalize lg (big N M B) = l
  generalize share T M = h at *
  generalize N / M = y
  generalize M / T = z at *
  generalize hL : T + y + z + 1 = L
  have t1 : (T + z) * (u * X) ≤ L * (u * X) := Nat.mul_le_mul_right _ (by omega)
  have t2 : h * (u * X + 3) ≤ 9 * L * (u * X + 3) := Nat.mul_le_mul_right _ (by omega)
  have t3 : (y + 1) * (u * X + 2 * (u * X) + 8 + 54 * l + 3) ≤ L * (u * X + 2 * (u * X) + 8 + 54 * l + 3) := Nat.mul_le_mul_right _ (by omega)
  have t4 : l + 3 + 4 + 1 ≤ L * (l + 8) := Nat.le_mul_of_pos_left _ (by omega)
  have t5 : L * (110 * l + 92) ≤ L * (110 * l + 92) * X := Nat.le_mul_of_pos_right _ hX
  have e : (26 * u + 110 * l + 92) * (X * L) = 26 * (L * (u * X)) + L * (110 * l + 92) * X := by ring
  rw [e]
  have e1 : 9 * L * (u * X + 3) = 9 * (L * (u * X)) + 27 * L := by ring
  have e2 : L * (u * X + 2 * (u * X) + 8 + 54 * l + 3) = 3 * (L * (u * X)) + 11 * L + 54 * (L * l) := by ring
  have e3 : L * (l + 8) = L * l + 8 * L := by ring
  have e4 : L * (110 * l + 92) = 110 * (L * l) + 92 * L := by ring
  rw [e1] at t2
  rw [e2] at t3
  rw [e3] at t4
  omega

theorem start_price {u l e N M X : ℕ} (hM : 5 ≤ M) (hX : 1 ≤ X) :
    (N / M + 1) * (u * X * (M + 1) + M + 1 + 84 * l * M + M + 3 + 8 * M + 4) + N + 8 + (3 * l + e + 2) ≤
      (2 * (u + 84 * l + 8) + 3 * l + e + 19) * X * (N + M) := by
  have h1 := O7.start_price (u := u) (l := l) (N := N) hM hX
  have h2 : (N / M + 1) * (8 * M) ≤ 8 * (N + M) := by
    have := Nat.div_mul_le_self N M
    have e : (N / M + 1) * (8 * M) = 8 * (N / M * M) + 8 * M := by ring
    omega
  have h3 : 8 * (N + M) + (3 * l + e + 2) ≤ (3 * l + e + 10) * X * (N + M) := by
    have a1 : 3 * l + e + 2 ≤ (3 * l + e + 2) * (N + M) := Nat.le_mul_of_pos_right _ (by omega)
    have a2 : (3 * l + e + 10) * (N + M) ≤ (3 * l + e + 10) * X * (N + M) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hX)
    have a3 : (3 * l + e + 10) * (N + M) = (3 * l + e + 2) * (N + M) + 8 * (N + M) := by ring
    omega
  have e1 : (N / M + 1) * (u * X * (M + 1) + M + 1 + 84 * l * M + M + 3 + 8 * M + 4) =
      (N / M + 1) * (u * X * (M + 1) + M + 1 + 84 * l * M + M + 3 + 4) + (N / M + 1) * (8 * M) := by ring
  have e2 : (2 * (u + 84 * l + 8) + 3 * l + e + 19) * X * (N + M) =
      (2 * (u + 84 * l + 8) + 9) * X * (N + M) + (3 * l + e + 10) * X * (N + M) := by ring
  rw [e1, e2]
  omega

end Slow

open Slow O7 in
/-- **For every budget all answers are right**, on a tape that supports the history. -/
theorem chainRight (cover : CoverStmt) {P₁ P₂ : Price} (Q : Price) {β : Type} {M R : ℕ} (O : Blocks β M R) (inv : ℕ → ℤ → ℤ → BlockInv β M R)
    (T c : ℕ) (calm : ∀ n l r, BlockCalm (O.ops n l r) (inv n l r) P₁ T c n l r)
    (event : ∀ n l r, BlockEvent (O.ops n l r) (inv n l r) P₂ T c n l r) (adv : Adversary) (a₀ : Arr) (s B : ℕ) (ω : Tape (Shared.Scale M) R)
    (ht : 5 ≤ T) (tm : T ≤ M) (hB : Within B adv a₀) (ok : Fixed.Supports T c a₀.length (Fixed.history adv a₀ [] s) ω) :
    (play (slowOps O Q T c) adv ω s ((slowOps O Q T c).start B ω a₀).val []).1 = truth adv a₀ [] s := by
  have S : Setting O inv P₁ P₂ T c a₀.length B ω (Fixed.history adv a₀ [] s) := ⟨ht, tm, calm, event, cover, ok⟩
  have ha : Known (Fixed.history adv a₀ [] s) a₀.length B a₀ := ⟨Fixed.head_history _ _ _ _, rfl, hB.1⟩
  exact (Slow.run_ok (Slow.rig (enough P₁ P₂).2 S) (K := Q) hB.2 s a₀ _ [] ha (Slow.startS_ok (enough P₁ P₂).2 Q S ha).1 fun _ m => m).1

open Slow O7 in
/-- **The whole structure, every assignment in the worst case.** `Q` is the price of the budget that the program uses, and it is enough for the
blocks. The price for the bounds is given: it serves for all block lengths, numbers of repetitions, limits `c` and block structures, and has the
power of the logarithm of `Q`. -/
theorem chainWorst (cover : CoverStmt) {P₁ P₂ Q : Price} (hQ : Enough Q P₁ P₂) (h1 : 1 ≤ Q.e) {β : Type} {M R : ℕ} (O : Blocks β M R)
    (inv : ℕ → ℤ → ℤ → BlockInv β M R) (T c : ℕ) (calm : ∀ n l r, BlockCalm (O.ops n l r) (inv n l r) P₁ T c n l r)
    (event : ∀ n l r, BlockEvent (O.ops n l r) (inv n l r) P₂ T c n l r) : ChainWorst (slowOps O Q T c) ⟨26 * Q.c + 300 + Q.e, Q.e⟩ T c := by
  intro adv a₀ s B ω ht tm hc' hB ok N n
  have S : Setting O inv P₁ P₂ T c N B ω (Fixed.history adv a₀ [] s) := ⟨ht, tm, calm, event, cover, ok⟩
  have ha : Known (Fixed.history adv a₀ [] s) N B a₀ := ⟨Fixed.head_history _ _ _ _, rfl, hB.1⟩
  obtain ⟨g1, g2⟩ := Slow.startS_ok hQ Q S ha
  obtain ⟨p1, p2⟩ := Slow.run_ok (Slow.rig hQ S) (K := Q) hB.2 s a₀ _ [] ha g1 (fun _ m => m)
  -- everything in units of `lg n ^ Q.e`
  have l1 : 1 ≤ lg n ^ Q.e := K3.one_le_lg_pow n _
  have l2 : lg n ≤ lg n ^ Q.e := Nat.le_self_pow (by omega) _
  have l4 : Q.unit n 0 = Q.c * lg n ^ Q.e := by unfold Price.unit; ring
  have l5 : (⟨26 * Q.c + 300 + Q.e, Q.e⟩ : Price).unit n 0 = 26 * (Q.c * lg n ^ Q.e) + 300 * lg n ^ Q.e + Q.e * lg n ^ Q.e := by
    unfold Price.unit; ring
  have l7 : Q.e ≤ Q.e * lg n ^ Q.e := Nat.le_mul_of_pos_right _ l1
  have h1 : 2 * (P₁.unit n (kap n) + 84 * lg n + 8) + 3 * lg n + Q.e + 19 ≤ (⟨26 * Q.c + 300 + Q.e, Q.e⟩ : Price).unit n 0 := by
    have k := hQ n
    have : P₁.unit n (kap n) ≤ P₁.unit n (kap n) * (kap n + 1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [l5]
    omega
  have h2 : 26 * Q.unit n 0 + 110 * lg n + 92 ≤ (⟨26 * Q.c + 300 + Q.e, Q.e⟩ : Price).unit n 0 := by
    rw [l5, l4]
    omega
  generalize (⟨26 * Q.c + 300 + Q.e, Q.e⟩ : Price).unit n 0 = U at *
  refine ⟨?_, p1, fun t m => (p2 t m).trans ?_⟩
  · refine g2.trans ?_
    unfold rowE buildE
    rw [Nat.mul_assoc (P₁.unit _ _)]
    refine (Slow.start_price (u := P₁.unit n (kap n)) (l := lg n) (e := Q.e) (N := N) (M := M) (X := (R + 1) * (c + 1)) (by omega)
      (Nat.mul_pos (by omega) (by omega))).trans ?_
    rw [Nat.mul_assoc U]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  · refine (Slow.step_price ht Q N B R c).trans ((Nat.mul_le_mul_right _ h2).trans (le_of_eq ?_))
    ring

end DynLIS.CubeOuter
