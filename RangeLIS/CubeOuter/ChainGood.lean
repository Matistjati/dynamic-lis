module

public import RangeLIS.CubeOuter.ChainStep

/-!
# The chain of blocks: preprocessing, the whole run, `ChainGood`

Proofs. `startS_ok`: preprocessing makes a right state, with fresh blocks. `play_ok`: against an adversary who sees the answers, on a tape that
supports the true history, all answers are right (so the adversary stays on the true history), and `s` assignments cost at most `s` times the amount
of `assignS_ok`; the debts start at zero, so this holds for every `s`. `chainGood` puts the bounds into one price.

**Hypotheses of `chainGood`:** `BlockCalm` and `BlockEvent` for one invariant, for every strip and every bound `n`, and `CoverStmt`. The price depends
on the two prices of these contracts only.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps
open RangeLIS.SqrtAlg (replayS)

namespace O7

variable {β : Type} {M R : ℕ} {O : Blocks β M R} {inv : ℕ → ℤ → ℤ → BlockInv β M R} {P₁ P₂ : Price} {T c N B : ℕ}
  {ω : Tape (Shared.Scale M) R} {A : Finset Arr} {a : Arr}

/-- The steps of preprocessing for one block. -/
def rowE (P₁ : Price) (n M R c : ℕ) : ℕ := buildE P₁ n M R c + 84 * lg n * M + M + 3

namespace Setting

variable (S : Setting O inv P₁ P₂ T c N B ω A)
include S

theorem blocksS_ok (ha : Known A N B a) : ∀ (cnt k : ℕ) (t : Ordnode ℤ), TailOk a (bd N M k) t →
    let r := blocksS O ω B a.toArray cnt k t
    r.val.length = cnt ∧ r.cost ≤ cnt * rowE P₁ (big N M B) M R c + 1 ∧
      ∀ j < cnt, ∃ s t', r.val[j]? = some (some s, t') ∧ SlotOk inv T N B ω A a (k + j) s ∧ s.used = 0 ∧ TailOk a (bd N M (k + j + 1)) t'
  | 0, k, t, _ => ⟨rfl, by simp [blocksS], fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | cnt + 1, k, t, ht => by
    obtain ⟨b1, b2, b3, b4⟩ := S.buildS_ok ha ht
    have hl := strip_length (a := a) (M := M) (k := k)
    rw [ha.len] at hl
    obtain ⟨c1, c2⟩ := replay_ok' (n := big N M B) ht (width k).1 hl (by rw [ha.len]; unfold big; omega)
    obtain ⟨r1, r2, r3⟩ := blocksS_ok ha cnt (k + 1) _ c1
    simp only [blocksS, val_bind, cost_bind, cost_tick, val_mapL, cost_mapL, val_pure, cost_pure, b1]
    refine ⟨by rw [List.length_cons, r1], ?_, fun j hj => ?_⟩
    · rw [add_one_mul]
      generalize cnt * rowE P₁ (big N M B) M R c = X at *
      unfold rowE
      omega
    · cases j with
      | zero => exact ⟨_, _, rfl, b2, b3, c1⟩
      | succ j =>
        obtain ⟨s, t', q1, q2, q3, q4⟩ := r3 j (by omega)
        exact ⟨s, t', by simpa using q1, by rw [show k + (j + 1) = k + 1 + j by omega]; exact q2, q3,
          by rw [show k + (j + 1) + 1 = k + 1 + j + 1 by omega]; exact q4⟩

theorem startS_ok (ha : Known A N B a) : let r := startS O B ω a
    Good inv T N B ω A a r.val ∧ (∀ j, usedOf r.val.slots j = 0) ∧
      r.cost ≤ (N / M + 1) * (rowE P₁ (big N M B) M R c + 4) + N + 8 := by
  obtain ⟨r1, r2, r3⟩ := S.blocksS_ok ha (N / M + 1) 0 .nil (tailOk_nil (by rw [bd_zero]; omega))
  have hs : a.toArray.size = N := by simpa using ha.len
  have hl : a.length = N := ha.len
  simp only [startS, val_bind, cost_bind, cost_tick, val_toArrayL, cost_toArrayL, val_mapL, cost_mapL, val_pure, cost_pure, hs, hl,
    List.length_cons, List.length_map, r1]
  obtain ⟨L, hL⟩ : ∃ L, L = (blocksS O ω B a.toArray (N / M + 1) 0 .nil).val := ⟨_, rfl⟩
  rw [← hL] at r1 r3 ⊢
  have slot : ∀ j, (L.map Prod.fst).toArray.getD j none = (L[j]?.map Prod.fst).getD none := fun j => by
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
  have tail : ∀ j, (Ordnode.nil :: L.map Prod.snd).toArray.getD (j + 1) .nil = (L[j]?.map Prod.snd).getD .nil := fun j => by
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_map]
  refine ⟨⟨rfl, rfl, by simp [r1], by simp [r1], fun j hj => ?_, fun j hj => ?_⟩, fun j => ?_, ?_⟩
  · rw [ite_self]
    cases j with
    | zero => exact tailOk_nil (by rw [bd_zero]; omega)
    | succ j =>
      obtain ⟨s, t', q1, -, -, q4⟩ := r3 j (by omega)
      change TailOk a _ ((Ordnode.nil :: L.map Prod.snd).toArray.getD (j + 1) .nil)
      rw [tail, q1]
      simpa using q4
  · obtain ⟨s, t', q1, q2, -, -⟩ := r3 j (by omega)
    refine ⟨s, ?_, by simpa using q2⟩
    change (L.map Prod.fst).toArray.getD j none = _
    rw [slot, q1]; rfl
  · unfold usedOf
    change ((((L.map Prod.fst).toArray.getD j none)).map Slot.used).getD 0 = 0
    rw [slot]
    by_cases hj : j < N / M + 1
    · obtain ⟨s, t', q1, -, q3, -⟩ := r3 j hj
      rw [q1]; exact q3
    · rw [List.getElem?_eq_none (by omega)]; rfl
  · rw [Nat.mul_add]; omega

/-- **The run.** -/
theorem play_ok {adv : Adversary} (hB : ∀ h, |(adv h).2| ≤ B) : ∀ (s : ℕ) (a : Arr) (g : Chain β) (h : List ℕ), Known A N B a →
    Good inv T N B ω A a g → (∀ j, 2 * usedOf g.slots j + 4 ≤ T) → Fixed.history adv a h s ⊆ A →
    (play (chainOps O T) adv ω s g h).1 = truth adv a h s ∧
      (play (chainOps O T) adv ω s g h).2 ≤
        debtE P₁ (big N M B) T M R c * events (N / M + 1) g.slots + s * stepE P₁ P₂ (big N M B) T N M R c
  | 0, _, _, _, _, _, _, _ => ⟨rfl, Nat.zero_le _⟩
  | s + 1, a, g, h, ha, hg, hu, hA => by
    rw [Fixed.history] at hA
    have h1 : clear a (adv h).1 ∈ A := hA (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have rest : Fixed.history adv (DirectLIS.apply a (adv h)) (lis (vals (DirectLIS.apply a (adv h))) :: h) s ⊆ A :=
      fun _ m => hA (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m))
    have h2 := rest (Fixed.head_history _ _ _ _)
    obtain ⟨g1, g2, g3, g4⟩ := S.assignS_ok ha hg hu h1 h2 (hB h)
    obtain ⟨i1, i2⟩ := play_ok hB s (DirectLIS.apply a (adv h)) _ _ (ha.set h2 (by simpa using hB h)) g1 g2 rest
    have e : ((chainOps O T).step ω g (adv h)) = assignS O T ω g (adv h) := rfl
    simp only [play, truth, e, g3]
    refine ⟨by rw [i1], ?_⟩
    rw [add_one_mul]
    omega

end Setting

/-! ### One price -/

theorem mul_le_all {u X Y x y : ℕ} (hx : x ≤ X) (hy : y ≤ Y) : u * x * y ≤ u * (X * Y) := by
  rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hx hy)

theorem start_price {u l N M K : ℕ} (hM : 5 ≤ M) (hK : 1 ≤ K) :
    (N / M + 1) * (u * K * (M + 1) + M + 1 + 84 * l * M + M + 3 + 4) + N + 8 ≤ (2 * (u + 84 * l + 8) + 9) * K * (N + M) := by
  have h1 : (N / M + 1) * (M + 1) ≤ 2 * (N + M) := by
    have := Nat.div_mul_le_self N M
    have := Nat.div_le_self N M
    have e : (N / M + 1) * (M + 1) = N / M * M + N / M + M + 1 := by ring
    omega
  have h2 : u * K * (M + 1) + M + 1 + 84 * l * M + M + 3 + 4 ≤ (u + 84 * l + 8) * K * (M + 1) := by
    have e1 : 84 * l * M ≤ 84 * l * K * (M + 1) := by
      calc 84 * l * M = 84 * l * 1 * M := by ring
        _ ≤ _ := by gcongr; omega
    have e2 : 8 * 1 * (M + 1) ≤ 8 * K * (M + 1) := by gcongr
    have e3 : (u + 84 * l + 8) * K * (M + 1) = u * K * (M + 1) + 84 * l * K * (M + 1) + 8 * K * (M + 1) := by ring
    omega
  have h3 : N + 8 ≤ 9 * K * (N + M) := by
    calc N + 8 ≤ 9 * 1 * (N + M) := by omega
      _ ≤ _ := by gcongr
  calc _ ≤ (N / M + 1) * ((u + 84 * l + 8) * K * (M + 1)) + 9 * K * (N + M) := by
        rw [Nat.add_assoc]; exact Nat.add_le_add (Nat.mul_le_mul_left _ h2) h3
    _ = (u + 84 * l + 8) * K * ((N / M + 1) * (M + 1)) + 9 * K * (N + M) := by ring
    _ ≤ (u + 84 * l + 8) * K * (2 * (N + M)) + 9 * K * (N + M) := by gcongr
    _ = _ := by ring

open Setting (stepE eventE passE)

/-- The bound for one assignment, with everything that is polylogarithmic in front. -/
def stepU (P₁ P₂ : Price) (n : ℕ) : ℕ :=
  2 * (P₂.unit n (kap n) * (kap n + 1) + (P₁.unit n (kap n) * (kap n + 1) + 54 * lg n + 3) + 4) + 10 * (P₁.unit n (kap n) + 3) + 4

theorem step_price (P₁ P₂ : Price) (n T N M R c : ℕ) :
    stepE P₁ P₂ n T N M R c ≤ stepU P₁ P₂ n * ((R + 1) ^ 2 * (c + 1) * (T + N / M + M / T + 1)) := by
  have hR : R + 1 ≤ (R + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hR1 : 1 ≤ (R + 1) ^ 2 := le_trans (by omega) hR
  have hX : (R + 1) ^ 2 ≤ (R + 1) ^ 2 * (c + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hY : (R + 1) * (c + 1) ≤ (R + 1) ^ 2 * (c + 1) := Nat.mul_le_mul_right _ hR
  unfold stepE eventE debtE passE stepU
  generalize P₂.unit n (kap n) * (kap n + 1) = u₂
  generalize P₁.unit n (kap n) = u₁
  generalize kap n + 1 = q
  generalize 54 * lg n = l
  generalize hK : (R + 1) ^ 2 * (c + 1) = K at *
  generalize N / M = y
  generalize M / T = z
  generalize hL : T + y + z + 1 = L
  have k1 : 1 ≤ K := hR1.trans hX
  have l1 : 1 ≤ L := by omega
  have o1 : ∀ x, x ≤ x * (K * L) := fun x => Nat.le_mul_of_pos_right _ (Nat.mul_pos k1 l1)
  have t1 : u₂ * (R + 1) ^ 2 * (c + 1) * (T + z) ≤ u₂ * (K * L) := by
    rw [Nat.mul_assoc u₂, hK]; exact mul_le_all le_rfl (by omega)
  have t2 : (y + 1) * (u₁ * q * (R + 1) + l + 3) ≤ (u₁ * q + l + 3) * (K * L) := by
    have a1 : u₁ * q * (R + 1) + l + 3 ≤ (u₁ * q + l + 3) * K := by
      have b1 : u₁ * q * (R + 1) ≤ u₁ * q * K := Nat.mul_le_mul_left _ (hR.trans hX)
      have b2 : l + 3 ≤ (l + 3) * K := Nat.le_mul_of_pos_right _ k1
      have b3 : (u₁ * q + l + 3) * K = u₁ * q * K + (l + 3) * K := by ring
      omega
    calc _ ≤ L * ((u₁ * q + l + 3) * K) := Nat.mul_le_mul (by omega) a1
      _ = _ := by ring
  have t3 : 5 * (u₁ * (R + 1) * (c + 1) + 3) * (z + 1) ≤ 5 * (u₁ + 3) * (K * L) := by
    have a1 : u₁ * (R + 1) * (c + 1) + 3 ≤ (u₁ + 3) * K := by
      have b1 : u₁ * (R + 1) * (c + 1) ≤ u₁ * K := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hY
      have b2 : 3 ≤ 3 * K := by omega
      rw [Nat.add_mul]; omega
    calc _ ≤ 5 * ((u₁ + 3) * K) * L := Nat.mul_le_mul (Nat.mul_le_mul_left _ a1) (by omega)
      _ = _ := by ring
  have t4 := o1 4
  have e : (2 * (u₂ + (u₁ * q + l + 3) + 4) + 10 * (u₁ + 3) + 4) * (K * L) =
      2 * (u₂ * (K * L) + (u₁ * q + l + 3) * (K * L) + 4 * (K * L)) + 2 * (5 * (u₁ + 3) * (K * L)) + 4 * (K * L) := by ring
  rw [e]
  omega

end O7

open O7 in
/-- **The whole structure.** One price serves for all block lengths, numbers of repetitions, limits `c` and block structures. -/
def chainGood (cover : CoverStmt) (P₁ P₂ : Price) : {P : Price // ∀ {β : Type} {M R : ℕ} (O : Blocks β M R)
    (inv : ℕ → ℤ → ℤ → BlockInv β M R) (T c : ℕ), (∀ n l r, BlockCalm (O.ops n l r) (inv n l r) P₁ T c n l r) →
    (∀ n l r, BlockEvent (O.ops n l r) (inv n l r) P₂ T c n l r) → ChainGood (chainOps O T) P T c} := by
  obtain ⟨P, hP⟩ := K3.Cheap.both (f := fun n _ => 2 * (P₁.unit n (kap n) + 84 * lg n + 8) + 9) (g := fun n _ => stepU P₁ P₂ n)
    (by unfold kap; cheap) (by unfold stepU kap; cheap)
  refine ⟨P, fun {β M R} O inv T c calm event adv a₀ s B ω ht tm hc hB ok => ?_⟩
  intro N n
  have S : Setting O inv P₁ P₂ T c N B ω (Fixed.history adv a₀ [] s) := ⟨ht, tm, calm, event, cover, ok⟩
  have ha : Known (Fixed.history adv a₀ [] s) N B a₀ := ⟨Fixed.head_history _ _ _ _, rfl, hB.1⟩
  obtain ⟨g1, g2, g3⟩ := S.startS_ok ha
  obtain ⟨p1, p2⟩ := S.play_ok hB.2 s a₀ _ [] ha g1 (fun j => by rw [g2]; omega) (fun _ m => m)
  obtain ⟨h1, h2⟩ := hP n 0
  refine ⟨?_, p1, p2.trans ?_⟩
  · refine g3.trans ?_
    unfold rowE buildE
    rw [Nat.mul_assoc (P₁.unit _ _)]
    refine (start_price (u := P₁.unit n (kap n)) (l := lg n) (N := N) (M := M) (K := (R + 1) * (c + 1)) (by omega)
      (Nat.mul_pos (by omega) (by omega))).trans ?_
    rw [Nat.mul_assoc (P.unit n 0)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  · have e : events (N / M + 1) ((chainOps O T).start B ω a₀).val.slots = 0 := Finset.sum_eq_zero fun j _ => g2 j
    change debtE _ _ _ _ _ _ * events (N / M + 1) ((chainOps O T).start B ω a₀).val.slots + _ ≤ _
    rw [e, Nat.mul_zero, Nat.zero_add]
    calc s * Setting.stepE P₁ P₂ (big N M B) T N M R c
        ≤ s * (P.unit n 0 * ((R + 1) ^ 2 * (c + 1) * (T + N / M + M / T + 1))) :=
          Nat.mul_le_mul_left _ ((step_price P₁ P₂ n T N M R c).trans (Nat.mul_le_mul_right _ h2))
      _ = _ := by generalize P.unit n 0 = U; generalize T + N / M + M / T + 1 = L; ring

end DynLIS.CubeOuter
