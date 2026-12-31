import RangeLIS.Short.LegOkay

/-!
# Short proof, leg calculations, 16: **`leg_ok`**, the end of the leg calculations

**Paper:** `lem:prices`, `lem:advance`, `sec:sizes` for one leg calculation.

`leg_none`: without sources there is nothing to do.  **`leg_ok`**: for every kit that keeps `LegKit.Ok`, `legOf kit` keeps `LegOk`; it uses `thm_calc`, the theorem on calculations.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L six_le)

variable {W : Truth} {r : Life} {A : GMaker} {k : ℕ} {kit : LegKit}

theorem none_play (e : r.G.src = []) : ∀ k, r.splay (legOf kit A) k = none
  | 0 => by
    show ((legOf kit A).birth r.G).val = none
    unfold legOf legWith; dsimp only; rw [e]; rfl
  | k + 1 => by
    unfold Life.splay
    split
    · rw [none_play e k]; rfl
    · exact none_play e k

theorem none_price (e : r.G.src = []) (k : ℕ) : r.sprice (legOf kit A) k ≤ 1 := by
  unfold Life.sprice
  split
  · rw [none_play e k]; exact le_rfl
  · exact Nat.zero_le _

theorem none_run (e : r.G.src = []) (R : r.Right W) (S3 : 3 ≤ r.G.N.S) (hk : k ≤ r.cs.length) (y : ℕ) : ∑ i ∈ Finset.range k, r.sprice (legOf kit A) i ≤ runB r k y := by
  obtain ⟨⟨c1, c2⟩, c3, -⟩ := counts R hk
  have h : ∑ i ∈ Finset.range k, r.sprice (legOf kit A) i ≤ k := (Finset.sum_le_sum fun i _ => none_price e i).trans (by simp)
  have : 3 * r.events k ≤ r.events k * r.G.N.S := by rw [Nat.mul_comm 3]; exact Nat.mul_le_mul_left _ S3
  unfold runB; omega

theorem L_sum (n a a' : ℕ) : 35 + 4 * L n ^ a + 4 * L n ^ a' ≤ L n ^ (5 * a + a' + 3) ∧ 5 + 2 * L n ^ a + 4 * L n ^ a' + 4 * L n ^ a' * L n ^ (4 * a) ≤ L n ^ (5 * a + a' + 3) := by
  have six := six_le n
  obtain ⟨x, hx⟩ : ∃ x, x = L n ^ a := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = L n ^ a' := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = L n ^ (4 * a) := ⟨_, rfl⟩
  have x1 : 1 ≤ x := by rw [hx]; exact L_pos _ _
  have y1 : 1 ≤ y := by rw [hy]; exact L_pos _ _
  have q1 : 1 ≤ q := by rw [hq]; exact L_pos _ _
  have l3 : 216 ≤ L n ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left six 3)
  have e : L n ^ (5 * a + a' + 3) = q * x * y * L n ^ 3 := by rw [hq, hx, hy, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  rw [e, ← hx, ← hy, ← hq]
  obtain ⟨m, hm⟩ : ∃ m, m = q * x * y := ⟨_, rfl⟩
  have h1 : x ≤ m := by rw [hm]; calc x = 1 * x * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ q1) y1
  have h2 : y * q ≤ m := by rw [hm]; calc y * q = q * 1 * y := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ x1)
  have h3 : y ≤ y * q := Nat.le_mul_of_pos_right _ q1
  have h4 : 4 * y * q = 4 * (y * q) := by ring
  rw [← hm, h4]
  have : m * 216 ≤ m * L n ^ 3 := Nat.mul_le_mul_left _ l3
  constructor <;> omega

/-- **lem:prices, lem:advance and the build for a leg calculation.** -/
theorem leg_ok (kit : LegKit) (hk : kit.Ok) : LegOk (legOf kit) := by
  classical
  intro b
  obtain ⟨a₀, h0⟩ := laws_of kit hk b
  refine ⟨a₀, fun a => ?_⟩
  obtain ⟨a', -, Inv, hl⟩ := h0 a
  obtain ⟨κ₁, h1⟩ := side_ok (kit := kit) (thm_calc b) a a'
  refine ⟨κ₁ + (5 * a + a' + 3), fun n H h K K' n2 K1 hK' A hA => ?_⟩
  obtain ⟨l1, l2⟩ := L_sum n a a'
  have pw : L n ^ (κ₁ + (5 * a + a' + 3)) = L n ^ κ₁ * L n ^ (5 * a + a' + 3) := pow_add _ _ _
  have KA : K * L n ^ κ₁ ≤ K' := le_trans (Nat.mul_le_mul_left _ (by rw [pw]; exact Nat.le_mul_of_pos_right _ (L_pos _ _))) hK'
  have KB : L n ^ (5 * a + a' + 3) * K ≤ K' := le_trans (by rw [pw, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (L_pos _ _))) hK'
  have K1' : 1 ≤ K' := le_trans (Nat.mul_pos (L_pos _ _) K1) KB
  have up : ∀ {q B : ℕ}, q ≤ L n ^ (5 * a + a' + 3) → q * (K * B) ≤ K' * B := fun {q B} hq => by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hq).trans KB)
  refine ⟨fun W r R U => ?_, fun W r R U k hk => ?_, fun W r R U k hk => ?_⟩
  all_goals
    have en : W.n = n := R.size
    have z := R.nums.2
    obtain ⟨g16, -, -⟩ := sizes_plain z
    have gg := z.g16
  · by_cases ne : r.G.src = []
    · have : ((legOf kit A).birth r.G).cost = 1 := by unfold legOf legWith; dsimp only; rw [ne]; rfl
      rw [this]; exact Nat.mul_pos K1' (by omega)
    · have Y := ctx_of hl n2 K1 hA R U ne
      obtain ⟨-, t⟩ := born_time Y (by omega)
      rw [en] at t
      refine le_trans (le_of_eq ?_) (t.trans (up l1))
      unfold legOf legWith
      dsimp only
      split
      · contradiction
      · show 1 + ((legBirth kit A r.G).cost + 0) = _
        rfl
  · refine le_trans ?_ (Nat.mul_le_mul_left K' (Nat.le_add_right _ _))
    by_cases ne : r.G.src = []
    · exact (none_run ne R.right (by omega) hk _).trans (Nat.le_mul_of_pos_left _ K1')
    · have Y := ctx_of hl n2 K1 hA R U ne
      have t := run_total Y (by omega) g16 hk
      rw [en] at t
      exact t.trans (up l2)
  · intro e
    by_cases ne : r.G.src = []
    · rw [none_play ne k]
      have em : ∀ i z, ¬ (legShape r.G.I r.G.src r.G.i₀).Feas i z := fun i z q => by
        unfold legShape at q; rw [ne] at q
        have a := q.1.1; have b := q.1.2
        simp [Curve.full] at a b; omega
      refine idle_good em (near_empty em) ?_
      split_ifs
      · exact L_pos _ _
      · exact K1'
    · have Y := ctx_of hl n2 K1 hA R U ne
      obtain ⟨st, e1, S⟩ := playing Y (by omega) hk
      rw [e1]
      have t := h1 (K' := K') Y (by omega) (by rw [en]; exact KA) hk S
      rw [en] at t
      exact t

end RangeLIS.Short
