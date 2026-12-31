import RangeLIS.Short.GroupPointsText

/-!
# Short proof: the factors are `≲ 1`

`bigG_text`: `bigG` is at most a power of `L`, uniformly in all data; `points_claim`: lem:group-points in the form of the contract.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L lt_L six_le one_le_pow pow_mono)
open RangeLIS.Short.Pass

theorem L_pow {n b k : ℕ} (hn : 1 ≤ n) (h : k ≤ n ^ b) : L k ≤ (b + 1) * L n := by
  have eL : ∀ m, L m = Nat.clog 2 (64 * (m + 2)) := fun m => by unfold L; rfl
  rw [eL k]
  refine Nat.clog_le_of_le_pow ?_
  have a := lt_L n
  have a' : n ^ b + 2 ≤ (n + 2) ^ (b + 1) := by
    have h1 : n ^ b ≤ (n + 2) ^ b := Nat.pow_le_pow_left (by omega) b
    have h2 : 1 ≤ (n + 2) ^ b := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    have : (n + 2) ^ b * 3 ≤ (n + 2) ^ b * (n + 2) := Nat.mul_le_mul_left _ (by omega)
    omega
  calc 64 * (k + 2) ≤ 64 ^ (b + 1) * (n + 2) ^ (b + 1) := Nat.mul_le_mul (Nat.le_self_pow (by omega) 64) (by omega)
    _ = (64 * (n + 2)) ^ (b + 1) := (Nat.mul_pow _ _ _).symm
    _ ≤ (2 ^ L n) ^ (b + 1) := Nat.pow_le_pow_left a _
    _ = 2 ^ ((b + 1) * L n) := by rw [← pow_mul, mul_comm (b + 1)]

/-- The depth is `≲ 1`. -/
theorem depth_text (b : ℕ) {n k : ℕ} (hn : 1 ≤ n) (h : k ≤ n ^ b) : 2 * (L n + L k) + 2 ≤ L n ^ (2 * b + 7) := by
  have a := L_pow hn h
  have s := six_le n
  have c := Curve.Text.const_le n (2 * b + 6)
  calc 2 * (L n + L k) + 2 ≤ (2 * b + 6) * L n := by nlinarith
    _ ≤ L n ^ (2 * b + 6) * L n := Nat.mul_le_mul_right _ c
    _ = _ := (pow_succ _ _).symm

/-- **The factor of a list of questions is `≲ 1`.** -/
theorem bigG_text (b a : ℕ) : ∃ a', ∀ n k : ℕ, 1 ≤ n → k ≤ n ^ b → bigG (2 * (L n + L k)) (L n ^ a) ≤ L n ^ a' := by
  refine ⟨50 + (2 * b + 7) + 3 * a + ((a + 1) + (9 + (2 * b + 7) * 6)), fun n k hn h => ?_⟩
  have d := depth_text b hn h
  set w := 2 * (L n + L k)
  have s := six_le n
  have c1 := Curve.Text.const_le n 50
  have c2 : 2400000 ≤ L n ^ 9 := le_trans (by norm_num) (Nat.pow_le_pow_left s 9)
  have o := one_le_pow n a
  unfold bigG bigP big
  have h1 : 50 + 9 * w ≤ L n ^ 50 * L n ^ (2 * b + 7) := le_trans (by omega : _ ≤ 50 * (w + 2)) (Nat.mul_le_mul c1 d)
  have h2 : L n ^ a + 1 ≤ L n ^ (a + 1) := by rw [pow_succ]; nlinarith
  have h3 : 60 * (40000 * (w + 2) ^ 6) ≤ L n ^ 9 * (L n ^ (2 * b + 7)) ^ 6 := by
    calc _ = 2400000 * (w + 2) ^ 6 := by ring
      _ ≤ _ := Nat.mul_le_mul c2 (Nat.pow_le_pow_left d 6)
  calc _ ≤ L n ^ 50 * L n ^ (2 * b + 7) * (L n ^ a) ^ 3 * (L n ^ (a + 1) * (L n ^ 9 * (L n ^ (2 * b + 7)) ^ 6)) := by gcongr
    _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, mul_comm a 3]

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ}

/-- The number of events is polynomial. -/
theorem own_poly (A : At b n ω κ cφ cρ C W K X u D src) : (C.I.own W u D).length ≤ n ^ b := by
  have h : W.es.length ≤ W.n ^ b := A.truth.1.short
  rw [A.truth.2.1] at h
  refine le_trans ?_ h
  unfold Place.own
  refine (List.length_filter_le _ _).trans ?_
  unfold PaperText.Below.evsAt
  split_ifs <;> simp only [List.length_map, List.length_drop, List.length_take] <;> omega

end

/-- **lem:group-points**, in the form of the contract. -/
theorem points_claim (b a : ℕ) : ∃ a', ∀ (τ : Type) (n κ cφ cρ : ℕ) (C : Calc) (W : Truth) (K : Desk τ) (X : Parts) (u D : ℕ) (src : ℕ → List PaperText.Below.Pt), At b n (L n ^ a) κ cφ cρ C W K X u D src →
    ∀ f, 1 ≤ f → f ≤ C.t → 1 ≤ (C.I.own W u D).length → ∀ qs : List Quest, (∀ q ∈ qs, q.Ok C W (X.group f) D f u ∧ q.z₁ = q.z₂) → qs.Pairwise Quest.Before → qs.length ≤ n ^ 2 →
      let r := pointsG (stationOf n C W K X u D f) qs
      List.Forall₂ (fun q x => (x.i = q.i ∧ x.z = q.z₁) ∧ RepOk C W (X.group f) D f x ∧ Told C W (X.group f) D f q x) qs r.val ∧
        r.cost ≤ L n ^ a' * groupN κ cφ cρ (qs.length + (qs.map fun q => q.runs.length).sum) (C.I.own W u D).length (C.evts W u D f) := by
  obtain ⟨a', h⟩ := bigG_text b a
  refine ⟨a', fun τ n κ cφ cρ C W K X u D src A f h1 h2 _ qs hqs o len => ?_⟩
  obtain ⟨r1, r2⟩ := pointsG_spec A ⟨h1, h2⟩ (one_le_pow n a) (fun q hq => ⟨Quest.Ok.half (hqs q hq).1, (hqs q hq).2⟩) o (len.trans (Nat.pow_le_pow_left (Nat.le_succ n) 2))
  exact ⟨r1, r2.trans (Nat.mul_le_mul_right _ (h n _ (le_trans (by norm_num) A.truth.2.2) (own_poly A)))⟩

end RangeLIS.Short.Grp
