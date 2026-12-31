import RangeLIS.Short.CalcSlow

/-!
# Short proof, thm:calc: the numbers

**Paper:** thm:calc: "`C ≲ t k + Σ C_c` flags and the price `P ≲ t (k + C) + Σ P_c`", after lem:compress.

`sized`: `dep = bits n + 6` is enough for all halvings; `calm_zero`: "If `k = 0`, the change is `0`"; `num_kappa`, `num_flags`, `num_rho`: the three numbers of `thinScreen (slowScreen …)` are `≲` those of the theorem.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Calcul

open RangeLIS.Steps
open RangeLIS.Curve (Screen calmScreen thinScreen thinκ thinρ full full_feas)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L lt_L six_le pow_mono)

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt}

theorem bitsT_spec (n : ℕ) : (bitsT n).cost = (bitsT n).val + 1 ∧ n < 2 ^ (bitsT n).val ∧ (1 ≤ n → ∃ w, (bitsT n).val = w + 1 ∧ 2 ^ w ≤ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [bitsT]
    by_cases h : n = 0
    · subst h; simp
    · obtain ⟨h1, h2, h3⟩ := ih (n / 2) (by omega)
      simp only [h, ite_false, val_bind, cost_bind, cost_tick, cost_pure, val_pure, h1]
      refine ⟨by omega, by rw [pow_succ]; omega, fun _ => ⟨_, rfl, ?_⟩⟩
      rcases Nat.eq_zero_or_pos (n / 2) with h0 | h0
      · have : (bitsT (n / 2)).val = 0 := by rw [h0, bitsT]; simp
        rw [this]; simp; omega
      · obtain ⟨w, hw, h5⟩ := h3 h0
        rw [hw, pow_succ]; omega

theorem depT_spec (h : 1 ≤ n) : (depT n).cost ≤ (depT n).val ∧ (depT n).val ≤ L n ∧ 64 * n + 64 ≤ 2 ^ (depT n).val ∧ 2 ^ (depT n).val ≤ 128 * n := by
  obtain ⟨h1, h2, h3⟩ := bitsT_spec n
  obtain ⟨w, h4, h5⟩ := h3 h
  unfold depT
  simp only [val_bind, cost_bind, val_pure, cost_pure, h1]
  rw [h4] at h2 ⊢
  have e1 : 2 ^ (w + 1 + 6) = 128 * 2 ^ w := by ring
  have e2 : 2 ^ (w + 1) = 2 * 2 ^ w := by ring
  have e3 : 2 ^ (w + 6) = 64 * 2 ^ w := by ring
  refine ⟨by omega, ?_, by omega, by omega⟩
  by_contra hc
  have := lt_L n
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show L n ≤ w + 6 by omega)
  omega

/-- **One number for all halvings.** -/
theorem sized (A : At b n ω κ cφ cρ C W K X u D src) : Sized n C (depT n).val := by
  have n1 : 2 ^ 64 ≤ n := A.truth.2.2
  obtain ⟨-, h2, h3, h4⟩ := depT_spec (n := n) (by omega)
  have six := six_le n
  have hp := A.calc_.place.1.labels
  rw [A.truth.2.1] at hp
  have hs := A.size.2.1
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · by_contra hc
    rw [show (depT n).val = 0 by omega] at h3; omega
  · have : L n ^ 3 = L n * L n * L n := by ring
    have : 36 * L n ≤ L n ^ 3 := by rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul six six)
    omega
  · have : 256 * n ≤ n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ]; omega
  · have : ((64 * n + 64 : ℕ) : ℤ) ≤ ((2 ^ (depT n).val : ℕ) : ℤ) := Int.ofNat_le.2 h3
    push_cast at this; omega

/-- "If `k = 0`, the change is `0`." -/
theorem calm_zero (A : At b n ω κ cφ cρ C W K X u D src) (h : (C.I.own W u D).length = 0) {κ' φ ρ : ℕ} (h1 : 1 ≤ κ') :
    calmScreen.Good (C.shape C.I C.t) (fun i z => C.F D C.t i z - C.F u C.t i z) κ' φ ρ := by
  have p := Grp.fam_path A (f := C.t) le_rfl
  rw [h] at p
  have e : C.F D C.t = C.F u C.t := by
    generalize C.F D C.t = M' at p
    generalize C.F u C.t = M at p
    cases p; rfl
  constructor
  · intro L _ _
    simp only [calmScreen, val_mapL, cost_mapL, e, sub_self]
    exact ⟨trivial, le_trans (Nat.le_mul_of_pos_left _ h1) (Nat.le_add_right _ _)⟩
  · intro L _ _
    simp only [calmScreen, val_mapL, cost_mapL, e, sub_self]
    refine ⟨?_, ?_, le_trans (Nat.le_mul_of_pos_left _ h1) (Nat.le_add_right _ _)⟩
    · rw [List.forall₂_map_right_iff, List.forall₂_same]
      intro b _ c hc p j _
      simpa using hc
    · rw [List.countP_map]; exact le_trans (le_of_eq (List.countP_eq_zero.2 fun b _ => by simp)) (Nat.zero_le _)

/-! ### The three numbers -/

variable {ℓ m dep : ℕ}

theorem num_factor (six : 6 ≤ ℓ) (hd : dep ≤ ℓ) : factor (ℓ ^ m) dep ≤ ℓ ^ (m + 7) := by
  unfold factor
  calc 180 * ℓ ^ m * dep ^ 2 * (dep + 3) ≤ 180 * ℓ ^ m * ℓ ^ 2 * (2 * ℓ) := by gcongr; omega
    _ = 360 * ℓ ^ (m + 3) := by ring
    _ ≤ ℓ ^ 4 * ℓ ^ (m + 3) := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left six 4))
    _ = _ := by ring

theorem num_kappa (six : 6 ≤ ℓ) (hd : dep ≤ ℓ) (hκ : 1 ≤ κ) : thinκ dep + dep ≤ ℓ ^ (2 * m + 19) * κ := by
  have h2 : ℓ ^ 4 ≤ ℓ ^ (2 * m + 19) := Nat.pow_le_pow_right (by omega) (by omega)
  have e : ℓ ^ 4 = ℓ ^ 2 * (ℓ * ℓ) := by ring
  have s2 : 6 * ℓ ≤ ℓ * ℓ := Nat.mul_le_mul_right _ six
  have e2 : 36 * (ℓ * ℓ) ≤ ℓ ^ 4 := by rw [e]; exact Nat.mul_le_mul_right _ (by nlinarith)
  have a : (dep + 1) * (dep + 1) ≤ (2 * ℓ) * (2 * ℓ) := Nat.mul_le_mul (by omega) (by omega)
  have a2 : (2 * ℓ) * (2 * ℓ) = 4 * (ℓ * ℓ) := by ring
  refine le_trans ?_ (h2.trans (Nat.le_mul_of_pos_right _ hκ))
  unfold thinκ; omega

theorem num_flags (A : At b n ω κ cφ cρ C W K X u D src) (hk : 1 ≤ (C.I.own W u D).length) {M : ℕ} (hM : 1 ≤ M) : allFlags cφ M C W u D ≤ 4 * M * ((C.t + cφ) * (C.I.own W u D).length) := by
  have h := Nat.mul_le_mul_left (2 * M * cφ) (evts_sum A)
  unfold allFlags
  set k := (C.I.own W u D).length
  have h1 : C.t ≤ C.t * (M * k) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hM hk)
  have e : 4 * M * ((C.t + cφ) * k) = 4 * (C.t * (M * k)) + 2 * M * cφ * (2 * k) := by ring
  rw [e]; omega

/-- **The price after lem:compress.** -/
theorem num_rho {F k t φ κs ρs : ℕ} (six : 6 ≤ ℓ) (hd : dep ≤ ℓ) (hF : 1 ≤ F) (hκ : 1 ≤ κ) (ht : 1 ≤ t) (hk : 1 ≤ k) (hφ : φ ≤ F * ((t + cφ) * k)) (hκs : κs ≤ 48 * F * (κ * t)) (hρ : ρs ≤ 4 * F * ((κ * (t + cφ) + cρ) * k)) :
    thinρ dep κs φ ρs ≤ ℓ ^ 5 * F ^ 2 * ((κ * (t * (t + cφ)) + cρ) * k) := by
  set Q := (t + cφ) * k with hQ
  set R := (κ * (t * (t + cφ)) + cρ) * k with hR
  have Q1 : 1 ≤ Q := Nat.mul_pos (by omega) hk
  have FQ : 1 ≤ F * Q := Nat.mul_pos hF Q1
  have kt : 1 ≤ κ * t := Nat.mul_pos hκ ht
  have R1 : κ * t * Q ≤ R := by have : R = κ * t * Q + cρ * k := by rw [hR, hQ]; ring
                                omega
  have R2 : (κ * (t + cφ) + cρ) * k ≤ R := by rw [hR]; gcongr; exact Nat.le_mul_of_pos_left _ ht
  have R3 : Q ≤ R := (Nat.le_mul_of_pos_left _ kt).trans R1
  have F2 : F ≤ F ^ 2 := Nat.le_self_pow (by omega) _
  set Z := F ^ 2 * R with hZ
  have z1 : F * Q ≤ Z := Nat.mul_le_mul F2 R3
  have z2 : ρs ≤ 4 * Z := hρ.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul F2 R2))
  have z3 : κs * (F * Q) ≤ 48 * Z := by
    calc _ ≤ 48 * F * (κ * t) * (F * Q) := Nat.mul_le_mul_right _ hκs
      _ = 48 * (F ^ 2 * (κ * t * Q)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ R1)
  have p1 : κs * (2 * φ + 2) ≤ 192 * Z := by
    calc _ ≤ κs * (4 * (F * Q)) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * (κs * (F * Q)) := by ring
      _ ≤ _ := by omega
  have d2 : dep + 1 ≤ 2 * ℓ := by omega
  have p2 : κs * ((dep + 1) * φ + 1) ≤ 144 * (ℓ * Z) := by
    calc _ ≤ κs * (2 * ℓ * (F * Q) + ℓ * (F * Q)) := by
          refine Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul d2 hφ) (Nat.mul_pos (by omega) FQ))
      _ = 3 * ℓ * (κs * (F * Q)) := by ring
      _ ≤ 3 * ℓ * (48 * Z) := Nat.mul_le_mul_left _ z3
      _ = _ := by ring
  have p3 : (dep + 1) * (κs * (2 * φ + 2) + ρs + 16 * φ + 13) ≤ 450 * (ℓ * Z) := by
    calc _ ≤ 2 * ℓ * (225 * Z) := Nat.mul_le_mul d2 (by omega)
      _ = _ := by ring
  have p4 : Z ≤ ℓ * Z := Nat.le_mul_of_pos_left _ (by omega)
  have p5 : 746 * (ℓ * Z) ≤ ℓ ^ 4 * (ℓ * Z) := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left six 4))
  have e : ℓ ^ 5 * F ^ 2 * R = ℓ ^ 4 * (ℓ * Z) := by rw [hZ]; ring
  rw [e]; unfold thinρ; omega

end

end RangeLIS.Short.Calcul
