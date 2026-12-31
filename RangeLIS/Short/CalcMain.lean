import RangeLIS.Short.CalcNum

/-!
# Short proof, thm:calc

**Paper:** `thm:calc` (Calculation): "The change of the last profiles `F^t_i(z)` since the save has a helper with `C ≲ t k + Σ C_c` flags and the price `P ≲ t (k + C) + Σ P_c`."

`thm_calc_of`: the theorem for `calcWith ⟨gp, gb, gi⟩`, from the statements of the three group lemmas for the programs `gp`, `gb`, `gi`, word for word as `lem_group_pointsT`, `lem_group_boxesT`, `lem_group_intervalsT`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve (Screen Box Ordered Runs Piece thinScreen thinScreen_good thinκ thinρ full)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L six_le)
open Calcul

/-- lem:group-points for the program `gp`. -/
def PointsClaim (gp : ∀ {τ : Type}, Station τ → List Quest → Steps (List Rep)) : Prop :=
  ∀ b a : ℕ, ∃ a', ∀ (τ : Type) (n κ cφ cρ : ℕ) (C : Calc) (W : Truth) (K : Desk τ) (X : Parts) (u D : ℕ) (src : ℕ → List PaperText.Below.Pt), At b n (L n ^ a) κ cφ cρ C W K X u D src →
    ∀ f, 1 ≤ f → f ≤ C.t → 1 ≤ (C.I.own W u D).length → ∀ qs : List Quest, (∀ q ∈ qs, q.Ok C W (X.group f) D f u ∧ q.z₁ = q.z₂) → qs.Pairwise Quest.Before → qs.length ≤ n ^ 2 →
      let r := gp (stationOf n C W K X u D f) qs
      List.Forall₂ (fun q x => (x.i = q.i ∧ x.z = q.z₁) ∧ RepOk C W (X.group f) D f x ∧ Told C W (X.group f) D f q x) qs r.val ∧
        r.cost ≤ L n ^ a' * groupN κ cφ cρ (qs.length + (qs.map fun q => q.runs.length).sum) (C.I.own W u D).length (C.evts W u D f)

/-- lem:group-boxes for the program `gb`. -/
def BoxesClaim (gb : ∀ {τ : Type}, Station τ → List Block → Steps (List (Option ℤ))) : Prop :=
  ∀ b a : ℕ, ∃ a', ∀ (τ : Type) (n κ cφ cρ : ℕ) (C : Calc) (W : Truth) (K : Desk τ) (X : Parts) (u D : ℕ) (src : ℕ → List PaperText.Below.Pt), At b n (L n ^ a) κ cφ cρ C W K X u D src →
    ∀ f, 1 ≤ f → f ≤ C.t → 1 ≤ (C.I.own W u D).length → ∀ qs : List Block, (∀ q ∈ qs, q.Ok C W (X.group f) D f u) → Ordered (qs.map Block.B) → qs.length ≤ n ^ 2 →
      let r := gb (stationOf n C W K X u D f) qs
      List.Forall₂ (fun q o => ∀ c ∈ o, ∀ i z, q.B.Has i z → C.F D f i z - C.F u f i z = c) qs r.val ∧
        r.val.countP Option.isNone ≤ L n ^ a' * ((C.I.own W u D).length + cφ * C.evts W u D f) ∧ r.cost ≤ L n ^ a' * groupN κ cφ cρ qs.length (C.I.own W u D).length (C.evts W u D f)

/-- lem:group-intervals for the program `gi`. -/
def IntervalsClaim (gi : ∀ {τ : Type}, Station τ → List Quest → Steps (List (List Piece))) : Prop :=
  ∀ b a : ℕ, ∃ a', ∀ (τ : Type) (n κ cφ cρ : ℕ) (C : Calc) (W : Truth) (K : Desk τ) (X : Parts) (u D : ℕ) (src : ℕ → List PaperText.Below.Pt), At b n (L n ^ a) κ cφ cρ C W K X u D src →
    ∀ f, 1 ≤ f → f ≤ C.t → 1 ≤ (C.I.own W u D).length → ∀ qs : List Quest, (∀ q ∈ qs, q.Ok C W (X.group f) D f u) → qs.Pairwise Quest.Before → qs.length ≤ n ^ 2 →
      let r := gi (stationOf n C W K X u D f) qs
      List.Forall₂ (fun q P => Runs (fun z => C.F D f q.i z - C.F u f q.i z) q.z₁ q.z₂ P) qs r.val ∧ (r.val.map List.length).sum ≤ qs.length + 6 * (C.I.own W u D).length ∧
        r.cost ≤ L n ^ a' * groupN κ cφ cρ (qs.length + (qs.map fun q => q.runs.length).sum) (C.I.own W u D).length (C.evts W u D f)

/-- `thm_calc` for a program `prog`, word for word. -/
def CalcClaim (prog : ∀ {τ : Type}, ℕ → CalcData → ℤ → ℤ → Desk τ → Parts → ℕ → Screen) : Prop :=
  ∀ b a : ℕ, ∃ a', ∀ (τ : Type) (n κ cφ cρ : ℕ) (C : Calc) (W : Truth) (K : Desk τ) (X : Parts) (u D : ℕ) (src : ℕ → List PaperText.Below.Pt), At b n (L n ^ a) κ cφ cρ C W K X u D src →
    let k := (C.I.own W u D).length
    (prog n C.toCalcData C.I.d C.I.e K X k).Good (C.shape C.I C.t) (fun i z => C.F D C.t i z - C.F u C.t i z) (L n ^ a' * κ) (L n ^ a' * ((C.t + cφ) * k)) (L n ^ a' * ((κ * (C.t * (C.t + cφ)) + cρ) * k))

/-- **thm:calc (Calculation)**, from the three group lemmas. -/
theorem thm_calc_of {gp : ∀ {τ : Type}, Station τ → List Quest → Steps (List Rep)} {gb : ∀ {τ : Type}, Station τ → List Block → Steps (List (Option ℤ))} {gi : ∀ {τ : Type}, Station τ → List Quest → Steps (List (List Piece))}
    (hp : PointsClaim gp) (hb : BoxesClaim gb) (hi : IntervalsClaim gi) :
    CalcClaim (calcWith ⟨gp, gb, gi⟩) := by
  intro b a
  obtain ⟨a₁, h₁⟩ := hp b a
  obtain ⟨a₂, h₂⟩ := hb b a
  obtain ⟨a₃, h₃⟩ := hi b a
  set m := a₁ + a₂ + a₃ with hm
  refine ⟨2 * m + 19, fun τ n κ cφ cρ C W K X u D src A => ?_⟩
  intro k
  have six := six_le n
  have hκ : 1 ≤ κ := A.size.2.2
  have L1 : ∀ j, 1 ≤ L n ^ j := fun j => Nat.one_le_pow _ _ (by omega)
  by_cases hk : k = 0
  · beta_reduce; unfold calcWith; rw [if_pos hk]
    exact calm_zero A hk (Nat.mul_pos (L1 _) hκ)
  have k1 : 1 ≤ (C.I.own W u D).length := by have : k = (C.I.own W u D).length := rfl
                                             omega
  have up : ∀ {j s : ℕ}, j ≤ m → L n ^ j * s ≤ L n ^ m * s := fun h => Nat.mul_le_mul_right _ (Curve.Text.pow_mono n h)
  have T : TrioOk n κ cφ cρ C W K X u D ⟨gp, gb, gi⟩ (L n ^ m) :=
    ⟨fun f f1 f2 qs o1 o2 o3 => by
        obtain ⟨r1, r2⟩ := h₁ τ n κ cφ cρ C W K X u D src A f f1 f2 k1 qs o1 o2 o3
        exact ⟨r1, r2.trans (up (by omega))⟩,
      fun f f1 f2 qs o1 o2 o3 => by
        obtain ⟨r1, r2, r3⟩ := h₂ τ n κ cφ cρ C W K X u D src A f f1 f2 k1 qs o1 o2 o3
        exact ⟨r1, r2.trans (up (by omega)), r3.trans (up (by omega))⟩,
      fun f f1 f2 qs o1 o2 o3 => by
        obtain ⟨r1, r2, r3⟩ := h₃ τ n κ cφ cρ C W K X u D src A f f1 f2 k1 qs o1 o2 o3
        exact ⟨r1, r2, r3.trans (up (by omega))⟩⟩
  have Z := sized A
  obtain ⟨d1, d2, -, -⟩ := depT_spec (n := n) (by have := A.truth.2.2; omega)
  have S := slow_good (T := ⟨gp, gb, gi⟩) A T Z (L1 m)
  have G := thinScreen_good S (e := (depT n).val) (by exact_mod_cast Z.shape)
  set dep := (depT n).val with hdep
  have F := num_factor (m := m) six d2
  have F1 : 1 ≤ L n ^ (m + 7) := L1 _
  have t1 : 1 ≤ C.t := A.calc_.cuts.1.1
  -- the three numbers
  have nκ := num_kappa (m := m) six d2 hκ
  have nφ := num_flags A k1 (L1 m)
  have e4 : 4 * L n ^ m ≤ L n ^ (m + 7) := by
    calc 4 * L n ^ m ≤ L n ^ 1 * L n ^ m := Nat.mul_le_mul_right _ (by rw [pow_one]; omega)
      _ ≤ _ := by rw [← pow_add]; exact Curve.Text.pow_mono n (by omega)
  have nφ' : allFlags cφ (L n ^ m) C W u D ≤ L n ^ (m + 7) * ((C.t + cφ) * (C.I.own W u D).length) := nφ.trans (Nat.mul_le_mul_right _ e4)
  have eκ : 24 * factor (L n ^ m) dep * (κ * (C.t + 1)) ≤ 48 * L n ^ (m + 7) * (κ * C.t) := by
    calc _ ≤ 24 * L n ^ (m + 7) * (κ * (2 * C.t)) := by gcongr; omega
      _ = _ := by ring
  have eρ : 2 * factor (L n ^ m) dep * fixedLoad κ cφ cρ C W u D ≤ 4 * L n ^ (m + 7) * ((κ * (C.t + cφ) + cρ) * (C.I.own W u D).length) := by
    unfold fixedLoad
    calc _ ≤ 2 * L n ^ (m + 7) * ((κ * (2 * C.t) + 2 * (κ * cφ + cρ)) * (C.I.own W u D).length) := by gcongr; omega
      _ = _ := by ring
  have nρ := num_rho six d2 F1 hκ t1 k1 nφ' eκ eρ
  have pw : L n ^ 5 * (L n ^ (m + 7)) ^ 2 = L n ^ (2 * m + 19) := by rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [pw] at nρ
  have pφ : allFlags cφ (L n ^ m) C W u D ≤ L n ^ (2 * m + 19) * ((C.t + cφ) * k) := nφ'.trans (Nat.mul_le_mul_right _ (Curve.Text.pow_mono n (by omega)))
  have pc : ∀ {l c : ℕ}, c ≤ thinκ dep * (l + 1) + thinρ dep (24 * factor (L n ^ m) dep * (κ * (C.t + 1))) (allFlags cφ (L n ^ m) C W u D) (2 * factor (L n ^ m) dep * fixedLoad κ cφ cρ C W u D) →
      (depT n).cost + c ≤ L n ^ (2 * m + 19) * κ * (l + 1) + L n ^ (2 * m + 19) * ((κ * (C.t * (C.t + cφ)) + cρ) * k) := fun {l c} h => by
    have h1 : dep ≤ dep * (l + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h2 := Nat.mul_le_mul_right (l + 1) nκ
    rw [Nat.add_mul] at h2
    have nρ' : _ ≤ L n ^ (2 * m + 19) * ((κ * (C.t * (C.t + cφ)) + cρ) * k) := nρ
    omega
  beta_reduce
  unfold calcWith
  rw [if_neg hk]
  constructor
  · intro Q q1 q2
    obtain ⟨g1, g2⟩ := G.points Q q1 q2
    simp only [val_bind, cost_bind]
    exact ⟨g1, pc g2⟩
  · intro Q q1 q2
    obtain ⟨g1, g2, g3⟩ := G.test Q q1 q2
    simp only [val_bind, cost_bind]
    exact ⟨g1, g2.trans pφ, pc g3⟩

end RangeLIS.Short
