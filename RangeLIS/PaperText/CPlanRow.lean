import RangeLIS.PaperText.CPlanWins

/-! # The plan of a copy, 6: all windows of one scale, and all scales -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps DynLIS.CubeOuter

variable {M Y D κ Q u τ b1 S : ℕ} {b2 : ℕ → ℕ → ℕ} {P : Finset (ℕ × ℕ)} {rt : ℕ → ℕ → Steps ℕ}

/-- All windows of the scale `D`. `K`: all points by increasing key. -/
def rowP {Sc : Scores S M Y τ b1 b2} (B : ScoreBuild Sc u) (χ : Fin Q → ℕ) (rt : ℕ → ℕ → Steps ℕ) (K : List (ℕ × ℕ)) (D pd : ℕ) : Steps (List (PWin Q Sc.σ1 Sc.σ2)) := do
  let l ← piecesL rt D Y (M + 2) 0 K
  let w ← windowsL l
  traverseL (winP B χ D pd) w

/-- "the sum of `m_W+1` over the windows of one scale is `O(M)`" -/
theorem sum_windows (hS : 1 ≤ S) (hY : 1 ≤ Y) (hP : IsPts M Y P) (hD : IsScale S M D) :
    ((List.range (winNum M Y P D)).map fun i => #(inWin P (winAt M Y P D i)) + 1).sum ≤ 3 * M + 1 := by
  classical
  have hD1 := (hD.pos hS).1
  obtain ⟨-, ⟨w1, -, -, w4⟩, -⟩ := lem_windows hS hY hP hD
  have e : windows M Y P D = (range (winNum M Y P D)).image (winAt M Y P D) := by
    ext W; rw [winAt_mem, mem_image]; simp only [mem_range]
  have inj : Set.InjOn (winAt M Y P D) (range (winNum M Y P D) : Set ℕ) := by
    intro i hi j hj h
    have hi' := mem_range.1 (mem_coe.1 hi); have hj' := mem_range.1 (mem_coe.1 hj)
    by_contra hne
    unfold winNum at hi' hj'; unfold winAt at h
    split_ifs at hi' hj' h with h1
    · omega
    · have h2 := congrArg Prod.snd h; dsimp only at h2
      rcases lt_or_gt_of_ne hne with h3 | h3
      · have := cut_strict (M := M) (Y := Y) (P0 := P) (D := D) hP hD1 (show i+2 < j+2 by omega) (by omega); omega
      · have := cut_strict (M := M) (Y := Y) (P0 := P) (D := D) hP hD1 (show j+2 < i+2 by omega) (by omega); omega
  have s1 : ((List.range (winNum M Y P D)).map fun i => #(inWin P (winAt M Y P D i)) + 1).sum = ∑ W ∈ windows M Y P D, (#(inWin P W) + 1) := by
    rw [e, sum_image inj]; rfl
  rw [s1, sum_add_distrib, ← card_eq_sum_ones]
  have : M / (400 * D) ≤ M := Nat.div_le_self _ _
  omega

/-- The price of one scale. -/
def rowPrice (Q u M Y κ : ℕ) : ℕ := (M + 1) * (lgY Y * (κ + 1) + 11 + 3 * winPrice Q u M)

theorem rowP_spec {C : View Q} {Sc : Scores C.S C.M C.Y τ b1 b2} (B : ScoreBuild Sc u) (hS : 1 ≤ C.S) (hY : 1 ≤ C.Y) (h0 : C.P = C.P0) (hP : IsPts C.M C.Y C.P0)
    (hKe : C.K = C.P0.image Prod.snd) (hr : ReadsT C.M C.Y C.P0 rt κ) {K : List (ℕ × ℕ)} (hK : ByKey K) (hKP : K.toFinset = C.P0) (hD : IsScale C.S C.M D) :
    IsPRow C Sc D (rowP B C.χ rt K D (PD D)).val ∧ (rowP B C.χ rt K D (PD D)).cost ≤ rowPrice Q u C.M C.Y κ := by
  classical
  have hD1 := (hD.pos hS).1
  have g1 : pieces C.M C.Y C.P0 D ≤ C.M + 1 := by
    have := pieces_le (D := D) hP hD1
    have h2 : pieces C.M C.Y C.P0 D - 1 ≤ 400 * D * (pieces C.M C.Y C.P0 D - 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hKl : K.length ≤ C.M := by rw [← List.toFinset_card_of_nodup hK.nodup, hKP]; exact card_pts hP
  obtain ⟨a1, a2⟩ := piecesL_spec hP hD1 hr hK (pieces C.M C.Y C.P0 D) (C.M + 2) 0 (Nat.zero_add _) (by omega)
  have c0 : cut C.M C.Y C.P0 D 0 = 0 := rfl
  have k0 : (K.filter fun p => decide (cut C.M C.Y C.P0 D 0 < p.2)) = K := List.filter_eq_self.2 fun p hp => by
    have := (hP.key p (by rw [← hKP]; exact List.mem_toFinset.2 hp)).1; rw [c0]; exact decide_eq_true this
  rw [k0, c0] at a1 a2
  obtain ⟨b1, b2⟩ := windowsL_spec (D := D) hP hD1 hY hK
  have wp := fun i (hi : i < winNum C.M C.Y C.P0 D) => winP_spec B hS hY h0 hP hKe hD hK hKP (winAt_mem.2 ⟨i, hi, rfl⟩)
  unfold rowP
  simp only [val_bind, cost_bind, val_traverseL]
  rw [a1, b1]
  have ev : ((List.range (winNum C.M C.Y C.P0 D)).map fun i => (winAt C.M C.Y C.P0 D i, slice K (winAt C.M C.Y C.P0 D i))).map (fun e => (winP B C.χ D (PD D) e).val) =
      (List.range (winNum C.M C.Y C.P0 D)).map fun i => (winP B C.χ D (PD D) (winAt C.M C.Y C.P0 D i, slice K (winAt C.M C.Y C.P0 D i))).val := by rw [List.map_map]; rfl
  constructor
  · rw [ev]
    refine ⟨winArr_ok hP hD1 PWin.W (fun W => (winP B C.χ D (PD D) (W, slice K W)).val) fun W => ?_, fun W => ?_, fun w hw => ?_⟩
    · unfold winP; simp only [val_bind]; split_ifs <;> simp only [val_bind, val_pure]
    · rw [winAt_mem]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨_, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, (wp i hi).1⟩
      · rintro ⟨w, hw, rfl⟩; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw; exact ⟨i, List.mem_range.1 hi, (wp i (List.mem_range.1 hi)).1.symm⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw; exact (wp i (List.mem_range.1 hi)).2.1
  · have t1 := traverse_sum (winP B C.χ D (PD D)) (fun e => winPrice Q u C.M * (#(inWin C.P0 e.1) + 1))
      ((List.range (winNum C.M C.Y C.P0 D)).map fun i => (winAt C.M C.Y C.P0 D i, slice K (winAt C.M C.Y C.P0 D i))) (fun e he => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he; exact (wp i (List.mem_range.1 hi)).2.2)
    rw [List.map_map, List.length_map, List.length_range] at t1
    have t2 : ((List.range (winNum C.M C.Y C.P0 D)).map ((fun e : (ℕ × ℕ) × List (ℕ × ℕ) => winPrice Q u C.M * (#(inWin C.P0 e.1) + 1)) ∘
        fun i => (winAt C.M C.Y C.P0 D i, slice K (winAt C.M C.Y C.P0 D i)))).sum = winPrice Q u C.M * ((List.range (winNum C.M C.Y C.P0 D)).map fun i => #(inWin C.P0 (winAt C.M C.Y C.P0 D i)) + 1).sum := by
      rw [← List.sum_map_mul_left]; rfl
    rw [t2] at t1
    have t3 := Nat.mul_le_mul_left (winPrice Q u C.M) (sum_windows hS hY hP hD)
    have t4 : winNum C.M C.Y C.P0 D ≤ C.M + 1 := by unfold winNum; split_ifs <;> omega
    have t5 : pieces C.M C.Y C.P0 D * (lgY C.Y * (κ + 1) + 3) ≤ (C.M + 1) * (lgY C.Y * (κ + 1) + 3) := Nat.mul_le_mul_right _ g1
    have t6 : winPrice Q u C.M * (3 * C.M + 1) ≤ winPrice Q u C.M * (3 * (C.M + 1)) := Nat.mul_le_mul_left _ (by omega)
    have e1 : rowPrice Q u C.M C.Y κ = (C.M + 1) * (lgY C.Y * (κ + 1) + 3) + 8 * (C.M + 1) + winPrice Q u C.M * (3 * (C.M + 1)) := by unfold rowPrice; ring
    rw [e1]
    omega

/-- The scales `D, 2D, 4D, … ≤ M`; `pd` is `P_D`. -/
def scalesL {Sc : Scores S M Y τ b1 b2} (B : ScoreBuild Sc u) (χ : Fin Q → ℕ) (rt : ℕ → ℕ → Steps ℕ) (K : List (ℕ × ℕ)) :
    ℕ → ℕ → ℕ → Steps (List (List (PWin Q Sc.σ1 Sc.σ2)))
  | 0, _, _ => do tick; return []
  | f+1, D, pd => do
    tick
    if D ≤ M then
      let w ← rowP B χ rt K D pd
      let r ← scalesL B χ rt K f (2 * D) (2 * pd)
      return w :: r
    else return []

theorem scalesL_spec {Sc : Scores S M Y τ b1 b2} (B : ScoreBuild Sc u) (χ : Fin Q → ℕ) (K : List (ℕ × ℕ)) (hS : 1 ≤ S) {R : ℕ}
    (hR : ∀ D, IsScale S M D → (rowP B χ rt K D (PD D)).cost ≤ R) : ∀ f i, Nat.log 2 M + 1 ≤ i + f →
    let r := scalesL B χ rt K f (S * 2 ^ i) (PD (S * 2 ^ i))
    (∀ l ∈ r.val, ∃ D, IsScale S M D ∧ l = (rowP B χ rt K D (PD D)).val) ∧ (∀ j, i ≤ j → S * 2 ^ j ≤ M → (rowP B χ rt K (S * 2 ^ j) (PD (S * 2 ^ j))).val ∈ r.val) ∧
    r.val.length ≤ Nat.log 2 M + 1 - i ∧ r.cost ≤ (Nat.log 2 M + 1 - i) * (R + 1) + 1 := by
  have small : ∀ j, S * 2 ^ j ≤ M → j ≤ Nat.log 2 M := fun j h => Nat.le_log_of_pow_le (by norm_num) ((Nat.le_mul_of_pos_left _ hS).trans h)
  intro f; induction f with
  | zero => intro i hi r; exact ⟨fun l hl => by simp [r, scalesL] at hl, fun j h1 h2 => by have := small j h2; omega, by simp [r, scalesL], by simp [r, scalesL]⟩
  | succ f ih =>
    intro i hi r
    have hr : r = scalesL B χ rt K (f+1) (S * 2 ^ i) (PD (S * 2 ^ i)) := rfl
    rw [scalesL] at hr
    by_cases h : S * 2 ^ i ≤ M
    · obtain ⟨v1, v2, v3, v4⟩ := ih (i+1) (by omega)
      have e : S * 2 ^ (i+1) = 2 * (S * 2 ^ i) := by ring
      rw [e, PD_double (Nat.mul_pos hS (Nat.two_pow_pos i))] at v1 v2 v3 v4
      have h1 := small i h; have h2 := hR _ ⟨i, rfl, h⟩
      rw [hr]
      simp only [ite_eq_left h, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
      refine ⟨fun l hl => ?_, fun j j1 j2 => ?_, ?_, ?_⟩
      · rcases List.mem_cons.1 hl with rfl | hl
        · exact ⟨_, ⟨i, rfl, h⟩, rfl⟩
        · exact v1 l hl
      · rcases Nat.lt_or_ge i j with h3 | h3
        · exact List.mem_cons_of_mem _ (v2 j h3 j2)
        · rw [show j = i by omega]; exact List.mem_cons_self
      · rw [List.length_cons]; omega
      · rw [show Nat.log 2 M + 1 - i = (Nat.log 2 M + 1 - (i+1)) + 1 by omega, add_mul]; omega
    · rw [hr]
      simp only [ite_eq_right h, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
      refine ⟨fun l hl => absurd hl List.not_mem_nil, fun j j1 j2 => absurd ((Nat.mul_le_mul_left S (Nat.pow_le_pow_right (by norm_num) j1)).trans j2) h, by simp, by omega⟩

end RangeLIS.PaperText.Cube
