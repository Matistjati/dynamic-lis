import RangeLIS.Short.LegLift

/-!
# Short proof, leg calculations, 15: **`leg_ok`**, a leg calculation from any groups

**Paper:** `lem:prices`, `lem:advance`, `sec:sizes` for one leg calculation, with thm:calc (`thm_calc`) and the kit of desks (`LegKit.Ok`).

* `ctx_of`: the hypotheses of the contract give `LegCtx`.
* `run_total`: all commands until now cost `≲ K (N S + q g² S ⌊(m+N)/S²⌋)`.
* `side_ok`: in a period the helper is that of thm:calc, after `finish` that of `advance`; without an event since the last save nothing has changed.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L six_le pow_mono)
open LegCtx (advTime)

variable {W : Truth} {r : Life} {E : Env} {A : GMaker} {K h k b a₀ a a' : ℕ} {kit : LegKit} {Inv : Calc → Truth → ℕ → (ℕ → GView) → (ℕ → ℕ → Prop) → kit.St → Prop}

theorem L_pos (n a : ℕ) : 1 ≤ L n ^ a := Nat.one_le_pow _ _ (by have := six_le n; omega)

/-- Sizes in numbers. -/
theorem sizes_plain {g H n S : ℕ} (z : Sizes g H n S) : 16 * g ≤ S ∧ S ≤ n ∧ 1 ≤ S := by
  have M := Curve.Sample.bins_pos n
  have g2 : g ^ 2 ≤ S := (Nat.le_mul_of_pos_left _ M).trans z.bins
  have := z.g16
  have a : 16 * g ≤ S := le_trans (by nlinarith) g2
  exact ⟨a, le_trans (by nlinarith) z.root, by omega⟩

theorem ctx_of (hl : Laws kit b a₀ a a' Inv) {n H : ℕ} (n2 : 2 ≤ n) (hK : 1 ≤ K) (hA : GroupClaims ⟨b, n, H⟩ (L n ^ a) K h A) (R : r.Ok W ⟨b, n, H⟩) (U : InUnit h W r) (ne : r.G.src ≠ []) :
    LegCtx kit Inv b a₀ a a' W r ⟨b, n, H⟩ A K h (cutOf W r).1 (cutOf W r).2 := by
  have en : W.n = n := R.size
  subst en
  have z := R.nums.2
  obtain ⟨s1, s2, s3⟩ := sizes_plain z
  have s2 : r.G.N.S ≤ W.n := s2
  have g1 : 1 ≤ r.G.N.g := by have := z.g16; omega
  have P := R.right.place
  obtain ⟨H', -⟩ := cut_ok (leg := true) (src := r.G.src) (i₀ := r.G.i₀) (i₁ := r.G.i₀ + r.G.src.length - 1) R.truth P.slab.2.1 g1 (R.right.srcs.2.imp fun q => q.2)
  have H' : CutDone W r.G.I r.G.N.g r.G.src r.G.i₀ (r.G.i₀ + r.G.src.length - 1) true (cutOf W r).1 (cutOf W r).2 := H'
  obtain ⟨o1, -, o3⟩ := leg_calc (src := r.G.src) (i₀ := r.G.i₀) R.truth P R.right.span H'.cuts (sources_of R.right ne) H'.last (sorts_of R.right ne H')
  have few := R.right.few
  exact ⟨hl, R.truth, sizes_big z (by omega), ne, ⟨R, hA, L_pos _ _, hK, H', fun _ => rfl, fun f hf => part_inside R U g1 H' hf⟩, o1, o3, by nlinarith, H'.few.trans (show _ ≤ W.n by omega)⟩

theorem adv_le (R : r.Ok W E) (g : 16 * r.G.N.g ≤ r.G.N.S) (S1 : 1 ≤ r.G.N.S) {C : CalcData} (few : C.t ≤ r.G.N.g) (e : ℕ) : advTime W r C a e ≤ e * (4 * L W.n ^ (4 * a) * r.G.N.S) := by
  unfold advTime
  obtain ⟨ω, hω⟩ : ∃ ω, ω = L W.n ^ a := ⟨_, rfl⟩
  have w1 : 1 ≤ ω := by rw [hω]; exact L_pos _ _
  rw [Nat.mul_comm 4 a, pow_mul, ← hω]
  have f := R.right.few
  have h1 : (1 + r.G.src.length) * C.t ≤ 2 * r.G.N.S := by
    calc _ ≤ (1 + r.G.src.length) * r.G.N.g := Nat.mul_le_mul_left _ few
      _ ≤ _ := by nlinarith
  have w4 : 1 ≤ ω ^ 4 := Nat.one_le_pow _ _ w1
  have w2 : ω * ω ≤ ω ^ 4 := by
    calc ω * ω = ω ^ 2 := by ring
      _ ≤ _ := Nat.pow_le_pow_right w1 (by norm_num)
  have h2 : ω * ω * (1 + ω * (ω * r.G.N.S)) ≤ 2 * (ω ^ 4 * r.G.N.S) := by
    have e1 : ω * ω * (1 + ω * (ω * r.G.N.S)) = ω * ω + ω ^ 4 * r.G.N.S := by ring
    have : ω * ω ≤ ω ^ 4 * r.G.N.S := w2.trans (Nat.le_mul_of_pos_right _ S1)
    omega
  have h3 : 2 * r.G.N.S ≤ 2 * (ω ^ 4 * r.G.N.S) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ w4)
  calc _ = e * ((1 + r.G.src.length) * C.t + ω * ω * (1 + ω * (ω * r.G.N.S))) := by ring
    _ ≤ e * (2 * (ω ^ 4 * r.G.N.S) + 2 * (ω ^ 4 * r.G.N.S)) := Nat.mul_le_mul_left _ (Nat.add_le_add (h1.trans h3) h2)
    _ = _ := by ring

/-- **All commands.** -/
theorem run_total (Y : LegCtx kit Inv b a₀ a a' W r E A K h (cutOf W r).1 (cutOf W r).2) (g1 : 1 ≤ r.G.N.g) (g : 16 * r.G.N.g ≤ r.G.N.S) (hk : k ≤ r.cs.length) :
    ∑ i ∈ Finset.range k, r.sprice (legOf kit A) i ≤ (5 + 2 * L W.n ^ a + 4 * L W.n ^ a' + 4 * L W.n ^ a' * L W.n ^ (4 * a)) * (K * runB r k (mass r k)) := by
  classical
  have S1 : 1 ≤ r.G.N.S := by omega
  have few := Y.X.H.few
  obtain ⟨N, hN⟩ : ∃ N, N = r.events k := ⟨_, rfl⟩
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := counts Y.X.R.right hk
  have k3 : k ≤ 3 * N := by omega
  have en : ∑ i ∈ Finset.range k, ended W r i ≤ N := by omega
  have tot := fan_total Y.X.A Y.X.R Y.X.H Y.X.I hk
  obtain ⟨B, hB⟩ : ∃ B, B = runB r k (mass r k) := ⟨_, rfl⟩
  have BN : N * r.G.N.S ≤ B := by rw [hB, hN]; exact Nat.le_add_right _ _
  rw [← hB] at tot ⊢
  obtain ⟨c, hc⟩ : ∃ c, c = L W.n ^ a' := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = L W.n ^ (4 * a) := ⟨_, rfl⟩
  have s0 : ∑ i ∈ Finset.range k, r.sprice (legOf kit A) i ≤ ∑ i ∈ Finset.range k, actB A W r (cutOf W r).1 a a' i := Finset.sum_le_sum fun i hi => price_le Y g1 (by have := Finset.mem_range.1 hi; omega)
  have s1 : ∑ i ∈ Finset.range k, L W.n ^ a' * advTime W r (cutOf W r).1 a (ended W r i) ≤ c * (N * (4 * q * r.G.N.S)) := by
    rw [← Finset.mul_sum, ← hc]
    refine Nat.mul_le_mul_left _ ((Finset.sum_le_sum fun i _ => adv_le Y.X.R g S1 few (ended W r i)).trans ?_)
    rw [← Finset.sum_mul, ← hq]; exact Nat.mul_le_mul_right _ en
  have tk : (cutOf W r).1.t * k ≤ B := by
    calc _ ≤ r.G.N.g * (3 * N) := Nat.mul_le_mul few k3
      _ ≤ N * r.G.N.S := by nlinarith
      _ ≤ B := BN
  have t2 : (2 * (cutOf W r).1.t + 4) * k ≤ 2 * B := by
    calc _ ≤ (6 * r.G.N.g) * (3 * N) := Nat.mul_le_mul (by omega) k3
      _ ≤ 2 * (N * r.G.N.S) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_left _ BN
  have KB : B ≤ K * B := Nat.le_mul_of_pos_left _ Y.X.K1
  refine s0.trans ?_
  unfold actB
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum, Nat.mul_comm k]
  have t3 : stepQ W.n a a' * ∑ i ∈ Finset.range k, ∑ f ∈ Finset.range (cutOf W r).1.t, seatPrice A W r (partG W r (cutOf W r).1 true f) (ids A W r (cutOf W r).1 true f) i ≤ (1 + L W.n ^ a + 2 * c) * (2 * (K * B)) := by
    unfold stepQ; rw [← hc]; exact Nat.mul_le_mul_left _ (by omega)
  have t4 : c * (N * (4 * q * r.G.N.S)) ≤ 4 * c * q * (K * B) := by
    calc _ = 4 * c * q * (N * r.G.N.S) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (BN.trans KB)
  simp only [← hc] at s1 t3 ⊢
  rw [← hq]
  calc _ ≤ 2 * (K * B) + (1 + L W.n ^ a + 2 * c) * (2 * (K * B)) + 4 * c * q * (K * B) := by omega
    _ = (4 + 2 * L W.n ^ a + 4 * c + 4 * c * q) * (K * B) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- Without an event nothing has changed. -/
theorem calm_good {S : BelowHalf.Meet.Shape} {M : BelowHalf.Meet.Mat} {p : Curve.Entry} {ω κ φ ρ : ℕ} (h : p.Reads S M ω) (o : BelowHalf.Meet.Rising S M) (h1 : 1 ≤ κ) {fin : Prop} :
    (⟨p, p, Curve.calmScreen, fun _ => return some 0⟩ : Side).Good S M M 0 ω κ φ ρ fin := by
  have G : (⟨p, p, Curve.calmScreen, fun _ => return none⟩ : Side).Good S M M 0 ω 1 0 0 False :=
    ⟨h, (Curve.Path.refl o).near, Curve.zero_good (fun x j => sub_self _) le_rfl, False.elim, False.elim⟩
  exact G.quiet rfl h1

-- the proof uses only the statement of thm:calc, never the program
attribute [local irreducible] calcScreen in
/-- **The helper in a period.** -/
theorem side_ok (T : ∀ a, ∃ a', ∀ (τ : Type) (n κ cφ cρ : ℕ) (C : Calc) (W : Truth) (K : Desk τ) (X : Parts) (u D : ℕ) (src : ℕ → List PaperText.Below.Pt), At b n (L n ^ a) κ cφ cρ C W K X u D src →
    let k := (C.I.own W u D).length
    (calcScreen n C.toCalcData C.I.d C.I.e K X k).Good (C.shape C.I C.t) (fun i z => C.F D C.t i z - C.F u C.t i z) (L n ^ a' * κ) (L n ^ a' * ((C.t + cφ) * k)) (L n ^ a' * ((κ * (C.t * (C.t + cφ)) + cρ) * k)))
    (a a' : ℕ) : ∃ κ, ∀ {W : Truth} {r : Life} {E : Env} {A : GMaker} {K K' h k a₀ : ℕ} {Inv : Calc → Truth → ℕ → (ℕ → GView) → (ℕ → ℕ → Prop) → kit.St → Prop} {st : kit.St},
      LegCtx kit Inv b a₀ a a' W r E A K h (cutOf W r).1 (cutOf W r).2 → 1 ≤ r.G.N.g → K * L W.n ^ κ ≤ K' → k ≤ r.cs.length → Keep kit Inv a₀ W r A (cutOf W r).1 k st →
        let e := unsaved W r k
        ((stateAt kit A W r (cutOf W r).1 k st).side solvers).Good (legShape r.G.I r.G.src r.G.i₀) (legsAt W r.G.I r.G.src r.G.i₀ (r.saved k)) (legsAt W r.G.I r.G.src r.G.i₀ (r.date k)) e (L W.n ^ a₀)
          (by classical exact if r.fin k then L W.n ^ a₀ else K') (by classical exact (if r.fin k then L W.n ^ a₀ else K' * r.G.N.g) * e) (by classical exact (if r.fin k then L W.n ^ a₀ else K' * K' * r.G.N.g ^ 2) * e) (r.fin k) := by
  classical
  obtain ⟨m, hm⟩ := T (max a a')
  obtain ⟨κ, hκ⟩ := calc_fits m
  refine ⟨κ, fun {W r E A K K' h k a₀ Inv st} Y g1 hK' hk S => ?_⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (cutOf W r).1 := ⟨_, rfl⟩
  have ne := Y.ne
  have R := Y.X.R.right
  have sh := leg_shape R ne Y.X.H
  have la := leg_last (r := r) (C := (cutOf W r).1) Y.X.H
  have sv := saved_le R hk
  have dn := (Clock.date_now R hk).2
  intro e
  by_cases f : r.fin k
  · have G := (S.done f).2
    rw [sh, la, la] at G
    simp only [f, ite_true]
    unfold stateAt LegState.side
    simp only [f, decide_true, ite_true]
    exact G
  · have I := S.calm f
    simp only [f, ite_false]
    have I' := Y.laws.weak _ _ _ (raw A W r (cutOf W r).1 true k) (viewAt (fan A W r (cutOf W r).1 true k).toArray) _ (fun f j => (((viewAt (fan A W r (cutOf W r).1 true k).toArray) f).term j).val ≠ none) st I (Here.view_follow rfl _) (fun f j q => by
      obtain ⟨h1, h2⟩ := fan_out q
      exact ⟨h1, h2, (Here.view_names h1 h2 j).1 q⟩)
    have P := Y.laws.prof _ _ _ _ _ _ I'
    have K1 := Y.X.K1
    have KK : K ≤ K' := (Nat.le_mul_of_pos_right _ (L_pos _ _)).trans hK'
    have old : ((kit.desk st (viewAt (fan A W r (cutOf W r).1 true k).toArray)).prof (cutOf W r).1.t).Reads (legShape r.G.I r.G.src r.G.i₀) (legsAt W r.G.I r.G.src r.G.i₀ (r.saved k)) (L W.n ^ a₀) := by
      rw [← sh, ← la]; exact P
    by_cases z : unsaved W r k = 0
    · have o : r.G.I.own W (r.saved k) (r.date k) = [] := List.eq_nil_of_length_eq_zero z
      have same : legsAt W r.G.I r.G.src r.G.i₀ (r.date k) = legsAt W r.G.I r.G.src r.G.i₀ (r.saved k) := (legs_flat (pop_flat Y.hW sv.2 o) _ _).symm
      have ri : BelowHalf.Meet.Rising (legShape r.G.I r.G.src r.G.i₀) (legsAt W r.G.I r.G.src r.G.i₀ (r.saved k)) := by
        rw [← sh, ← la]; exact Y.ok.rise _ sv.1 (sv.2.trans dn) _ le_rfl
      unfold stateAt LegState.side
      simp only [f, z, decide_false, Bool.false_eq_true, ite_true, ite_false]
      rw [same, show e = 0 from z]
      exact calm_good old ri (K1.trans KK)
    · have n1 : 1 ≤ L W.n := by have := six_le W.n; omega
      have wm : L W.n ^ a ≤ L W.n ^ max a a' := Nat.pow_le_pow_right n1 (le_max_left _ _)
      have wm' : L W.n ^ a' ≤ L W.n ^ max a a' := Nat.pow_le_pow_right n1 (le_max_right _ _)
      have dsk := Y.laws.desk _ _ _ _ _ _ I' (Y.X.view_reads rfl rfl hk) (fun f j _ _ q => q)
      have pts := leg_parts Y.hW ne Y.X hk Y.ok Y.start
      simp only [f, ite_false] at pts
      have src1 := Y.X.H.last
      have at_ : At b W.n (L W.n ^ max a a') K (K * r.G.N.g) (K * K * r.G.N.g ^ 2) (legQ W r (cutOf W r).1) W (kit.desk st (viewAt (fan A W r (cutOf W r).1 true k).toArray)) (partsOf (fan A W r (cutOf W r).1 true k).toArray) (r.saved k) (r.date k) _ :=
        ⟨⟨Y.hW, rfl, Y.big⟩, calc_until Y.ok (sv.1.trans sv.2) dn, sv, ⟨Y.few.2, by
          have a1 := (sorts_of R ne Y.X.H).2.1
          show (cutOf W r).1.i₁ - (cutOf W r).1.fst (cutOf W r).1.t ≤ _
          rw [a1, src1]; have := Y.few.1; omega, K1⟩, desk_larger dsk wm', parts_larger pts wm⟩
      have G := hm _ _ _ _ _ _ _ _ _ _ _ _ at_
      obtain ⟨f1, f2, f3⟩ := hκ W.n r.G.N.g (cutOf W r).1.t K (unsaved W r k) K1 g1 (Y.X.H.few.trans (by omega))
      have G : (calcScreen W.n (cutOf W r).1 r.G.I.d r.G.I.e (kit.desk st (viewAt (fan A W r (cutOf W r).1 true k).toArray)) (partsOf (fan A W r (cutOf W r).1 true k).toArray) (unsaved W r k)).Good ((cutOf W r).1.shape r.G.I (cutOf W r).1.t) _ _ _ _ := G
      have pa := leg_path R Y.hW ne Y.X.H sv.2
      rw [la, la] at pa
      rw [sh] at pa G
      have sd : r.G.sd.n = W.n := by rw [R.seed]; rfl
      unfold stateAt LegState.side
      simp only [f, z, decide_false, Bool.false_eq_true, ite_false]
      rw [sd]
      have k2 : K * L W.n ^ κ * (K * L W.n ^ κ) * r.G.N.g ^ 2 ≤ K' * K' * r.G.N.g ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hK' hK')
      refine ⟨old, pa.near, ?_, False.elim, False.elim⟩
      have la' : ∀ D, (legCalc W r.G.I (cutOf W r).1 (source' r.G.src r.G.i₀)).F D (cutOf W r).1.t = legsAt W r.G.I r.G.src r.G.i₀ D := la
      have G := Curve.Little.good_mono G (fun i z _ => congrArg₂ (· - ·) (congrFun (congrFun (la _) i) z).symm (congrFun (congrFun (la _) i) z).symm) (f1.trans hK')
        (f2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK'))) (f3.trans (Nat.mul_le_mul_right _ k2))
      exact G

end RangeLIS.Short
