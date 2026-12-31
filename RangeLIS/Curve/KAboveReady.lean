import RangeLIS.Curve.KAboveRun

/-!
# Above one third: the limits are never reached

**Paper:** `thm:above-third`.

`above_ready`: for one history with enough events and any limits `cap` with `(T + 260 lg² n) n ≤ V`, `(T + 260 lg² n) S ≤ U`, `T ⌈√(n/S)⌉ ≤ Q`.  The walk through the slots at each new epoch is what `260 lg² n` pays: an epoch has `S R ≥ n/S` events, and an assignment has at most `20 lg² n`.
As `ready_of` (`ETopReady.lean`), but in natural numbers and for each `S`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Above

open DynLIS.CubeOuter (lg)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Rates (Run noAccounts)
open RangeLIS.Curve.Top

variable {Φ : ℕ → Step} {Ψ : ∀ b, Sense (Φ b)}

theorem above_ready {N : Nums} {n S M T : ℕ} (z : Sizes n S) (hn : 1 ≤ n) {W : Truth} (hW : W.Ok N.b) (hWn : W.n = n) (hM : (M + 1) * (S * aboveR n S) ≤ W.es.length) (H : Bounds (aboveRun Φ Ψ N n S W M) W n S M T)
    {cap : Caps} (hE : cap.E = S * aboveR n S) (hV : (T + 260 * lg n ^ 2) * n ≤ cap.V) (hU : (T + 260 * lg n ^ 2) * S ≤ cap.U) (hQ : T * aboveQ n S ≤ cap.Q) :
    Ready (aboveMaker Φ N n S) cap W N.b M (20 * lg n ^ 2) := by
  obtain ⟨r1, r3, r2⟩ := H
  have l1 : 1 ≤ lg n ^ 2 := Nat.pow_pos (Nat.succ_pos _)
  have E1 : 1 ≤ S * aboveR n S := Nat.mul_pos (by have := z.S2; omega) z.R1
  have nE : n ≤ S * (S * aboveR n S) := z.grid.trans_eq (by ring)
  obtain ⟨E, qE⟩ : ∃ E, E = S * aboveR n S := ⟨_, rfl⟩
  have rE : (aboveRun Φ Ψ N n S W M).E = E := qE.symm
  have X1 : W.X + 1 ≤ 13 * n := by have := hW.pos.2; rw [hWn] at this; omega
  have V' : T * n + 260 * (lg n ^ 2 * n) ≤ cap.V := (by ring : _ = (T + 260 * lg n ^ 2) * n).trans_le hV
  have ln : n ≤ lg n ^ 2 * n := Nat.le_mul_of_pos_left _ l1
  refine ⟨⟨hW, by rw [hE]; exact E1, by rw [hE]; exact hM, fun i hi => ?_⟩, fun D m hD hDM => ?_, fun D m hDM F hF x j h1 h2 h3 => ?_⟩
  · -- one epoch
    have h := r3 i
    have e : buildC (aboveMaker Φ N n S) W (S * aboveR n S) i + ∑ t ∈ Finset.range (S * aboveR n S), (rootScript (aboveMaker Φ N n S) W (S * aboveR n S) i).price W.seed t =
        (W.X + 1) + (((aboveRun Φ Ψ N n S W M).epoch i).build + ∑ t ∈ Finset.range (S * aboveR n S), ((aboveRun Φ Ψ N n S W M).epoch i).event t) := by
      show _ = (W.X + 1) + ((rootEpoch _ _ W noAccounts (S * aboveR n S) (min i M)).build + ∑ t ∈ Finset.range (S * aboveR n S), (rootEpoch _ _ W noAccounts (S * aboveR n S) (min i M)).event t)
      rw [min_eq_left hi, ← Nat.add_assoc]; rfl
    rw [hE, e]
    have h' : ((aboveRun Φ Ψ N n S W M).epoch i).build + ∑ t ∈ Finset.range (S * aboveR n S), ((aboveRun Φ Ψ N n S W M).epoch i).event t ≤ T * n := h
    omega
  · -- the budget
    rw [hE] at hDM ⊢
    have t : totalC (aboveMaker Φ N n S) W (S * aboveR n S) D = ((aboveRun Φ Ψ N n S W M).epoch 0).build + (aboveRun Φ Ψ N n S W M).work D + (D / (S * aboveR n S) + 1) * (W.X + 1) :=
      total_run (aboveMaker Φ N n S) (aboveSpec Φ Ψ N n S) W (S * aboveR n S) M (fun _ => 20 * lg n ^ 2) (fun _ => 0) hDM
    have h := r1 m
    have w : (aboveRun Φ Ψ N n S W M).work D ≤ (aboveRun Φ Ψ N n S W M).assign m := by
      refine (work_mono _ (hD.trans_eq ?_)).trans (Nat.le_add_left _ _)
      show _ = ∑ i ∈ Finset.range m, 20 * lg n ^ 2
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have d1 : D / (S * aboveR n S) * n ≤ m * (20 * lg n ^ 2) * S := by
      calc _ ≤ D / (S * aboveR n S) * (S * (S * aboveR n S)) := Nat.mul_le_mul_left _ nE
        _ = D / (S * aboveR n S) * (S * aboveR n S) * S := by ring
        _ ≤ D * S := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
        _ ≤ _ := Nat.mul_le_mul_right _ hD
    have d2 : (D / (S * aboveR n S) + 1) * (W.X + 1) ≤ 13 * (m * (20 * lg n ^ 2) * S) + 13 * n := by
      calc _ ≤ (D / (S * aboveR n S) + 1) * (13 * n) := Nat.mul_le_mul_left _ X1
        _ = 13 * (D / (S * aboveR n S) * n) + 13 * n := by ring
        _ ≤ _ := by omega
    have u := Nat.mul_le_mul_left m hU
    have e1 : m * ((T + 260 * lg n ^ 2) * S) = T * (m * S) + 13 * (m * (20 * lg n ^ 2) * S) := by ring
    have e2 : T * (n + m * S) = T * n + T * (m * S) := by ring
    rw [t]
    omega
  · -- a query
    rw [hE] at hDM
    rw [hWn] at h3
    have lt : D < (M + 1) * (S * aboveR n S) := (Nat.div_lt_iff_lt_mul E1).1 (Nat.lt_succ_of_le hDM)
    obtain ⟨v, co⟩ := r2 D lt x j h1 h2 h3
    have q : ((aboveRun Φ Ψ N n S W M).ask D x j).cost ≤ cap.Q := co.trans hQ
    obtain ⟨e, u, v', q'⟩ := cap
    subst hE
    refine (congrArg (Nat.cast (R := ℤ)) (read_good hF (aboveSpec Φ Ψ N n S) (fun _ => noAccounts) (fun _ => 20 * lg n ^ 2) (fun _ => 0) hDM q)).trans ?_
    refine (congrArg (fun z : ℤ => ((z.toNat : ℕ) : ℤ)) v).trans ?_
    unfold Place.score
    simp only [Int.toNat_natCast]

end RangeLIS.Curve.Above
