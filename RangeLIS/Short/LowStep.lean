import RangeLIS.Short.LowSweep
import RangeLIS.Short.LegMain

/-!
# Short proof, low calculations, 8: the state of the program, and one command

**Paper:** `sec:low-calculation`.

`LowKeep k st last`: after `k` commands the desk `st` belongs to the last save (to the present date, if the rectangle is finished), its scores and rectangles are right; `last` is there exactly after `finish`, and gives the old scores and the change of the period.
**`low_act`**: one command, with its time `lowB`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.LowT

open Steps
open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.Curve (full Entry Screen BoxTest Exact)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

variable {W : Truth} {r : Life} {E : Env} {A : GMaker} {Dv : SMaker} {K h k m b a₀ a a' a₂ : ℕ} {kit : LowKit} {Inv : Calc → Truth → ℕ → (ℕ → GView) → (ℕ → ℕ → Prop) → kit.St → Prop}

/-- The state after `k` commands. -/
noncomputable def lowState (kit : LowKit) (A : GMaker) (Dv : SMaker) (W : Truth) (r : Life) (k : ℕ) (st : kit.St) (last : Option (Entry × Screen × BoxTest)) : LowState kit A Dv :=
  ⟨r.G, (lowCut W r).1, (seatsAt A W r (pos r k)).toArray, divAt Dv W r (pos r k), st, unsaved W r k, last⟩

/-- The date of the desk. -/
def deskDate (r : Life) (k : ℕ) : ℕ := (early r).saved (pos r k)

structure LowKeep (kit : LowKit) (Inv : Calc → Truth → ℕ → (ℕ → GView) → (ℕ → ℕ → Prop) → kit.St → Prop) (a₀ a₂ : ℕ) (W : Truth) (r : Life) (A : GMaker) (k : ℕ) (st : kit.St) (last : Option (Entry × Screen × BoxTest)) : Prop where
  inv : Inv (lowQ W r) W (deskDate r k) (rawAt A W r (pos r k)) (fullAt A W r (pos r k)) st
  read : (kit.read st).Reads (lowS r) (transAt W r.G.I (deskDate r k)) (L W.n ^ a₀)
  told : Told r.G.I.d r.G.mid r.G.I.e (lowV W r) (kit.rects st) (transAt W r.G.I (deskDate r k))
  calm : ¬ r.fin k → last = none
  done : r.fin k → ∃ q, last = some q ∧ q.1.Reads (lowS r) (transAt W r.G.I (r.saved k)) (L W.n ^ a₀) ∧
    Exact q.2.2 (lowS r) (fun p j => transAt W r.G.I (r.date k) p j - transAt W r.G.I (r.saved k) p j) (L W.n ^ a₂) ∧
      q.2.1.Good (lowS r) (fun p j => transAt W r.G.I (r.date k) p j - transAt W r.G.I (r.saved k) p j) (L W.n ^ a₂) (L W.n ^ a₂ * unsaved W r k) (L W.n ^ a₂ * unsaved W r k)

/-- The time of the parts for their command `m`. -/
noncomputable def partPay (A : GMaker) (Dv : SMaker) (W : Truth) (r : Life) (a a' m : ℕ) : ℕ :=
  stepQ W.n a a' * ∑ f ∈ Finset.range (lowCut W r).1.t, seatPrice A W (early r) (partG W (early r) (lowCut W r).1 false f) (ids A W (early r) (lowCut W r).1 false f) m + chairPrice Dv W (early r) (divG r.G) m

/-- The time of a sweep and of the finished helper. -/
noncomputable def sweepPay (W : Truth) (r : Life) (K a' a₂ k : ℕ) : ℕ :=
  L W.n ^ a' * (K * ((lowCut W r).1.t + (r.G.Z.length + r.events k) / r.G.N.S) + (1 + (lowCut W r).1.t) * (1 + lowV W r)) + L W.n ^ a₂ * (1 + lowV W r)

open Classical in
/-- The time that one command may take. -/
noncomputable def lowB (A : GMaker) (Dv : SMaker) (W : Truth) (r : Life) (K a a' a₂ k : ℕ) : ℕ :=
  4 * (lowCut W r).1.t + 10 + ∑ m ∈ Finset.Ico (pos r k) (pos r (k + 1)), partPay A Dv W r a a' m + (if r.fin (k + 1) then sweepPay W r K a' a₂ (k + 1) else 0)

theorem seats_len : (seatsAt A W r m).length = (lowCut W r).1.t := fan_len

section
variable (Y : LowCtx kit Inv b a₀ a a' W r E A Dv K h)
include Y

/-- One command for all parts. -/
theorem parts_step {c : ℕ × Cmd} (hc : (early r).cs[m]? = some c) :
    (stepsT (Seat.step W.seed r.G.I.g c.1 c.2) (seatsAt A W r m)).val = seatsAt A W r (m + 1) ∧ (Chair.step W.seed r.G.I.g c.1 c.2 (divAt Dv W r m)).val = divAt Dv W r (m + 1) ∧
      (stepsT (Seat.step W.seed r.G.I.g c.1 c.2) (seatsAt A W r m)).cost + ((seatsAt A W r (m + 1)).map (coldPrice (L W.n ^ a') (L W.n ^ a))).sum + (Chair.step W.seed r.G.I.g c.1 c.2 (divAt Dv W r m)).cost ≤ 1 + (lowCut W r).1.t + partPay A Dv W r a a' m := by
  obtain ⟨s1, -⟩ := fan_step (A := A) (W := W) (r := early r) (C := (lowCut W r).1) (leg := false) hc
  have pay := fan_paid (r := early r) Y.X.A Y.X.I (L W.n ^ a') hc
  refine ⟨s1, (chairAt_succ hc).symm, ?_⟩
  have ch : chairPrice Dv W (early r) (divG r.G) m = (Chair.step W.seed r.G.I.g c.1 c.2 (divAt Dv W r m)).cost := by unfold chairPrice; rw [hc]; rfl
  unfold partPay stepQ
  rw [ch]
  have pay : (stepsT (Seat.step W.seed r.G.I.g c.1 c.2) (seatsAt A W r m)).cost + ((seatsAt A W r (m + 1)).map (coldPrice (L W.n ^ a') (L W.n ^ a))).sum ≤ _ := pay
  omega

variable (hov : ∀ (n V k : ℕ) (d μ e : ℤ) (old new : List Curve.Rect) (M M' : Mat), d < μ → μ ≤ e → e - d ≤ n → V ≤ n → Told d μ e V old M → Told d μ e V new M' → Curve.Path (full d (μ - 1) μ e) k M M' → 1 ≤ k →
    let q := overT d μ e old new
    q.cost ≤ L n ^ a₂ * (1 + V) ∧ Exact q.val.2 (full d (μ - 1) μ e) (fun p j => M' p j - M p j) (L n ^ a₂) ∧
      q.val.1.Good (full d (μ - 1) μ e) (fun p j => M' p j - M p j) (L n ^ a₂) (L n ^ a₂ * k) (L n ^ a₂ * k))
include hov

theorem act_event {D : ℕ} {v : PaperText.Below.Ev} (hc : r.cs[k]? = some (D, .event v)) {st : kit.St} {last : Option (Entry × Screen × BoxTest)} (S : LowKeep kit Inv a₀ a₂ W r A k st last) :
    let x := (lowState kit A Dv W r k st last).act D (.event v)
    (∃ st' last', x.val = lowState kit A Dv W r (k + 1) st' last' ∧ LowKeep kit Inv a₀ a₂ W r A (k + 1) st' last') ∧ 1 + x.cost ≤ lowB A Dv W r K a a' a₂ k := by
  classical
  have sd : r.G.sd = W.seed := Y.room.ok.right.seed
  obtain ⟨p, q⟩ := pos_event hc
  obtain ⟨s1, s2, s3⟩ := parts_step Y q
  obtain ⟨⟨I1, I2, I3⟩, I4⟩ := cold_event Y.laws Y.hW Y.big Y.X Y.few (Q := lowQ W r) rfl rfl q S.inv
  have f1 : ¬ r.fin (k + 1) := fun f => by cases (Clock.fin_succ hc).1 f
  have us : unsaved W r (k + 1) = unsaved W r k + 1 := by
    have := unsaved_succ Y.room.ok.right hc
    unfold unsaved at this ⊢; rw [Clock.saved_succ hc, Clock.date_succ hc]; exact this
  have dd : deskDate r (k + 1) = deskDate r k := by unfold deskDate; rw [p, Clock.saved_succ q]; rfl
  refine ⟨⟨(coldsT (fun s f j τ => kit.cold W.n s (lowCut W r).1 r.G.I f j τ) 1 (seatsAt A W r (pos r k + 1)) st).val, none, ?_, ?_⟩, ?_⟩
  · unfold lowState LowState.act
    rw [sd, us, p]
    simp only [val_bind, val_toArrayL, val_pure]
    rw [s1, s2]; rfl
  · refine ⟨?_, ?_, ?_, fun _ => rfl, fun f => absurd f f1⟩
    · unfold deskDate; rw [p]; exact I1
    · rw [dd]; exact I2 ▸ S.read
    · rw [dd]; exact I3 ▸ S.told
  · unfold lowState LowState.act lowB
    rw [sd, p, Nat.Ico_succ_singleton, Finset.sum_singleton, if_neg f1]
    simp only [cost_bind, val_bind, cost_toArrayL, cost_pure]
    rw [s1, seats_len]
    have I4 : (coldsT (fun s f j τ => kit.cold W.seed.n s (lowCut W r).1 r.G.I f j τ) 1 (seatsAt A W r (pos r k + 1)) st).cost ≤ 1 + ((seatsAt A W r (pos r k + 1)).map (coldPrice (L W.n ^ a') (L W.n ^ a))).sum := I4
    dsimp only at I4 s3 ⊢
    omega

theorem act_renew {D : ℕ} (hc : r.cs[k]? = some (D, .renew)) {st : kit.St} {last : Option (Entry × Screen × BoxTest)} (S : LowKeep kit Inv a₀ a₂ W r A k st last) :
    let x := (lowState kit A Dv W r k st last).act D .renew
    (∃ st' last', x.val = lowState kit A Dv W r (k + 1) st' last' ∧ LowKeep kit Inv a₀ a₂ W r A (k + 1) st' last') ∧ 1 + x.cost ≤ lowB A Dv W r K a a' a₂ k := by
  classical
  have p := pos_renew hc
  have f1 : ¬ r.fin (k + 1) := fun f => by cases (Clock.fin_succ hc).1 f
  have us : unsaved W r (k + 1) = 0 := by unfold unsaved; rw [Clock.saved_succ hc, Clock.date_succ hc]; exact congrArg List.length (Curve.Ind.Place.own_self _)
  have dd : deskDate r (k + 1) = deskDate r k := by unfold deskDate; rw [p]
  refine ⟨⟨st, none, ?_, ?_⟩, ?_⟩
  · unfold lowState LowState.act; rw [us, p]; rfl
  · refine ⟨by rw [dd, p]; exact S.inv, by rw [dd]; exact S.read, by rw [dd]; exact S.told, fun _ => rfl, fun f => absurd f f1⟩
  · show 1 + 0 ≤ _
    unfold lowB; omega

theorem act_finish {D : ℕ} (hc : r.cs[k]? = some (D, .finish)) {st : kit.St} {last : Option (Entry × Screen × BoxTest)} (S : LowKeep kit Inv a₀ a₂ W r A k st last) :
    let x := (lowState kit A Dv W r k st last).act D .finish
    (∃ st' last', x.val = lowState kit A Dv W r (k + 1) st' last' ∧ LowKeep kit Inv a₀ a₂ W r A (k + 1) st' last') ∧ 1 + x.cost ≤ lowB A Dv W r K a a' a₂ k := by
  classical
  have R := Y.room.ok.right
  have hk : k < r.cs.length := (List.getElem?_eq_some_iff.1 hc).1
  have sd : r.G.sd = W.seed := R.seed
  obtain ⟨p, q, q'⟩ := pos_finish hc
  obtain ⟨s1, s2, s3⟩ := parts_step Y q
  obtain ⟨t1, t2, t3⟩ := parts_step Y q'
  have f0 : ¬ r.fin k := fun f => by cases (Clock.fin_next R hc).1 f
  have f1 : r.fin (k + 1) := (Clock.fin_succ hc).2 rfl
  have sv : r.saved (k + 1) = r.saved k := by rw [Clock.saved_succ hc]; rfl
  have us : unsaved W r (k + 1) = unsaved W r k := by
    have := unsaved_succ R hc
    unfold unsaved at this ⊢; rw [sv, Clock.date_succ hc]; exact this
  have pos1 : 1 ≤ unsaved W r (k + 1) := by unfold unsaved; rw [sv, Clock.date_succ hc]; exact (R.finish k D hc).1
  have e0 := early_dates R (k := k) hk.le
  have e1 := early_dates R (k := k + 1) hk
  have d0 : deskDate r k = r.saved (k + 1) := by unfold deskDate; rw [e0.2.1, if_neg f0, sv]
  have d1 : deskDate r (k + 1) = r.date (k + 1) := by unfold deskDate; rw [e1.2.1, if_pos f1]
  obtain ⟨w1, w2, w3, w4⟩ := sweep_now Y (pos_le r (k + 1))
  have vs := view_sum Y (pos_le r (k + 1))
  rw [e1.2.2.2.1] at vs
  have de := R.place.labels
  have told := S.told
  rw [d0] at told
  have w3' := w3
  rw [show (early r).saved (pos r (k + 1)) = r.date (k + 1) from d1] at w3'
  have dt := saved_le R (k := k + 1) hk
  obtain ⟨o1, o2, o3⟩ := hov W.n (lowV W r) (unsaved W r (k + 1)) r.G.I.d r.G.mid r.G.I.e (kit.rects st) (kit.rects (sweepAt kit A Dv W r (pos r (k + 1))).val) _ _ Y.room.mid.1 Y.room.mid.2 (by omega) (Nat.min_le_right _ _) told w3'
    (low_path Y.hW R.place dt.2 _ _ _ _) pos1
  refine ⟨⟨(sweepAt kit A Dv W r (pos r (k + 1))).val, some (kit.read st, (overT r.G.I.d r.G.mid r.G.I.e (kit.rects st) (kit.rects (sweepAt kit A Dv W r (pos r (k + 1))).val)).val), ?_, ?_⟩, ?_⟩
  · unfold lowState LowState.act
    rw [sd, us, p]
    simp only [val_bind, val_toArrayL, val_pure]
    rw [s1, s2, t1, t2]
    rfl
  · refine ⟨w1, w2, w3, fun f => absurd f1 f, fun _ => ⟨_, rfl, ?_, o2, o3⟩⟩
    rw [← d0]; exact S.read
  · unfold lowB
    rw [if_pos f1, p, show Finset.Ico (pos r k) (pos r k + 2) = {pos r k, pos r k + 1} by ext i; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega, Finset.sum_pair (by omega)]
    unfold lowState LowState.act
    rw [sd]
    simp only [cost_bind, val_bind, cost_toArrayL, val_toArrayL, cost_pure]
    rw [s1, s2, t1, t2, seats_len]
    unfold sweepPay
    rw [p] at w4 o1 vs
    unfold sweepAt at w4 o1
    have w5 := w4.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right vs _))
    dsimp only at s3 t3 w5 o1 ⊢
    have w5 : (kit.sweep W.seed.n (lowCut W r).1 r.G.I r.G.mid (dividerRead W.seed.n (divAt Dv W r (pos r k + 1 + 1)).side.old) (viewAt (seatsAt A W r (pos r k + 1 + 1)).toArray)).cost ≤ _ := w5
    have o1 : (overT r.G.I.d r.G.mid r.G.I.e (kit.rects st) (kit.rects (kit.sweep W.seed.n (lowCut W r).1 r.G.I r.G.mid (dividerRead W.seed.n (divAt Dv W r (pos r k + 1 + 1)).side.old) (viewAt (seatsAt A W r (pos r k + 1 + 1)).toArray)).val)).cost ≤ _ := o1
    omega
end

end RangeLIS.Short.LowT
