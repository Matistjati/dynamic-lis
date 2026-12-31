import RangeLIS.Curve.ETopEvery

/-!
# Short proof, the frame: preprocessing and assignments have separate limits

**Paper:** `sec:limits`: "the first build takes at most `ξ L^κ n` steps …; for every `k ≤ E` the first `k` events of an epoch take at most `ξ L^κ k S` steps together, where the build of the next epoch is included if `k = E`.  The program contains these numbers and uses the right-hand sides as limits.  In an epoch, what earlier events have not used may be used by later ones."

* **`frameService`**: the frame of the finished proof (`Curve.Top.curveService`), but after preprocessing the credit is `0`.  There it is what the first build has left over of its limit `V`, and the first assignment may use it.
* `Frame.lift δ`: the same frame with `δ` more credit.  **`pushes_lift`**: if the richer frame ends with a group and with `δ` credit or more, then the poorer one has done the same.
* `frame_play`, `frame_reach`: only the start differs.

**Difference to the text.**  The limits are `U` for each assignment (with its `O(log² n)` events and with the builds between them), not `S` for each event.  The credit is not reset at the end of an epoch: what is not used may also be used in later epochs; only `used ≤ V` is a limit for each epoch.  So this number, like the dates, can grow with `t`: it has `O(log n)` bits for `t ≤ n^B`, but not for every `t`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.BelowHalf (Phase Service mirS reach_some)
open RangeLIS.BelowHalf.Guard (meterS meterS_spec)
open RangeLIS.PaperText.E (Adversary)
open RangeLIS.PaperText.Below.TextFile (assignT)
open RangeLIS.PaperText.Below.Whole (toEv)
open RangeLIS.Curve
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Top

variable {A : Maker}

/-- No credit. -/
def poor (F : Frame A) : Frame A := { F with credit := 0 }

/-- **The structure for arrays**: assignments are paid by the budget of the assignments alone. -/
def frameService (A : Maker) (B : ℕ) (cap : Caps) : Service (List Bool) where
  State := (curveService A B cap).State
  start w L := do
    let σ ← (curveService A B cap).start w L
    tick
    return (σ.1, poor σ.2)
  assign := (curveService A B cap).assign
  ask := (curveService A B cap).ask

theorem frame_start (A : Maker) (B : ℕ) (cap : Caps) (w : List Bool) (L : List ℤ) :
    ((frameService A B cap).start w L).val = (((curveService A B cap).start w L).val.1, poor ((curveService A B cap).start w L).val.2) ∧
    ((frameService A B cap).start w L).cost = ((curveService A B cap).start w L).cost + 1 := ⟨rfl, rfl⟩

/-- After preprocessing both frames do the same. -/
theorem frame_play {B : ℕ} {cap : Caps} (adv : Adversary) : ∀ (t : ℕ) (σ : (curveService A B cap).State) (a : ℕ → ℤ) (seen : List (Option ℕ)),
    PaperText.E.play (frameService A B cap) adv t σ a seen = PaperText.E.play (curveService A B cap) adv t σ a seen
  | 0, _, _, _ => rfl
  | t + 1, σ, a, seen => by
    simp only [PaperText.E.play]
    cases adv seen with
    | assign h y => exact congrArg₂ List.cons rfl (frame_play adv t _ _ _)
    | report l r => exact congrArg₂ List.cons rfl (frame_play adv t _ _ _)

theorem frame_reach {B : ℕ} {cap : Caps} (π : BelowHalf.Policy) : ∀ (t : ℕ) (σ : (curveService A B cap).State) (seen : List BelowHalf.Reply),
    (frameService A B cap).reach π t σ seen = (curveService A B cap).reach π t σ seen
  | 0, _, _ => rfl
  | t + 1, σ, seen => by
    cases h : π seen with
    | none =>
      have e : ∀ S : Service (List Bool), ∀ τ : S.State, S.reach π (t + 1) τ seen = (τ, []) := fun S τ => by simp only [Service.reach, h]
      exact (e (frameService A B cap) σ).trans (e (curveService A B cap) σ).symm
    | some q =>
      refine (reach_some (frameService A B cap) h t σ).trans (Eq.trans ?_ (reach_some (curveService A B cap) h t σ).symm)
      have ap : ∀ (es : List (ℕ × ℤ)) (r r' : (curveService A B cap).State × List (ℕ × ℤ)), r = r' → (r.1, es ++ r.2) = (r'.1, es ++ r'.2) := fun _ _ _ h => by rw [h]
      cases q with
      | assign p v => exact ap _ _ _ (frame_reach π t _ _)
      | ask l r => exact ap _ _ _ (frame_reach π t _ _)

/-! ### More credit -/

/-- The same with `δ` more credit. -/
def lift (δ : ℕ) (F : Frame A) : Frame A := { F with credit := F.credit + δ }

theorem lift_pay (δ : ℕ) (F : Frame A) : (lift δ F).pay = lift δ F.pay := by
  unfold lift Frame.pay; dsimp only; rw [Nat.add_right_comm]

/-- An event never adds credit, and a group that is given up does not come back. -/
theorem push_less (F : Frame A) (z : Phase) : (pushT F z).val.credit ≤ F.credit ∧ (F.live = none → (pushT F z).val.live = none) := by
  simp only [pushT, val_bind]
  cases F.live with
  | none => exact ⟨Nat.zero_le _, fun _ => rfl⟩
  | some s =>
    refine ⟨?_, fun h => by cases h⟩
    simp only [val_bind]
    split
    · exact Nat.zero_le _
    · split_ifs
      · exact Nat.sub_le _ _
      · simp only [val_bind]
        split
        · exact Nat.zero_le _
        · exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)

theorem pushes_less : ∀ (zs : List Phase) (F : Frame A), (pushesT F zs).val.credit ≤ F.credit ∧ (F.live = none → (pushesT F zs).val.live = none)
  | [], F => ⟨le_rfl, id⟩
  | z :: zs, F => by
    have e : (pushesT F (z :: zs)).val = (pushesT (pushT F z).val zs).val := by simp only [pushesT, val_bind]
    obtain ⟨a1, a2⟩ := push_less F z
    obtain ⟨b1, b2⟩ := pushes_less zs (pushT F z).val
    rw [e]
    exact ⟨b1.trans a1, fun h => b2 (a2 h)⟩

/-- One event, written out. -/
theorem push_eq (sd : Seed) (cap : Caps) (M : Array (Option ℕ)) (date age used credit : ℕ) (s : A.State) (z : Phase) :
    (pushT ⟨sd, cap, M, date, age, used, credit, some s⟩ z).val =
      let act := A.act noLent s (date + 1) (.event (toEv (PaperText.E.ev z)))
      let O := openT A sd (mirS M z).val (date + 1)
      if act.cost ≤ min credit (cap.V - used) then
        if age + 1 < cap.E then ⟨sd, cap, (mirS M z).val, date + 1, age + 1, used + act.cost, credit - act.cost, some act.val⟩
        else if O.cost ≤ min (credit - act.cost) cap.V then ⟨sd, cap, (mirS M z).val, date + 1, 0, O.cost, credit - act.cost - O.cost, some O.val⟩
        else ⟨sd, cap, (mirS M z).val, date + 1, 0, 0, 0, none⟩
      else ⟨sd, cap, (mirS M z).val, date + 1, 0, 0, 0, none⟩ := by
  dsimp only
  simp only [pushT, val_bind]
  rw [(meterS_spec _ (A.act noLent s (date + 1) (.event (toEv (PaperText.E.ev z))))).1]
  by_cases c : (A.act noLent s (date + 1) (.event (toEv (PaperText.E.ev z)))).cost ≤ min credit (cap.V - used)
  · rw [if_pos c, if_pos c]
    dsimp only
    by_cases q : age + 1 < cap.E
    · rw [if_pos q, if_pos q]; rfl
    · rw [if_neg q, if_neg q]
      simp only [val_bind]
      rw [(meterS_spec _ (openT A sd (mirS M z).val (date + 1))).1]
      split_ifs <;> rfl
  · rw [if_neg c, if_neg c]; rfl

/-- **One event**: a frame that did not need the additional credit. -/
theorem push_lift {δ : ℕ} {F : Frame A} {z : Phase} (h1 : (pushT (lift δ F) z).val.live ≠ none) (h2 : δ ≤ (pushT (lift δ F) z).val.credit) :
    (pushT (lift δ F) z).val = lift δ (pushT F z).val := by
  obtain ⟨sd, cap, M, date, age, used, credit, live⟩ := F
  cases live with
  | none => exact absurd rfl h1
  | some s =>
    have e1 := push_eq sd cap M date age used (credit + δ) s z
    have e2 := push_eq sd cap M date age used credit s z
    dsimp only at e1 e2
    change (pushT ⟨sd, cap, M, date, age, used, credit + δ, some s⟩ z).val.live ≠ none at h1
    change δ ≤ (pushT ⟨sd, cap, M, date, age, used, credit + δ, some s⟩ z).val.credit at h2
    change (pushT ⟨sd, cap, M, date, age, used, credit + δ, some s⟩ z).val = _
    rw [e1] at h1 h2 ⊢
    rw [e2]
    generalize A.act noLent s (date + 1) (.event (toEv (PaperText.E.ev z))) = act at *
    generalize openT A sd (mirS M z).val (date + 1) = O at *
    clear e1 e2
    split_ifs at h1 h2 ⊢ <;> first
      | exact absurd rfl h1
      | (dsimp only at h2; simp only [le_min_iff] at *; exfalso; omega)
      | (dsimp only at h2; simp only [lift, Frame.mk.injEq, true_and, and_true]; simp only [le_min_iff] at *; omega)

/-- **All events of an assignment.** -/
theorem pushes_lift {δ : ℕ} : ∀ (zs : List Phase) {F : Frame A}, (pushesT (lift δ F) zs).val.live ≠ none → δ ≤ (pushesT (lift δ F) zs).val.credit →
    (pushesT (lift δ F) zs).val = lift δ (pushesT F zs).val
  | [], _, _, _ => rfl
  | z :: zs, F, h1, h2 => by
    have e : ∀ G : Frame A, (pushesT G (z :: zs)).val = (pushesT (pushT G z).val zs).val := fun G => by simp only [pushesT, val_bind]
    rw [e] at h1 h2 ⊢
    rw [e]
    obtain ⟨b1, b2⟩ := pushes_less zs (pushT (lift δ F) z).val
    have one := push_lift (fun h => h1 (b2 h)) (h2.trans b1)
    rw [one] at h1 h2 ⊢
    exact pushes_lift zs h1 h2

end RangeLIS.Short
