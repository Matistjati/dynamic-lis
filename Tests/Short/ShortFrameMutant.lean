import RangeLIS.Short.ShortFramePrompt

/-!
# Short proof, the frame, part 6: the statement about the first assignments can fail

`Prompt` is false for the frame of the finished proof (`curveService`), whatever numbers `D`, `U` one takes: with the limit `V` for the first build, a build of `u` steps, and a group that spends all it gets, the first assignment takes at least `3 (V - u)` steps.
On a tape with a bad sample nothing is known of the steps of the group, and `V ≈ n log^k n`: so this is the reason why `thm:below` for every outcome needs `frameService`.

* `burn X`: a program of a group whose events take `X` steps and do nothing.
* **`old_frame_fails`**, **`new_frame_holds`**: the same program, the same limits.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.BelowHalf (Phase)
open RangeLIS.BelowHalf.Guard (meterS meterS_spec)
open RangeLIS.BelowHalf.Odds (tapes)
open RangeLIS.PaperText.E (Op Adversary assignTimes arr)
open RangeLIS.PaperText.Below.TextFile (buildT assignT)
open RangeLIS.PaperText.Below.Whole (toEv)
open RangeLIS.Curve
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Top

/-- A group that spends `X` steps at each event. -/
def burn (X : ℕ) : Maker := { noMaker with act := fun _ _ _ _ => ⟨(), X⟩ }

/-- The array `0, 1`; the assignment `A[1] := 5`. -/
def twoA : ℕ → ℤ := fun i => (i : ℤ) - 1

/-- "Assign `5` to position 1, again and again." -/
def always : Adversary := fun _ => .assign 1 5

/-- An assignment to an index of the file has an event: the deletion empties a slot. -/
theorem events_ne {A : List ℤ} {F : BelowHalf.File} (h : BelowHalf.FileInv A F) {p : ℕ} (hp : p < A.length) (v : ℤ) : (BelowHalf.assignS F p v).val.2 ≠ [] := by
  obtain ⟨E, c₁, f₁, c₂, f₂, w₁, w₂, -, h2, -, h4, h5, -⟩ := BelowHalf.assignS_all h hp v
  obtain ⟨ks, hK, hperm⟩ := h
  intro e
  rw [h2] at e
  have e1 := (List.append_eq_nil_iff.1 e).1
  rw [e1] at h4
  have h6 : F.slots = E.slots := h4
  have l1 := h5.length_eq
  rw [← h6, hK.owners, hperm.length_eq, List.length_erase_of_mem (List.mem_range.2 hp), List.length_range] at l1
  omega

/-- The assignment changes the file. -/
theorem some_event (A : List ℤ) {p : ℕ} (hp : p < A.length) (v : ℤ) : (assignT (buildT A).val p v).val.2 ≠ [] := by
  have hi := (BelowHalf.buildS_spec A).1
  rw [(PaperText.Below.TextFile.buildT_eq A).1, (PaperText.Below.TextFile.assignT_eq hi hp v).1]
  exact events_ne hi hp v

/-- The tape of the first build. -/
def firstSd (A : List ℤ) (b : ℕ) (w : List Bool) : Seed := ⟨(buildT A).val.own.size, (buildT A).val.keys.size, (drawT b (buildT A).val.keys.size w).val.toArray⟩

/-- The slots at the first build. -/
def firstM (A : List ℤ) : Array (Option ℕ) := (BelowHalf.Frame.cellsS (buildT A).val.own (buildT A).val.own.size []).val.toArray

/-- The first build. -/
def firstU (A : List ℤ) (X b : ℕ) (w : List Bool) : ℕ := (openT (burn X) (firstSd A b w) (firstM A) 0).cost

/-- The limits: the first build may take `X` steps more than it does, an assignment has no budget. -/
def tight (A : List ℤ) (X b : ℕ) (w : List Bool) : Caps := ⟨2, 0, firstU A X b w + X, 0⟩

/-- The state after preprocessing. -/
def firstF (A : List ℤ) (X b : ℕ) (w : List Bool) : Frame (burn X) := ⟨firstSd A b w, tight A X b w, firstM A, 0, 0, firstU A X b w, X, some (openT (burn X) (firstSd A b w) (firstM A) 0).val⟩

theorem first_state (A : List ℤ) (X b : ℕ) (w : List Bool) : ((curveService (burn X) b (tight A X b w)).start w A).val = ((buildT A).val, firstF A X b w) := by
  have h : (meterS (tight A X b w).V (openT (burn X) (firstSd A b w) (firstM A) 0)).val = some ((openT (burn X) (firstSd A b w) (firstM A) 0).val, firstU A X b w) :=
    meterS_ok (Nat.le_add_right _ _)
  have e : (tight A X b w).V - firstU A X b w = X := Nat.add_sub_cancel_left _ _
  simp only [firstSd, firstM] at h
  simp only [curveService, startT, val_bind, val_pure, val_toArrayL, h, e, firstF, firstSd, firstM]

/-- One event of `burn X` with credit `X`: two passes of the meter and the event itself. -/
theorem push_long {X u c : ℕ} (sd : Seed) (M : Array (Option ℕ)) (s : (burn X).State) (z : Phase) :
    3 * X ≤ (pushT (Frame.pay ⟨sd, ⟨2, 0, u + X, c⟩, M, 0, 0, u, X, some s⟩ : Frame (burn X)) z).cost := by
  have m := (meterS_spec (min (X + 0) (u + X - u)) ((burn X).act noLent s (0 + 1) (.event (toEv (PaperText.E.ev z))))).2
  have e : u + X - u = X := Nat.add_sub_cancel_left _ _
  have e' : ((burn X).act noLent s (0 + 1) (.event (toEv (PaperText.E.ev z)))).cost = X := rfl
  rw [e, e', Nat.add_zero, min_self, min_self] at m
  simp only [pushT, Frame.pay, cost_bind]
  rw [e, Nat.add_zero, min_self, m]
  omega

/-- The first assignment takes `3 X` steps. -/
theorem first_long (A : List ℤ) {p : ℕ} (hp : p < A.length) (v : ℤ) (X b : ℕ) (w : List Bool) :
    3 * X ≤ ((curveService (burn X) b (tight A X b w)).assign ((curveService (burn X) b (tight A X b w)).start w A).val p v).cost := by
  rw [first_state]
  obtain ⟨z, zs, hz⟩ := List.exists_cons_of_ne_nil (some_event A hp v)
  have q : 3 * X ≤ (pushesT (Frame.pay (firstF A X b w)) (assignT (buildT A).val p v).val.2).cost := by
    rw [hz]
    simp only [pushesT, cost_bind]
    have h : 3 * X ≤ (pushT (Frame.pay (firstF A X b w)) z).cost := push_long _ _ _ z
    omega
  simp only [curveService, cost_bind]
  omega

/-- **The old frame**: whatever `D` and `U` are, there are a group and limits, with budget `0` for an assignment, so that the first assignment takes more than `D U` steps.  This is about some group.  It is not known whether the program of the paper had such a tape. -/
theorem old_frame_fails (b : ℕ) (D U : ℝ) : ∃ (A : Maker) (cap : Caps), cap.U = 0 ∧ ¬ Prompt (curveService A b cap) D (tapeBits b 2) 2 U := by
  obtain ⟨X, hX⟩ := exists_nat_gt (D * U)
  obtain ⟨w, hw⟩ : (tapes (tapeBits b 2)).Nonempty := ⟨List.replicate _ false, BelowHalf.Odds.mem_tapes.2 (List.length_replicate ..)⟩
  refine ⟨burn X, tight (arr 2 twoA) X b w, rfl, fun h => ?_⟩
  have := h twoA always (fun _ => ⟨le_rfl, by norm_num⟩) w hw 1 1
  have len : 0 < (arr 2 twoA).length := by simp [arr]
  have e : ((assignTimes (PaperText.E.play (curveService (burn X) b (tight (arr 2 twoA) X b w)) always 1 ((curveService (burn X) b (tight (arr 2 twoA) X b w)).start w (arr 2 twoA)).val twoA [])).take 1).sum =
      ((curveService (burn X) b (tight (arr 2 twoA) X b w)).assign ((curveService (burn X) b (tight (arr 2 twoA) X b w)).start w (arr 2 twoA)).val 0 5).cost := by
    simp [PaperText.E.play, always, assignTimes, Op.isAssign]
  rw [e] at this
  have long : ((3 * X : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 (first_long (arr 2 twoA) len 5 X b w)
  push_cast at long this
  have x0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  linarith

/-- **The new frame**: for every group and all such limits the same bound. -/
theorem new_frame_holds (A : Maker) (b : ℕ) (cap : Caps) (hU : cap.U = 0) : Prompt (frameService A b cap) 1 (tapeBits b 2) 2 (1300 * DynLIS.CubeOuter.lg 2 ^ 2 + 1) := fun a adv valid w _ t m => by
  have := assign_frame (M := A) (b := b) (cap := cap) (by norm_num : 1 ≤ 2) a valid w t m
  rw [hU, Nat.mul_zero, Nat.add_zero] at this
  rw [one_mul]
  exact_mod_cast this

end RangeLIS.Short

#print axioms RangeLIS.Short.old_frame_fails
#print axioms RangeLIS.Short.new_frame_holds
