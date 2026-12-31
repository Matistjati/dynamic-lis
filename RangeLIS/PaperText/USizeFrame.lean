import RangeLIS.PaperText.USizeEpoch
import RangeLIS.PaperText.QStart
import RangeLIS.PaperText.LSmallEpoch

/-!
# The sizes of the stored numbers: the frame, and all reachable states

As `LSmallEpoch.lean`, for free `S` and with the present points.  `f` are the slots of the file as the frame knows them; `gridOf f` are the points.

* `tidy_grid`, `event_grid`: the points of a proper file are `Tidy`, and an event that is possible (`Phase.Ok`) is an `Event`.
* `FrameAt`: parameters, limits, the copy of the slots, the age, the credit, and the epoch if there is one.  `frameAt_push`: one event with everything that the frame does (limits, the start of a new epoch).  `frameAt_new`: preprocessing.
* **`frameAt_all`**: after `s` operations of any policy, on every tape.  **`frameAt_events`**: after every single event of the next assignment.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf WaveLIS Gap
open RangeLIS.BelowHalf.Frame (Env TermOps OnGrid Frame Tame FileSize renewS pushF on_grid file_size)
open RangeLIS.PivotAlg (lg)

variable {leaf low high : TermOps}

/-! ### Points and events of the file -/

section Grid
variable {n S Y : ℕ} {ws : List ℕ} {f : Slots}

theorem tidy_grid (hf : Proper n f) (hl : 2 * f.length = Y) : Tidy (envQ n S Y ws) (gridOf f) where
  sorted := gridOf_sorted f
  grid z hz := by
    obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := gridOf_bounds hf z hz
    have w : wide f = Y := by unfold wide; exact_mod_cast hl
    rw [w] at a2
    exact ⟨⟨by omega, a2⟩, by omega, a4⟩
  even z hz := ⟨(gridOf_bounds hf z hz).2.1.two_dvd, (gridOf_bounds hf z hz).2.2.two_dvd⟩
  heights := heights_nodup hf
  few := (length_gridOf f).trans_le hf.length_le

theorem event_grid (hf : Proper n f) (hl : 2 * f.length = Y) {z : Phase} (hz : z.Ok n f) : Event (envQ n S Y ws) (gridOf f) (gridOf (Phase.act f z)) z.head z.fill where
  before := tidy_grid hf hl
  after := tidy_grid (hf.act hz) (by simpa [Phase.act] using hl)
  on := on_grid (ws := ws) hf hl hz
  even := ⟨⟨z.slot + 1, by simp only [Phase.head]; ring⟩, ⟨z.idx + 1, by simp only [Phase.head]; ring⟩⟩
  move := by
    have h := gridOf_low hz
    unfold Phase.high Phase.low at h
    unfold Moves
    cases c : z.fill <;> simp only [c, if_true, Bool.false_eq_true, if_false] at h ⊢ <;> exact h

end Grid

/-! ### The frame -/

section Run
variable {n S Y : ℕ} {ws : List ℕ} {Tl : Entry → List Point → ℕ → leaf.State → Prop} {Tm : Entry → List Point → ℕ → low.State → Prop} {Th : Entry → List Point → ℕ → high.State → Prop}

variable (Tl Tm Th) in
/-- **The state of the index** when the slots are `f`. -/
structure FrameAt (env : Env) (U Q : ℕ) (f : Slots) (F : Frame (epochQ leaf low high).State) : Prop where
  tame : Tame (epochQ leaf low high) env U Q F
  mirror : F.mirror.toList = f
  live : ∀ x, F.live = some x → EpochAt env Tl Tm Th (gridOf f) F.age x

theorem renewAt (H : Keeps leaf low high (envQ n S Y ws) Tl Tm Th) (hS : 0 < sizeH n S) {M : Array (Option ℕ)} (hM : Proper n M.toList) (hl : 2 * M.toList.length = Y) :
    EpochAt (envQ n S Y ws) Tl Tm Th (gridOf M.toList) 0 (renewS (epochQ leaf low high) (envQ n S Y ws) M).val := by
  have e : (renewS (epochQ leaf low high) (envQ n S Y ws) M).val = ((epochQ leaf low high).opn (envQ n S Y ws) (gridOf M.toList)).val := by simp only [renewS, val_bind, (pointsS_spec M).1]
  rw [e]
  exact epochAt_new H (by change 2 ≤ 256; norm_num) hS (tidy_grid hM hl)

/-- **One event at the frame**, on every tape. -/
theorem frameAt_push (H : Keeps leaf low high (envQ n S Y ws) Tl Tm Th) (hS : 0 < sizeH n S) {U Q : ℕ} {f : Slots} (hf : Proper n f) (hl : 2 * f.length = Y) {F : Frame (epochQ leaf low high).State}
    (h : FrameAt Tl Tm Th (envQ n S Y ws) U Q f F) {z : Phase} (hz : z.Ok n f) : FrameAt Tl Tm Th (envQ n S Y ws) U Q (Phase.act f z) (pushF (epochQ leaf low high) F z).val := by
  have m : (mirS F.mirror z).val.toList = Phase.act f z := by rw [(mirS_spec _ _).1, h.mirror]
  have fresh := renewAt H hS (M := (mirS F.mirror z).val) (by rw [m]; exact hf.act hz) (by rw [m]; simpa [Phase.act] using hl)
  rw [m] at fresh
  refine ⟨h.tame.push z, ?_, ?_⟩
  · simp only [pushF, val_bind]
    cases F.live with
    | none => exact m
    | some x =>
      simp only [val_bind]
      cases (Guard.meterS (F.credit + F.U) ((epochQ leaf low high).push F.env x z.head z.fill)).val with
      | none => exact m
      | some r => simp only [val_ite]; split_ifs <;> exact m
  · intro y hy
    cases hx : F.live with
    | none => simp [pushF, hx, Frame.off] at hy
    | some x =>
      have grow := epochAt_push H (event_grid hf hl hz) (h.tame.env_eq ▸ h.tame.age : F.age + 1 ≤ (envQ n S Y ws).E) (h.live x hx)
      simp only [pushF, hx, val_bind] at hy ⊢
      cases hr : (Guard.meterS (F.credit + F.U) ((epochQ leaf low high).push F.env x z.head z.fill)).val with
      | none => simp [hr, Frame.off] at hy
      | some r =>
        obtain ⟨a, u⟩ := r
        have ha := (Guard.meterS_some hr).1
        simp only [hr] at hy ⊢
        by_cases c : F.age + 1 < F.env.E
        · simp only [c, if_true, val_pure] at hy ⊢
          obtain rfl : a = y := by simpa using hy
          rw [ha, h.tame.env_eq]; exact grow
        · simp only [c, if_false, val_bind, val_pure, Guard.stopS_val] at hy ⊢
          split_ifs at hy
          obtain rfl : _ = y := by simpa using hy
          rw [h.tame.env_eq]; exact fresh

theorem frameAt_run {K e a c S' : ℕ} (H : Keeps leaf low high (envQ n S Y ws) Tl Tm Th) (hS : 0 < sizeH n S) {U Q : ℕ} : ∀ (zs : List Phase) {f : Slots} {F : Frame (epochQ leaf low high).State}, Proper n f → 2 * f.length = Y → Legal n f zs →
    FrameAt Tl Tm Th (envQ n S Y ws) U Q f F → FrameAt Tl Tm Th (envQ n S Y ws) U Q (after f zs) ((indexQ (epochQ leaf low high) K e a c S').pushS F zs).val
  | [], f, F, _, _, _, h => h
  | z :: zs, f, F, hf, hl, hz, h => frameAt_run H hS zs (hf.act hz.1) (by simpa [Phase.act] using hl) hz.2 (frameAt_push H hS hf hl h hz.1)

end Run

/-- The parameters of the program for the file `D` and the tape `bits`. -/
abbrev envAt (n S a c : ℕ) (own : Array (Option ℕ)) (bits : List Bool) : Env := envQ n S (2 * own.size) (Odds.drawS a c n bits).val

section All
variable {Tl : Entry → List Point → ℕ → leaf.State → Prop} {Tm : Entry → List Point → ℕ → low.State → Prop} {Th : Entry → List Point → ℕ → high.State → Prop}

/-- **Preprocessing**, on every tape. -/
theorem frameAt_new (K e a c : ℕ) (bits : List Bool) {n S : ℕ} (z : Sized n S) {own : Array (Option ℕ)} (hp : Proper n own.toList) (H : Keeps leaf low high (envAt n S a c own bits) Tl Tm Th) :
    FrameAt Tl Tm Th (envAt n S a c own bits) (capU K e n S) (capA K e n S) own.toList (startQ (epochQ leaf low high) K e a c S bits n own).val := by
  rw [startQ_val]
  refine ⟨⟨rfl, rfl, rfl, z.E_one, Nat.zero_le _⟩, rfl, fun x hx => ?_⟩
  simp only [Guard.stopS_val] at hx
  split_ifs at hx
  obtain rfl : _ = x := by simpa using hx
  exact renewAt H z.H_pos hp (by rw [Array.length_toList])

/-- **The state after `s` operations** of any policy, on every tape. -/
theorem frameAt_all (K e a c S : ℕ) (A : List ℤ) (fit : Fit A.length S) (bits : List Bool) {π : Policy} (hπ : π.Valid A.length) (s : ℕ) (H : Keeps leaf low high (envAt A.length S a c (buildS A).val.own bits) Tl Tm Th) :
    let V := service (indexQ (epochQ leaf low high) K e a c S); let r := V.reach π s (V.start bits A).val []
    FileSize A.length (arrayRun A r.2) r.1.1 ∧ FrameAt Tl Tm Th (envAt A.length S a c (buildS A).val.own bits) (capU K e A.length S) (capA K e A.length S) r.1.1.slots r.1.2 := by
  intro V r
  have hA : 0 < A.length := by have := fit.two; have := fit.le; omega
  have z := sized fit
  have inv := (buildS_spec A).1
  have st : (V.start bits A).val = (fileRun (buildS A).val [], (indexQ (epochQ leaf low high) K e a c S).stateAt bits A []) := by
    simp only [V, service, val_bind, val_pure, size_keys]; rfl
  obtain ⟨h1, h2⟩ := reach_spec (indexQ (epochQ leaf low high) K e a c S) bits A hπ s [] [] _ st (by simp) r rfl
  rw [List.nil_append] at h1 h2
  obtain ⟨f1, f2, f3⟩ := file_run A r.2 h2
  have la := length_arrayRun A r.2
  have fs := file_size (by rw [la]; exact hA) f1
  rw [la] at fs
  rw [h1]
  refine ⟨fs, ?_⟩
  have := frameAt_run (K := K) (e := e) (a := a) (c := c) (S' := S) H z.H_pos (filePhases (buildS A).val r.2) inv.holds.proper
    (by change 2 * (buildS A).val.own.toList.length = _; rw [Array.length_toList]) f2 (frameAt_new K e a c bits z inv.holds.proper H)
  rw [f3] at this
  exact this

/-- **Every moment between two events of the next assignment** `A[p] := v`.  `R` is the file after the assignment with the list of its events, `zs` the events that the index has got. -/
theorem frameAt_events (K e a c S : ℕ) (A : List ℤ) (fit : Fit A.length S) (bits : List Bool) {π : Policy} (hπ : π.Valid A.length) (s : ℕ) {p : ℕ} (hp : p < A.length) (v : ℤ) (H : Keeps leaf low high (envAt A.length S a c (buildS A).val.own bits) Tl Tm Th) :
    let V := service (indexQ (epochQ leaf low high) K e a c S); let r := V.reach π s (V.start bits A).val []; let R := (assignS r.1.1 p v).val
    FileSize A.length (arrayRun A (r.2 ++ [(p, v)])) R.1 ∧ (∀ z ∈ R.2, z.slot ≤ 12 * A.length ∧ z.idx < A.length) ∧
      ∀ zs, zs <+: R.2 → ∃ f, Proper A.length f ∧ FrameAt Tl Tm Th (envAt A.length S a c (buildS A).val.own bits) (capU K e A.length S) (capA K e A.length S) f ((indexQ (epochQ leaf low high) K e a c S).pushS r.1.2 zs).val := by
  intro V r R
  have hA : 0 < A.length := by have := fit.two; have := fit.le; omega
  have z := sized fit
  have inv := (buildS_spec A).1
  have st : (V.start bits A).val = (fileRun (buildS A).val [], (indexQ (epochQ leaf low high) K e a c S).stateAt bits A []) := by
    simp only [V, service, val_bind, val_pure, size_keys]; rfl
  obtain ⟨h1, h2⟩ := reach_spec (indexQ (epochQ leaf low high) K e a c S) bits A hπ s [] [] _ st (by simp) r rfl
  rw [List.nil_append] at h1 h2
  have h2' : ∀ x ∈ r.2 ++ [(p, v)], x.1 < A.length := fun x hx => (List.mem_append.1 hx).elim (h2 x) fun h => by rw [List.mem_singleton.1 h]; exact hp
  obtain ⟨f1, f2, f3⟩ := file_run A r.2 h2
  obtain ⟨g1, g2, -⟩ := file_run A (r.2 ++ [(p, v)]) h2'
  have e1 : r.1.1 = fileRun (buildS A).val r.2 := by rw [h1]
  have eR : fileRun (buildS A).val (r.2 ++ [(p, v)]) = R.1 := by simp only [R, e1, fileRun, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have eP : filePhases (buildS A).val (r.2 ++ [(p, v)]) = filePhases (buildS A).val r.2 ++ R.2 := by simp only [R, e1, filePhases_append, filePhases, List.append_nil]
  rw [eP] at g2
  have leg := Odds.Legal.right g2
  rw [f3, ← e1] at leg
  have la := length_arrayRun A (r.2 ++ [(p, v)])
  have fs := file_size (by rw [la]; exact hA) g1
  rw [la, eR] at fs
  have lr := length_arrayRun A r.2
  have pr : Proper A.length r.1.1.slots := by rw [e1, ← lr]; exact f1.holds.proper
  have len : r.1.1.slots.length = Gap.slotN A.length := by rw [e1, f1.length_slots, lr]
  have fr := (frameAt_all K e a c S A fit bits hπ s H).2
  refine ⟨fs, legal_small (by rw [len]; exact Gap.slotN_le' (show 1 ≤ A.length from hA)) R.2 pr le_rfl leg, fun zs hz => ?_⟩
  obtain ⟨ws, hw⟩ := hz
  rw [← hw] at leg
  have := (Odds.Legal.left leg).proper pr zs.length
  rw [List.take_length] at this
  refine ⟨_, this, frameAt_run H z.H_pos zs pr ?_ (Odds.Legal.left leg) fr⟩
  have : (buildS A).val.own.size = (buildS A).val.slots.length := (Array.length_toList ..).symm
  rw [len, this, inv.length_slots]

end All

end RangeLIS.PaperText.Below.Trade
