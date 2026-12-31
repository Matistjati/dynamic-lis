import RangeLIS.PaperText.FSmallEpoch

/-!
# The size of the numbers in an epoch and in the whole state, for structures that get points with even doubled slots

The same as in `FSmallEpoch.lean`; only the condition for the structure of an outer rectangle is weaker (`TermsE`): at the start its points have even slots in the doubled grid, so that slots can be halved.  `entry_sub`: they are points of the grid.
* `epochS_newE`, `epochS_pushE`: an epoch, and one event.  **`frame_allE`**: after any number of operations.  **`frame_eventsE`**: after every single event of the next assignment.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.All
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame WaveLIS
open scoped RangeLIS.BelowHalf.Scale
open RangeLIS.BelowHalf.Scale (side)

/-- **What is asked of the structures of the outer rectangles**: a condition `T k` for a state after at most `k` events. -/
structure TermsE (O : TermOps) (env : Env) (T : ℕ → O.State → Prop) : Prop where
  more : ∀ {k k' : ℕ} {s : O.State}, k ≤ k' → T k s → T k' s
  new : ∀ {e : Entry}, Seated env e → (∀ z ∈ e.pts, 2 ∣ z.1) → T 0 (O.build env e).val
  push : ∀ {k : ℕ} {s : O.State} {z : Pt} (up : Bool), k + 1 ≤ env.E → OnGrid env z → T k s → T (k + 1) (O.edit env s z up).val

/-! ### An epoch -/

/-- The points of an outer rectangle are points of the grid. -/
theorem entry_sub {env : Env} (hB : 2 ≤ env.B) (hS : 0 < env.S) {Z : List Pt} (hs : Sorted Z) (hZ : ∀ z ∈ Z, OnGrid env z) (hn : Z.length ≤ env.n) {e : Entry}
    (he : e ∈ (partS env.B env.S env.P (2 * env.n + 1) 0 (2 * env.n) 0 Z).val.1.entries) : ∀ z ∈ e.pts, z ∈ Z := by
  have full : band Z 0 (2 * env.n) = Z := List.filter_eq_self.2 fun z hz => decide_eq_true (hZ z hz).2
  have sp := partS_spec (B := env.B) (S := env.S) (P := env.P) hB hS hs (x₀ := 0) (x₁ := env.X) (by positivity) (fun z hz => (hZ z hz).1) hn (2 * env.n + 1) 0 (2 * env.n) 0 (by positivity) (by omega)
  rw [full] at sp
  intro z hz
  rw [(sp.entry e he).pts] at hz
  exact (mem_band.1 hz).1

section Epoch
variable {O : TermOps} {env : Env} {T : ℕ → O.State → Prop} {k : ℕ}

variable (H : TermsE O env T)
include H

theorem epochS_newE (hB : 2 ≤ env.B) (hS : 0 < env.S) {Z : List Pt} (hs : Sorted Z) (hZ : ∀ z ∈ Z, OnGrid env z) (hn : Z.length ≤ env.n) (even : ∀ z ∈ Z, 2 ∣ z.1) : EpochK env T 0 ((epochOps O).opn env Z).val := by
  have p := part_new hB hS hs hZ hn
  have l := (listS_spec (partS env.B env.S env.P (2 * env.n + 1) 0 (2 * env.n) 0 Z).val.1 []).1
  rw [List.append_nil] at l
  simp only [epochOps, val_bind, val_pure, val_traverseL, val_toArrayL, l]
  refine ⟨p, fun i s h => ?_⟩
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map] at h
  cases he : (partS env.B env.S env.P (2 * env.n + 1) 0 (2 * env.n) 0 Z).val.1.entries[i]? with
  | none => rw [he] at h; simp at h
  | some e =>
    rw [he] at h
    obtain rfl : _ = s := by simpa using h
    exact H.new (p.entries e (List.mem_of_getElem? he)) fun z hz => even z (entry_sub hB hS hs hZ hn (List.mem_of_getElem? he) z hz)

/-- The rectangles of a list with different numbers get one event each. -/
theorem editAll_allE (hk : k + 1 ≤ env.E) {z : Pt} (hz : OnGrid env z) (up : Bool) : ∀ (es : List Entry) (A : Array (Option O.State)), (es.map Entry.id).Nodup →
    (∀ (i : ℕ) s, A.getD i none = some s → T (k + 1) s ∧ (i ∈ es.map Entry.id → T k s)) → ∀ (i : ℕ) s, (editAll O env z up es A).val.getD i none = some s → T (k + 1) s
  | [], A, _, h => fun i s e => (h i s e).1
  | e :: es, A, nd, h => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    rw [editAll]
    simp only [val_bind]
    cases ha : A.getD e.id none with
    | none => exact editAll_allE hk hz up es A n2 fun i s q => ⟨(h i s q).1, fun m => (h i s q).2 (List.mem_cons_of_mem _ m)⟩
    | some s =>
      simp only [val_bind, val_writeA]
      have new := H.push up hk hz ((h _ s ha).2 (by simp))
      refine editAll_allE hk hz up es (A.setIfInBounds e.id (some (O.edit env s z up).val)) n2 fun i s' q => ?_
      by_cases hi : e.id = i
      · subst hi
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, if_pos rfl] at q
        split_ifs at q
        · obtain rfl : _ = s' := by simpa using q
          exact ⟨new, fun m => absurd m n1⟩
        · simp at q
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, if_neg hi, ← Array.getD_eq_getD_getElem?] at q
        exact ⟨(h i s' q).1, fun m => (h i s' q).2 (List.mem_cons_of_mem _ m)⟩

theorem epochS_pushE (hk : k + 1 ≤ env.E) {z : Pt} (hz : OnGrid env z) (up : Bool) {G : (epochOps O).State} (h : EpochK env T k G) : EpochK env T (k + 1) ((epochOps O).push env G z up).val := by
  obtain ⟨Z, Q, sp⟩ := h.part.shape
  have i := (incidentS_spec sp z.2 (Account.heights_lt env.n)).1
  have nd : ((incidentS z.2 G.part).val.map Entry.id).Nodup := by
    rw [i]
    exact (List.filter_sublist.map Entry.id).nodup (by rw [h.part.nums]; exact List.nodup_range')
  exact ⟨h.part, editAll_allE H hk hz up (incidentS z.2 G.part).val G.terms nd fun i s q => ⟨H.more (Nat.le_succ k) (h.terms i s q), fun _ => h.terms i s q⟩⟩

end Epoch

/-! ### The frame -/

section Frame
variable {O : TermOps} {n Y : ℕ} {ws : List ℕ} {T : ℕ → O.State → Prop} (H : TermsE O (Env.std n (side n) Y ws) T)
include H

theorem epochS_renewE {M : Array (Option ℕ)} (hM : Proper n M.toList) (hl : 2 * M.toList.length = Y) : EpochK (Env.std n (side n) Y ws) T 0 (renewS (epochOps O) (Env.std n (side n) Y ws) M).val := by
  have R2 := Scale.two_le_side n
  have e : (renewS (epochOps O) (Env.std n (side n) Y ws) M).val = ((epochOps O).opn (Env.std n (side n) Y ws) (gridOf M.toList)).val := by simp only [renewS, val_bind, (pointsS_spec M).1]
  rw [e]
  refine epochS_newE H (by change 2 ≤ 256; norm_num) (by change 0 < W⟮side n⟯; positivity) (gridOf_sorted _) (fun z hz => ?_) ((length_gridOf _).trans_le hM.length_le) fun z hz => by obtain ⟨k, q, -, rfl⟩ := BelowHalf.mem_gridOf.1 hz; exact ⟨k + 1, by ring⟩
  obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := gridOf_bounds hM z hz
  have w : wide M.toList = Y := by unfold wide; exact_mod_cast hl
  rw [w] at a2
  exact ⟨⟨by omega, a2⟩, by omega, a4⟩

theorem frameS_pushE {U : ℕ} {f : Slots} (hf : Proper n f) (hl : 2 * f.length = Y) {F : Frame (epochOps O).State} (h : FrameK (Env.std n (side n) Y ws) T U f F) {z : Phase} (hz : z.Ok n f) :
    FrameK (Env.std n (side n) Y ws) T U (Phase.act f z) (pushF (epochOps O) F z).val := by
  have m : (mirS F.mirror z).val.toList = Phase.act f z := by rw [(mirS_spec _ _).1, h.mirror]
  have fresh := epochS_renewE H (M := (mirS F.mirror z).val) (by rw [m]; exact hf.act hz) (by rw [m]; simpa [Phase.act] using hl)
  refine ⟨h.tame.push z, ?_, ?_⟩
  · simp only [pushF, val_bind]
    cases F.live with
    | none => exact m
    | some x =>
      simp only [val_bind]
      cases (Guard.meterS (F.credit + F.U) ((epochOps O).push F.env x z.head z.fill)).val with
      | none => exact m
      | some r => simp only [val_ite]; split_ifs <;> exact m
  · intro y hy
    cases hx : F.live with
    | none => simp [pushF, hx, Frame.off] at hy
    | some x =>
      have grow := epochS_pushE H (h.tame.env_eq ▸ h.tame.age : F.age + 1 ≤ (Env.std n (side n) Y ws).E) (on_grid (ws := ws) hf hl hz) z.fill (h.live x hx)
      simp only [pushF, hx, val_bind] at hy ⊢
      cases hr : (Guard.meterS (F.credit + F.U) ((epochOps O).push F.env x z.head z.fill)).val with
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

theorem frameS_runE {K e a c U : ℕ} : ∀ (zs : List Phase) {f : Slots} {F : Frame (epochOps O).State}, Proper n f → 2 * f.length = Y → Legal n f zs → FrameK (Env.std n (side n) Y ws) T U f F →
    FrameK (Env.std n (side n) Y ws) T U (after f zs) ((index (epochOps O) K e a c).pushS F zs).val
  | [], f, F, _, _, _, h => h
  | z :: zs, f, F, hf, hl, hz, h => frameS_runE zs (hf.act hz.1) (by simpa [Phase.act] using hl) hz.2 (frameS_pushE H hf hl h hz.1)

end Frame

theorem frameS_newE {O : TermOps} (K e a c : ℕ) (bits : List Bool) {n : ℕ} {own : Array (Option ℕ)} (hp : Proper n own.toList) {T : ℕ → O.State → Prop}
    (H : TermsE O (Env.std n (side n) (2 * own.size) (Odds.drawS a c n bits).val) T) :
    FrameK (Env.std n (side n) (2 * own.size) (Odds.drawS a c n bits).val) T (cap K e n) own.toList (startF (epochOps O) K e a c bits n own).val := by
  have t := start_tame (epochOps O) K e a c bits n own
  rw [start_val] at t ⊢
  refine ⟨t, rfl, fun x hx => ?_⟩
  simp only [Guard.stopS_val] at hx
  split_ifs at hx
  obtain rfl : _ = x := by simpa using hx
  exact epochS_renewE H hp (by rw [Array.length_toList])

/-- **The sizes of the whole state**, after `s` operations of any policy, on every tape. -/
theorem frame_allE {O : TermOps} (K e a c : ℕ) (A : List ℤ) (hA : 0 < A.length) (bits : List Bool) {π : Policy} (hπ : π.Valid A.length) (s : ℕ) :
    let env := Env.std A.length (side A.length) (2 * (buildS A).val.own.size) (Odds.drawS a c A.length bits).val
    ∀ {T : ℕ → O.State → Prop}, TermsE O env T → let S := service (index (epochOps O) K e a c); let r := S.reach π s (S.start bits A).val []
      FileSize A.length (arrayRun A r.2) r.1.1 ∧ FrameK env T (cap K e A.length) r.1.1.slots r.1.2 := by
  intro env T H S r
  have inv := (buildS_spec A).1
  have st : (S.start bits A).val = (fileRun (buildS A).val [], (index (epochOps O) K e a c).stateAt bits A []) := by
    simp only [S, service, val_bind, val_pure, size_keys]; rfl
  obtain ⟨h1, h2⟩ := reach_spec (index (epochOps O) K e a c) bits A hπ s [] [] _ st (by simp) r rfl
  rw [List.nil_append] at h1 h2
  obtain ⟨f1, f2, f3⟩ := file_run A r.2 h2
  have la := length_arrayRun A r.2
  have fs := file_size (by rw [la]; exact hA) f1
  rw [la] at fs
  rw [h1]
  refine ⟨fs, ?_⟩
  have := frameS_runE H (K := K) (e := e) (a := a) (c := c) (filePhases (buildS A).val r.2) inv.holds.proper
    (by change 2 * (buildS A).val.own.toList.length = _; rw [Array.length_toList]) f2 (frameS_newE K e a c bits inv.holds.proper H)
  rw [f3] at this
  exact this

/-- **Every moment between two events of the next assignment** `A[p] := v`, after `s` operations.  `R` is the file after the assignment with the list of its events, `zs` the events that the index has got.  The stopping rule is a part of an event (`pushF`), also the start of a new epoch. -/
theorem frame_eventsE {O : TermOps} (K e a c : ℕ) (A : List ℤ) (hA : 0 < A.length) (bits : List Bool) {π : Policy} (hπ : π.Valid A.length) (s : ℕ) {p : ℕ} (hp : p < A.length) (v : ℤ) :
    let env := Env.std A.length (side A.length) (2 * (buildS A).val.own.size) (Odds.drawS a c A.length bits).val
    ∀ {T : ℕ → O.State → Prop}, TermsE O env T → let S := service (index (epochOps O) K e a c); let r := S.reach π s (S.start bits A).val []; let R := (assignS r.1.1 p v).val
      FileSize A.length (arrayRun A (r.2 ++ [(p, v)])) R.1 ∧ (∀ z ∈ R.2, z.slot ≤ 12 * A.length ∧ z.idx < A.length) ∧
        ∀ zs, zs <+: R.2 → ∃ f, Proper A.length f ∧ FrameK env T (cap K e A.length) f ((index (epochOps O) K e a c).pushS r.1.2 zs).val := by
  intro env T H S r R
  have inv := (buildS_spec A).1
  have st : (S.start bits A).val = (fileRun (buildS A).val [], (index (epochOps O) K e a c).stateAt bits A []) := by
    simp only [S, service, val_bind, val_pure, size_keys]; rfl
  obtain ⟨h1, h2⟩ := reach_spec (index (epochOps O) K e a c) bits A hπ s [] [] _ st (by simp) r rfl
  rw [List.nil_append] at h1 h2
  have h2' : ∀ x ∈ r.2 ++ [(p, v)], x.1 < A.length := fun x hx => (List.mem_append.1 hx).elim (h2 x) fun h => by rw [List.mem_singleton.1 h]; exact hp
  obtain ⟨f1, f2, f3⟩ := file_run A r.2 h2
  obtain ⟨g1, g2, -⟩ := file_run A (r.2 ++ [(p, v)]) h2'
  have e1 : r.1.1 = fileRun (buildS A).val r.2 := by rw [h1]
  have eR : fileRun (buildS A).val (r.2 ++ [(p, v)]) = R.1 := by
    simp only [R, e1, fileRun, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have eP : filePhases (buildS A).val (r.2 ++ [(p, v)]) = filePhases (buildS A).val r.2 ++ R.2 := by
    simp only [R, e1, filePhases_append, filePhases, List.append_nil]
  rw [eP] at g2
  have leg := Odds.Legal.right g2
  rw [f3, ← e1] at leg
  have la := length_arrayRun A (r.2 ++ [(p, v)])
  have fs := file_size (by rw [la]; exact hA) g1
  rw [la, eR] at fs
  have lr := length_arrayRun A r.2
  have pr : Proper A.length r.1.1.slots := by rw [e1, ← lr]; exact f1.holds.proper
  have len : r.1.1.slots.length = Gap.slotN A.length := by rw [e1, f1.length_slots, lr]
  have fr := (frame_allE K e a c A hA bits hπ s H).2
  refine ⟨fs, legal_small (by rw [len]; exact Gap.slotN_le' (show 1 ≤ A.length from hA)) R.2 pr le_rfl leg, fun zs hz => ?_⟩
  obtain ⟨ws, hw⟩ := hz
  rw [← hw] at leg
  have := (Odds.Legal.left leg).proper pr zs.length
  rw [List.take_length] at this
  refine ⟨_, this, frameS_runE H zs pr ?_ (Odds.Legal.left leg) fr⟩
  have : (buildS A).val.own.size = (buildS A).val.slots.length := (Array.length_toList ..).symm
  rw [len, this, inv.length_slots]

end RangeLIS.PaperText.Below.All
