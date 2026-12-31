import RangeLIS.Curve.ETopPoints

/-!
# The whole structure, part 3: one event on a good tape

**Paper:** a statement of the longer text (`thm:main`), `sec:epochs`.

`Tracks cap W F D m`: after `D` events and `m` payments the frame `F` is where the true history `W` says: same slots, the group is the root of the epoch `D / E` after `D % E` events, and the accounts are exact (`usedC`, `totalC`).
**`push_good`**: this stays true through one event, also when a new epoch begins, if the budget covers it.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Top

open Steps
open RangeLIS.BelowHalf (Phase Slots mirS mirS_spec)
open RangeLIS.BelowHalf.Guard (stopS meterS meterS_spec)
open RangeLIS.PaperText.Below (InGrid ptsAt runEv)
open RangeLIS.PaperText.Below.Whole (toEv run_grid)
open RangeLIS.Curve.Ind

theorem meterS_ok {α : Type} {k : ℕ} {m : Steps α} (h : m.cost ≤ k) : (meterS k m).val = some (m.val, m.cost) := by
  rw [(meterS_spec k m).1, if_pos h]

/-! ### The accounts -/

section accounts
variable (A : Maker) (W : Truth) (E : ℕ)

/-- The build of the epoch `k`, with the walk through the slots. -/
noncomputable def buildC (k : ℕ) : ℕ := W.X + 1 + (A.birth W.seed (rootScript A W E k).I (rootScript A W E k).Z).cost
/-- The event `t + 1` of the history. -/
noncomputable def eventC (t : ℕ) : ℕ := (rootScript A W E (t / E)).price W.seed (t % E)
/-- The steps of the present epoch after `D` events. -/
noncomputable def usedC (D : ℕ) : ℕ := buildC A W E (D / E) + ∑ i ∈ Finset.range (D % E), (rootScript A W E (D / E)).price W.seed i
/-- All steps after `D` events. -/
noncomputable def totalC (D : ℕ) : ℕ := ∑ k ∈ Finset.range (D / E + 1), buildC A W E k + ∑ t ∈ Finset.range D, eventC A W E t

variable {E} {D : ℕ}

theorem next_in (h : D % E + 1 < E) : (D + 1) / E = D / E ∧ (D + 1) % E = D % E + 1 := by
  have e := Nat.div_add_mod D E
  exact (Nat.div_mod_unique (by omega)).2 ⟨by omega, h⟩

theorem next_out (hE : 1 ≤ E) (h : ¬ D % E + 1 < E) : (D + 1) / E = D / E + 1 ∧ (D + 1) % E = 0 ∧ (D / E + 1) * E = D + 1 := by
  have e := Nat.div_add_mod D E
  have l := Nat.mod_lt D hE
  have e' : (D / E + 1) * E = D + 1 := by rw [Nat.succ_mul, Nat.mul_comm]; omega
  obtain ⟨a, b⟩ := (Nat.div_mod_unique (a := D + 1) (b := E) (c := 0) (d := D / E + 1) (by omega)).2 ⟨by rw [Nat.mul_comm]; omega, by omega⟩
  exact ⟨a, b, e'⟩

theorem used_in (h : D % E + 1 < E) : usedC A W E (D + 1) = usedC A W E D + eventC A W E D := by
  obtain ⟨e1, e2⟩ := next_in h
  unfold usedC eventC; rw [e1, e2, Finset.sum_range_succ, Nat.add_assoc]

theorem total_in (h : D % E + 1 < E) : totalC A W E (D + 1) = totalC A W E D + eventC A W E D := by
  unfold totalC; rw [(next_in h).1, Finset.sum_range_succ _ D, Nat.add_assoc]

theorem used_out (hE : 1 ≤ E) (h : ¬ D % E + 1 < E) : usedC A W E (D + 1) = buildC A W E (D / E + 1) := by
  obtain ⟨e1, e2, -⟩ := next_out hE h
  unfold usedC; rw [e1, e2, Finset.sum_range_zero, Nat.add_zero]

theorem total_out (hE : 1 ≤ E) (h : ¬ D % E + 1 < E) : totalC A W E (D + 1) = totalC A W E D + eventC A W E D + buildC A W E (D / E + 1) := by
  unfold totalC; rw [(next_out hE h).1, Finset.sum_range_succ _ D, Finset.sum_range_succ _ (D / E + 1)]; omega

/-- What the epoch has used, with the next event, is at most what the whole epoch uses. -/
theorem used_le (hE : 1 ≤ E) : usedC A W E D + eventC A W E D ≤ buildC A W E (D / E) + ∑ i ∈ Finset.range E, (rootScript A W E (D / E)).price W.seed i := by
  unfold usedC eventC
  rw [Nat.add_assoc, ← Finset.sum_range_succ]
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Nat.mod_lt D hE))) _

end accounts

/-! ### The program of one event -/

variable {A : Maker} {F : Frame A} {s : A.State} {z : Phase}

theorem push_in (hl : F.live = some s) (h1 : (A.act noLent s (F.date + 1) (.event (toEv (PaperText.E.ev z)))).cost ≤ min F.credit (F.cap.V - F.used)) (h2 : F.age + 1 < F.cap.E) :
    let R := A.act noLent s (F.date + 1) (.event (toEv (PaperText.E.ev z)))
    (pushT F z).val = ⟨F.sd, F.cap, (mirS F.mirror z).val, F.date + 1, F.age + 1, F.used + R.cost, F.credit - R.cost, some R.val⟩ := by
  simp only [pushT, val_bind, hl, meterS_ok h1, h2, if_true, val_pure]

theorem push_out (hl : F.live = some s) (h1 : (A.act noLent s (F.date + 1) (.event (toEv (PaperText.E.ev z)))).cost ≤ min F.credit (F.cap.V - F.used)) (h2 : ¬ F.age + 1 < F.cap.E)
    (h3 : (openT A F.sd (mirS F.mirror z).val (F.date + 1)).cost ≤ min (F.credit - (A.act noLent s (F.date + 1) (.event (toEv (PaperText.E.ev z)))).cost) F.cap.V) :
    let R := A.act noLent s (F.date + 1) (.event (toEv (PaperText.E.ev z)))
    let O := openT A F.sd (mirS F.mirror z).val (F.date + 1)
    (pushT F z).val = ⟨F.sd, F.cap, (mirS F.mirror z).val, F.date + 1, 0, O.cost, F.credit - R.cost - O.cost, some O.val⟩ := by
  simp only [pushT, val_bind, hl, meterS_ok h1, h2, if_false, meterS_ok h3, val_pure]

/-- The mirror follows the slots, on every tape. -/
theorem push_mirror (F : Frame A) (z : Phase) : (pushT F z).val.mirror = (mirS F.mirror z).val := by
  simp only [pushT, val_bind]
  cases F.live with
  | none => rfl
  | some s =>
    simp only [val_bind]
    split
    · rfl
    · split_ifs
      · rfl
      · simp only [val_bind]
        split <;> rfl

/-! ### The invariant -/

/-- **The frame follows the true history**: `D` events, `m` payments. -/
structure Tracks (cap : Caps) (W : Truth) (F : Frame A) (D m : ℕ) : Prop where
  sd : F.sd = W.seed
  caps : F.cap = cap
  shown : Shown F.mirror.toList (ptsAt W.X W.n W.P W.es false D)
  size : F.mirror.size = W.X
  date : F.date = D
  age : F.age = D % cap.E
  live : F.live = some ((rootScript A W cap.E (D / cap.E)).play W.seed (D % cap.E))
  used : F.used = usedC A W cap.E D
  credit : F.credit + totalC A W cap.E D = cap.V + m * cap.U

theorem Tracks.pay {cap : Caps} {W : Truth} {D m : ℕ} (h : Tracks cap W F D m) : Tracks cap W F.pay D (m + 1) :=
  ⟨h.sd, h.caps, h.shown, h.size, h.date, h.age, h.live, h.used, by
    have := h.credit
    have e : F.pay.credit = F.credit + cap.U := by unfold Frame.pay; rw [h.caps]
    rw [e, Nat.succ_mul]; omega⟩

/-- The commands of an epoch are the events of the history. -/
theorem script_cmd (A : Maker) {W : Truth} {E D : ℕ} (hE : 1 ≤ E) {v : PaperText.Below.Ev} (hv : W.es[D]? = some v) : (rootScript A W E (D / E)).cs[D % E]? = some (D + 1, .event v) := by
  have e := Nat.div_add_mod D E
  have l := Nat.mod_lt D hE
  rw [Nat.mul_comm] at e
  show (List.map _ _)[D % E]? = _
  rw [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_take, if_pos l, List.getElem?_drop, e, hv]
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
  omega

theorem grid_at {W : Truth} {b : ℕ} (hW : W.Ok b) (D : ℕ) : InGrid W.X W.n (ptsAt W.X W.n W.P W.es false D) :=
  run_grid hW.inside.1 fun e he => by
    obtain ⟨h1, h2, h3, h4⟩ := hW.inside.2 e (List.mem_of_mem_take he)
    exact ⟨by omega, h2, by omega, h4⟩

theorem pts_next {W : Truth} {D : ℕ} {v : PaperText.Below.Ev} (hv : W.es[D]? = some v) : ptsAt W.X W.n W.P W.es false (D + 1) = v.app (ptsAt W.X W.n W.P W.es false D) := by
  have e : W.es.take (D + 1) = W.es.take D ++ [v] := by rw [List.take_add_one, hv]; rfl
  show runEv W.P (W.es.take (D + 1)) = v.app (runEv W.P (W.es.take D))
  rw [e, PaperText.Below.runEv_append]; rfl

/-- **One event.** -/
theorem push_good {cap : Caps} {W : Truth} {b N D m : ℕ} (hW : W.Ok b) (hE : 1 ≤ cap.E) (hN : (N + 1) * cap.E ≤ W.es.length)
    (epo : ∀ k ≤ N, buildC A W cap.E k + ∑ i ∈ Finset.range cap.E, (rootScript A W cap.E k).price W.seed i ≤ cap.V)
    (h : Tracks cap W F D m) (hz : z.Ok W.n F.mirror.toList) (hv : W.es[D]? = some (toEv (PaperText.E.ev z))) (hD : (D + 1) / cap.E ≤ N) (room : totalC A W cap.E (D + 1) ≤ cap.V + m * cap.U) :
    Tracks cap W (pushT F z).val (D + 1) m := by
  obtain ⟨sd, hc, sh, sz, da, ag, li, us, cr⟩ := h
  have cmd := script_cmd A hE hv
  have hD' : D / cap.E ≤ N := (Nat.div_le_div_right (Nat.le_succ D)).trans hD
  -- the event is the next command of the epoch
  have act : A.act noLent ((rootScript A W cap.E (D / cap.E)).play W.seed (D % cap.E)) (F.date + 1) (.event (toEv (PaperText.E.ev z))) =
      A.act ((rootScript A W cap.E (D / cap.E)).Q (D % cap.E + 1)) ((rootScript A W cap.E (D / cap.E)).play W.seed (D % cap.E)) (D + 1) (.event (toEv (PaperText.E.ev z))) := by rw [da]; rfl
  have cost : (A.act noLent ((rootScript A W cap.E (D / cap.E)).play W.seed (D % cap.E)) (F.date + 1) (.event (toEv (PaperText.E.ev z)))).cost = eventC A W cap.E D := by
    rw [act]; unfold eventC Script.price; rw [cmd]
  have val : (A.act noLent ((rootScript A W cap.E (D / cap.E)).play W.seed (D % cap.E)) (F.date + 1) (.event (toEv (PaperText.E.ev z)))).val =
      (rootScript A W cap.E (D / cap.E)).play W.seed (D % cap.E + 1) := by
    rw [act, Script.play, cmd]
  have ep := (used_le A W (D := D) hE).trans (epo _ hD')
  have sh' : Shown (mirS F.mirror z).val.toList (ptsAt W.X W.n W.P W.es false (D + 1)) := by
    rw [(mirS_spec _ _).1, pts_next hv]; exact shown_act sh hz
  have sz' : (mirS F.mirror z).val.size = W.X := by
    rw [← Array.length_toList, (mirS_spec _ _).1]; unfold Phase.act; rw [List.length_set, Array.length_toList, sz]
  by_cases c : D % cap.E + 1 < cap.E
  · have t := total_in A W c
    obtain ⟨n1, n2⟩ := next_in c
    rw [push_in li (by rw [cost, hc, us]; exact le_min (by omega) (by omega)) (by rw [ag, hc]; exact c), cost, val]
    exact ⟨sd, hc, sh', sz', by rw [da], by rw [n2, ag], by rw [n1, n2], by rw [used_in A W c, us], by dsimp only; omega⟩
  · have t := total_out A W hE c
    obtain ⟨n1, n2, n3⟩ := next_out hE c
    have hk : (D / cap.E + 1 + 1) * cap.E ≤ W.es.length := (Nat.mul_le_mul_right _ (by omega)).trans hN
    obtain ⟨o1, o2⟩ := openT_spec A hW hk (M := (mirS F.mirror z).val) (by rw [n3]; exact sh') (by rw [n3]; exact grid_at hW _)
    rw [n3, sz'] at o2
    rw [n3] at o1
    have ob : (openT A W.seed (mirS F.mirror z).val (D + 1)).cost = buildC A W cap.E (D / cap.E + 1) := o2
    have ep' := epo (D / cap.E + 1) (by omega)
    rw [push_out li (by rw [cost, hc, us]; exact le_min (by omega) (by omega)) (by rw [ag, hc]; exact c) (by rw [cost, hc, sd, da, ob]; exact le_min (by omega) (by omega)), cost, sd, da, ob, o1]
    exact ⟨rfl, hc, sh', sz', rfl, n2.symm, by rw [n1, n2]; rfl, by rw [used_out A W hE c], by dsimp only; omega⟩

end RangeLIS.Curve.Top
