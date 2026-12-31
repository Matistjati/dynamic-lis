import RangeLIS.Curve.ETopPush
import RangeLIS.Curve.ETopTape

/-!
# The whole structure, part 4: an assignment, the start and a query on a good tape

**Paper:** a statement of the longer text (`thm:main`), `sec:epochs`.

`pushes_good`: all events of an assignment; `start_good`: preprocessing; **`read_good`**: a query reads the door of the present epoch.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Top

open Steps
open RangeLIS.BelowHalf (Phase Slots Legal after mirS mirS_spec)
open RangeLIS.BelowHalf.Frame (cellsS cellsS_spec)
open RangeLIS.BelowHalf.Guard (stopS meterS stopS_enough)
open RangeLIS.PaperText.Below (ptsAt)
open RangeLIS.PaperText.Below.Whole (toEv)
open RangeLIS.Curve.Ind

variable {A : Maker} {cap : Caps} {W : Truth}

/-- The accounts only grow. -/
theorem total_mono (A : Maker) (W : Truth) (E : ℕ) {D D' : ℕ} (h : D ≤ D') : totalC A W E D ≤ totalC A W E D' :=
  Nat.add_le_add (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Nat.succ_le_succ (Nat.div_le_div_right h)))) (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h))

/-- What is true of one history and one choice of the limits: enough events for `N + 1` epochs, and no epoch is over the limit. -/
structure Room (A : Maker) (cap : Caps) (W : Truth) (b N : ℕ) : Prop where
  ok : W.Ok b
  E : 1 ≤ cap.E
  full : (N + 1) * cap.E ≤ W.es.length
  epoch : ∀ k ≤ N, buildC A W cap.E k + ∑ i ∈ Finset.range cap.E, (rootScript A W cap.E k).price W.seed i ≤ cap.V

theorem pushes_mirror (zs : List Phase) : ∀ F : Frame A, (pushesT F zs).val.mirror.toList = after F.mirror.toList zs := by
  induction zs with
  | nil => intro F; rfl
  | cons z zs ih =>
    intro F
    have e : (pushesT F (z :: zs)).val = (pushesT (pushT F z).val zs).val := by simp only [pushesT, val_bind]
    rw [e, ih, push_mirror, (mirS_spec _ _).1]; rfl

/-- **The events of an assignment.** -/
theorem pushes_good {b N m : ℕ} (R : Room A cap W b N) : ∀ (zs : List Phase) {F : Frame A} {D : ℕ}, Tracks cap W F D m → Legal W.n F.mirror.toList zs →
    (∃ rest, W.es.drop D = zs.map (fun z => toEv (PaperText.E.ev z)) ++ rest) → (D + zs.length) / cap.E ≤ N → totalC A W cap.E (D + zs.length) ≤ cap.V + m * cap.U →
    Tracks cap W (pushesT F zs).val (D + zs.length) m
  | [], _, _, h, _, _, _, _ => h
  | z :: zs, F, D, h, hl, ⟨rest, he⟩, hD, room => by
    have e : (pushesT F (z :: zs)).val = (pushesT (pushT F z).val zs).val := by simp only [pushesT, val_bind]
    have len : D + (z :: zs).length = D + 1 + zs.length := by rw [List.length_cons]; omega
    rw [len] at hD room ⊢
    rw [List.map_cons, List.cons_append] at he
    have hv : W.es[D]? = some (toEv (PaperText.E.ev z)) := by
      have := congrArg (fun l => l[0]?) he
      simpa using this
    have hd : W.es.drop (D + 1) = zs.map (fun z => toEv (PaperText.E.ev z)) ++ rest := by
      rw [← List.drop_drop, he]; rfl
    have g := push_good R.ok R.E R.full R.epoch h hl.1 hv ((Nat.div_le_div_right (Nat.le_add_right _ _)).trans hD) ((total_mono A W cap.E (Nat.le_add_right _ _)).trans room)
    rw [e]
    exact pushes_good R zs g (by rw [push_mirror, (mirS_spec _ _).1]; exact hl.2) ⟨rest, hd⟩ hD room

/-- **Preprocessing.** -/
theorem start_good {b N B : ℕ} (R : Room A cap W b N) {w : List Bool} {own : Array (Option ℕ)} (hw : (drawT B W.n w).val = List.ofFn W.χ) (hs : own.size = W.X)
    (sh : Shown own.toList (ptsAt W.X W.n W.P W.es false 0)) : Tracks cap W (startT A B cap w W.n own).val 0 0 := by
  have hk : (0 + 1) * cap.E ≤ W.es.length := (Nat.mul_le_mul_right _ (by omega)).trans R.full
  have m : (cellsS own own.size []).val.toArray = own := by
    rw [(cellsS_spec own own.size [] le_rfl).1, List.append_nil, ← Array.length_toList, List.take_length]
  have sd : (⟨own.size, W.n, (drawT B W.n w).val.toArray⟩ : Seed) = W.seed := by
    rw [hw, hs, List.toArray_ofFn]; rfl
  obtain ⟨o1, o2⟩ := openT_spec A R.ok hk (M := own) (by rw [Nat.zero_mul]; exact sh) (by rw [Nat.zero_mul]; exact grid_at R.ok _)
  rw [Nat.zero_mul] at o1 o2
  have ob : (openT A W.seed own 0).cost = buildC A W cap.E 0 := by rw [o2, hs]; rfl
  have le : buildC A W cap.E 0 ≤ cap.V := (Nat.le_add_right _ _).trans (R.epoch 0 (Nat.zero_le _))
  have v : (startT A B cap w W.n own).val = ⟨W.seed, cap, own, 0, 0, buildC A W cap.E 0, cap.V - buildC A W cap.E 0, some (openT A W.seed own 0).val⟩ := by
    simp only [startT, val_bind, toArrayL, m, sd]
    rw [meterS_ok (by rw [ob]; exact le), ob]; rfl
  have d0 : 0 / cap.E = 0 := Nat.zero_div _
  have m0 : 0 % cap.E = 0 := Nat.zero_mod _
  rw [v, o1]
  refine ⟨rfl, rfl, sh, hs, rfl, m0.symm, by rw [d0, m0]; rfl, ?_, ?_⟩
  · unfold usedC; rw [d0, m0, Finset.sum_range_zero]; rfl
  · unfold totalC; rw [d0, Finset.sum_range_zero, Nat.add_zero, Finset.sum_range_one, Nat.zero_mul]; dsimp only; omega

/-- The mirror begins as the slots, on every tape. -/
theorem start_mirror (A : Maker) (B : ℕ) (cap : Caps) (w : List Bool) (n : ℕ) (own : Array (Option ℕ)) : (startT A B cap w n own).val.mirror = own := by
  have m : (cellsS own own.size []).val.toArray = own := by
    rw [(cellsS_spec own own.size [] le_rfl).1, List.append_nil, ← Array.length_toList, List.take_length]
  simp only [startT, val_bind, toArrayL, m]
  split <;> rfl

/-- **A query.** -/
theorem read_good {N D m : ℕ} {F : Frame A} (h : Tracks cap W F D m) (Z : Spec A) (a : ℕ → Accounts) (events file : ℕ → ℕ) (hD : D / cap.E ≤ N) {x j : ℤ}
    (hc : ((rootRun A Z W a cap.E N events file).ask D x j).cost ≤ cap.Q) : (readT F x j).val = ((rootRun A Z W a cap.E N events file).ask D x j).val.toNat := by
  have e : (rootRun A Z W a cap.E N events file).ask D x j = Rates.askT (A.door ((rootScript A W cap.E (D / cap.E)).play W.seed (D % cap.E)) D) x j := by
    show Rates.askT (A.door ((rootScript A W cap.E (min (D / cap.E) N)).play W.seed (D % cap.E)) (min (D / cap.E) N * cap.E + D % cap.E)) x j = _
    rw [min_eq_left hD, Nat.div_add_mod']
  rw [e] at hc ⊢
  simp only [readT, val_bind, h.live, h.date, h.caps]
  rw [(stopS_enough hc).1]; rfl

end RangeLIS.Curve.Top
