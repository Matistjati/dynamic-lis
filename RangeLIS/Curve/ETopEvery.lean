import RangeLIS.Curve.ETopTape
import RangeLIS.PaperText.GFileRun

/-!
# The whole structure, part 6: every tape

**Paper:** a statement of the longer text (`thm:main`), `sec:epochs`.

No assumption on the sample here.  Every step of a group is paid with `credit`, at most three steps for one unit, and `credit` grows only by `U` in an assignment.
`Keeps`: what never changes, and `used ≤ V`.  `push_keeps`, `pushes_keeps`, `start_keeps`, `ask_every`; **`times_every`**: the first `m` assignments together, **`reach_every`**: the state after any operations.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Top

open Steps
open RangeLIS.BelowHalf (Phase Slots mirS mirS_spec Service Req Reply reach_some)
open RangeLIS.BelowHalf.Frame (cellsS cellsS_spec)
open RangeLIS.BelowHalf.Guard (stopS meterS meterS_some meterS_spec meterS_le stopS_le)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.PaperText.Below.TextFile (FileT assignT fileRunT fileCostT eventsT)
open RangeLIS.PaperText.E (Op Adversary policy assignTimes toReq toReply ofReply)
open RangeLIS.PaperText.Below.Whole (toEv)
open RangeLIS.Curve.Ind

variable {A : Maker} {cap : Caps} {X q : ℕ}

/-- What is true on every tape. -/
structure Keeps (cap : Caps) (X q : ℕ) (F : Frame A) : Prop where
  caps : F.cap = cap
  size : F.mirror.size = X
  rand : F.sd.χ.size = q
  used : F.used ≤ cap.V

theorem mir_size (M : Array (Option ℕ)) (z : Phase) : (mirS M z).val.size = M.size := by
  rw [← Array.length_toList, (mirS_spec _ _).1]; unfold Phase.act; rw [List.length_set, Array.length_toList]

/-- **One event**: three steps for each unit of the budget, and at most 4 more. -/
theorem push_keeps {F : Frame A} (h : Keeps cap X q F) (z : Phase) : Keeps cap X q (pushT F z).val ∧ (pushT F z).cost + 3 * (pushT F z).val.credit ≤ 3 * F.credit + 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have sz := (mir_size F.mirror z).trans h2
  have off : Keeps cap X q (F.off (mirS F.mirror z).val) := ⟨h1, sz, h3, Nat.zero_le _⟩
  have o0 : (F.off (mirS F.mirror z).val).credit = 0 := rfl
  have mc := (mirS_spec F.mirror z).2
  simp only [pushT, val_bind, cost_bind, cost_tick, mc]
  cases F.live with
  | none => exact ⟨off, by simp only [cost_pure, val_pure, o0]; omega⟩
  | some s =>
    simp only [val_bind, cost_bind]
    have c1 := (meterS_spec (min F.credit (F.cap.V - F.used)) (A.act noLent s (F.date + 1) (.event (toEv (PaperText.E.ev z))))).2
    have b1 := Nat.min_le_left (min F.credit (F.cap.V - F.used)) (A.act noLent s (F.date + 1) (.event (toEv (PaperText.E.ev z)))).cost
    cases e1 : (meterS (min F.credit (F.cap.V - F.used)) (A.act noLent s (F.date + 1) (.event (toEv (PaperText.E.ev z))))).val with
    | none => exact ⟨off, by simp only [cost_pure, val_pure, o0]; omega⟩
    | some r =>
      obtain ⟨s', u⟩ := r
      obtain ⟨-, -, k1, k2⟩ := meterS_some e1
      dsimp only
      split_ifs with c
      · exact ⟨⟨h1, sz, h3, by rw [h1] at k1; simp only [val_pure]; omega⟩, by simp only [cost_pure, val_pure]; omega⟩
      · simp only [val_bind, cost_bind]
        have c2 := (meterS_spec (min (F.credit - u) F.cap.V) (openT A F.sd (mirS F.mirror z).val (F.date + 1))).2
        have b2 := Nat.min_le_left (min (F.credit - u) F.cap.V) (openT A F.sd (mirS F.mirror z).val (F.date + 1)).cost
        cases e2 : (meterS (min (F.credit - u) F.cap.V) (openT A F.sd (mirS F.mirror z).val (F.date + 1))).val with
        | none => exact ⟨off, by simp only [cost_pure, val_pure, o0]; omega⟩
        | some r' =>
          obtain ⟨s'', u'⟩ := r'
          obtain ⟨-, -, k3, k4⟩ := meterS_some e2
          exact ⟨⟨h1, sz, h3, by rw [h1] at k3; simp only [val_pure]; omega⟩, by simp only [cost_pure, val_pure]; omega⟩

/-- One event alone: at most six times the limit of an epoch. -/
theorem push_once {F : Frame A} (h : Keeps cap X q F) (z : Phase) : (pushT F z).cost ≤ 6 * cap.V + 4 := by
  have mc := (mirS_spec F.mirror z).2
  simp only [pushT, cost_bind, cost_tick, mc]
  cases F.live with
  | none => simp only [cost_pure]; omega
  | some s =>
    simp only [cost_bind]
    have c1 := meterS_le (min F.credit (F.cap.V - F.used)) (A.act noLent s (F.date + 1) (.event (toEv (PaperText.E.ev z))))
    have b1 : min F.credit (F.cap.V - F.used) ≤ cap.V := (Nat.min_le_right _ _).trans ((Nat.sub_le _ _).trans_eq (by rw [h.caps]))
    cases (meterS (min F.credit (F.cap.V - F.used)) (A.act noLent s (F.date + 1) (.event (toEv (PaperText.E.ev z))))).val with
    | none => simp only [cost_pure]; omega
    | some r =>
      dsimp only
      split_ifs with c
      · simp only [cost_pure]; omega
      · simp only [cost_bind]
        have c2 := meterS_le (min (F.credit - r.2) F.cap.V) (openT A F.sd (mirS F.mirror z).val (F.date + 1))
        have b2 : min (F.credit - r.2) F.cap.V ≤ cap.V := (Nat.min_le_right _ _).trans_eq (by rw [h.caps])
        split <;> simp only [cost_pure] <;> omega

theorem pushes_keeps (zs : List Phase) : ∀ {F : Frame A}, Keeps cap X q F → Keeps cap X q (pushesT F zs).val ∧ (pushesT F zs).cost + 3 * (pushesT F zs).val.credit ≤ 3 * F.credit + 5 * zs.length + 1 := by
  induction zs with
  | nil => intro F h; exact ⟨h, by simp only [pushesT, cost_bind, cost_tick, cost_pure, val_bind, val_pure, List.length_nil]; omega⟩
  | cons z zs ih =>
    intro F h
    obtain ⟨a1, a2⟩ := push_keeps h z
    obtain ⟨b1, b2⟩ := ih a1
    simp only [pushesT, cost_bind, cost_tick, val_bind, List.length_cons]
    exact ⟨b1, by omega⟩

theorem start_keeps (A : Maker) (B : ℕ) (cap : Caps) (w : List Bool) (n : ℕ) (own : Array (Option ℕ)) : Keeps cap own.size (Sample.draws B n) (startT A B cap w n own).val ∧
    (startT A B cap w n own).val.credit ≤ cap.V ∧ (startT A B cap w n own).cost ≤ Sample.draws B n * (bits n + 3) + bits n + 2 * own.size + 3 * cap.V + 8 := by
  obtain ⟨v, c⟩ := cellsS_spec own own.size [] le_rfl
  have dc := drawT_cost B n w
  have dl := drawT_length B n w
  have m : (cellsS own own.size []).val.length = own.size := by
    rw [v, List.append_nil, ← Array.length_toList, List.take_length]
  simp only [startT, val_bind, cost_bind, cost_tick, toArrayL, c, m, dl]
  have r1 := (meterS_spec cap.V (openT A ⟨own.size, n, (drawT B n w).val.toArray⟩ (cellsS own own.size []).val.toArray 0)).2
  have r2 := Nat.min_le_left cap.V (openT A ⟨own.size, n, (drawT B n w).val.toArray⟩ (cellsS own own.size []).val.toArray 0).cost
  have ma : (cellsS own own.size []).val.toArray.size = own.size := by rw [List.size_toArray, m]
  have da : (drawT B n w).val.toArray.size = Sample.draws B n := by rw [List.size_toArray, dl]
  have e : Sample.draws B n * (bits n + 3) = Sample.draws B n * (bits n + 2) + Sample.draws B n := by ring
  cases e1 : (meterS cap.V (openT A ⟨own.size, n, (drawT B n w).val.toArray⟩ (cellsS own own.size []).val.toArray 0)).val with
  | none => exact ⟨⟨rfl, ma, da, Nat.zero_le _⟩, Nat.zero_le _, by simp only [cost_pure]; omega⟩
  | some r =>
    obtain ⟨s, u⟩ := r
    obtain ⟨-, -, k1, k2⟩ := meterS_some e1
    exact ⟨⟨rfl, ma, da, k1⟩, Nat.sub_le _ _, by simp only [cost_pure]; omega⟩

/-- **A query**: at most the limit. -/
theorem ask_every {B : ℕ} {σ : (curveService A B cap).State} (h : Keeps cap X q σ.2) (l r : ℕ) : ((curveService A B cap).ask σ l r).cost ≤ cap.Q + 3 := by
  show (do tick; if r < l then return 0 else readT σ.2 l ((r : ℤ) + 1) : Steps ℕ).cost ≤ _
  simp only [cost_bind, cost_tick]
  split_ifs
  · rw [cost_pure]; omega
  · simp only [readT, cost_bind, cost_tick]
    cases σ.2.live with
    | none => rw [cost_pure]; omega
    | some s =>
      simp only [cost_bind]
      have := stopS_le σ.2.cap.Q (Rates.askT (A.door s σ.2.date) (l : ℤ) ((r : ℤ) + 1))
      rw [h.caps] at this
      split <;> rw [cost_pure, h.caps] <;> omega

/-- **An assignment**: the file, and the budget. -/
theorem assign_every {B : ℕ} {σ : (curveService A B cap).State} (h : Keeps cap X q σ.2) (p : ℕ) (v : ℤ) : let R := (curveService A B cap).assign σ p v
    R.val.1 = (assignT σ.1 p v).val.1 ∧ Keeps cap X q R.val.2 ∧ R.cost + 3 * R.val.2.credit ≤ (assignT σ.1 p v).cost + 3 * σ.2.credit + 3 * cap.U + 5 * (assignT σ.1 p v).val.2.length + 1 := by
  have k : Keeps cap X q σ.2.pay := ⟨h.caps, h.size, h.rand, h.used⟩
  obtain ⟨a, b⟩ := pushes_keeps (assignT σ.1 p v).val.2 k
  have c : σ.2.pay.credit = σ.2.credit + cap.U := by unfold Frame.pay; rw [h.caps]
  refine ⟨rfl, a, ?_⟩
  show (assignT σ.1 p v).cost + ((pushesT σ.2.pay (assignT σ.1 p v).val.2).cost + 0) + 3 * (pushesT σ.2.pay (assignT σ.1 p v).val.2).val.credit ≤ _
  omega

/-! ### Runs -/

variable {n B : ℕ} {adv : Adversary}

theorem times_assign (p : ℕ) (y : ℤ) (a : ℕ → ℤ) (o : Option ℕ) (c : ℕ) (L : List PaperText.E.Done) : assignTimes (⟨.assign p y, a, o, c⟩ :: L) = c :: assignTimes L := rfl
theorem times_report (l r : ℕ) (a : ℕ → ℤ) (o : Option ℕ) (c : ℕ) (L : List PaperText.E.Done) : assignTimes (⟨.report l r, a, o, c⟩ :: L) = assignTimes L := rfl

/-- **The first `m` assignments of a run together**, and every query. -/
theorem times_every (valid : ∀ seen, (adv seen).In n) : ∀ (t : ℕ) (σ : (curveService A B cap).State) (a : ℕ → ℤ) (seen : List (Option ℕ)), Keeps cap X q σ.2 →
    (∀ x ∈ PaperText.E.play (curveService A B cap) adv t σ a seen, ∀ l r, x.op = .report l r → x.steps ≤ cap.Q + 3) ∧
    ∀ m, ∃ as : List (ℕ × ℤ), as.length ≤ m ∧ (∀ x ∈ as, x.1 < n) ∧
      ((assignTimes (PaperText.E.play (curveService A B cap) adv t σ a seen)).take m).sum ≤ fileCostT σ.1 as + 3 * σ.2.credit + as.length * (3 * cap.U + 1) + 5 * (eventsT σ.1 as).length
  | 0, σ, a, seen, _ => ⟨(fun _ h => by cases h), fun m => ⟨[], Nat.zero_le _, (fun _ h => by cases h), by simp [PaperText.E.play, assignTimes]⟩⟩
  | t + 1, σ, a, seen, h => by
    have v := valid seen
    cases e : adv seen with
    | report l r =>
      obtain ⟨i1, i2⟩ := times_every valid t σ a (some ((curveService A B cap).ask σ (l - 1) (r - 1)).val :: seen) h
      simp only [PaperText.E.play, e]
      refine ⟨fun x hx l' r' hx' => ?_, fun m => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact ask_every h _ _
        · exact i1 x hx l' r' hx'
      · rw [times_report]; exact i2 m
    | assign p y =>
      rw [e] at v
      obtain ⟨e1, k, c⟩ := assign_every (B := B) h (p - 1) y
      obtain ⟨i1, i2⟩ := times_every valid t ((curveService A B cap).assign σ (p - 1) y).val (Function.update a p y) (none :: seen) k
      simp only [PaperText.E.play, e]
      refine ⟨fun x hx l' r' hx' => ?_, fun m => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · cases hx'
        · exact i1 x hx l' r' hx'
      · cases m with
        | zero => exact ⟨[], le_rfl, (fun _ h => by cases h), by simp⟩
        | succ m =>
          obtain ⟨as, j1, j2, j3⟩ := i2 m
          refine ⟨(p - 1, y) :: as, by rw [List.length_cons]; omega, fun x hx => ?_, ?_⟩
          · rcases List.mem_cons.1 hx with rfl | hx
            · have := v.1; have := v.2; dsimp only; omega
            · exact j2 x hx
          · rw [e1] at j3
            have e2 : (as.length + 1) * (3 * cap.U + 1) = as.length * (3 * cap.U + 1) + (3 * cap.U + 1) := Nat.succ_mul _ _
            rw [times_assign, List.take_succ_cons, List.sum_cons, fileCostT, eventsT, List.length_append, List.length_cons, e2]
            dsimp only
            omega

/-- **The state after `t` operations** against an adversary: the file after some assignments, and a frame within its limits. -/
theorem reach_every (valid : ∀ seen, (adv seen).In n) : ∀ (t : ℕ) (σ : (curveService A B cap).State) (seen : List Reply), Keeps cap X q σ.2 →
    ∃ as : List (ℕ × ℤ), (∀ x ∈ as, x.1 < n) ∧ ((curveService A B cap).reach (policy adv) t σ seen).1.1 = fileRunT σ.1 as ∧ Keeps cap X q ((curveService A B cap).reach (policy adv) t σ seen).1.2
  | 0, σ, _, h => ⟨[], (fun _ h => by cases h), rfl, h⟩
  | t + 1, σ, seen, h => by
    have v := valid (seen.map ofReply)
    have hs : policy adv seen = some (toReq (adv (seen.map ofReply))) := rfl
    cases e : adv (seen.map ofReply) with
    | report l r =>
      rw [e] at hs
      rw [reach_some _ hs]
      exact reach_every valid t σ _ h
    | assign p y =>
      rw [e] at hs v
      rw [reach_some _ hs]
      obtain ⟨e1, k, -⟩ := assign_every (B := B) h (p - 1) y
      obtain ⟨as, j1, j2, j3⟩ := reach_every valid t ((curveService A B cap).assign σ (p - 1) y).val (.ack :: seen) k
      refine ⟨(p - 1, y) :: as, fun x hx => ?_, ?_, j3⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · have := v.1; have := v.2; dsimp only; omega
        · exact j1 x hx
      · refine j2.trans ?_
        rw [e1]; rfl

end RangeLIS.Curve.Top
