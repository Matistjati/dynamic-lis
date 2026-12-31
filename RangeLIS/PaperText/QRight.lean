import RangeLIS.PaperText.QEpoch
import RangeLIS.PaperText.QStart

/-!
# On good words no limit is reached and all answers are right, for free sizes

As `FrameRight.lean` of the library, for a `Run`.  `Fine C s t F`: the frame `F` at the date `t`, with an epoch from the date `s`.  Its credit is at least the potential of the epoch and what each of its events has put aside for the next epoch.

* `push_fine`, `start_fine`, `ask_fine`: no limit stops the work, by `Enough`: `E` deposits pay for `E` events and one construction.
* **`indexQ_right`**: so the index is right on every run whose words are good.
-/

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps WaveLIS Gap
open RangeLIS.BelowHalf
open RangeLIS.BelowHalf.Frame (Env EpochOps Frame Ctx renewS pushF askF)
open RangeLIS.BelowHalf.Guard (stopS meterS stopS_enough meterS_spec)
open RangeLIS.BelowHalf.Odds (drawS Good RightIfGood)
open RangeLIS.PivotAlg (lg)

variable {a c : ℕ} {O : EpochOps} {Inv : Run a c → ℕ → ℕ → O.State → ℕ → Prop} {u g q : ℕ → ℕ → ℕ} {K e : ℕ}

structure Fine (Inv : Run a c → ℕ → ℕ → O.State → ℕ → Prop) (u : ℕ → ℕ → ℕ) (K e : ℕ) (C : Run a c) (s t : ℕ) (F : Frame O.State) : Prop where
  env : F.env = C.par
  dep : F.U = capU K e C.n C.S
  lim : F.Q = capA K e C.n C.S
  mirror : F.mirror.toList = after C.f (C.zs.take t)
  date : t = s + F.age
  young : F.age < sizeE C.n C.S
  live : ∃ x φ, F.live = some x ∧ Inv C s t x φ ∧ F.age * capU K e C.n C.S + φ ≤ F.credit + F.age * u C.n C.S

/-- The next epoch, from the mirror. -/
theorem renew_ok (good : EpochGood O Inv u g q) (C : Run a c) {t : ℕ} (ht : t ≤ C.zs.length) {M : Array (Option ℕ)} (hM : M.toList = after C.f (C.zs.take t)) :
    Inv C t t (renewS O C.par M).val 0 ∧ (renewS O C.par M).cost ≤ 12 * C.n + 1 + g C.n C.S := by
  obtain ⟨h1, h2⟩ := pointsS_spec M
  obtain ⟨g1, g2⟩ := good.opn C t ht
  have w : M.size ≤ 12 * C.n := by
    have h := C.wide_pts t
    have := C.width
    rw [← hM] at h
    unfold wide at h
    rw [Array.length_toList] at h
    omega
  have e : (pointsS M M.size []).val = C.pts t := by rw [h1, hM]; rfl
  simp only [renewS, val_bind, cost_bind, e, h2]
  exact ⟨g1, by omega⟩

theorem push_fine (good : EpochGood O Inv u g q) {C : Run a c} (en : Enough u g q K e C.n C.S) {s t : ℕ} {F : Frame O.State} (h : Fine Inv u K e C s t F) (ht : t < C.zs.length) :
    ∃ s', Fine Inv u K e C s' (t + 1) (pushF O F C.zs[t]).val := by
  obtain ⟨x, φ, l1, l2, l3⟩ := h.live
  have date := h.date
  have young := h.young
  obtain ⟨φ', p1, p2⟩ := good.push C s t x φ l2 (by omega) (by omega) ht
  rw [← h.env] at p1 p2
  have m1 : (mirS F.mirror C.zs[t]).val.toList = after C.f (C.zs.take (t + 1)) := by rw [(mirS_spec _ _).1, h.mirror, (C.phase ht).1]
  have hE : F.env.E = sizeE C.n C.S := by rw [h.env]; rfl
  have grow : (F.age + 1) * u C.n C.S + (12 * C.n + 1 + g C.n C.S) ≤ (F.age + 1) * capU K e C.n C.S ∨ F.age + 1 < sizeE C.n C.S := by
    by_cases hh : F.age + 1 < sizeE C.n C.S
    · exact .inr hh
    · left; rw [show F.age + 1 = sizeE C.n C.S by omega]; exact en.phase
  have un : u C.n C.S ≤ capU K e C.n C.S := Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans en.phase) (C.sized.E_one)
  have un' := Nat.mul_le_mul_left F.age un
  have dep := h.dep
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul] at grow
  have fits : (O.push F.env x C.zs[t].head C.zs[t].fill).cost ≤ F.credit + F.U := by omega
  have run := (meterS_spec (F.credit + F.U) (O.push F.env x C.zs[t].head C.zs[t].fill)).1
  rw [ite_eq_left fits] at run
  simp only [pushF, l1, val_bind, run]
  by_cases hh : F.age + 1 < F.env.E
  · simp only [hh, ite_true, val_pure]
    refine ⟨s, h.env, h.dep, h.lim, m1, by simp only; omega, by simp only; omega, _, φ', rfl, p1, ?_⟩
    simp only [Nat.add_mul, Nat.one_mul]
    omega
  · obtain ⟨r1, r2⟩ := renew_ok good C ht m1
    rw [← h.env] at r1 r2
    simp only [hh, ite_false, val_bind, val_pure]
    rw [(stopS_enough (k := F.credit + F.U - (O.push F.env x C.zs[t].head C.zs[t].fill).cost) (r2.trans (by omega))).1]
    exact ⟨t + 1, h.env, h.dep, h.lim, m1, rfl, C.sized.E_one, _, 0, rfl, r1, by simp⟩

theorem start_fine (good : EpochGood O Inv u g q) {C : Run a c} (en : Enough u g q K e C.n C.S) {bits : List Bool} (hb : C.ws = (drawS a c C.n bits).val)
    {own : Array (Option ℕ)} (ho : own.toList = C.f) : Fine Inv u K e C 0 0 (startQ O K e a c C.S bits C.n own).val := by
  have env : envQ C.n C.S (2 * own.size) (drawS a c C.n bits).val = C.par := by rw [Run.par, hb, ← ho, Array.length_toList]
  have m : own.toList = after C.f (C.zs.take 0) := by rw [ho]; rfl
  obtain ⟨r1, r2⟩ := renew_ok good C (Nat.zero_le _) m
  rw [startQ_val, env, (stopS_enough (r2.trans en.setup)).1]
  exact ⟨rfl, rfl, rfl, m, rfl, C.sized.E_one, _, 0, rfl, r1, by simp⟩

theorem ask_fine (good : EpochGood O Inv u g q) {C : Run a c} (en : Enough u g q K e C.n C.S) {s t : ℕ} {F : Frame O.State} (h : Fine Inv u K e C s t F) (ht : t ≤ C.zs.length)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2 * C.n) : ((askF O F i j).val : ℤ) = C.H t i j := by
  obtain ⟨x, φ, l1, l2, l3⟩ := h.live
  obtain ⟨a1, a2⟩ := good.ask C s t x φ l2 (by have := h.date; omega) ht i j (by positivity) (by exact_mod_cast hij) (by exact_mod_cast hj)
  rw [← h.env] at a1 a2
  simp only [askF, l1, val_bind, (stopS_enough (a2.trans (en.query.trans_eq h.lim.symm))).1, val_pure, a1]
  exact Int.toNat_of_nonneg (by unfold Ctx.H strip score; positivity)

/-- After every number of phases. -/
theorem run_fine (good : EpochGood O Inv u g q) {C : Run a c} (en : Enough u g q K e C.n C.S) {bits : List Bool} (hb : C.ws = (drawS a c C.n bits).val)
    {own : Array (Option ℕ)} (ho : own.toList = C.f) (t : ℕ) (ht : t ≤ C.zs.length) :
    ∃ s, Fine Inv u K e C s t ((indexQ O K e a c C.S).pushS (startQ O K e a c C.S bits C.n own).val (C.zs.take t)).val := by
  induction t with
  | zero =>
    have key : ∀ F : Frame O.State, ((indexQ O K e a c C.S).pushS F []).val = F := fun _ => rfl
    exact ⟨0, (congrArg (Fine Inv u K e C 0 0) (key _)).mpr (start_fine good en hb ho)⟩
  | succ t ih =>
    obtain ⟨s, hs⟩ := ih (by omega)
    obtain ⟨s', hs'⟩ := push_fine good en hs ht
    refine ⟨s', ?_⟩
    rw [List.take_succ_eq_append_getElem ht]
    have key := (indexQ O K e a c C.S).pushS_append (C.zs.take t) [C.zs[t]] (startQ O K e a c C.S bits C.n own).val
    exact (congrArg (Fine Inv u K e C s' (t + 1)) key).mpr hs'

/-- **Good words, right answers.** -/
theorem indexQ_right (good : EpochGood O Inv u g q) (A : List ℤ) (hA : 0 < A.length) {S : ℕ} (fit : Fit A.length S) (en : Enough u g q K e A.length S) : RightIfGood (service (indexQ O K e a c S)) A a c := by
  refine Odds.right_index A _ fun bits _ as _ has gd pre hp l r hlr hr => ?_
  have inv := (buildS_spec A).1
  obtain ⟨f1, f2, -, -⟩ := Odds.file_ok A as has
  let C : Run a c := { toCtx := ⟨A.length, (buildS A).val.slots, filePhases (buildS A).val as, (drawS a c A.length bits).val, hA, f1, f2, by
    rw [show (buildS A).val.slots.length = slotN A.length from inv.length_slots]; exact slotN_le' hA, by rw [Odds.drawS_val, Odds.length_words], gd⟩, S := S, fit := fit }
  obtain ⟨as', rfl⟩ := hp
  have cut : C.zs = filePhases (buildS A).val pre ++ filePhases (fileRun (buildS A).val pre) as' := filePhases_append pre as' _
  obtain ⟨-, -, h3⟩ := file_run A pre fun x hx => has x (by simp [hx])
  set t := (filePhases (buildS A).val pre).length with ht
  have tl : t ≤ C.zs.length := by rw [cut, List.length_append]; omega
  have tk : C.zs.take t = filePhases (buildS A).val pre := by rw [cut, ht, List.take_left']; rfl
  obtain ⟨s, hs⟩ := run_fine good (C := C) en (bits := bits) rfl (own := (buildS A).val.own) rfl t tl
  have key := ask_fine good en hs tl (i := 2 * l) (j := 2 * r + 2) (by omega) (by change _ ≤ 2 * A.length; omega)
  rw [tk] at key
  have pts : C.pts t = gridOf (fileRun (buildS A).val pre).slots := by rw [Ctx.pts, tk]; exact congrArg gridOf h3
  have w := C.wide_pts t
  rw [tk] at w
  rw [show after C.f (filePhases (buildS A).val pre) = (fileRun (buildS A).val pre).slots from h3] at w
  rw [Ctx.H, pts, ← w] at key
  dsimp only
  refine Eq.trans ?_ (key.trans ?_)
  · rfl
  · rw [strip]; push_cast; rfl

end RangeLIS.PaperText.Below.Trade
