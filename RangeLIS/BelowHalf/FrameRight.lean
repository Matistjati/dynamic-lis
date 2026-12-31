module

public import RangeLIS.BelowHalf.FrameEpoch
public import RangeLIS.BelowHalf.FrameGuard

/-!
# Range LIS with both operations below `√n`: on good words no limit is reached and all answers are right

`Fine C s t F`: the frame `F` at the date `t` of the fixed run `C`, with an epoch from the date `s`. Its credit is at least the potential of the epoch and what each of its phases has put
aside for the next epoch.

* `push_fine`, `start_fine`, `ask_fine`: no guard stops the work, by `Enough`: `E` deposits pay `E` phases and one construction.
* **`index_right`**: so the index is right on every run whose words are good (`Odds.right_index` has this hypothesis).
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open scoped Scale
open Steps WaveLIS Gap
open PivotAlg (lg)
open Scale (side)
open Guard (stopS meterS stopS_enough meterS_spec)
open Odds (drawS numDraws numBits tapes Good RightIfGood)

variable {a c : ℕ} {O : EpochOps} {Inv : Ctx a c → ℕ → ℕ → O.State → ℕ → Prop} {u g q : ℕ → ℕ} {K e : ℕ}

/-- **The limits are large enough** for arrays with `n` cells. -/
structure Enough (u g q : ℕ → ℕ) (K e n : ℕ) : Prop where
  phase : E⟮side n⟯ * u n + (12 * n + 1 + g n) ≤ E⟮side n⟯ * cap K e n
  setup : 12 * n + 1 + g n ≤ K * lg n ^ e * N⟮side n⟯
  query : q n ≤ cap K e n

structure Fine (Inv : Ctx a c → ℕ → ℕ → O.State → ℕ → Prop) (u : ℕ → ℕ) (K e : ℕ) (C : Ctx a c) (s t : ℕ) (F : Frame O.State) : Prop where
  env : F.env = C.env
  dep : F.U = cap K e C.n
  lim : F.Q = cap K e C.n
  mirror : F.mirror.toList = after C.f (C.zs.take t)
  date : t = s + F.age
  young : F.age < E⟮side C.n⟯
  live : ∃ x φ, F.live = some x ∧ Inv C s t x φ ∧ F.age * cap K e C.n + φ ≤ F.credit + F.age * u C.n

/-- The next epoch, from the mirror. -/
theorem renew_ok (good : EpochGood O Inv u g q) (C : Ctx a c) {t : ℕ} (ht : t ≤ C.zs.length) {M : Array (Option ℕ)} (hM : M.toList = after C.f (C.zs.take t)) :
    Inv C t t (renewS O C.env M).val 0 ∧ (renewS O C.env M).cost ≤ 12 * C.n + 1 + g C.n := by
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

theorem push_fine (good : EpochGood O Inv u g q) {C : Ctx a c} (en : Enough u g q K e C.n) {s t : ℕ} {F : Frame O.State} (h : Fine Inv u K e C s t F) (ht : t < C.zs.length) :
    ∃ s', Fine Inv u K e C s' (t + 1) (pushF O F C.zs[t]).val := by
  obtain ⟨x, φ, l1, l2, l3⟩ := h.live
  have date := h.date
  have young := h.young
  obtain ⟨φ', p1, p2⟩ := good.push C s t x φ l2 (by omega) (by omega) ht
  rw [← h.env] at p1 p2
  have m1 : (mirS F.mirror C.zs[t]).val.toList = after C.f (C.zs.take (t + 1)) := by rw [(mirS_spec _ _).1, h.mirror, (C.phase ht).1]
  have hE : F.env.E = E⟮side C.n⟯ := by rw [h.env]; rfl
  have grow : (F.age + 1) * u C.n + (12 * C.n + 1 + g C.n) ≤ (F.age + 1) * cap K e C.n ∨ F.age + 1 < E⟮side C.n⟯ := by
    by_cases hh : F.age + 1 < E⟮side C.n⟯
    · exact .inr hh
    · left; rw [show F.age + 1 = E⟮side C.n⟯ by omega]; exact en.phase
  have un : u C.n ≤ cap K e C.n := Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans en.phase) (by have := Scale.two_le_side C.n; positivity)
  have un' := Nat.mul_le_mul_left F.age un
  have dep := h.dep
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul] at grow
  have fits : (O.push F.env x C.zs[t].head C.zs[t].fill).cost ≤ F.credit + F.U := by omega
  have run := (meterS_spec (F.credit + F.U) (O.push F.env x C.zs[t].head C.zs[t].fill)).1
  rw [if_pos fits] at run
  simp only [pushF, l1, val_bind, run]
  by_cases hh : F.age + 1 < F.env.E
  · simp only [hh, if_true, val_pure]
    refine ⟨s, h.env, h.dep, h.lim, m1, by simp only; omega, by simp only; omega, _, φ', rfl, p1, ?_⟩
    simp only [Nat.add_mul, Nat.one_mul]
    omega
  · obtain ⟨r1, r2⟩ := renew_ok good C ht m1
    rw [← h.env] at r1 r2
    simp only [hh, if_false, val_bind, val_pure]
    rw [(stopS_enough (k := F.credit + F.U - (O.push F.env x C.zs[t].head C.zs[t].fill).cost) (r2.trans (by omega))).1]
    exact ⟨t + 1, h.env, h.dep, h.lim, m1, rfl, by have := Scale.two_le_side C.n; positivity, _, 0, rfl, r1, by simp⟩

theorem start_fine (good : EpochGood O Inv u g q) {C : Ctx a c} (en : Enough u g q K e C.n) {bits : List Bool} (hb : C.ws = (drawS a c C.n bits).val)
    {own : Array (Option ℕ)} (ho : own.toList = C.f) : Fine Inv u K e C 0 0 (startF O K e a c bits C.n own).val := by
  have env : Env.std C.n (side C.n) (2 * own.size) (drawS a c C.n bits).val = C.env := by rw [Ctx.env, hb, ← ho, Array.length_toList]
  have m : own.toList = after C.f (C.zs.take 0) := by rw [ho]; rfl
  obtain ⟨r1, r2⟩ := renew_ok good C (Nat.zero_le _) m
  rw [start_val, env, (stopS_enough (r2.trans en.setup)).1]
  exact ⟨rfl, rfl, rfl, m, rfl, by have := Scale.two_le_side C.n; positivity, _, 0, rfl, r1, by simp⟩

theorem ask_fine (good : EpochGood O Inv u g q) {C : Ctx a c} (en : Enough u g q K e C.n) {s t : ℕ} {F : Frame O.State} (h : Fine Inv u K e C s t F) (ht : t ≤ C.zs.length)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2 * C.n) : ((askF O F i j).val : ℤ) = C.H t i j := by
  obtain ⟨x, φ, l1, l2, l3⟩ := h.live
  obtain ⟨a1, a2⟩ := good.ask C s t x φ l2 (by have := h.date; omega) ht i j (by positivity) (by exact_mod_cast hij) (by exact_mod_cast hj)
  rw [← h.env] at a1 a2
  simp only [askF, l1, val_bind, (stopS_enough (a2.trans (en.query.trans_eq h.lim.symm))).1, val_pure, a1]
  exact Int.toNat_of_nonneg (by unfold Ctx.H strip score; positivity)

/-- After every number of phases. -/
theorem run_fine (good : EpochGood O Inv u g q) {C : Ctx a c} (en : Enough u g q K e C.n) {bits : List Bool} (hb : C.ws = (drawS a c C.n bits).val)
    {own : Array (Option ℕ)} (ho : own.toList = C.f) (t : ℕ) (ht : t ≤ C.zs.length) :
    ∃ s, Fine Inv u K e C s t ((index O K e a c).pushS (startF O K e a c bits C.n own).val (C.zs.take t)).val := by
  induction t with
  | zero =>
    have key : ∀ F : Frame O.State, ((index O K e a c).pushS F []).val = F := fun _ => rfl
    exact ⟨0, (congrArg (Fine Inv u K e C 0 0) (key _)).mpr (start_fine good en hb ho)⟩
  | succ t ih =>
    obtain ⟨s, hs⟩ := ih (by omega)
    obtain ⟨s', hs'⟩ := push_fine good en hs ht
    refine ⟨s', ?_⟩
    rw [List.take_succ_eq_append_getElem ht]
    have key := (index O K e a c).pushS_append (C.zs.take t) [C.zs[t]] (startF O K e a c bits C.n own).val
    exact (congrArg (Fine Inv u K e C s' (t + 1)) key).mpr hs'

/-- **Good words, right answers.** -/
theorem index_right (good : EpochGood O Inv u g q) (A : List ℤ) (hA : 0 < A.length) (en : Enough u g q K e A.length) : RightIfGood (service (index O K e a c)) A a c := by
  refine Odds.right_index A _ fun bits _ as _ has gd pre hp l r hlr hr => ?_
  have inv := (buildS_spec A).1
  obtain ⟨f1, f2, -, -⟩ := Odds.file_ok A as has
  let C : Ctx a c := ⟨A.length, (buildS A).val.slots, filePhases (buildS A).val as, (drawS a c A.length bits).val, hA, f1, f2, by
    rw [show (buildS A).val.slots.length = slotN A.length from inv.length_slots]; exact slotN_le' hA, by rw [Odds.drawS_val, Odds.length_words], gd⟩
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

end RangeLIS.BelowHalf.Frame
