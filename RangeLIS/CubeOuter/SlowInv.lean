module

public import RangeLIS.CubeOuter.SlowJob
public import RangeLIS.CubeOuter.ChainPass

/-!
# One block: the copy that answers and the job, after each kind of event

Proofs. `Rig` adds to `O7.Setting` what the unit of work `F` and the height `d` of the trees of cells must satisfy. The budget `E` of a round is any
number; "in time" means `F ≤ E`. `SlotOk`: with `seen` events in the block since the last order, the copy that answers has seen at most `T / 4 +
seen` events (so its age is less than `T`), and the job will end with a copy that is right for the array now and has seen exactly `seen` events; in
time, it needs at most `M + 1 - seen * (M / (T / 4) + 1)` more rounds. `outer_ok`: an event before the block does not change this number.
`inner_ok`: an event in the block lowers it, and after `T / 4` of them it is 0 and the new copy takes over. If the budget is too small, a right copy
is built at once, which costs at most `M + 1` units (`late`). The two contracts are used through `O7.Setting.external_ok` and `event_ok`, once for
the copy that answers and once for all copies that the job can end with.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Slow

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps
open O7 (bd readS findS Blocks blockOf Setting Known TailOk Change Near big kap Off front_low)
open RangeLIS.Corridor (Later)
open RangeLIS.Corridor.Later (within_defer)

variable {β : Type} {M R : ℕ}

structure Rig (O : Blocks β M R) (inv : ℕ → ℤ → ℤ → BlockInv β M R) (P₁ P₂ : Price) (T c N B : ℕ)
    (ω : Tape (Shared.Scale M) R) (A : Finset Arr) (F d : ℕ) : Prop where
  set : Setting O inv P₁ P₂ T c N B ω A
  room : M ≤ 2 ^ d
  slim : 2 ^ d ≤ 2 * M
  high : d ≤ lg (big N M B)
  two : 2 ≤ F
  outer : P₁.unit (big N M B) (kap (big N M B)) * (kap (big N M B) + 1) * (R + 1) + 1 ≤ F
  inner : P₂.unit (big N M B) (kap (big N M B)) * (kap (big N M B) + 1) * (R + 1) ^ 2 * (c + 1) + 1 ≤ F
  make : P₁.unit (big N M B) (kap (big N M B)) * (R + 1) * (c + 1) + 4 ≤ F

section
variable (O : Blocks β M R) (inv : ℕ → ℤ → ℤ → BlockInv β M R) (T N B : ℕ) (ω : Tape (Shared.Scale M) R) (A : Finset Arr) (E F d : ℕ)

/-- The rounds that a job in time may still need. -/
def left (T M seen : ℕ) : ℕ := M + 1 - seen * (M / (T / 4) + 1)

structure SlotOk (a : Arr) (k : ℕ) (s : Slot β) : Prop where
  row : Row.Is d s.row (k * M) (cellsOf a ((k + 1) * M))
  seen : s.seen < T / 4
  serve : ∃ u ≤ T / 4 + s.seen, O7.SlotOk inv T N B ω A a k ⟨s.st, u⟩
  job : ∃ u, JobOk O T N B k F (fun st => O7.SlotOk inv T N B ω A a k ⟨st, s.seen⟩) s.job u ∧ (F ≤ E → u ≤ left T M s.seen)

end

variable {O : Blocks β M R} {inv : ℕ → ℤ → ℤ → BlockInv β M R} {P₁ P₂ : Price} {T c N B k E F d : ℕ}
  {ω : Tape (Shared.Scale M) R} {A : Finset Arr} {a a' : Arr}

/-- After `T / 4` events nothing is left. -/
theorem left_zero (ht : 5 ≤ T) (M : ℕ) : left T M (T / 4) = 0 := by
  have := Nat.lt_mul_div_succ M (show 0 < T / 4 by omega)
  unfold left
  omega

theorem left_succ (T M seen : ℕ) : left T M seen + (T + M / T + 1) - share T M = left T M (seen + 1) := by
  unfold left share
  rw [add_one_mul]
  generalize seen * (M / (T / 4) + 1) = y
  generalize M / (T / 4) = q
  generalize M / T = p
  omega

/-- A round pays one unit if the budget is large enough. -/
theorem units_paid (E F : ℕ) : ∃ p ≤ 1, p * F ≤ E ∧ (F ≤ E → p = 1) := by
  by_cases h : F ≤ E
  · exact ⟨1, le_rfl, by rwa [Nat.one_mul], fun _ => rfl⟩
  · exact ⟨0, Nat.zero_le _, by rw [Nat.zero_mul]; exact Nat.zero_le _, fun q => absurd q h⟩

namespace Rig

variable (S : Rig O inv P₁ P₂ T c N B ω A F d)
include S

theorem five : 5 ≤ T := S.set.ht

/-- The block keeps its points and its profile. -/
theorem slot_same {s : Slot β} (h : SlotOk O inv T N B ω A E F d a k s) (e : front a (bd N M k) = front a' (bd N M k))
    (p : ∀ z : Point, bd N M k < z.1 → z.1 ≤ bd N M (k + 1) → (z ∈ points a' ↔ z ∈ points a))
    (q : ∀ i, k * M ≤ i → i < (k + 1) * M → a.toArray.getD i none = a'.toArray.getD i none) : SlotOk O inv T N B ω A E F d a' k s := by
  obtain ⟨h1, h2, ⟨u, h3, h4⟩, ⟨m, h5, h6⟩⟩ := h
  refine ⟨?_, h2, ⟨u, h3, S.set.slot_same h4 e p⟩, ⟨m, h5.mono (fun st h => S.set.slot_same h e p) le_rfl, h6⟩⟩
  refine h1.congr fun i i1 _ => ?_
  unfold cellsOf
  split_ifs with w
  · exact q i i1 w
  · rfl

/-- **A build**, from the tree of cells: a right copy, with no event to do. -/
theorem make_ok (ha : Known A N B a) {t : Ordnode ℤ} (ht : TailOk a (bd N M k) t) {row : Row}
    (hr : Row.Is d row (k * M) (cellsOf a ((k + 1) * M))) :
    let r := makeS O ω N B k row t
    r.val.rest = [] ∧ O7.SlotOk inv T N B ω A a k ⟨r.val.st, 0⟩ ∧ r.cost ≤ (M + 1) * F := by
  have hp := row_points S.room hr
  rw [ha.len] at hp
  obtain ⟨b1, b2⟩ := S.set.build_ok (k := k) ha ht
  obtain ⟨-, l2⟩ := listS_ok d row (k * M) [] hr
  refine ⟨by simp only [makeS, val_bind, val_pure], ?_, ?_⟩
  · simp only [makeS, val_bind, val_pure, hp]
    exact b1
  · simp only [makeS, cost_bind, cost_pure, hp]
    have h1 := Nat.mul_le_mul_right (M + 1) S.make
    have h2 := S.slim
    rw [pow_succ] at l2
    rw [Nat.add_mul] at h1
    rw [Nat.mul_comm (M + 1) F]
    omega

/-- **A new job.** -/
theorem order_ok (ha : Known A N B a) {t : Ordnode ℤ} (ht : TailOk a (bd N M k) t) {row : Row}
    (hr : Row.Is d row (k * M) (cellsOf a ((k + 1) * M))) :
    JobOk O T N B k F (fun st => O7.SlotOk inv T N B ω A a k ⟨st, 0⟩) (orderS O ω N B k row t) (left T M 0) := by
  obtain ⟨h1, h2, h3⟩ := S.make_ok ha ht hr
  refine ⟨(makeS O ω N B k row t).val, M + 1, within_defer _ h3, ?_, by simp [orderS, h1, need, left]⟩
  simp only [orderS, h1, List.reverse_nil, List.append_nil, Leads]
  exact h2

/-- The steps of `outerS`: the event on the copy that answers, and two rounds. -/
def outerE (E F : ℕ) : ℕ := F + 2 * E + 8

/-- **An event before the block.** -/
theorem outer_ok (ha : Known A N B a) (ha' : Known A N B a') {s : Slot β} (h : SlotOk O inv T N B ω A E F d a k s) {x : ℕ} (off : Off x a a')
    (hx : (x : ℤ) ≤ bd N M k) (q : ∀ i, k * M ≤ i → i < (k + 1) * M → a.toArray.getD i none = a'.toArray.getD i none) {add : Bool} {I : Jump}
    (hc : Change add (front a (bd N M k)) (front a' (bd N M k)) (some I)) {t t' : Ordnode ℤ}
    (ht : TailOk a (bd N M k) t) (ht' : TailOk a' (bd N M k) t') :
    let e := outerS O N B k E t t' I add s
    SlotOk O inv T N B ω A E F d a' k e.val.1 ∧ Change add (front a (bd N M (k + 1))) (front a' (bd N M (k + 1))) e.val.2 ∧ e.cost ≤ outerE E F := by
  obtain ⟨h1, h2, ⟨u, h3, h4⟩, ⟨m, h5, h6⟩⟩ := h
  obtain ⟨p, p1, p2, p3⟩ := units_paid E F
  have five := S.five
  have cheap := S.outer
  -- the event on any right copy
  have one : ∀ (st : β) (w : ℕ), O7.SlotOk inv T N B ω A a k ⟨st, w⟩ → (applyS O N B k (.outer t t' I add) st).cost ≤ F ∧
      O7.SlotOk inv T N B ω A a' k ⟨(applyS O N B k (.outer t t' I add) st).val.1, w⟩ ∧
      Change add (front a (bd N M (k + 1))) (front a' (bd N M (k + 1))) (applyS O N B k (.outer t t' I add) st).val.2 := by
    intro st w hw
    obtain ⟨e1, e2, e3⟩ := S.set.external_ok ha ha' hw off hx hc ht ht'
    dsimp only at e3
    simp only [applyS, val_bind, cost_bind, cost_tick]
    exact ⟨by omega, e1, e2⟩
  have j1 := h5.push (P' := fun st => O7.SlotOk inv T N B ω A a' k ⟨st, s.seen⟩) (e := .outer t t' I add) fun st hw =>
    ⟨by simpa [units] using (one st _ hw).1, (one st _ hw).2.1⟩
  obtain ⟨j2, j3⟩ := roundsS_ok (by omega) S.two p1 p2 2 j1
  obtain ⟨o1, o2, o3⟩ := one s.st u h4
  simp only [outerS, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
  refine ⟨⟨?_, h2, ⟨u, h3, o2⟩, ⟨_, j2, fun q => ?_⟩⟩, o3, by unfold outerE; omega⟩
  · refine h1.congr fun i i1 _ => ?_
    unfold cellsOf
    split_ifs with w
    · exact q i i1 w
    · rfl
  · have := h6 q
    obtain rfl := p3 q
    simp only [units]
    omega

/-- The steps of an event in a block, for the block itself, if the budget is large enough. -/
def innerE (T M E F n : ℕ) : ℕ := (T + M / T) * F + share T M * (E + 3) + lg n + 3

/-- What is added if it is too small: a build. -/
def late (M E F : ℕ) : ℕ := if F ≤ E then 0 else (M + 1) * F

/-- **An event in the block.** -/
theorem inner_ok (ha : Known A N B a) (ha' : Known A N B a') {s : Slot β} (h : SlotOk O inv T N B ω A E F d a k s)
    {x : ℕ} {v : ℤ} (off : Off x a a') (hx : bd N M k < x ∧ (x : ℤ) ≤ bd N M (k + 1)) (hv : |v| ≤ B) {add : Bool}
    (ea : a' = a.set x (if add then some v else none)) (hN : x < N) (hk : k = x / M)
    (hz : ((x : ℤ), v) ∈ points (if add then a' else a) ∧
      (points (if add then a' else a)).erase ((x : ℤ), v) = points (if add then a else a'))
    {t : Ordnode ℤ} (ht : TailOk a (bd N M k) t) :
    let e := innerS O T ω N B k E t x v add s
    SlotOk O inv T N B ω A E F d a' k e.val.1 ∧ Change add (front a (bd N M (k + 1))) (front a' (bd N M (k + 1))) e.val.2 ∧
      e.cost ≤ innerE T M E F (big N M B) + late M E F := by
  obtain ⟨h1, h2, ⟨u, h3, h4⟩, ⟨m, h5, h6⟩⟩ := h
  obtain ⟨p, p1, p2, p3⟩ := units_paid E F
  have five := S.five
  have cheap := S.inner
  have one : ∀ (st : β) (w : ℕ), O7.SlotOk inv T N B ω A a k ⟨st, w⟩ → 2 * w + 2 ≤ T →
      (applyS O N B k (.inner t x v add) st).cost ≤ (T + M / T) * F ∧
      O7.SlotOk inv T N B ω A a' k ⟨(applyS O N B k (.inner t x v add) st).val.1, w + 1⟩ ∧
      Change add (front a (bd N M (k + 1))) (front a' (bd N M (k + 1))) (applyS O N B k (.inner t x v add) st).val.2 := by
    intro st w hw two
    obtain ⟨e1, e2, e3⟩ := S.set.event_ok ha ha' hw two off hx hv hz ht
    simp only [applyS, val_bind, cost_bind, cost_tick]
    refine ⟨?_, e1, e2⟩
    have h7 := Nat.mul_le_mul_left (T + M / T) cheap
    have h8 : 1 ≤ T + M / T := (show 1 ≤ T by omega).trans (Nat.le_add_right _ _)
    dsimp only at e3
    rw [Nat.mul_comm] at e3
    rw [Nat.mul_add, Nat.mul_one] at h7
    omega
  -- the tree of cells
  have hM : 0 < M := S.set.one_le
  have hx1 : k * M ≤ x := by rw [hk]; exact Nat.div_mul_le_self x M
  have hx2 : x < (k + 1) * M := by rw [hk, Nat.mul_comm]; exact Nat.lt_mul_div_succ x hM
  have hx3 : x - k * M < 2 ^ d := by have := S.room; rw [Nat.add_one_mul] at hx2; omega
  obtain ⟨r1, r2⟩ := putS_ok (if add then some v else none) d s.row (k * M) (x - k * M) h1 hx3
  rw [show k * M + (x - k * M) = x by omega, ← cellsOf_set (by rw [ha.len]; exact hN) hx2, ← ea] at r1
  -- the job
  have j1 := h5.push (P' := fun st => O7.SlotOk inv T N B ω A a' k ⟨st, s.seen + 1⟩) (e := .inner t x v add) fun st hw =>
    ⟨(one st _ hw (by omega)).1, (one st _ hw (by omega)).2.1⟩
  obtain ⟨j2, j3⟩ := roundsS_ok (by omega) S.two p1 p2 (share T M) j1
  rw [show units T M (.inner t x v add) = T + M / T from rfl] at j2
  have j4 : F ≤ E → m + (T + M / T + 1) - share T M * p ≤ left T M (s.seen + 1) := fun q => by
    have := h6 q
    rw [p3 q, Nat.mul_one, ← left_succ]
    omega
  obtain ⟨o1, o2, o3⟩ := one s.st u h4 (by omega)
  have high := S.high
  have time : 1 + (applyS O N B k (.inner t x v add) s.st).cost + (putS (if add then some v else none) s.row (x - k * M)).cost +
      (roundsS O N B k E (share T M) ⟨s.job.now, .inner t x v add :: s.job.back⟩).cost ≤ innerE T M E F (big N M B) := by
    unfold innerE; omega
  by_cases w : s.seen + 1 < T / 4
  · simp only [innerS, w, ↓reduceIte, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
    exact ⟨⟨r1, w, ⟨u + 1, by simp only; omega, o2⟩, ⟨_, j2, j4⟩⟩, o3, by omega⟩
  · have ht' := ht.congr (front_low off hx.1)
    have next := S.order_ok ha' ht' r1
    cases hr : (roundsS O N B k E (share T M) ⟨s.job.now, .inner t x v add :: s.job.back⟩).val.ready with
    | some st =>
      -- the new copy is ready
      have g := j2.done hr
      rw [show s.seen + 1 = T / 4 by omega] at g
      simp only [innerS, w, ↓reduceIte, hr, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
      exact ⟨⟨r1, by simp only; omega, ⟨T / 4, by simp, g⟩, ⟨_, next, fun _ => le_rfl⟩⟩, o3, by omega⟩
    | none =>
      -- it is late, so the budget is too small
      have slow : ¬ F ≤ E := fun q => by
        have := j4 q
        rw [show s.seen + 1 = T / 4 by omega, left_zero five] at this
        obtain ⟨st, h⟩ := (j2.mono (fun _ h => h) this).take (by omega)
        rw [hr] at h
        exact absurd h (by simp)
      obtain ⟨-, m2, m3⟩ := S.make_ok ha' ht' r1
      have l : late M E F = (M + 1) * F := ite_eq_right slow
      simp only [innerS, w, ↓reduceIte, hr, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
      exact ⟨⟨r1, by simp only; omega, ⟨0, Nat.zero_le _, m2⟩, ⟨_, next, fun _ => le_rfl⟩⟩, o3, by omega⟩

end Rig

end DynLIS.CubeOuter.Slow
