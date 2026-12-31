module

public import RangeLIS.Corridor.ValSweepRow

/-!
# A lane at a boundary, its request, and one step forward

`LaneAt t m L`: the lane `L` stands for the midpoint `m` at boundary `t`. `ReqAt t m q`: `q` is its request to child `t`, in the opposite
direction. The request is one that a procedure may be given (`ReqAt.ok`), the requests of ordered midpoints are ordered
(`ReqAt.before`), its weights are the present prefix scores (`ReqAt.weight`), and the answer of `profiles` is the next lane (`laneNext_at`).
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V4

open Steps

variable {n : ℕ} {v : View} {rev : Bool} {m : Mid} {t : ℕ}

/-- What the children say in the opposite direction: child `t` of the direction `rev` stands for `u`. -/
def KidOK (n : ℕ) (v : View) (rev : Bool) (t : ℕ) (u : View) : Prop :=
  ∀ x z, x ≤ n → z ≤ n → u.C n (!rev) (n - z) (n - x) = v.A n rev t x z ∧ u.C₀ n (!rev) (n - z) (n - x) = v.A₀ n rev t x z ∧
    T (u.next n (!rev)) (n - z) (n - x) = v.P₀ n rev t x z

/-- The difference of the prefix scores at boundary `t`, in the coordinates of the opposite direction. -/
def dif (n : ℕ) (v : View) (rev : Bool) (m : Mid) (t y : ℕ) : ℤ :=
  v.P n rev t m.ask.x (n - y) - v.P₀ n rev t m.ask.x (n - y)

structure LaneAt (n : ℕ) (v : View) (rev : Bool) (t : ℕ) (m : Mid) (L : Lane) : Prop where
  ask : L.ask = m.ask
  lb : L.lb = m.lb.map (List.drop (t + 1))
  rb : L.rb = m.rb.map (List.drop (t + 1))
  lo : L.lo = m.lo v t
  hi : L.hi = m.hi n t
  runs : Shows L.runs (dif n v rev m t) (n - m.hi n t) (n - m.lo v t)

structure ReqAt (n : ℕ) (v : View) (rev : Bool) (t : ℕ) (m : Mid) (q : Req) : Prop where
  box : q.box = ⟨n - m.hi n (t + 1), n - m.lo v (t + 1), n - m.hi n t, n - m.lo v t⟩
  y : q.y = n - m.ask.x
  runs : Shows q.runs (dif n v rev m t) (n - m.hi n t) (n - m.lo v t)

/-! ### The rows of the program are the rows of the statement -/

theorem nbTail_eq (o : Option (List ℕ)) : nbTail o = o.map (List.drop 1) := by
  rcases o with _ | _ | _ <;> rfl

theorem nbTail_drop (o : Option (List ℕ)) (t : ℕ) : nbTail (o.map (List.drop t)) = o.map (List.drop (t + 1)) := by
  rcases o with _ | l
  · rfl
  · simp [nbTail_eq, List.drop_drop]

theorem nbHead_drop (e : ℕ) {l : List ℕ} {t : ℕ} (h : t < l.length) : nbHead e (some (l.drop t)) = bdF l t := by
  rw [List.drop_eq_getElem_cons h]
  exact (List.getD_eq_getElem l 0 h).symm

theorem nbHead_zero (o : Option (List ℕ)) (t : ℕ) : nbHead 0 (o.map (List.drop t)) = (o.map fun l => bdF l t).getD 0 := by
  rcases o with _ | l
  · rfl
  · rcases Nat.lt_or_ge t l.length with h | h
    · exact nbHead_drop 0 h
    · simp [List.drop_eq_nil_of_le h, nbHead, bdF, List.getD, h]

theorem nbHead_of_lt (e : ℕ) (o : Option (List ℕ)) (t : ℕ) (ho : ∀ l, o = some l → t < l.length) :
    nbHead e (o.map (List.drop t)) = (o.map fun l => bdF l t).getD e := by
  rcases o with _ | l
  · rfl
  · exact nbHead_drop e (ho l rfl)

theorem laneRow_eq (R : RowOK n v rev m) {L : Lane} (hL : LaneAt n v rev t m L) (ht : t < v.k) {last : Bool}
    (hlast : last = true ↔ t + 1 = v.k) : laneRow n last L = (m.lo v (t + 1), m.hi n (t + 1)) := by
  have h1 : nbHead 0 L.lb = (m.lb.map fun l => bdF l (t + 1)).getD 0 := by rw [hL.lb, nbHead_zero]
  have h2 : nbHead n L.rb = (m.rb.map fun l => bdF l (t + 1)).getD n := by
    rw [hL.rb, nbHead_of_lt]
    intro l hl
    rw [R.rbl l hl]; omega
  unfold laneRow
  rw [h1, h2, hL.ask]
  simp only [Mid.lo, Mid.hi, rowLo, rowHi, Nat.succ_ne_zero, ite_false]
  by_cases h : t + 1 = v.k
  · simp [h, hlast.2 h]
  · have h' : last = false := by exact Bool.eq_false_iff.2 fun h2 => h (hlast.1 h2)
    simp [h, h']

theorem laneStart_at (R : RowOK n v rev m) : LaneAt n v rev 0 m (laneStart n m) := by
  refine ⟨rfl, nbTail_eq _, nbTail_eq _, R.first.1.symm, R.first.2.symm, ?_⟩
  rw [R.first.1, R.first.2]
  refine ⟨⟨rfl, rfl, le_rfl⟩, fun y _ h2 => ?_⟩
  simp [laneStart, runAt, h2, dif, P_zero, P₀_zero]

theorem laneReq_at (R : RowOK n v rev m) {L : Lane} (hL : LaneAt n v rev t m L) (ht : t < v.k) {last : Bool}
    (hlast : last = true ↔ t + 1 = v.k) : ReqAt n v rev t m (laneReq n last L) := by
  refine ⟨?_, ?_, hL.runs⟩
  · simp only [laneReq, laneRow_eq R hL ht hlast, hL.lo, hL.hi]
  · simp only [laneReq, hL.ask]

/-! ### The request -/

theorem ReqAt.ok (R : RowOK n v rev m) (ht : t < v.k) {q : Req} (h : ReqAt n v rev t m q) : ReqOK n q := by
  have h1 := R.ne t ht.le
  have h2 := R.ne (t + 1) ht
  have h3 := R.loS t ht
  have h4 := R.hiS t ht
  have h5 := R.low t ht.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.box]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
  · rw [h.box, h.y]; simp only; omega
  · rw [h.y]; omega
  · rw [h.box]; exact h.runs.1

theorem ReqAt.before {m' : Mid} (h : ∀ t ≤ v.k, m'.hi n t ≤ m.lo v t) (ht : t < v.k) {q q' : Req} (hq : ReqAt n v rev t m q)
    (hq' : ReqAt n v rev t m' q') : q.box.Before q'.box := by
  have h1 := h t ht.le
  have h2 := h (t + 1) ht
  rw [hq.box, hq'.box]
  refine ⟨?_, ?_⟩ <;> simp only <;> omega

/-- The weight of the end `n - s` is the present prefix score of `s`. -/
theorem ReqAt.weight (R : RowOK n v rev m) (ht : t < v.k) {u : View} (K : KidOK n v rev t u) {q : Req} (h : ReqAt n v rev t m q)
    {s : ℕ} (h1 : m.lo v t ≤ s) (h2 : s ≤ m.hi n t) : wt (u.next n (!rev)) q (n - s) = v.P n rev t m.ask.x s := by
  have h3 := R.top t ht.le
  have h4 := R.low t ht.le
  have h5 : n - (n - s) = s := by omega
  rw [wt, h.runs.2 _ (by omega) (by omega), h.y, (K m.ask.x s (by omega) (by omega)).2.2, dif, h5]
  ring

/-- The score that the child is asked to maximise, in forward coordinates. -/
theorem ReqAt.score (R : RowOK n v rev m) (ht : t < v.k) {u : View} (K : KidOK n v rev t u) {q : Req} (h : ReqAt n v rev t m q)
    {s z : ℕ} (hz : z ≤ n) (h1 : m.lo v t ≤ s) (h2 : s ≤ m.hi n t) :
    u.C n (!rev) (n - z) (n - s) + wt (u.next n (!rev)) q (n - s) = v.P n rev t m.ask.x s + v.A n rev t s z := by
  have h3 := R.top t ht.le
  rw [h.weight R ht K h1 h2, (K s z (by omega) hz).1]
  ring

/-- **One step forward.** -/
theorem ReqAt.gap (R : RowOK n v rev m) (ht : t < v.k) {u : View} (K : KidOK n v rev t u) {q : Req} (h : ReqAt n v rev t m q)
    {y : ℕ} (h1 : q.box.x0 ≤ y) (h2 : y ≤ q.box.x1) : u.gap n (!rev) q y = dif n v rev m (t + 1) y := by
  rw [h.box] at h1 h2
  simp only at h1 h2
  have a1 := R.top (t + 1) ht
  have a2 := R.ne (t + 1) ht
  have a3 := R.top t ht.le
  have a4 := R.ne t ht.le
  have a5 := R.low t ht.le
  have a6 := R.loS t ht
  obtain ⟨z, hz, z1, z2⟩ : ∃ z, y = n - z ∧ m.lo v (t + 1) ≤ z ∧ z ≤ m.hi n (t + 1) := ⟨n - y, by omega, by omega, by omega⟩
  subst hz
  have hzn : n - (n - z) = z := by omega
  rw [View.gap, dif, hzn]
  congr 1
  · rw [gain, h.box, ← R.step ht z1 z2]
    have e : max (n - z) (n - m.hi n t) = n - min (m.hi n t) z := by omega
    simp only
    rw [e]
    exact opt_refl (by omega) (by omega) fun s s1 s2 => h.score R ht K (by omega) s1 (by omega)
  · rw [h.y, P₀_succ v n rev t (show m.ask.x ≤ z by omega)]
    refine opt_refl (by omega) (by omega) fun s s1 s2 => ?_
    rw [(K s z (by omega) (by omega)).2.1, (K m.ask.x s (by omega) (by omega)).2.2]
    ring

theorem laneNext_at (R : RowOK n v rev m) {L : Lane} (hL : LaneAt n v rev t m L) (ht : t < v.k) {last : Bool}
    (hlast : last = true ↔ t + 1 = v.k) {u : View} (K : KidOK n v rev t u) {rs : List Run}
    (hrs : Shows rs (u.gap n (!rev) (laneReq n last L)) (laneReq n last L).box.x0 (laneReq n last L).box.x1) :
    LaneAt n v rev (t + 1) m (laneNext n last (L, rs)) := by
  have hq := laneReq_at R hL ht hlast
  refine ⟨hL.ask, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [laneNext]; rw [hL.lb, nbTail_drop]
  · simp only [laneNext]; rw [hL.rb, nbTail_drop]
  · simp only [laneNext, laneRow_eq R hL ht hlast]
  · simp only [laneNext, laneRow_eq R hL ht hlast]
  · have h1 := Shows.congr hrs fun y h1 h2 => hq.gap R ht K h1 h2
    rw [hq.box] at h1
    exact h1

end RangeLIS.Corridor.Alg.V4
