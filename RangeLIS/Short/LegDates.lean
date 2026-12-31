import RangeLIS.Short.ClaimsFan
import RangeLIS.Short.ClockRun
import RangeLIS.Curve.AWorld

/-!
# Short proof, leg calculations, 1: the dates of a part and of its parent

**Paper:** `sec:periods`.  A part is told of a save only if it had an event.  So its own last save may be earlier than that of its parent, but nothing has concerned it in between.

`cnt F l`: the number of events since the last `renew`, as `Seat.step` counts.
* `child_dates`: `cnt` is the number of events of the part since the last save of the *parent*; between the two last saves, and between the two present dates, there is no event of the part; the part is finished if the parent is and it had an event.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Truth Place Seed)
open Clock (last)

/-- The counter of `Seat.step`. -/
def cntStep (F : Ev → Option Ev) (k : ℕ) (c : ℕ × Cmd) : ℕ := match c.2 with
  | .event v => if (F v).isSome then k + 1 else k
  | .finish => k
  | .renew => 0
def cnt (F : Ev → Option Ev) (l : List (ℕ × Cmd)) : ℕ := l.foldl (cntStep F) 0

theorem cnt_snoc (F : Ev → Option Ev) (l : List (ℕ × Cmd)) (c : ℕ × Cmd) : cnt F (l ++ [c]) = cntStep F (cnt F l) c := by simp [cnt]

theorem flag_cnt (F : Ev → Option Ev) (l : List (ℕ × Cmd)) : flagOf F false l = decide (0 < cnt F l) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l c ih =>
    obtain ⟨D, c⟩ := c
    rw [flagOf_append, cnt_snoc, ih]
    cases c with
    | event v => cases h : F v <;> simp [flagOf, cntStep, h]
    | finish => show decide _ = decide _; rfl
    | renew => simp [flagOf, cntStep]

variable {W : Truth} {r : Life} {G : Given}

/-- The commands for the part, after `k` commands of the parent. -/
def partCs (W : Truth) (r : Life) (G : Given) (k : ℕ) : List (ℕ × Cmd) := thin (toward W.X W.n r.G.I.g G.I) false (r.cs.take k)

/-- The life of the part, until the present date of the parent. -/
def partLife (W : Truth) (r : Life) (G : Given) (k : ℕ) : Life := ⟨G, partCs W r G k, r.date k⟩

def partCnt (W : Truth) (r : Life) (G : Given) (k : ℕ) : ℕ := cnt (toward W.X W.n r.G.I.g G.I) (r.cs.take k)

theorem part_right (h : r.Right W) (f : G.Fits W r.G.I.D₀ r.G) (k : ℕ) : (partLife W r G k).Right W :=
  child_right (k₀ := 0) (k₁ := k) h (Nat.zero_le k) (fun D e => absurd (h.renew 0 D e).1 (by omega)) f

theorem partCs_succ {k : ℕ} {c : ℕ × Cmd} (hc : r.cs[k]? = some c) : partCs W r G (k + 1) = partCs W r G k ++ thin (toward W.X W.n r.G.I.g G.I) (decide (0 < partCnt W r G k)) [c] := by
  unfold partCs partCnt
  rw [List.take_add_one, hc, Option.toList_some, thin_append, flag_cnt]

theorem partCnt_succ {k : ℕ} {c : ℕ × Cmd} (hc : r.cs[k]? = some c) : partCnt W r G (k + 1) = cntStep (toward W.X W.n r.G.I.g G.I) (partCnt W r G k) c := by
  unfold partCnt
  rw [List.take_add_one, hc, Option.toList_some, cnt_snoc]

/-- The last save and the present date of the part. -/
def partSave (W : Truth) (r : Life) (G : Given) (k : ℕ) : ℕ := last G (partCs W r G k)

theorem own_nil_append {J : Place} {u v t : ℕ} (h1 : u ≤ v) (h2 : v ≤ t) (e1 : J.own W u v = []) (e2 : J.own W v t = []) : J.own W u t = [] := by
  rw [Place.own_split h1 h2, e1, e2]; rfl

theorem child_dates (h : r.Right W) (f : G.Fits W r.G.I.D₀ r.G) : ∀ k ≤ r.cs.length,
    partCnt W r G k = (G.I.own W (r.saved k) (r.date k)).length ∧ (partSave W r G k ≤ r.saved k ∧ r.saved k ≤ r.date k) ∧ G.I.own W (partSave W r G k) (r.saved k) = [] ∧
      (Clock.Ended (partCs W r G k) ↔ r.fin k ∧ 0 < partCnt W r G k)
  | 0, _ => by
    have e : partCs W r G 0 = [] := by simp [partCs, thin]
    refine ⟨?_, ⟨?_, le_rfl⟩, ?_, ?_⟩
    · show partCnt W r G 0 = (G.I.own W r.G.I.D₀ r.G.I.D₀).length
      rw [Curve.Ind.Place.own_self]; simp [partCnt, cnt]
    · unfold partSave; rw [e]; exact f.born.le
    · unfold partSave; rw [e]; show G.I.own W G.I.D₀ r.G.I.D₀ = []; rw [f.born]; exact Curve.Ind.Place.own_self _
    · rw [e]
      refine ⟨fun q => absurd q Clock.not_ended_nil, fun q => ?_⟩
      obtain ⟨D, q⟩ := q.1; simp at q
  | k + 1, hk => by
    obtain ⟨i1, ⟨i2, i2'⟩, i3, i4⟩ := child_dates h f k (by omega)
    obtain ⟨c, hc⟩ : ∃ c, r.cs[k]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have d1 : r.date (k + 1) = c.1 := Clock.date_succ hc
    have s1 : r.saved (k + 1) = if c.2.isRenew then c.1 else r.saved k := Clock.saved_succ hc
    have f1 : r.fin (k + 1) ↔ c.2 = .finish := Clock.fin_succ hc
    have le : r.date k ≤ c.1 := (Clock.date_le h hc le_rfl).2.1
    have nx := Clock.dated_next h hc
    have own' : G.I.own W (r.date k) c.1 = (c.2.event?.bind (toward W.X W.n r.G.I.g G.I)).toList := by
      have e0 : (r.G.I.dated W (r.date k) c.1).map Prod.snd = r.G.I.own W (r.date k) c.1 := Curve.Ind.Logs.dated_own le
      rw [own_toward f.sub, ← e0, nx]
      cases c.2.event? with
      | none => rfl
      | some v => cases q : toward W.X W.n r.G.I.g G.I v <;> simp [q]
    have cs' := partCs_succ (W := W) (G := G) hc
    have ct := partCnt_succ (W := W) (G := G) hc
    rw [d1, s1]
    unfold partSave at i2 i3 ⊢
    rw [f1, cs', ct]
    obtain ⟨D, c⟩ := c
    cases c with
    | event v =>
      have sp : (G.I.own W (r.saved k) D).length = partCnt W r G k + (toward W.X W.n r.G.I.g G.I v).toList.length := by
        rw [Place.own_split i2' le, List.length_append, ← i1]
        have := congrArg List.length own'
        simpa [Cmd.event?] using this
      simp only [Cmd.isRenew, Bool.false_eq_true, ite_false]
      cases q : toward W.X W.n r.G.I.g G.I v with
      | none =>
        rw [q] at sp
        simp only [thin, q, List.append_nil, cntStep]
        exact ⟨by simpa using sp.symm, ⟨i2, i2'.trans le⟩, i3, by
          refine ⟨fun e => ?_, fun e => by cases e.1⟩
          have := (Clock.fin_next h hc).1 (i4.1 e).1
          simp at this⟩
      | some w =>
        rw [q] at sp
        simp only [thin, q, cntStep]
        exact ⟨by simpa using sp.symm, ⟨by rw [Clock.last_push]; exact i2, i2'.trans le⟩, by rw [Clock.last_push]; exact i3, by rw [Clock.ended_push]; simp⟩
    | finish =>
      have D' : G.I.own W (r.date k) D = [] := by simpa [Cmd.event?] using own'
      have sp : (G.I.own W (r.saved k) D).length = partCnt W r G k := by
        rw [Place.own_split i2' le, D', List.append_nil, ← i1]
      simp only [Cmd.isRenew, Bool.false_eq_true, ite_false, cntStep]
      refine ⟨sp.symm, ⟨?_, i2'.trans le⟩, ?_, ?_⟩
      · by_cases p : 0 < partCnt W r G k <;> simp only [thin, p, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false, List.append_nil]
        · rw [Clock.last_push]; exact i2
        · exact i2
      · by_cases p : 0 < partCnt W r G k <;> simp only [thin, p, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false, List.append_nil]
        · rw [Clock.last_push]; exact i3
        · exact i3
      · by_cases p : 0 < partCnt W r G k <;> simp only [thin, p, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false, List.append_nil]
        · rw [Clock.ended_push]; simp
        · rw [i4]; simp [p]
    | renew =>
      have D' : G.I.own W (r.date k) D = [] := by simpa [Cmd.event?] using own'
      simp only [Cmd.isRenew, ite_true, cntStep]
      refine ⟨by rw [Curve.Ind.Place.own_self]; rfl, ⟨?_, le_rfl⟩, ?_, ?_⟩
      · by_cases p : 0 < partCnt W r G k <;> simp only [thin, p, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false, List.append_nil]
        · rw [Clock.last_push]; exact le_rfl
        · exact i2.trans (i2'.trans le)
      · by_cases p : 0 < partCnt W r G k <;> simp only [thin, p, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false, List.append_nil]
        · rw [Clock.last_push]; exact Curve.Ind.Place.own_self _
        · refine own_nil_append i2 (i2'.trans le) i3 (own_nil_append i2' le (List.eq_nil_of_length_eq_zero ?_) D')
          omega
      · by_cases p : 0 < partCnt W r G k <;> simp only [thin, p, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false, List.append_nil]
        · rw [Clock.ended_push]; simp
        · rw [i4]; simp [p]

/-- The date of the last command of the part: nothing has concerned the part since. -/
theorem child_date (h : r.Right W) (f : G.Fits W r.G.I.D₀ r.G) (k : ℕ) : let c := partLife W r G k
    c.date c.cs.length ≤ r.date k ∧ G.I.own W (c.date c.cs.length) (r.date k) = [] ∧ partSave W r G k ≤ c.date c.cs.length := by
  intro c
  have R := part_right h f k
  have d := Clock.date_now R (k := c.cs.length) le_rfl
  have e := Clock.evs_take R (k := c.cs.length) le_rfl
  rw [List.take_length] at e
  have e2 : Clock.evs c.cs = G.I.dated W G.I.D₀ (r.date k) := Clock.Right.evs R
  rw [e2] at e
  have e3 : G.I.dated W (c.date c.cs.length) (r.date k) = [] := by
    have := Curve.Ind.Comp.dated_append (W := W) (I := G.I) d.1 (show c.date c.cs.length ≤ r.date k from d.2)
    have e' : G.I.dated W G.I.D₀ (r.date k) = G.I.dated W G.I.D₀ (c.date c.cs.length) := e
    have this : G.I.dated W G.I.D₀ (r.date k) = _ := this
    rw [e'] at this
    exact List.append_cancel_left (as := G.I.dated W G.I.D₀ (c.date c.cs.length)) (by rw [List.append_nil]; exact this.symm)
  refine ⟨d.2, (Clock.own_flat d.2).1 e3, ?_⟩
  -- the last save is one of the dates
  show c.saved c.cs.length ≤ _
  unfold Life.saved
  cases q : (((c.cs.take c.cs.length).filter fun c => c.2.isRenew).map Prod.fst).getLast? with
  | none => exact d.1
  | some D =>
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_of_getLast? q)
    exact (R.dates c.cs.length).2.1 x (List.mem_filter.1 hx).1

end RangeLIS.Short
