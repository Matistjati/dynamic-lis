import RangeLIS.Short.LegFan

/-!
# Short proof, leg calculations, 7: sums over groups and over commands

**Paper:** `lem:units` (b), (c), `lem:structure-time`: "a point and an event lie in one group", "each event is paid once".

* `counts`: in a right life there are at most as many `finish` as events, the events of the periods that have ended are disjoint, and there are at most `3 N` commands.
* `slab_sum`: a sum over the groups of something that is additive in the slabs.
* `parts_bill`: `Σ_f runB` of the groups is at most `runB` of the calculation.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Truth Place)

variable {W : Truth} {r : Life} {E : Env} {A : GMaker} {ω K h k b : ℕ} {C : CalcData} {Zs : List (List PaperText.Below.Pt)} {i₁ : ℤ} {leg : Bool}

/-- The number of events since the last save. -/
def unsaved (W : Truth) (r : Life) (k : ℕ) : ℕ := (r.G.I.own W (r.saved k) (r.date k)).length

/-- The events of the period that the command `i` ends, if it is `finish`. -/
def ended (W : Truth) (r : Life) (i : ℕ) : ℕ := match r.cs[i]? with
  | some (_, .finish) => unsaved W r i
  | _ => 0

theorem saved_le (h : r.Right W) : ∀ {k : ℕ}, k ≤ r.cs.length → r.G.I.D₀ ≤ r.saved k ∧ r.saved k ≤ r.date k
  | 0, _ => ⟨le_rfl, le_rfl⟩
  | k + 1, hk => by
    obtain ⟨c, hc⟩ : ∃ c, r.cs[k]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨a, b⟩ := saved_le h (k := k) (by omega)
    have := Clock.date_le h hc (Nat.le_refl k)
    rw [Clock.date_succ hc, Clock.saved_succ hc]
    split_ifs <;> omega

/-- One command, for the events since the last save. -/
theorem unsaved_succ (h : r.Right W) {c : ℕ × Cmd} (hc : r.cs[k]? = some c) : (r.G.I.own W (r.saved k) c.1).length = unsaved W r k + if c.2.event?.isSome then 1 else 0 := by
  have hk : k < r.cs.length := (List.getElem?_eq_some_iff.1 hc).1
  have le := (Clock.date_le h hc (Nat.le_refl k)).2.1
  have e0 : (r.G.I.dated W (r.date k) c.1).map Prod.snd = r.G.I.own W (r.date k) c.1 := Curve.Ind.Logs.dated_own le
  rw [Place.own_split (saved_le h hk.le).2 le, List.length_append, ← e0, Clock.dated_next h hc]
  unfold unsaved
  cases c.2.event? <;> simp

open Classical in
theorem counts (h : r.Right W) : ∀ {k : ℕ}, k ≤ r.cs.length → (r.renews k + (if r.fin k then 1 else 0) = r.finishes k ∧ k = r.events k + r.finishes k + r.renews k) ∧
    r.finishes k + (if ¬ r.fin k ∧ 0 < unsaved W r k then 1 else 0) ≤ r.events k ∧ (∑ i ∈ Finset.range k, ended W r i) + (if r.fin k then 0 else unsaved W r k) ≤ r.events k
  | 0, _ => by
    have f : ¬ r.fin 0 := fun ⟨_, h⟩ => by simp at h
    have p : unsaved W r 0 = 0 := by unfold unsaved; show (r.G.I.own W r.G.I.D₀ r.G.I.D₀).length = 0; rw [Curve.Ind.Place.own_self]; rfl
    simp [f, p, Life.renews, Life.finishes, Life.events]
  | k + 1, hk => by
    obtain ⟨⟨D, c⟩, hc⟩ : ∃ c, r.cs[k]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨⟨i1, i2⟩, i3, i4⟩ := counts h (k := k) (by omega)
    have fs := Clock.fin_succ hc
    have fn := Clock.fin_next h hc
    have ps := unsaved_succ h hc
    have t : r.cs.take (k + 1) = r.cs.take k ++ [(D, c)] := by rw [List.take_add_one, hc]; rfl
    have ev : r.events (k + 1) = r.events k + if c.event?.isSome then 1 else 0 := by unfold Life.events; rw [t, List.countP_append, List.countP_singleton]
    have rn : r.renews (k + 1) = r.renews k + if c.isRenew then 1 else 0 := by unfold Life.renews; rw [t, List.countP_append, List.countP_singleton]
    have fi : r.finishes (k + 1) = r.finishes k + if c.isFinish then 1 else 0 := by unfold Life.finishes; rw [t, List.countP_append, List.countP_singleton]
    have en : ended W r k = if c.isFinish then unsaved W r k else 0 := by unfold ended; rw [hc]; cases c <;> rfl
    have pn : unsaved W r (k + 1) = if c.isRenew then 0 else unsaved W r k + if c.event?.isSome then 1 else 0 := by
      unfold unsaved at ps ⊢
      rw [Clock.date_succ hc, Clock.saved_succ hc]
      by_cases q : c.isRenew
      · rw [ite_eq_left q, ite_eq_left q, Curve.Ind.Place.own_self]; rfl
      · rw [ite_eq_right q, ite_eq_right q]; exact ps
    rw [Finset.sum_range_succ, ev, rn, fi, en, pn]
    cases c with
    | event v =>
      have n1 : ¬ r.fin (k + 1) := fun q => by cases fs.1 q
      have n0 : ¬ r.fin k := fun q => by have := fn.1 q; simp at this
      simp only [n1, n0, Cmd.event?, Cmd.isRenew, Cmd.isFinish, ite_true, ite_false, Option.isSome_some, Bool.false_eq_true, not_false_eq_true, true_and] at *
      refine ⟨⟨by omega, by omega⟩, ?_, by omega⟩
      split_ifs at i3 ⊢ <;> omega
    | finish =>
      have n1 : r.fin (k + 1) := fs.2 rfl
      have n0 : ¬ r.fin k := fun q => by have := fn.1 q; simp at this
      have pos : 0 < unsaved W r k := by
        have := (h.finish k D hc).1
        have e : (r.G.I.own W (r.saved k) D).length = unsaved W r k := by simpa [Cmd.event?] using ps
        omega
      simp only [n1, n0, pos, Cmd.event?, Cmd.isRenew, Cmd.isFinish, ite_true, ite_false, Option.isSome_none, Bool.false_eq_true, not_false_eq_true, not_true_eq_false, false_and, true_and] at *
      omega
    | renew =>
      have n1 : ¬ r.fin (k + 1) := fun q => by cases fs.1 q
      have n0 : r.fin k := (fn.2 rfl).1
      simp only [n1, n0, Cmd.event?, Cmd.isRenew, Cmd.isFinish, ite_true, ite_false, Option.isSome_none, Bool.false_eq_true, not_false_eq_true, not_true_eq_false, false_and, true_and, lt_irrefl] at *
      omega

/-! ### Sums over the groups -/

theorem slab_sum {φ : ℤ → ℤ → ℕ} (sl : Curve.Pass.Slabs φ) {J : Place} (H : C.CutsOk J) : ∑ f ∈ Finset.range C.t, φ (C.cut f) (C.cut (f + 1)) ≤ φ J.a J.b := by
  obtain ⟨⟨t1, -⟩, ⟨c1, c2⟩, c3⟩ := H
  have key : ∀ s, s + 1 ≤ C.t → C.cut 0 ≤ C.cut (s + 1) ∧ ∑ f ∈ Finset.range (s + 1), φ (C.cut f) (C.cut (f + 1)) ≤ φ (C.cut 0) (C.cut (s + 1)) := by
    intro s
    induction s with
    | zero => intro hs; rw [Finset.sum_range_one]; exact ⟨c3 0 (by omega), le_rfl⟩
    | succ s ih =>
      intro hs
      obtain ⟨a, b⟩ := ih (by omega)
      have c := c3 (s + 1) (by omega)
      rw [Finset.sum_range_succ]
      exact ⟨a.trans c, (Nat.add_le_add_right b _).trans (sl _ _ _ a c)⟩
  obtain ⟨s, hs⟩ : ∃ s, C.t = s + 1 := ⟨C.t - 1, by omega⟩
  have := (key s (by omega)).2
  rw [← hs, c1, c2] at this; exact this

/-- Points and events of the groups. -/
theorem own_sum (H : C.CutsOk r.G.I) (D : ℕ) : ∑ f ∈ Finset.range C.t, ((C.slab r.G.I (f + 1)).own W r.G.I.D₀ D).length ≤ (r.G.I.own W r.G.I.D₀ D).length :=
  slab_sum (φ := fun x y => ((⟨r.G.I.g, x, y, r.G.I.d, r.G.I.e, r.G.I.D₀⟩ : Place).own W r.G.I.D₀ D).length) (Curve.Ind.locs_add W r.G.I.g r.G.I.d r.G.I.e r.G.I.D₀ D) H

theorem pop_sum (H : C.CutsOk r.G.I) (D : ℕ) : ∑ f ∈ Finset.range C.t, ((C.slab r.G.I (f + 1)).pop W D).card ≤ (r.G.I.pop W D).card :=
  slab_sum (φ := fun x y => ((⟨r.G.I.g, x, y, r.G.I.d, r.G.I.e, r.G.I.D₀⟩ : Place).pop W D).card) (Curve.Ind.pops_add W r.G.I.g r.G.I.d r.G.I.e r.G.I.D₀ D) H

theorem div_sum {ι : Type} (s : Finset ι) (f : ι → ℕ) (d : ℕ) : ∑ i ∈ s, f i / d ≤ (∑ i ∈ s, f i) / d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (Nat.add_le_add_left ih _).trans Nat.div_add_div_le_add_div

theorem events_own (h : r.Right W) (hk : k ≤ r.cs.length) : r.events k = (r.G.I.own W r.G.I.D₀ (r.date k)).length := by
  have a := Clock.evs_take h hk
  have e0 : (r.G.I.dated W r.G.I.D₀ (r.date k)).map Prod.snd = r.G.I.own W r.G.I.D₀ (r.date k) := Curve.Ind.Logs.dated_own (Clock.date_now h hk).1
  rw [← e0, List.length_map, ← a, Clock.evs_count]; rfl

theorem fin_event {v : Ev} : (Cmd.event v).isFinish = false := rfl
theorem fin_finish : Cmd.finish.isFinish = true := rfl
theorem fin_renew : Cmd.renew.isFinish = false := rfl

theorem thin_finishes (F : Ev → Option Ev) : ∀ (l : List (ℕ × Cmd)) (b : Bool), (thin F b l).countP (fun c => c.2.isFinish) ≤ l.countP fun c => c.2.isFinish
  | [], _ => le_rfl
  | (D, .event v) :: l, b => by
    have a := thin_finishes F l true; have a' := thin_finishes F l b
    unfold thin
    cases F v <;> simp only [List.countP_cons, fin_event] <;> simpa
  | (D, .finish) :: l, b => by
    have a := thin_finishes F l b
    unfold thin
    cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false, List.countP_cons, fin_finish] <;> omega
  | (D, .renew) :: l, b => by
    have a := thin_finishes F l false; have a' := thin_finishes F l b
    unfold thin
    cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false, List.countP_cons, fin_renew] <;> simpa

/-- **All groups together**, in the numbers of `runB`. -/
theorem parts_bill (R : r.Ok W E) (H : CutDone W r.G.I r.G.N.g r.G.src r.G.i₀ i₁ leg C Zs) (I : ∀ f < C.t, Inside W E h r (partG W r C leg f)) (hk : k ≤ r.cs.length) :
    ∑ f ∈ Finset.range C.t, runB (partLife W r (partG W r C leg f) k) (partCs W r (partG W r C leg f) k).length (mass (partLife W r (partG W r C leg f) k) (partCs W r (partG W r C leg f) k).length) ≤ runB r k (mass r k) := by
  obtain ⟨S, hS⟩ : ∃ S, S = r.G.N.S := ⟨_, rfl⟩
  have N : ∀ f, (partG W r C leg f).N = r.G.N := fun f => by rw [partG_eq]
  have ev : ∀ f < C.t, (partLife W r (partG W r C leg f) k).events (partCs W r (partG W r C leg f) k).length = ((C.slab r.G.I (f + 1)).own W r.G.I.D₀ (r.date k)).length := fun f hf => by
    have a := events_own (part_right R.right (I f hf).fits k) (k := (partCs W r (partG W r C leg f) k).length) le_rfl
    have b := child_date R.right (I f hf).fits k
    have e : ((partG W r C leg f).I.own W (partG W r C leg f).I.D₀ (r.date k)).length = ((C.slab r.G.I (f + 1)).own W r.G.I.D₀ (r.date k)).length := by rw [partG_eq]; rfl
    have q := Place.own_split (W := W) (I := (partG W r C leg f).I) (Clock.date_now (part_right R.right (I f hf).fits k) (k := (partCs W r (partG W r C leg f) k).length) le_rfl).1 b.1
    have q2 : (partG W r C leg f).I.own W ((partLife W r (partG W r C leg f) k).date (partCs W r (partG W r C leg f) k).length) (r.date k) = [] := b.2.1
    rw [q2, List.append_nil] at q
    rw [a, ← e, show (partG W r C leg f).I.own W (partG W r C leg f).I.D₀ (r.date k) = _ from q]; rfl
  have fi : ∀ f, (partLife W r (partG W r C leg f) k).finishes (partCs W r (partG W r C leg f) k).length ≤ r.finishes k := fun f => by
    unfold Life.finishes; show List.countP _ (List.take _ (partCs W r (partG W r C leg f) k)) ≤ _
    rw [List.take_length]; exact thin_finishes _ _ _
  have sE := own_sum (W := W) (r := r) H.cuts (r.date k)
  rw [← events_own R.right hk] at sE
  have sP := pop_sum (W := W) (r := r) H.cuts r.G.I.D₀
  have zl : r.G.Z.length = (r.G.I.pop W r.G.I.D₀).card := by rw [R.right.list, Clock.pts_len]
  rw [← zl] at sP
  have one : ∀ f ∈ Finset.range C.t, runB (partLife W r (partG W r C leg f) k) (partCs W r (partG W r C leg f) k).length (mass (partLife W r (partG W r C leg f) k) (partCs W r (partG W r C leg f) k).length) ≤
      ((C.slab r.G.I (f + 1)).own W r.G.I.D₀ (r.date k)).length * r.G.N.S + r.finishes k * (r.G.N.g ^ 2 * r.G.N.S) * ((((C.slab r.G.I (f + 1)).pop W r.G.I.D₀).card + ((C.slab r.G.I (f + 1)).own W r.G.I.D₀ (r.date k)).length) / r.G.N.S ^ 2) := fun f hf => by
    have hf := Finset.mem_range.1 hf
    have z : (partLife W r (partG W r C leg f) k).G.Z.length = ((C.slab r.G.I (f + 1)).pop W r.G.I.D₀).card := by show (partG W r C leg f).Z.length = _; rw [partG_eq, Clock.pts_len]
    unfold runB mass
    rw [ev f hf, z, show (partLife W r (partG W r C leg f) k).G.N = r.G.N from N f]
    refine Nat.add_le_add_left ?_ _
    calc _ ≤ r.finishes k * _ := Nat.mul_le_mul_right _ (fi f)
      _ = _ := by ring
  refine (Finset.sum_le_sum one).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  unfold runB mass
  refine Nat.add_le_add (Nat.mul_le_mul_right _ sE) ?_
  rw [Nat.mul_assoc, ]
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((div_sum _ _ _).trans (Nat.div_le_div_right ?_)))
  rw [Finset.sum_add_distrib]; exact Nat.add_le_add sP sE

end RangeLIS.Short
