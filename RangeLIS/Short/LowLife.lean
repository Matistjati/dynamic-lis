import RangeLIS.Short.ClaimsLow
import RangeLIS.Short.LegSum
import RangeLIS.Short.TimeMoney

/-!
# Short proof, low calculations, 1: the life of the parts, in which `renew` comes at once

**Paper:** `sec:low-calculation`, *Save*: a low calculation replaces the units of its parts, sweeps and is finished in one step.  So its parts get `finish` and `renew` when it gets `finish` (`ahead`, `ClaimsLow.lean`).

`early r`: the life of the rectangle with every `renew` directly at its `finish`.  `pos r k`: the number of its commands after `k` commands of `r`.
* `pos_event`, `pos_finish`, `pos_renew`: which commands these are;
* `early_right`: the life is right; `early_dates`: its dates, saves and numbers: the last save is the present date as soon as the rectangle is finished.

So everything that is proved for a calculation that hands on its commands (`LegSeat` … `LegHere`) holds for the parts of a low calculation, with `early r` in the place of `r`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.LowT

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Truth Place)

variable {W : Truth} {r : Life} {E : Env} {k : ℕ}

theorem ahead_append : ∀ l l' : List (ℕ × Cmd), ahead (l ++ l') = ahead l ++ ahead l'
  | [], _ => rfl
  | (D, .finish) :: l, l' => by simp [ahead, ahead_append l l']
  | (_, .renew) :: l, l' => by simp [ahead, ahead_append l l']
  | (D, .event v) :: l, l' => by simp [ahead, ahead_append l l']

/-- What was given, with the name of the first start; a low rectangle has no sources, and `i₀` was not used. -/
def named (G : Given) : Given := { G with i₀ := G.I.d }

/-- The life for the parts. -/
def early (r : Life) : Life := ⟨named r.G, ahead r.cs, r.date r.cs.length⟩

def pos (r : Life) (k : ℕ) : ℕ := (ahead (r.cs.take k)).length

theorem early_take (r : Life) (k : ℕ) : (early r).cs.take (pos r k) = ahead (r.cs.take k) := by
  show (ahead r.cs).take _ = _
  conv_lhs => rw [← List.take_append_drop k r.cs, ahead_append]
  unfold pos; rw [List.take_left]

theorem pos_le (r : Life) (k : ℕ) : pos r k ≤ (early r).cs.length := by
  have := congrArg List.length (early_take r k)
  rw [List.length_take] at this; unfold pos at this ⊢; omega

theorem ahead_succ {c : ℕ × Cmd} (hc : r.cs[k]? = some c) : ahead (r.cs.take (k + 1)) = ahead (r.cs.take k) ++ ahead [c] := by
  rw [List.take_add_one, hc, ← ahead_append]; rfl

theorem get_succ {c : ℕ × Cmd} (hc : r.cs[k]? = some c) (i : ℕ) (hi : i < (ahead [c]).length) : (early r).cs[pos r k + i]? = (ahead [c])[i]? := by
  have e := early_take r (k + 1)
  rw [ahead_succ hc] at e
  have p : pos r (k + 1) = pos r k + (ahead [c]).length := by unfold pos; rw [ahead_succ hc, List.length_append]
  have h : ((early r).cs.take (pos r (k + 1)))[pos r k + i]? = (ahead [c])[i]? := by
    rw [e, List.getElem?_append_right (by unfold pos; omega)]; congr 1; unfold pos; omega
  rwa [List.getElem?_take, if_pos (by omega)] at h

theorem pos_zero : pos r 0 = 0 := rfl

theorem pos_event {D : ℕ} {v : Ev} (hc : r.cs[k]? = some (D, .event v)) : pos r (k + 1) = pos r k + 1 ∧ (early r).cs[pos r k]? = some (D, .event v) :=
  ⟨by unfold pos; rw [ahead_succ hc, List.length_append]; rfl, get_succ hc 0 (by simp [ahead])⟩

theorem pos_finish {D : ℕ} (hc : r.cs[k]? = some (D, .finish)) : pos r (k + 1) = pos r k + 2 ∧ (early r).cs[pos r k]? = some (D, .finish) ∧ (early r).cs[pos r k + 1]? = some (D, .renew) :=
  ⟨by unfold pos; rw [ahead_succ hc, List.length_append]; rfl, get_succ hc 0 (by simp [ahead]), get_succ hc 1 (by simp [ahead])⟩

theorem pos_renew {D : ℕ} (hc : r.cs[k]? = some (D, .renew)) : pos r (k + 1) = pos r k := by
  unfold pos; rw [ahead_succ hc, List.length_append]; rfl

/-! ### Right -/

/-- A right life, seen until its last command. -/
theorem right_cut (R : r.Right W) : (⟨r.G, r.cs, r.date r.cs.length⟩ : Life).Right W where
  seed := R.seed
  place := R.place
  list := R.list
  srcs := R.srcs
  few := R.few
  span := ⟨(Clock.date_now R le_rfl).1, (Clock.date_now R le_rfl).2.trans R.span.2⟩
  inside c hc := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
    have hi : i < r.cs.length := hi
    refine ⟨(R.inside _ hc).1, ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, m = r.cs.length - 1 := ⟨_, rfl⟩
    have e : r.cs[m]? = some r.cs[m] := List.getElem?_eq_getElem (by omega)
    have d := Clock.date_succ e
    rw [show m + 1 = r.cs.length by omega] at d
    show _ ≤ r.date r.cs.length
    rw [d]
    rcases Nat.lt_or_ge i m with h | h
    · exact (List.pairwise_iff_getElem.1 R.order i m hi (by omega) h).1
    · obtain rfl : i = m := by omega
      exact le_rfl
  order := R.order
  events := by
    have := Clock.evs_take R (k := r.cs.length) le_rfl
    rw [List.take_length] at this; exact this
  finish := R.finish
  renew := R.renew

theorem alt_of (R : r.Right W) (k : ℕ) : Alt (r.cs.take k) := by
  have form : Form r.cs := ⟨fun k D a => (R.finish k D a).2, R.renew⟩
  have h0 : ∀ D, r.cs[0]? ≠ some (D, .renew) := fun D e => absurd (R.renew 0 D e).1 (by omega)
  simpa using (form.segment (k₁ := k) h0).alt

theorem right_named {G : Given} {cs : List (ℕ × Cmd)} {now : ℕ} (h : (⟨G, cs, now⟩ : Life).Right W) : (⟨named G, cs, now⟩ : Life).Right W :=
  ⟨h.seed, h.place, h.list, h.srcs, h.few, h.span, h.inside, h.order, h.events, h.finish, h.renew⟩

/-- **The life of the parts is right.** -/
theorem early_right (R : r.Right W) : (early r).Right W := by
  refine right_named ?_
  have a := alt_of R r.cs.length
  rw [List.take_length] at a
  have C := right_cut R
  rcases ahead_alt a with e | ⟨l, D, e, q⟩
  · rw [e]; exact C
  · have d : D = r.date r.cs.length := by unfold Life.date; rw [List.take_length, e]; simp
    rw [q]
    rw [e] at C
    have d' : (⟨r.G, l ++ [(D, .finish)], r.date r.cs.length⟩ : Life).Right W := by rw [e]; exact C
    exact right_ahead d' d

theorem early_ok (H : r.Ok W E) : (early r).Ok W E := ⟨H.truth, H.size, H.nums, early_right H.right⟩

open Classical in
/-- **Dates and numbers.** -/
theorem early_dates (R : r.Right W) : ∀ {k : ℕ}, k ≤ r.cs.length →
    (early r).date (pos r k) = r.date k ∧ (early r).saved (pos r k) = (if r.fin k then r.date k else r.saved k) ∧ ¬ (early r).fin (pos r k) ∧ (early r).events (pos r k) = r.events k ∧ (early r).finishes (pos r k) = r.finishes k
  | 0, _ => by
    have f : ¬ r.fin 0 := fun ⟨_, h⟩ => by simp at h
    refine ⟨rfl, by rw [if_neg f]; rfl, fun ⟨_, h⟩ => by simp [pos_zero] at h, rfl, rfl⟩
  | k + 1, hk => by
    obtain ⟨c, hc⟩ : ∃ c, r.cs[k]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := early_dates R (k := k) (by omega)
    have ds := Clock.date_succ hc
    have ss := Clock.saved_succ hc
    have fs := Clock.fin_succ hc
    have es := Clock.events_succ hc
    have ns := Clock.finishes_succ hc
    have fn := Clock.fin_next R hc
    obtain ⟨D, c⟩ := c
    cases c with
    | event v =>
      obtain ⟨p, q⟩ := pos_event hc
      have f0 : ¬ r.fin k := fun f => by cases fn.1 f
      have f1 : ¬ r.fin (k + 1) := fun f => by cases fs.1 f
      rw [if_neg f0] at h2
      rw [p, Clock.date_succ q, Clock.saved_succ q, Clock.fin_succ q, Clock.events_succ q, Clock.finishes_succ q, ds, ss, es, ns, h2, h4, h5, if_neg f1]
      exact ⟨rfl, rfl, by simp, rfl, rfl⟩
    | finish =>
      obtain ⟨p, q, q'⟩ := pos_finish hc
      have f1 : r.fin (k + 1) := fs.2 rfl
      rw [p, Clock.date_succ q', Clock.saved_succ q', Clock.fin_succ q', Clock.events_succ q', Clock.finishes_succ q', Clock.events_succ q, Clock.finishes_succ q, ds, es, ns, h4, h5, if_pos f1]
      exact ⟨rfl, rfl, by simp, rfl, rfl⟩
    | renew =>
      obtain ⟨g1, g2⟩ := fn.2 rfl
      have f1 : ¬ r.fin (k + 1) := fun f => by cases fs.1 f
      rw [if_pos g1] at h2
      rw [pos_renew hc, h1, h2, ds, ss, es, ns, h4, h5, if_neg f1]
      exact ⟨g2, g2, h3, rfl, rfl⟩

end RangeLIS.Short.LowT
