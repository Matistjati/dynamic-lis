import RangeLIS.Curve.ETopFollow
import RangeLIS.PaperText.EAnswers

/-!
# The whole structure, part 5: the true history of an adversary

**Paper:** a statement of the longer text (`thm:main`), `sec:epochs`.

* `pad`: the adversary for `t` operations, then assignments to the position 1; so the last epoch that is used is complete.  `pad_hist`, `pad_events`: nothing changes in the first `t` operations; `pad_length`: every later operation gives an event.
* `truthOf`, **`truth_ok`**: this history with a dense outcome satisfies `Truth.Ok`.  `score_lis`: its scores are the answers.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Top

open RangeLIS.Gap (slotN)
open RangeLIS.BelowHalf (assignS owners)
open RangeLIS.PaperText.E (Op Adversary arr arrAfter lisT)
open RangeLIS.PaperText.Below (bits Omega num ptsAt runEv tr World)
open RangeLIS.PaperText.Below.Whole
open RangeLIS.Curve.Ind

variable {n : ℕ}

/-- `t` operations of the adversary, then assignments to the position 1. -/
def pad (hn : 1 ≤ n) (adv : Adversary) (valid : ∀ seen, (adv seen).In n) (t : ℕ) (l : List (Option ℕ)) : {o : Op // o.In n} :=
  if l.length < t then advOf adv valid l else ⟨.assign 1 0, le_rfl, hn⟩

section
variable (hn : 1 ≤ n) (A : ℕ → ℤ) {adv : Adversary} (valid : ∀ seen, (adv seen).In n)

theorem hist_length {Op Ans : Type} (W : World Op Ans) (adv : List Ans → Op) : ∀ t, (W.hist adv t).2.length = t
  | 0 => rfl
  | t + 1 => by rw [World.hist, List.length_append, hist_length W adv t]; rfl

theorem pad_hist (t : ℕ) : ∀ s ≤ t, (world n A).hist (pad hn adv valid t) s = (world n A).hist (advOf adv valid) s
  | 0, _ => rfl
  | s + 1, h => by
    have i := pad_hist t s (by omega)
    have e : pad hn adv valid t ((world n A).hist (advOf adv valid) s).2 = advOf adv valid ((world n A).hist (advOf adv valid) s).2 := by
      unfold pad; rw [hist_length, if_pos (by omega)]
    rw [World.hist, World.hist, i, e]

theorem pad_events (t : ℕ) : ∀ s ≤ t, (world n A).events (pad hn adv valid t) s = (world n A).events (advOf adv valid) s
  | 0, _ => rfl
  | s + 1, h => by
    have e : pad hn adv valid t ((world n A).hist (advOf adv valid) s).2 = advOf adv valid ((world n A).hist (advOf adv valid) s).2 := by
      unfold pad; rw [hist_length, if_pos (by omega)]
    rw [World.events, World.events, pad_events t s (by omega), pad_hist hn A valid t s (by omega), e]

/-- An assignment has an event: its position leaves the file. -/
theorem assign_event (hn : 1 ≤ n) (A : ℕ → ℤ) (as : Asg n) {h : ℕ} (y : ℤ) (h1 : 1 ≤ h) (h2 : h ≤ n) : 1 ≤ (evsOf n A as.1 (.assign h y)).length := by
  have has' : ∀ a ∈ as.1.map PaperText.E.low, a.1 < (arr n A).length := fun a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    rw [PaperText.E.length_arr]; simp only [PaperText.E.low]; have := as.2 b hb; omega
  have inv : BelowHalf.FileInv (arr n (arrAfter A as.1)) (fileAt n A as.1) := by
    rw [PaperText.E.arr_run as.1 A fun a ha => (as.2 a ha).1]; exact (BelowHalf.file_run (arr n A) _ has').1
  have hp : h - 1 < (arr n (arrAfter A as.1)).length := by rw [PaperText.E.length_arr]; omega
  obtain ⟨z₁, z₂, e, no, -⟩ := PaperText.E.assign_sorted inv hp y
  have mem : h - 1 ∈ owners (fileAt n A as.1).slots := inv.holds.1.symm.subset (List.mem_range.2 hp)
  have ne : z₁ ≠ [] := fun q => by subst q; exact no mem
  have := List.length_pos_iff.2 ne
  show 1 ≤ (List.map _ (assignS (fileAt n A as.1) (h - 1) y).val.2).length
  rw [List.length_map, e, List.length_append]; omega

theorem pad_length (t : ℕ) : ∀ m, ((world n A).events (advOf adv valid) t).length + m ≤ ((world n A).events (pad hn adv valid t) (t + m)).length
  | 0 => by rw [Nat.add_zero, Nat.add_zero, pad_events hn A valid t t le_rfl]
  | m + 1 => by
    have i := pad_length t m
    have e : pad hn adv valid t ((world n A).hist (pad hn adv valid t) (t + m)).2 = ⟨.assign 1 0, le_rfl, hn⟩ := by
      unfold pad; rw [hist_length, if_neg (by omega)]
    show _ ≤ ((world n A).events (pad hn adv valid t) (t + m + 1)).length
    rw [World.events, e, List.length_append]
    have : 1 ≤ ((world n A).evs ((world n A).hist (pad hn adv valid t) (t + m)).1 ⟨.assign 1 0, le_rfl, hn⟩).length := assign_event hn A _ 0 le_rfl hn
    omega

/-- **The true history** of the first `t` operations and `E` more assignments, with the outcome `χ`. -/
noncomputable def truthOf (t E b : ℕ) (χ : Omega (Sample.draws b n) (bits n)) : Truth :=
  ⟨slotN n, n, (world n A).pts (world n A).init, (world n A).events (pad hn adv valid t) (t + E), Sample.draws b n, num χ⟩

theorem truth_ok {t E b : ℕ} {χ : Omega (Sample.draws b n) (bits n)} (ht : 4 * slotN n * (t + E) ≤ n ^ b)
    (hd : Sample.AllDense (Sample.bins n) (bits n) (slotN n) n ((world n A).pts (world n A).init) ((world n A).events (pad hn adv valid t) (t + E)) (num χ)) : (truthOf hn A valid t E b χ).Ok b := by
  obtain ⟨o1, o2, o3⟩ := (world_ok hn A).hist (adv := pad hn adv valid t) (t + E)
  have f := (file_facts hn A)
  have g : ∀ c ∈ (world n A).pts (world n A).init, 1 ≤ c.1 ∧ c.1 ≤ (slotN n : ℤ) ∧ 1 ≤ c.2 ∧ c.2 ≤ (n : ℤ) := in_grid (f.2 [] fun _ h => by cases h).1.1
  exact ⟨⟨hn, f.1.2.1⟩, (world_ok hn A).one, o1, ⟨g, fun v hv => by
    obtain ⟨h1, h2, h3, h4⟩ := events_in hn (pad hn adv valid t) _ v hv
    exact ⟨by omega, h2, by omega, h4⟩⟩, o3.trans ht, rfl, hd⟩

/-- **The scores are the answers**, after each of the first `t` operations. -/
theorem score_lis {t E b s : ℕ} {χ : Omega (Sample.draws b n) (bits n)} (hs : s ≤ t) {l r : ℕ} (h1 : 1 ≤ l) (h3 : r ≤ n) :
    (rootPlace (truthOf hn A valid t E b χ) 0).score (truthOf hn A valid t E b χ) ((world n A).events (advOf adv valid) s).length ((l : ℤ) - 1) r =
      (lisT (arrAfter A ((world n A).hist (advOf adv valid) s).1.1) l r : ℤ) := by
  obtain ⟨rest, e⟩ := events_prefix (world n A) (pad hn adv valid t) (show s ≤ t + E by omega)
  rw [pad_events hn A valid t s hs] at e
  obtain ⟨-, o2, -⟩ := (world_ok hn A).hist (adv := advOf adv valid) s
  have fact := ((file_facts hn A).2 _ ((world n A).hist (advOf adv valid) s).1.2).1
  have f : ptsAt (slotN n) n ((world n A).pts (world n A).init) ((world n A).events (pad hn adv valid t) (t + E)) false ((world n A).events (advOf adv valid) s).length = (world n A).pts ((world n A).hist (advOf adv valid) s).1 := by
    show runEv _ (List.take _ _) = _
    rw [e, List.take_left, ← o2]
  show ((tr (ptsAt (slotN n) n ((world n A).pts (world n A).init) ((world n A).events (pad hn adv valid t) (t + E)) false ((world n A).events (advOf adv valid) s).length) 0 (slotN n) ((l : ℤ) - 1) r : ℕ) : ℤ) = _
  rw [f, PaperText.E.eq_below_answer fact.1 fact.2 h1 h3, ch_same]; rfl

end

end RangeLIS.Curve.Top
