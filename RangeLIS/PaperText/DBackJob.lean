import RangeLIS.PaperText.DBackItem

/-! # "Every single assignment: copies in the background", 8: the invariant of a job, and its rounds

`JobOk … H f R j`: the job `j` works for the copy with the point sets `H` and the incoming profile `f`, and at most `R` units are left: "Let `R` be the number of units that a job has left." -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps Background RangeLIS.Corridor DynLIS.CubeOuter.Slow

variable {c : Par} {Q τ b1 lam β B g R : ℕ} {b2 : ℕ → ℕ → ℕ} {χ : Fin Q → ℕ} {Sc : Scores c.S c.M c.Y τ b1 b2} {Dc : Dict c.Y τ} {H : Hist} {f : ℕ → ℕ} {j : JobW Q Sc Dc}

/-- **The invariant of a job.** The present piece will return a stored copy `s` that is right for `H₀`, `f₀`, in at most `g·r` steps; the log holds the list `l`; it leads to `H`, `f`; and `r` and the units
of the logged events are together at most `R`. (`Later.Within` speaks of the result of an unfinished piece. It is for proofs only, no program reads it.) -/
def JobOk (c : Par) (χ : Fin Q → ℕ) (Sc : Scores c.S c.M c.Y τ b1 b2) (Dc : Dict c.Y τ) (lam g : ℕ) (H : Hist) (f : ℕ → ℕ) (R : ℕ) (j : JobW Q Sc Dc) : Prop :=
  ∃ H0 f0 s r l, Stored c χ Sc Dc lam H0 f0 s ∧ j.cur.Within s (g * r) ∧ RingOk (c.M + 2) j.log l ∧ Leads c χ Dc H0 f0 l H f ∧ r + (l.map (Item.units c.S c.M)).sum ≤ R

theorem length_units (hS : 1 ≤ c.S) (l : List (Item Dc)) : l.length ≤ (l.map (Item.units c.S c.M)).sum := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih => have := x.units_pos (c := c) hS; simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

/-- **The log never overflows.** Every logged event is at least one unit, and a job has at most `M+1` units left; so before a push there are at most `M+1` events in the log, and its array has `M+2` cells. -/
theorem job_room (hS : 1 ≤ c.S) (h : JobOk c χ Sc Dc lam g H f R j) (hR : R ≤ c.M + 1) : j.log.len + 1 ≤ j.log.a.size := by
  obtain ⟨H0, f0, s, r, l, -, -, h3, -, h5⟩ := h
  have := length_units (c := c) hS l
  rw [h3.len, h3.size]; omega

/-- "append it to the log": a logged event adds its units. -/
theorem job_push (hS : 1 ≤ c.S) {P P' : Finset (ℕ × ℕ)} {r : Hist} {f' : ℕ → ℕ} {it : Item Dc} (h : JobOk c χ Sc Dc lam g (P :: r) f R j) (hR : R ≤ c.M + 1)
    (g1 : GoodHist c.S c.M c.Y χ (P :: r)) (g2 : GoodHist c.S c.M c.Y χ (it.hist P' (P :: r))) (hi : ItemOk c Dc P P' f f' it) (n : ℕ) :
    JobOk c χ Sc Dc lam g (it.hist P' (P :: r)) f' (R + it.units c.S c.M) ⟨j.cur, (j.log.push it).val, n⟩ ∧ (j.log.push it).cost = 1 := by
  have room := job_room hS h hR
  obtain ⟨H0, f0, s, r', l, h1, h2, h3, h4, h5⟩ := h
  rw [h3.size, h3.len] at room
  obtain ⟨u1, u2⟩ := ring_push h3 (by omega) it
  exact ⟨⟨H0, f0, s, r', l ++ [it], h1, h2, u1, h4.snoc g1 g2 hi, by simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega⟩, u2⟩

/-- **"So a round reduces `R` by at least `1` unless `R = 0`."** -/
theorem round_ok (hS : 2 ≤ c.S) (hl : 1 ≤ lam) (hlam : c.Y + 1 ≤ 2 ^ lam) (hB1 : b1 ≤ B) (hB : ∀ D r, IsScale c.S c.M D → 2 * c.S ≤ D → r * D ≤ c.M → b2 D r ≤ B)
    (hg : IsBudget c Q lam τ B β g) (h : JobOk c χ Sc Dc lam g H f R j) :
    JobOk c χ Sc Dc lam g H f (R - 1) (roundW (4 * c.S * Q + c.S + 2) g j).val ∧ (roundW (4 * c.S * Q + c.S + 2) g j).val.cnt = j.cnt ∧
      (roundW (4 * c.S * Q + c.S + 2) g j).cost ≤ g + 2 := by
  obtain ⟨H0, f0, s, r, l, h1, h2, h3, h4, h5⟩ := h
  have hm : ∀ x, 1 ≤ x → g * x - g ≤ g * (x - 1) := fun x hx => by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hx; rw [Nat.add_sub_cancel, mul_add]; omega
  unfold roundW
  simp only [val_bind, cost_bind, cost_tick]
  by_cases h0 : j.cur.unpaid = 0
  · have e : j.cur.take? = some s := by unfold Later.take?; rw [ite_eq_left h0, h2.1]
    rw [e]; dsimp only
    rcases l with _ | ⟨it, l⟩
    · rw [ring_pop_nil h3]; dsimp only [val_pure]
      refine ⟨⟨H0, f0, s, 0, [], h1, ⟨h2.1, by rw [h0]; exact Nat.zero_le _⟩, h3, h4, by simp⟩, rfl, by simp only [cost_pure]; omega⟩
    · obtain ⟨log, p1, p2⟩ := ring_pop_cons h3
      rw [p1]; dsimp only
      cases h4 with
      | cons a1 a2 a3 a4 =>
        obtain ⟨w1, -, -, w4⟩ := apply_spec (B := B) (β := β) (g := g) hS hl hlam hB1 hB hg a1 a2 a3 h1
        have hu := it.units_pos (c := c) (by omega)
        have d := Later.within_defer (itemW Sc Dc (4 * c.S * Q + c.S + 2) s it) (r := g * it.units c.S c.M) (by unfold itemW; simp only [cost_bind, cost_pure, add_zero]; exact w4)
        have ev : (itemW Sc Dc (4 * c.S * Q + c.S + 2) s it).val = (applyW Sc Dc (4 * c.S * Q + c.S + 2) s it).val.1 := rfl
        rw [ev] at d
        have d' := d.work g
        have wc := Later.work_cost g (Later.defer (itemW Sc Dc (4 * c.S * Q + c.S + 2) s it))
        simp only [val_bind, cost_bind, val_pure, cost_pure, add_zero]
        refine ⟨⟨_, _, _, it.units c.S c.M - 1, l, w1, ⟨d'.1, d'.2.trans (hm _ hu)⟩, p2, a4, ?_⟩, trivial, by omega⟩
        simp only [List.map_cons, List.sum_cons] at h5; omega
  · have e : j.cur.take? = none := by unfold Later.take?; rw [ite_eq_right h0]
    rw [e]; dsimp only
    have hr : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with rfl | h
      · have := h2.2; rw [mul_zero] at this; omega
      · exact h
    have d' := h2.work g
    have wc := Later.work_cost g j.cur
    simp only [val_bind, cost_bind, val_pure, cost_pure, add_zero]
    exact ⟨⟨H0, f0, s, r - 1, l, h1, ⟨d'.1, d'.2.trans (hm _ hr)⟩, h3, h4, by omega⟩, trivial, by omega⟩

theorem rounds_ok (hS : 2 ≤ c.S) (hl : 1 ≤ lam) (hlam : c.Y + 1 ≤ 2 ^ lam) (hB1 : b1 ≤ B) (hB : ∀ D r, IsScale c.S c.M D → 2 * c.S ≤ D → r * D ≤ c.M → b2 D r ≤ B)
    (hg : IsBudget c Q lam τ B β g) : ∀ m {R} {j : JobW Q Sc Dc}, JobOk c χ Sc Dc lam g H f R j →
    JobOk c χ Sc Dc lam g H f (R - m) (roundsW (4 * c.S * Q + c.S + 2) g m j).val ∧ (roundsW (4 * c.S * Q + c.S + 2) g m j).val.cnt = j.cnt ∧
      (roundsW (4 * c.S * Q + c.S + 2) g m j).cost ≤ m * (g + 3) + 1 := by
  intro m; induction m with
  | zero => intro R j h; exact ⟨h, rfl, by simp [roundsW]⟩
  | succ m ih =>
    intro R j h
    obtain ⟨a1, a2, a3⟩ := round_ok (B := B) (β := β) hS hl hlam hB1 hB hg h
    obtain ⟨b1', b2', b3⟩ := ih a1
    rw [roundsW]; simp only [val_bind, cost_bind, cost_tick]
    refine ⟨by rw [show R - (m + 1) = R - 1 - m by omega]; exact b1', b2'.trans a2, by rw [add_mul, one_mul]; omega⟩

/-- "When a new copy takes over, its job is finished: it has done all logged events." -/
theorem ready_ok (hS : 1 ≤ c.S) (h : JobOk c χ Sc Dc lam g H f 0 j) : ∃ s, j.ready = some s ∧ Stored c χ Sc Dc lam H f s := by
  obtain ⟨H0, f0, s, r, l, h1, h2, h3, h4, h5⟩ := h
  have := length_units (c := c) hS l
  obtain rfl : l = [] := List.length_eq_zero_iff.1 (by omega)
  obtain rfl : r = 0 := by omega
  cases h4
  refine ⟨s, ?_, h1⟩
  unfold JobW.ready
  rw [ite_eq_left (by rw [h3.len]; rfl)]
  exact h2.take (mul_zero g)

theorem job_size (h : JobOk c χ Sc Dc lam g H f R j) : j.log.a.size = c.M + 2 := by obtain ⟨-, -, -, -, l, -, -, h3, -⟩ := h; exact h3.size

/-- **An order**: "at the order `R = M+1`." The build is right for the cells and the tails of this moment, whatever happens to the arrays later: it gets two trees. -/
theorem order_ok (Jb : RowBuilder c Q Sc Dc lam β) (hg : IsBudget c Q lam τ B β g) {A : Arr} {row : Row} {k : ℕ} {t : Dc.δ} (hA : Small c.n c.U A) (hr : RowOk c A k row) (k1 : 1 ≤ k) (k2 : k ≤ c.n')
    (ht : Dc.rep (c.tails A (k - 1)) t) {q : Array (Item Dc)} (hq : q.size = c.M + 2) :
    JobOk c χ Sc Dc lam g [blk c.M (pts c.n c.U A) k] (cnt (c.tails A (k-1))) (c.M + 1) (orderW Jb χ row k t q) := by
  obtain ⟨u1, u2, u3⟩ := Jb.ok (χ := χ) hA hr k1 k2 ht
  refine ⟨_, _, (buildW Jb χ row k t).val, c.M + 1, [], ⟨u1, u2, rfl⟩, Later.within_defer _ ?_, ring_empty hq (by omega), .nil, by simp⟩
  unfold buildW; simp only [cost_bind, cost_pure, add_zero]; exact u3.trans hg.build

end RangeLIS.PaperText.Cube
