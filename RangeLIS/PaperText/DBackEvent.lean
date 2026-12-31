import RangeLIS.PaperText.DBackLoop
import RangeLIS.PaperText.DBackTrue

/-! # "Every single assignment: copies in the background", 10: a local event, and the procedure `Event`

`innerW_spec`: "a local event adds `V` to `R` and pays for `V+X` rounds. So `R` falls by `X`, or becomes `0`", and "when a new copy takes over, its job is finished". `eventW_spec`:
**one event on the stored state**, with a bound for its steps that has no build in it. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps Background DynLIS.CubeOuter.Slow

variable {c : Par} {Q τ b1 lam β B g : ℕ} {b2 : ℕ → ℕ → ℕ} {χ : Fin Q → ℕ} {Sc : Scores c.S c.M c.Y τ b1 b2} {Dc : Dict c.Y τ}

/-- The price of a local event at its block: the present copy, and `V+X` rounds. -/
def innerPrice (S M g : ℕ) : ℕ := g * VV S M + (VV S M + XX S M) * (g + 3) + 2

/-- **A local event at its block.** `r`, `r'`: the older point sets of the present copy and of the copy of the job. -/
theorem innerW_spec (hS : 2 ≤ c.S) (hl : 1 ≤ lam) (hlam : c.Y + 1 ≤ 2 ^ lam) (hB1 : b1 ≤ B) (hB : ∀ D r, IsScale c.S c.M D → 2 * c.S ≤ D → r * D ≤ c.M → b2 D r ≤ B)
    (hg : IsBudget c Q lam τ B β g) (Jb : RowBuilder c Q Sc Dc lam β) {A' : Arr} {row : Row} {k : ℕ} {t : Dc.δ} (hA : Small c.n c.U A') (hr : RowOk c A' k row) (k1 : 1 ≤ k) (k2 : k ≤ c.n')
    (ht : Dc.rep (c.tails A' (k - 1)) t) {p : ℕ × ℕ} {up : Bool} {P P' : Finset (ℕ × ℕ)} (hP' : P' = blk c.M (pts c.n c.U A') k) {r r' : Hist} {f : ℕ → ℕ} (hf : f = cnt (c.tails A' (k - 1)))
    (g1 : GoodHist c.S c.M c.Y χ (P :: r)) (g2 : GoodHist c.S c.M c.Y χ (P' :: P :: r)) (g3 : GoodHist c.S c.M c.Y χ (P :: r')) (g4 : GoodHist c.S c.M c.Y χ (P' :: P :: r'))
    (hi : ItemOk c Dc P P' f f (.loc t p up)) {s : Slot Q Sc Dc} (hs : Stored c χ Sc Dc lam (P :: r) f s) {j : JobW Q Sc Dc} (hj : JobInv c χ Sc Dc lam g (P :: r') f j)
    (hy : (P :: r').length ≤ qq c.S) :
    let E := innerW Jb χ (4 * c.S * Q + c.S + 2) g k row t p up s j
    (∀ a b, E.val.2.1 = some (a, b) → a ≤ b ∧ b ≤ c.Y) ∧ (∀ z ≤ c.Y, InI E.val.2.1 z ↔ fo c.M P' f z ≠ fo c.M P f z) ∧
    Stored c χ Sc Dc lam (if (P' :: P :: r').length - 1 = qq c.S then P' :: P :: r' else P' :: P :: r) f E.val.1 ∧
    JobInv c χ Sc Dc lam g (if (P' :: P :: r').length - 1 = qq c.S then [P'] else P' :: P :: r') f E.val.2.2 ∧ E.cost ≤ innerPrice c.S c.M g := by
  obtain ⟨w1, w2, w3, w4⟩ := apply_spec (B := B) (β := β) (g := g) (it := .loc t p up) (P' := P') hS hl hlam hB1 hB hg g1 g2 hi hs
  obtain ⟨e, R, u1, u2⟩ := hj
  have hR : R ≤ c.M + 1 := by rcases u2 with h | h <;> omega
  obtain ⟨v1, v2⟩ := job_push (it := .loc t p up) (P' := P') (by omega) u1 hR g3 g4 hi (j.cnt + 1)
  obtain ⟨x1, x2, x3⟩ := rounds_ok (B := B) (β := β) hS hl hlam hB1 hB hg (VV c.S c.M + XX c.S c.M) v1
  change JobOk c χ Sc Dc lam g (P' :: P :: r') f (R + VV c.S c.M - (VV c.S c.M + XX c.S c.M)) _ at x1
  rw [show R + VV c.S c.M - (VV c.S c.M + XX c.S c.M) = R - XX c.S c.M by omega] at x1
  change _ ≤ g * VV c.S c.M at w4
  have el : j.cnt + 1 = (P' :: P :: r').length - 1 := by rw [e]; simp
  change _ = j.cnt + 1 at x2
  have hy' : j.cnt + 1 ≤ qq c.S := by rw [el]; simpa using hy
  have qX := q_mul_X (M := c.M) hS
  have hc : (j.cnt + 1) * XX c.S c.M = j.cnt * XX c.S c.M + XX c.S c.M := by ring
  intro E
  unfold innerPrice
  simp only [E, innerW, val_bind, cost_bind, v2]
  rw [x2]
  generalize roundsW (4 * c.S * Q + c.S + 2) g (VV c.S c.M + XX c.S c.M) ⟨j.cur, (j.log.push (.loc t p up)).val, j.cnt + 1⟩ = J at *
  rw [← el]
  by_cases hq : j.cnt + 1 = qq c.S
  · have h0 : R - XX c.S c.M = 0 := by
      rcases u2 with h | h
      · omega
      · rw [hq] at hc; omega
    rw [h0] at x1
    obtain ⟨s', r1, r2⟩ := ready_ok (by omega) x1
    have o := order_ok (χ := χ) Jb hg hA hr k1 k2 ht (job_size x1)
    rw [← hP', ← hf] at o
    simp only [ite_eq_left hq, r1, val_pure, cost_pure, add_zero]
    exact ⟨w2, w3, r2, ⟨rfl, _, o, Or.inr (by change c.M + 1 + 0 * _ ≤ _; omega)⟩, by omega⟩
  · simp only [ite_eq_right hq, val_pure, cost_pure, add_zero]
    refine ⟨w2, w3, w1, ⟨x2.trans el, _, x1, ?_⟩, by omega⟩
    rw [x2]
    rcases u2 with h | h
    · left; omega
    · by_cases h' : R ≤ XX c.S c.M
      · left; omega
      · right; omega

/-- **The invariant of the state**: the array, the tails and the present copies are right (`RepT`); for each block the tree of its cells is right, and so is its job. -/
structure RepW (c : Par) (χ : Fin Q → ℕ) (Sc : Scores c.S c.M c.Y τ b1 b2) (Dc : Dict c.Y τ) (lam g : ℕ) (s : SkelW) (T : WSt c Q Sc Dc) : Prop where
  main : RepT c χ Sc Dc lam s.toSkel T.main
  rws : T.rw.size = c.n' + 1
  jbs : T.jb.size = c.n' + 1
  rw : ∀ j, 1 ≤ j → j ≤ c.n' → RowOk c s.A j T.rw[j]!
  jb : ∀ j, 1 ≤ j → j ≤ c.n' → JobInv c χ Sc Dc lam g (s.job j) (cnt (c.tails s.A (j-1))) T.jb[j]!

/-- "No copy ever sees more than `S` local events." The counter in the slot of the present copy is this number. -/
theorem RepW.age {s : SkelW} {T : WSt c Q Sc Dc} (h : RepW c χ Sc Dc lam g s T) (hs : SkInvW c s) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ c.n') : T.cp[j]!.age ≤ c.S := by
  have a1 := (h.main.cp j h1 h2).age; have a2 := (hs.cop j h1 h2).plain.age
  change T.cp[j]!.age = _ at a1
  omega

/-- The price of an event: "`Õ(S+M/S)` on the present copy, and `(V+X)G` for the job; and at most `n'` external events, each with `Õ(1)` on the present copy and `G` for the job". -/
def eventPrice (c : Par) (g : ℕ) : ℕ := innerPrice c.S c.M g + c.n' * (3 * g + 7) + (Nat.log 2 c.M + 8)

theorem CopyInv.good {A : Arr} {L : List (Finset (ℕ × ℕ) × Finset (ℕ × ℕ))} {k : ℕ} {H : Hist} (h : CopyInv c A L k H) (hc : ∀ p ∈ L, Covered c.S c.M c.Y p.1 χ p.2) : GoodHist c.S c.M c.Y χ H :=
  good_of h.ne h.plain fun P hP => hc _ (h.pairs P hP)

end RangeLIS.PaperText.Cube
