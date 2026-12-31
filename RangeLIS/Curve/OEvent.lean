import RangeLIS.Curve.OSend

/-!
# The life of a crossing, date by date

**Paper:** `lem:low-step`.

`Live`: the state is right, and all openings but the last have had a **complete** period: exactly `H` events of the span lie between two neighbours, and fewer than `H` since the last one.  `total`: so `(number of openings - 1) · H` events are over, also at a date that ends exactly with an opening.
`event_spec`: one event costs what its at most two groups do, a search, and an opening only if it completes a period.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.Curve.Ind
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.PaperText.Below (Ev evsAt)

variable {A : Maker} {Y : Spec A} {W : Truth} {I : Ind.Place} {C : Box} {g g' : ℕ} {cut cut' : ℕ → ℤ} {M' : Ind.Num} {u now V S κ₀ K L H c κ κ' D nn : ℕ} {x : Cross A} {O : List Begin} {kl : Bool → List (Kid A)} {rs : Bool → ℕ → Script A}

structure Live {A : Maker} (Y : Spec A) (W : Truth) (I : Ind.Place) (C : Box) (g g' : ℕ) (cut cut' : ℕ → ℤ) (u V S κ₀ L H c κ κ' : ℕ) (D : ℕ) (x : Cross A) (O : List Begin) (kl : Bool → List (Kid A)) (rs : Bool → ℕ → Script A) : Prop where
  inv : Inv Y W I C g g' cut cut' u V S κ₀ L H c κ D x O kl rs
  first : (O.map Begin.date).head? = some u
  run : ∀ o, O.getLast? = some o → x.run = ((span I C u).own W o.date D).length
  short : x.run < H
  gaps : ∀ j (hj : j + 1 < O.length), ((span I C u).own W (O[j]'(Nat.lt_of_succ_lt hj)).date O[j + 1].date).length = H ∧
    Exact O[j + 1].diff.testT (full C.r₁ C.c₁ C.c₁ C.c₂) (fun i k => I.score W O[j + 1].date i k - I.score W (O[j]'(Nat.lt_of_succ_lt hj)).date i k) κ'
  total : (O.length - 1) * H + x.run = (span I C u).loc W D

/-- The work of both rows. -/
def allWk (W : Truth) (g g' : ℕ) (rs : Bool → ℕ → Script A) : ℕ := rowWk W (rs false) g + rowWk W (rs true) g'

theorem Live.some (h : Live Y W I C g g' cut cut' u V S κ₀ L H c κ κ' D x O kl rs) : ∃ o, O.getLast? = some o ∧ 1 ≤ O.length := by
  have e := h.first
  rcases List.eq_nil_or_concat O with e' | ⟨O', q, e'⟩
  · rw [e'] at e; simp at e
  · exact ⟨q, by rw [e']; simp, by rw [e']; simp⟩

theorem Live.since (h : Live Y W I C g g' cut cut' u V S κ₀ L H c κ κ' D x O kl rs) : u ≤ D := by
  obtain ⟨o, ho, -⟩ := h.some
  have := h.inv.past o (List.mem_of_getLast? ho)
  omega

/-- **A date without an event of the span.** -/
theorem Live.wait (h : Live Y W I C g g' cut cut' u V S κ₀ L H c κ κ' D x O kl rs) (E : Env Y W I C g g' cut cut' M' u now V S κ₀ K) (hD : D + 1 ≤ W.es.length) (h0 : (span I C u).own W D (D + 1) = []) :
    ∃ rs', Live Y W I C g g' cut cut' u V S κ₀ L H c κ κ' (D + 1) x O kl rs' ∧ allWk W g g' rs' = allWk W g g' rs := by
  have od := E.order
  have n1 : ∀ k < g, (lane I C u (cut k) (cut (k + 1))).own W D (D + 1) = [] := fun k hk => by
    refine List.length_eq_zero_iff.1 (Nat.le_zero.1 ?_)
    have : (lane I C u (cut k) (cut (k + 1))).In (span I C u) := ⟨rfl, ⟨by show I.a ≤ cut k; rw [← E.cuts.first.1]; exact E.cut_mono (Nat.zero_le k) hk.le, by show cut (k + 1) ≤ I.b; rw [← E.cuts.first.2]; exact E.cut_mono (show k + 1 ≤ g from hk) le_rfl⟩, ⟨le_rfl, le_rfl⟩, le_rfl⟩
    have := Ind.Place.own_le (W := W) (u := D) (t := D + 1) this
    rw [h0] at this; exact this
  have n2 : ∀ k < g', (flip W I C u (cut' k) (cut' (k + 1))).own W D (D + 1) = [] := fun k hk => by
    refine List.length_eq_zero_iff.1 (Nat.le_zero.1 ?_)
    have := flip_own (W := W) (I := I) (C := C) (u := u) (v := D) (s := D + 1) E.cuts od.2 (E.cut_mono' (Nat.zero_le k) hk.le) (E.cut_mono' (show k + 1 ≤ g' from hk) le_rfl)
    rw [h0] at this; exact this
  have rw' : ∀ back, RowAt Y W I C g g' cut cut' u S κ₀ (D + 1) x (O.map Begin.date) back (x.kids back) (kl back) (fun k => { rs back k with now := D + 1 }) ∧ rowWk W (fun k => ({ rs back k with now := D + 1 } : Script A)) (ar g g' back) = rowWk W (rs back) (ar g g' back) := fun back =>
    (h.inv.row back).wait hD (by cases back; exacts [n1, n2])
  have i := h.inv
  refine ⟨fun back k => { rs back k with now := D + 1 }, ⟨⟨i.grid, i.ends, i.nums, i.book, i.rows, fun back k hk => (rw' back).1.2 k hk, i.pages, fun o ho => ⟨(i.past o ho).1, (i.past o ho).2.trans (Nat.le_succ _)⟩⟩, h.first, fun o ho => ?_, h.short, h.gaps, ?_⟩, ?_⟩
  · rw [h.run o ho, Ind.Place.own_split (i.past o (List.mem_of_getLast? ho)).2 (Nat.le_succ D), h0, List.append_nil]
  · rw [h.total, Ind.Place.loc_add (I := span I C u) (show u ≤ D from h.since) (Nat.le_succ D), h0]; rfl
  · unfold allWk
    exact congrArg₂ (· + ·) (rw' false).2 (rw' true).2

/-- The price of an event without its groups and its opening. -/
noncomputable def evU (nn : ℕ) : ℕ := 2 * (ap nn + 2 * tp nn) + 2

/-- **One event of the span.** -/
theorem event_spec (h : Live Y W I C g g' cut cut' u V S κ₀ L H c κ (periodGood.1.unit nn 0) D x O kl rs) (E : Env Y W I C g g' cut cut' M' u now V S κ₀ K) (hK : 1 ≤ K) (hM : M'.S = S ∧ 1 ≤ S ∧ 1 ≤ M'.save) (hD : D + 1 ≤ now) (hH : 1 ≤ H) (hc : (span I C u).loc W (D + 1) ≤ c)
    (hn : W.n ^ 4 ≤ nn ∧ W.n ≤ nn ∧ g ≤ nn ∧ g' ≤ nn) (hn' : c ≤ nn) (hκ : openGood.1.unit nn 0 ≤ κ) (hκ₀ : ap nn + tp nn + κ ≤ κ₀) {v : Ev} (hv : (span I C u).own W D (D + 1) = [v]) : let y := x.eventT (D + 1) v
    ∃ O' kl' rs', Live Y W I C g g' cut cut' u V S κ₀ L H c κ (periodGood.1.unit nn 0) (D + 1) y.val O' kl' rs' ∧ (∃ Z, O' = O ++ Z ∧ ∀ o ∈ Z, D < o.date) ∧
      y.cost + allWk W g g' rs + (O.length - 1) * (openU nn K * (rowQ W I C cut cut' u now S M'.save K g g' + (1 + g + g') * (V + 1))) ≤ allWk W g g' rs' + evU nn + (O'.length - 1) * (openU nn K * (rowQ W I C cut cut' u now S M'.save K g g' + (1 + g + g') * (V + 1))) := by
  intro y
  have hs := h.since
  have i := h.inv
  have od := E.order
  have hD' : D + 1 ≤ W.es.length := hD.trans E.dates.2
  obtain ⟨-, vb⟩ := evs_eq hv
  obtain ⟨o, ho, lo⟩ := h.some
  set Q := openU nn K * (rowQ W I C cut cut' u now S M'.save K g g' + (1 + g + g') * (V + 1)) with eQ
  -- the forward row
  obtain ⟨R₀, r₀, a1, a2⟩ := send_spec i E hD' hn' hκ₀ (back := false) hn.2.2.1 (w := v) (fun k _ => own_lane hv _ _) (fun {i m} a b => E.cut_mono a b) (by
    show cut 0 < v.c.1 ∧ v.c.1 ≤ cut g
    rw [E.cuts.first.1, E.cuts.first.2]; exact ⟨vb.1, vb.2.1⟩)
  -- the turned row
  set B : Steps (Table (Kid A)) := if v.c.2 ≤ x.μ then x.sendT true (D + 1) (v.turn x.X x.n) else pure x.bwd with eB
  obtain ⟨R₁, r₁, b1, b2⟩ : ∃ R r, RowAt Y W I C g g' cut cut' u S κ₀ (D + 1) x (O.map Begin.date) true B.val R r ∧ B.cost + rowWk W (rs true) g' ≤ rowWk W r g' + (ap nn + 2 * tp nn) := by
    by_cases hv2 : v.c.2 ≤ C.c₁
    · have e : B = x.sendT true (D + 1) (v.turn W.X W.n) := by rw [eB, if_pos (by rw [i.ends.2.1]; exact hv2), i.grid.1, i.grid.2]
      rw [e]
      refine send_spec i E hD' hn' hκ₀ (back := true) hn.2.2.2 (fun k _ => ?_) (fun {i m} a b => E.cut_mono' a b) ?_
      · refine (own_flip hv _ _).trans ?_
        simp only [hv2, true_and]; rfl
      · show cut' 0 < W.X + 1 - v.c.1 ∧ W.X + 1 - v.c.1 ≤ cut' g'
        have := vb.1; have := vb.2.1
        rw [E.cuts.first'.1, E.cuts.first'.2]; omega
    · have e : B = pure x.bwd := by rw [eB, if_neg (by rw [i.ends.2.1]; exact hv2)]
      rw [e]
      obtain ⟨q1, q2⟩ := (i.row true).wait hD' fun k _ => (own_flip hv _ _).trans (by rw [if_neg (fun q => hv2 q.1)])
      exact ⟨_, _, q1, by show 0 + _ ≤ _; have := q2.ge; have e : ar g g' true = g' := rfl; rw [e] at this; omega⟩
  -- the state after both
  set z : Cross A := { x with fwd := (x.sendT false (D + 1) v).val, bwd := B.val, run := x.run + 1 } with ez
  have iz : Inv Y W I C g g' cut cut' u V S κ₀ L H c κ (D + 1) z O (fun b => if b then R₁ else R₀) (fun b => if b then r₁ else r₀) :=
    ⟨i.grid, i.ends, i.nums, ⟨i.book.rep, i.book.num, i.book.dates⟩, fun back => by cases back; exacts [a1.1, b1.1], fun back k hk => by cases back; exacts [a1.2 k hk, b1.2 k hk], i.pages, fun o ho => ⟨(i.past o ho).1, (i.past o ho).2.trans (Nat.le_succ _)⟩⟩
  have wz : allWk W g g' (fun b => if b then r₁ else r₀) = rowWk W r₀ g + rowWk W r₁ g' := rfl
  have a2 : (x.sendT false (D + 1) v).cost + rowWk W (rs false) g ≤ rowWk W r₀ g + (ap nn + 2 * tp nn) := a2
  have lc : (span I C u).loc W (D + 1) = (span I C u).loc W D + 1 := by rw [Ind.Place.loc_add (I := span I C u) (show u ≤ D from hs) (Nat.le_succ D), hv]; rfl
  have rn : ∀ o, O.getLast? = some o → x.run + 1 = ((span I C u).own W o.date (D + 1)).length := fun o ho => by
    rw [Ind.Place.own_split (i.past o (List.mem_of_getLast? ho)).2 (Nat.le_succ D), hv, List.length_append, ← h.run o ho]; rfl
  have ey : y = (do tick; let F ← x.sendT false (D + 1) v; let B' ← B; let y : Cross A := { x with fwd := F, bwd := B', run := x.run + 1 }; if y.H ≤ y.run then y.openT (D + 1) else return y) := rfl
  have tt := h.total
  by_cases hr : H ≤ x.run + 1
  · -- the period is complete
    have hrun : x.run + 1 = H := by have := h.short; omega
    have ev : y.val = (z.openT (D + 1)).val := by
      rw [ey]; simp only [val_bind]
      rw [if_pos (show x.H ≤ x.run + 1 by rw [i.nums.2.1]; exact hr)]
    have ec : y.cost = 1 + ((x.sendT false (D + 1) v).cost + (B.cost + (z.openT (D + 1)).cost)) := by
      rw [ey]; simp only [cost_bind, val_bind, cost_tick]
      rw [if_pos (show x.H ≤ x.run + 1 by rw [i.nums.2.1]; exact hr)]
    have Oc : O.length ≤ c := by
      have : O.length - 1 ≤ (O.length - 1) * H := Nat.le_mul_of_pos_right _ hH
      omega
    obtain ⟨q, kl', rs', c1, c2, c3, c4, c5, c6⟩ := open_spec iz E hK hM ⟨by omega, hD⟩ (fun o ho => Nat.lt_succ_of_le (i.past o ho).2) Oc hn hn' hκ hκ₀
    refine ⟨O ++ [q], kl', rs', ⟨by rw [ev]; exact c1, ?_, fun o' ho' => ?_, by rw [ev, c3]; exact hH, fun j hj => ?_, ?_⟩, ?_, ?_⟩
    · have := h.first
      rw [List.map_append, List.head?_append, this]; rfl
    · have : q = o' := by simpa using ho'
      subst this
      rw [ev, c3, c2]
      have : (span I C u).own W (D + 1) (D + 1) = [] := by
        unfold Ind.Place.own evsAt
        have : (W.es.take (D + 1)).drop (D + 1) = [] := List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
        split_ifs <;> simp [this]
      rw [this]; rfl
    · rw [List.length_append, List.length_singleton] at hj
      rcases Nat.lt_or_ge (j + 1) O.length with l | l
      · have := h.gaps j l
        rw [List.getElem_append_left l, List.getElem_append_left (by omega)]; exact this
      · have ej : j + 1 = O.length := by omega
        have e1 : (O ++ [q])[j + 1]'(by simp; omega) = q := by simp only [ej]; simp
        have e2 : O.getLast? = some ((O ++ [q])[j]'(by simp; omega)) := by
          rw [List.getLast?_eq_getElem?, List.getElem_append_left (by omega), ← List.getElem?_eq_getElem]; congr 1; omega
        rw [e1, c2]
        exact ⟨(rn _ e2).symm.trans hrun, c4 _ e2⟩
    · rw [ev, c3, lc, ← tt, List.length_append, List.length_singleton]
      have : (O.length + 1 - 1) * H = (O.length - 1) * H + H := by rw [← Nat.succ_mul]; congr 1; omega
      rw [this]; omega
    · exact ⟨[q], rfl, fun o ho => by rw [List.mem_singleton] at ho; subst ho; omega⟩
    · rw [ec, List.length_append, List.length_singleton]
      have : (O.length + 1 - 1) * Q = (O.length - 1) * Q + Q := by rw [← Nat.succ_mul]; congr 1; omega
      rw [this]
      have w : allWk W g g' rs' = rowWk W r₀ g + rowWk W r₁ g' := by
        unfold allWk
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk => c5 false k (Finset.mem_range.1 hk)) (Finset.sum_congr rfl fun k hk => c5 true k (Finset.mem_range.1 hk))
      rw [w]
      have : allWk W g g' rs = rowWk W (rs false) g + rowWk W (rs true) g' := rfl
      unfold evU
      omega
  · have ev : y.val = z := by
      rw [ey]; simp only [val_bind]
      rw [if_neg (show ¬ x.H ≤ x.run + 1 by rw [i.nums.2.1]; exact hr)]; rfl
    have ec : y.cost = 1 + ((x.sendT false (D + 1) v).cost + (B.cost + 0)) := by
      rw [ey]; simp only [cost_bind, val_bind, cost_tick]
      rw [if_neg (show ¬ x.H ≤ x.run + 1 by rw [i.nums.2.1]; exact hr)]; rfl
    refine ⟨O, _, _, ⟨by rw [ev]; exact iz, h.first, fun o ho => by rw [ev]; exact rn o ho, by rw [ev]; exact Nat.lt_of_not_ge hr, h.gaps, by rw [ev, lc, ← tt]; rfl⟩, ⟨[], (List.append_nil _).symm, fun o ho => absurd ho List.not_mem_nil⟩, ?_⟩
    rw [ec, wz]
    have : allWk W g g' rs = rowWk W (rs false) g + rowWk W (rs true) g' := rfl
    unfold evU
    omega

end RangeLIS.Curve.Low
