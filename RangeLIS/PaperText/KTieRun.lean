import RangeLIS.PaperText.KShift
import RangeLIS.BelowHalf.PieceBTie

/-!
# The small piece of the text: the procedure `Ties`

All here is in the lower state.  `tieT_does`: the test at one end.  **`seek_doesT`**: `Ties(η)` returns `J_η ∩ E_η`: "`[z₁,z₂] := J_η`; while `z₁ ≤ z₂`: …" (`seekS`), and "the interval of ties around `z` in `J_η`, with both ends found by binary search"
(`around`).  **`uniteT_does`**: the interval from the least to the greatest end that was found.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Piece
open RangeLIS.Steps WaveLIS RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Sel
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins Edit)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock

variable {σs σl : Type}

/-! ### The test -/

section Tie

variable {K : Piece.Inner σs σl} {A : Setup} {κ : ℕ} {s : Inst σs σl} {i : ℤ} {Q P Pt Pv : Price} {β V G : ℤ → ℤ} {Z : List Point} {v : NameT} {g : Geo σs σl} {e : Entry} {x : ℤ}
  (T : ToolsT Q P Pt Pv) (H : Scene K A κ s i) (N : NowT K Q A κ s i g Z β v) (hG : Top (A.q.whole (A.W.lo i)) β (A.q.H Z) G)

include T H N hG

theorem tieT_does (he : e ∈ s.p.entries) (hl : A.W.lo i ≤ e.term.h) (hV : Top (A.q.rows (A.W.lo i) e.term) β (A.q.H Z) V) (hx : (e.term.shape (A.W.lo i)).Col x) :
    (tieT K A.q A.I s g v e x).cost ≤ tieC P Pt Pv A.q κ ∧ (tieT K A.q A.I s g v e x).val = (decide (V x = G x), (askT K A.q A.I s g v x).val.2.1) := by
  obtain ⟨c1, l, r, e1, -⟩ := askOne_someT T H N he hl hV hx
  have h := rows_col.1 (term_rows (H.lies he) hx)
  obtain ⟨c2, e2, -⟩ := ask_doesT T H N hG ((le_max_left _ _).trans h.1) h.2
  constructor
  · simp only [tieT, cost_bind, cost_pure, tieC]; omega
  · simp only [tieT, val_bind, val_pure, e1, e2]

/-- **One term**: nothing if it never ties on its interval, else the interval of the ties. -/
theorem seek_doesT {y : Entry × (ℤ × ℤ)} (hy : Inside A s i y) :
    let o := seekS (tieT K A.q A.I s g v y.1) (max v.lo y.1.term.l) y.2.1 (y.2.2 + 1)
    o.cost ≤ (tieC P Pt Pv A.q κ + 1) * lg A.q.n + 1 ∧ match o.val with
      | none => ∀ x, ¬ Ties A i β Z G y x
      | some m => let J := around y.2.1 y.2.2 m fun j => do let r ← tieT K A.q A.I s g v y.1 j; return r.1
        J.cost ≤ findC A.q (tieC P Pt Pv A.q κ) ∧ Hulls (Ties A i β Z G y) J.val ∧ J.val.1 ≤ J.val.2 := by
  intro o
  obtain ⟨he, hl, hJ⟩ := hy
  have L := H.lies he
  have hq := H.good.spot.cols.1
  have hgt := H.good.spot.heights
  have low := H.low
  have S := whole_good (q := A.q) (l := A.W.lo i)
  have M := whole_rising (l := A.W.lo i) hq N.holds.sorted
  obtain ⟨V, hV⟩ := rows_exists L hl β (A.q.H Z)
  have col : ∀ x, y.2.1 ≤ x → x ≤ y.2.2 → (y.1.term.shape (A.W.lo i)).Col x := fun x h1 h2 => by
    have h := hJ (h1.trans h2)
    exact ⟨h.1.1.trans h1, h2.trans_lt h.2.2⟩
  have test := fun x h1 h2 => tieT_does T H N hG he hl hV (col x h1 h2)
  have ties : ∀ x, y.2.1 ≤ x → x ≤ y.2.2 → (Ties A i β Z G y x ↔ V x = G x) := fun x h1 h2 =>
    ⟨fun h => h.2 V hV, fun h => ⟨⟨h1, h2⟩, fun V' hV' => by
      rw [← h]
      exact top_same hV' hV (term_rows L (col x h1 h2))⟩⟩
  have wide : y.2.1 ≤ y.2.2 → y.2.2 - y.2.1 ≤ A.q.n ∧ A.q.b < y.2.2 + 1 + A.q.n := fun h => by
    have h1 := rows_col.1 (term_rows L (col _ le_rfl h))
    have h2 := rows_col.1 (term_rows L (col _ h le_rfl))
    omega
  have ev : o.val = Meet.seek (fun x => decide (V x = G x)) (fun x => (askT K A.q A.I s g v x).val.2.1) (max (A.W.lo i) y.1.term.l) y.2.1 (y.2.2 + 1) := by
    rw [← N.name.lo_eq]
    exact seekS_val fun x h1 h2 => (test x h1 (Int.lt_add_one_iff.1 h2)).2
  refine ⟨seekS_cost _ _ _ ?_ fun x h1 h2 => (test x h1 (Int.lt_add_one_iff.1 h2)).1, ?_⟩
  · have : ((A.q.n + 2 : ℕ) : ℤ) < ((2 ^ lg A.q.n : ℕ) : ℤ) := by exact_mod_cast K3.lt_two_pow_lg A.q.n
    push_cast at this
    by_cases h : y.2.1 ≤ y.2.2
    · have := wide h; omega
    · omega
  rw [ev]
  rcases hs : Meet.seek (fun x => decide (V x = G x)) (fun x => (askT K A.q A.I s g v x).val.2.1) (max (A.W.lo i) y.1.term.l) y.2.1 (y.2.2 + 1) with _ | m
  · intro x hx
    have h := hJ (hx.1.1.trans hx.1.2)
    have a1 := (term_col.1 h.1).1
    have a2 := (term_col.1 h.2).2
    have top := L.top
    have lt := Meet.seek_none S rows_lo (rows_hi L) M hG hV (fun x _ => decide_eq_true_iff) (fun x hx => by
      have hx := rows_col.1 hx
      exact (ask_doesT T H N hG ((le_max_left _ _).trans hx.1) hx.2).2.2.1.1) (show max (A.W.lo i) y.1.term.l ≤ y.2.1 by omega) (show y.2.2 + 1 ≤ A.q.b + 1 by omega) hs hx.1.1
      (Int.lt_add_one_iff.2 hx.1.2)
    exact lt.ne ((ties x hx.1.1 hx.1.2).1 hx)
  · obtain ⟨m1, m2, m3⟩ := Meet.seek_some hs
    have m2 := Int.lt_add_one_iff.1 m2
    have w := wide (m1.trans m2)
    have pv : ∀ x, y.2.1 ≤ x → x ≤ y.2.2 → (((do let r ← tieT K A.q A.I s g v y.1 x; return r.1) : Steps Bool).val = true ↔ V x = G x) := fun x h1 h2 => by
      simp only [val_bind, val_pure, (test x h1 h2).2, decide_eq_true_eq]
    have pm := (pv m m1 m2).2 (of_decide_eq_true m3)
    have conv : ∀ a b c, y.2.1 ≤ a → a ≤ b → b ≤ c → c ≤ y.2.2 → ((do let r ← tieT K A.q A.I s g v y.1 a; return r.1) : Steps Bool).val = true →
        ((do let r ← tieT K A.q A.I s g v y.1 c; return r.1) : Steps Bool).val = true → ((do let r ← tieT K A.q A.I s g v y.1 b; return r.1) : Steps Bool).val = true := by
      intro a b c h1 h2 h3 h4 ta tc
      refine (pv b (h1.trans h2) (h3.trans h4)).2 ?_
      exact Meet.ties_convex S rows_lo (rows_hi L) M hG hV (term_rows L (col a h1 (h2.trans (h3.trans h4)))) (term_rows L (col c (h1.trans (h2.trans h3)) h4)) h2 h3
        ((pv a h1 (h2.trans (h3.trans h4))).1 ta) ((pv c (h1.trans (h2.trans h3)) h4).1 tc)
    have sp := fun x h1 h2 => (around_spec m1 m2 pm conv (i := x) h1 h2).symm.trans ((pv x h1 h2).trans (ties x h1 h2).symm)
    have in1 := (around_spec m1 m2 pm conv m1 m2).1 pm
    generalize hJ' : around y.2.1 y.2.2 m (fun j => do let r ← tieT K A.q A.I s g v y.1 j; return r.1) = J at sp in1
    have r1 : y.2.1 ≤ J.val.1 ∧ J.val.2 ≤ y.2.2 := by
      rw [← hJ']
      exact ⟨(K3.first_range _ (by omega)).1, (K3.last_range _ (by omega)).2⟩
    subst hJ'
    refine ⟨?_, ⟨fun x hx => (sp x hx.1.1 hx.1.2).2 hx, fun h => ⟨(sp _ r1.1 (h.trans r1.2)).1 ⟨le_rfl, h⟩, (sp _ (r1.1.trans h) r1.2).1 ⟨h, le_rfl⟩⟩⟩, in1.1.trans in1.2⟩
    show (around y.2.1 y.2.2 m _).cost ≤ _
    refine around_cost w.1 m1 m2 fun x h1 h2 => ?_
    simp only [cost_bind, cost_pure]
    exact (test x h1 h2).1

/-- **The hull of all ties.** -/
theorem uniteT_does : ∀ xs : List (Entry × (ℤ × ℤ)), (∀ y ∈ xs, Inside A s i y) →
    (uniteT K A.q A.I s g v xs).cost ≤ unionC P Pt Pv A.q κ * xs.length + 1 ∧ Hulls (fun x => ∃ y ∈ xs, Ties A i β Z G y x) (uniteT K A.q A.I s g v xs).val
  | [], _ => ⟨by simp [uniteT], fun x ⟨y, h, _⟩ => by simp at h, fun h => absurd h (by simp [uniteT])⟩
  | y :: xs, h => by
    obtain ⟨a1, a2⟩ := uniteT_does xs fun z hz => h z (List.mem_cons_of_mem _ hz)
    obtain ⟨b1, b2⟩ := seek_doesT T H N hG (h y List.mem_cons_self)
    have uc : unionC P Pt Pv A.q κ = (tieC P Pt Pv A.q κ + 1) * lg A.q.n + 1 + findC A.q (tieC P Pt Pv A.q κ) + 1 := rfl
    have r : unionC P Pt Pv A.q κ * (xs.length + 1) = unionC P Pt Pv A.q κ * xs.length + unionC P Pt Pv A.q κ := by ring
    have ex : ∀ x, (∃ z ∈ y :: xs, Ties A i β Z G z x) ↔ Ties A i β Z G y x ∨ ∃ z ∈ xs, Ties A i β Z G z x := fun x => by simp
    generalize hU : uniteT K A.q A.I s g v xs = U at a1 a2
    generalize hO : seekS (tieT K A.q A.I s g v y.1) (max v.lo y.1.term.l) y.2.1 (y.2.2 + 1) = O at b1 b2
    rcases hv : O.val with _ | m <;> rw [hv] at b2 <;> simp only at b2
    · constructor
      · simp only [uniteT, cost_bind, cost_tick, hU, hO, hv, cost_pure, List.length_cons, r]
        omega
      · simp only [uniteT, val_bind, hU, hO, hv, val_pure]
        exact ⟨fun x hx => a2.1 x (((ex x).1 hx).resolve_left (b2 x)), fun c => ⟨(ex _).2 (Or.inr (a2.2 c).1), (ex _).2 (Or.inr (a2.2 c).2)⟩⟩
    · obtain ⟨c1, c2, c3⟩ := b2
      constructor
      · simp only [uniteT, cost_bind, cost_tick, hU, hO, hv, cost_pure, List.length_cons, r]
        omega
      · simp only [uniteT, val_bind, hU, hO, hv, val_pure]
        generalize (around y.2.1 y.2.2 m fun j => do let r ← tieT K A.q A.I s g v y.1 j; return r.1).val = J at c2 c3
        have j := c2.2 c3
        split_ifs with c
        · have u := a2.2 c
          refine ⟨fun x hx => ?_, fun _ => ⟨(ex _).2 ?_, (ex _).2 ?_⟩⟩
          · rcases (ex x).1 hx with hx | hx
            · have := c2.1 x hx; simp only; omega
            · have := a2.1 x hx; simp only; omega
          · rcases le_total U.val.1 J.1 with q | q
            · simp only [min_eq_left q]; exact Or.inr u.1
            · simp only [min_eq_right q]; exact Or.inl j.1
          · rcases le_total U.val.2 J.2 with q | q
            · simp only [max_eq_right q]; exact Or.inl j.2
            · simp only [max_eq_left q]; exact Or.inr u.2
        · refine ⟨fun x hx => ?_, fun _ => ⟨(ex _).2 (Or.inl j.1), (ex _).2 (Or.inl j.2)⟩⟩
          rcases (ex x).1 hx with hx | hx
          · exact c2.1 x hx
          · exact absurd ((a2.1 x hx).1.trans (a2.1 x hx).2) c

end Tie

end RangeLIS.PaperText.Below
