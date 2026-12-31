module

public import RangeLIS.BelowHalf.MeetCold

/-!
# The tie search: at a strict loss one side is excluded

A **term** is a range `s ≤ z < e` of the rows (sites). In one state let `G x` be the maximum over all rows feasible at the terminal `x` and `V
x` that over the rows of the term, for the terminals where the term has a feasible row (`(S.cut s e).Col x`). A **tie** is `V x = G x`; the
winner itself may be outside of the term.

* `loss_side`: at a strict loss `V x < G x` every winner of the whole lies before the term or after it.
* **`loss_early`**: before it: no terminal `k ≤ x` ties. **`loss_late`**: after it: no terminal `k ≥ x` ties.
  The text takes a leaf and a rectangle apart; this is not needed: if a row after the term is feasible at `x`, all rows of the term are.
* `seek`: the bisection of the text, with **any** winner to choose the side. `seek_some`, `seek_none`: it finds a tie or there is none.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Meet

variable {S : Shape} {M : Mat} {b G V : ℤ → ℤ} {s e : ℤ}

theorem loss_side (hs : S.lo ≤ s) (he : e ≤ S.hi) (hV : Top (S.cut s e) b M V) {x g : ℤ} (hg : Wins S b M G g x) (loss : V x < G x) :
    g < s ∨ e ≤ g := by
  by_contra hc
  rw [not_or, not_lt, not_le] at hc
  linarith [hV.le g x ((Shape.feas_cut hs he).2 ⟨hg.1, hc.1, hc.2⟩), hg.2]

/-- **A loss to a row before the term excludes all earlier terminals.** -/
theorem loss_early (hS : S.Good) (hs : S.lo ≤ s) (he : e ≤ S.hi) (hM : Rising S M) (hG : Top S b M G)
    (hV : Top (S.cut s e) b M V) {x g k : ℤ} (hg : Wins S b M G g x) (loss : V x < G x) (hgs : g < s)
    (hk : (S.cut s e).Col k) (h : k ≤ x) : V k < G k := by
  linarith [bracket_falls hs he hM hG hV hS hk h hg hgs]

/-- **A loss to a row after the term excludes all later terminals.** -/
theorem loss_late (hS : S.Good) (hs : S.lo ≤ s) (he : e ≤ S.hi) (hM : Rising S M) (hG : Top S b M G)
    (hV : Top (S.cut s e) b M V) {x g k : ℤ} (hg : Wins S b M G g x) (loss : V x < G x) (hge : e ≤ g)
    (hk : (S.cut s e).Col k) (h : x ≤ k) : V k < G k := by
  linarith [bracket_rises hs he hM hG hV hS hk h hg hge]

/-- The term never beats the whole. -/
theorem term_le (hs : S.lo ≤ s) (he : e ≤ S.hi) (hG : Top S b M G) (hV : Top (S.cut s e) b M V) {x : ℤ} (hx : (S.cut s e).Col x) :
    V x ≤ G x := by linarith [bracket_nonneg hs he hG hV hx]

/-- **The ties of a term form an interval.** -/
theorem ties_convex (hS : S.Good) (hs : S.lo ≤ s) (he : e ≤ S.hi) (hM : Rising S M) (hG : Top S b M G) (hV : Top (S.cut s e) b M V)
    {x y w : ℤ} (hx : (S.cut s e).Col x) (hw : (S.cut s e).Col w) (h1 : x ≤ y) (h2 : y ≤ w) (tx : V x = G x) (tw : V w = G w) :
    V y = G y := by
  have hy : (S.cut s e).Col y := ⟨hx.1.trans h1, h2.trans_lt hw.2⟩
  refine le_antisymm (term_le hs he hG hV hy) (not_lt.1 fun loss => ?_)
  obtain ⟨z, fz, _⟩ := hV.hit y hy
  obtain ⟨g, hg⟩ := hG.hit y (hS.first ((Shape.feas_cut hs he).1 fz).1)
  rcases loss_side hs he hV hg loss with c | c
  · exact (loss_early hS hs he hM hG hV hg loss c hx h1).ne tx
  · exact (loss_late hS hs he hM hG hV hg loss c hw h2).ne tw

/-! ### The search -/

/-- The bisection on `a ≤ x < c`. `tie x`: the test. `win x`: some winner of the whole at `x`. -/
def seek (tie : ℤ → Bool) (win : ℤ → ℤ) (s a c : ℤ) : Option ℤ :=
  if h : a < c then
    if tie ((a + c) / 2) then some ((a + c) / 2)
    else if win ((a + c) / 2) < s then seek tie win s ((a + c) / 2 + 1) c else seek tie win s a ((a + c) / 2)
  else none
termination_by (c - a).toNat
decreasing_by all_goals omega

/-- What the search finds is a tie in the range. -/
theorem seek_some {tie : ℤ → Bool} {win : ℤ → ℤ} {s a c x : ℤ} (h : seek tie win s a c = some x) : a ≤ x ∧ x < c ∧ tie x = true := by
  induction a, c using seek.induct (tie := tie) (win := win) (s := s) with
  | case1 a c hlt ht => rw [seek, dif_pos hlt, if_pos ht] at h; cases h; exact ⟨by omega, by omega, ht⟩
  | case2 a c hlt ht hw ih =>
    rw [seek, dif_pos hlt, if_neg ht, if_pos hw] at h
    obtain ⟨h1, h2⟩ := ih h
    exact ⟨by omega, h2⟩
  | case3 a c hlt ht hw ih =>
    rw [seek, dif_pos hlt, if_neg ht, if_neg hw] at h
    obtain ⟨h1, h2, h3⟩ := ih h
    exact ⟨h1, by omega, h3⟩
  | case4 a c hlt => rw [seek, dif_neg hlt] at h; cases h

/-- **If it finds nothing there is no tie in the range.** The range is any interval of terminals of the term. -/
theorem seek_none (hS : S.Good) (hs : S.lo ≤ s) (he : e ≤ S.hi) (hM : Rising S M) (hG : Top S b M G) (hV : Top (S.cut s e) b M V)
    {tie : ℤ → Bool} {win : ℤ → ℤ} (ht : ∀ x, (S.cut s e).Col x → (tie x = true ↔ V x = G x))
    (hw : ∀ x, (S.cut s e).Col x → Wins S b M G (win x) x) {a c : ℤ} (ha : S.adm s ≤ a) (hc : c ≤ S.stop)
    (h : seek tie win s a c = none) {x : ℤ} (h1 : a ≤ x) (h2 : x < c) : V x < G x := by
  have col : ∀ y, a ≤ y → y < c → (S.cut s e).Col y := fun y h h' => ⟨ha.trans h, h'.trans_le hc⟩
  induction a, c using seek.induct (tie := tie) (win := win) (s := s) with
  | case1 a c hlt ht => rw [seek, dif_pos hlt, if_pos ht] at h; cases h
  | case2 a c hlt hn hl ih =>
    rw [seek, dif_pos hlt, if_neg hn, if_pos hl] at h
    have hm := col ((a + c) / 2) (by omega) (by omega)
    have loss := lt_of_le_of_ne (term_le hs he hG hV hm) fun e => hn ((ht _ hm).2 e)
    rcases le_or_gt x ((a + c) / 2) with d | d
    · exact loss_early hS hs he hM hG hV (hw _ hm) loss hl (col x h1 h2) d
    · exact ih (by omega) hc h (by omega) h2 fun y h h' => col y (by omega) h'
  | case3 a c hlt hn hl ih =>
    rw [seek, dif_pos hlt, if_neg hn, if_neg hl] at h
    have hm := col ((a + c) / 2) (by omega) (by omega)
    have loss := lt_of_le_of_ne (term_le hs he hG hV hm) fun e => hn ((ht _ hm).2 e)
    rcases lt_or_ge x ((a + c) / 2) with d | d
    · exact ih ha (by omega) h h1 d fun y h h' => col y h (by omega)
    · exact loss_late hS hs he hM hG hV (hw _ hm) loss ((loss_side hs he hV (hw _ hm) loss).resolve_left hl) (col x h1 h2) d
  | case4 a c hlt => omega

end RangeLIS.BelowHalf.Meet
