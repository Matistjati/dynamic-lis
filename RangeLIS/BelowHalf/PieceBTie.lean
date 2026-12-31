module

public import RangeLIS.BelowHalf.PieceBShift

/-!
# Part 7, the names: where a term ties with the whole

All here is in the lower state, the one without the point.

* `seekS_val`, `seekS_cost`: the counted bisection is `Meet.seek`. `tie_does`: its test.
* `Ties y x`: the changed term `y` attains the output at `x`, and `x` is in the interval where the term changes.
* **`unite_does`**: `unite` returns the hull of all `x` with `Ties y x` for some `y` of the list.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open Meet (Shape Mat Rising Top Wins Edit)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock

variable {σs σl : Type}

/-- The maxima are determined. -/
theorem top_same {S : Shape} {b V V' : ℤ → ℤ} {M : Mat} {x : ℤ} (h : Top S b M V) (h' : Top S b M V') (hx : S.Col x) : V x = V' x := by
  obtain ⟨z, f, e⟩ := h.hit x hx
  obtain ⟨z', f', e'⟩ := h'.hit x hx
  exact le_antisymm (e ▸ h'.le z x f) (e' ▸ h.le z' x f')

/-! ### The bisection -/

theorem seekS_val {test : ℤ → Steps (Bool × ℤ)} {tie : ℤ → Bool} {win : ℤ → ℤ} {f a c : ℤ} (h : ∀ x, a ≤ x → x < c → (test x).val = (tie x, win x)) :
    (seekS test f a c).val = Meet.seek tie win f a c := by
  induction a, c using Meet.seek.induct (tie := tie) (win := win) (s := f) with
  | case1 a c hlt ht =>
    have e := h ((a + c) / 2) (by omega) (by omega)
    rw [seekS, Meet.seek, dif_pos hlt, if_pos ht]
    simp only [val_bind, dif_pos hlt, e, ht, if_true, val_pure]
  | case2 a c hlt ht hw ih =>
    have e := h ((a + c) / 2) (by omega) (by omega)
    rw [seekS, Meet.seek, dif_pos hlt, if_neg ht, if_pos hw, ← ih fun x h1 h2 => h x (by omega) h2]
    simp only [val_bind, dif_pos hlt, e, ht, hw, if_true, Bool.false_eq_true, if_false]
  | case3 a c hlt ht hw ih =>
    have e := h ((a + c) / 2) (by omega) (by omega)
    rw [seekS, Meet.seek, dif_pos hlt, if_neg ht, if_neg hw, ← ih fun x h1 h2 => h x h1 (by omega)]
    simp only [val_bind, dif_pos hlt, e, ht, hw, Bool.false_eq_true, if_false]
  | case4 a c hlt =>
    rw [seekS, Meet.seek, dif_neg hlt]
    simp only [val_bind, dif_neg hlt, val_pure]

theorem seekS_cost {test : ℤ → Steps (Bool × ℤ)} {f : ℤ} {C : ℕ} : ∀ (k : ℕ) (a c : ℤ), c - a < 2 ^ k → (∀ x, a ≤ x → x < c → (test x).cost ≤ C) →
    (seekS test f a c).cost ≤ (C + 1) * k + 1
  | 0, a, c, hk, h => by
    rw [pow_zero] at hk
    rw [seekS]
    simp only [cost_bind, cost_tick, dif_neg (show ¬ a < c by omega), cost_pure]; omega
  | k + 1, a, c, hk, h => by
    rw [pow_succ] at hk
    rw [seekS]
    by_cases hlt : a < c
    · have e := h ((a + c) / 2) (by omega) (by omega)
      have h1 := seekS_cost (f := f) k ((a + c) / 2 + 1) c (by omega) fun x x1 x2 => h x (by omega) x2
      have h2 := seekS_cost (f := f) k a ((a + c) / 2) (by omega) fun x x1 x2 => h x x1 (by omega)
      have r : (C + 1) * (k + 1) = (C + 1) * k + (C + 1) := by ring
      simp only [cost_bind, cost_tick, dif_pos hlt]
      split_ifs
      · simp only [cost_pure]; omega
      · omega
      · omega
    · simp only [cost_bind, cost_tick, dif_neg hlt, cost_pure]; omega

/-! ### The test -/

/-- The steps of one test, and of one term of `unite`. -/
def tieC (P Pt Pv : Price) (q : Spot) (κ : ℕ) : ℕ := oneC P Pt Pv q κ + askC P Pt Pv q κ

def unionC (P Pt Pv : Price) (q : Spot) (κ : ℕ) : ℕ := (tieC P Pt Pv q κ + 1) * lg q.n + 1 + findC q (tieC P Pt Pv q κ) + 1

/-- The term `y.1` attains the output `G` at `x`, a member of the interval `y.2`. -/
def Ties (A : Setup) (i : ℤ) (β : ℤ → ℤ) (Z : List Point) (G : ℤ → ℤ) (y : Entry × (ℤ × ℤ)) (x : ℤ) : Prop :=
  (y.2.1 ≤ x ∧ x ≤ y.2.2) ∧ ∀ V, Top (A.q.rows (A.W.lo i) y.1.term) β (A.q.H Z) V → V x = G x

/-- The term has sites and the interval is one of its terminals. -/
def Inside (A : Setup) (s : Inst σs σl) (i : ℤ) (y : Entry × (ℤ × ℤ)) : Prop :=
  y.1 ∈ s.p.entries ∧ A.W.lo i ≤ y.1.term.h ∧ (y.2.1 ≤ y.2.2 → (y.1.term.shape (A.W.lo i)).Col y.2.1 ∧ (y.1.term.shape (A.W.lo i)).Col y.2.2)

/-- `r` is the hull of the places `x` with `S x`. -/
def Hulls (S : ℤ → Prop) (r : ℤ × ℤ) : Prop := (∀ x, S x → r.1 ≤ x ∧ x ≤ r.2) ∧ (r.1 ≤ r.2 → S r.1 ∧ S r.2)

section Tie

variable {K : Inner σs σl} {A : Setup} {κ : ℕ} {s : Inst σs σl} {i : ℤ} {Q P Pt Pv : Price} {β V G : ℤ → ℤ} {Z : List Point} {v : Name} {g : Geo σs σl} {e : Entry} {x : ℤ}
  (T : Tools Q P Pt Pv) (H : Scene K A κ s i) (N : Now K Q A κ s i g Z β v) (hG : Top (A.q.whole (A.W.lo i)) β (A.q.H Z) G)
include T H N hG

theorem tie_does (he : e ∈ s.p.entries) (hl : A.W.lo i ≤ e.term.h) (hV : Top (A.q.rows (A.W.lo i) e.term) β (A.q.H Z) V) (hx : (e.term.shape (A.W.lo i)).Col x) :
    (tie K A.q A.I s g v e x).cost ≤ tieC P Pt Pv A.q κ ∧ (tie K A.q A.I s g v e x).val = (decide (V x = G x), (ask K A.q A.I s g v x).val.2.1) := by
  obtain ⟨c1, l, r, e1, -⟩ := askOne_some T H N he hl hV hx
  have h := rows_col.1 (term_rows (H.lies he) hx)
  obtain ⟨c2, e2, -⟩ := ask_does T H N hG ((le_max_left _ _).trans h.1) h.2
  constructor
  · simp only [tie, cost_bind, cost_pure, tieC]; omega
  · simp only [tie, val_bind, val_pure, e1, e2]

/-- **One term**: nothing if it never ties on its interval, else the interval of the ties. -/
theorem seek_does {y : Entry × (ℤ × ℤ)} (hy : Inside A s i y) :
    let o := seekS (tie K A.q A.I s g v y.1) (max v.lo y.1.term.l) y.2.1 (y.2.2 + 1)
    o.cost ≤ (tieC P Pt Pv A.q κ + 1) * lg A.q.n + 1 ∧ match o.val with
      | none => ∀ x, ¬ Ties A i β Z G y x
      | some m => let J := around y.2.1 y.2.2 m fun j => do let r ← tie K A.q A.I s g v y.1 j; return r.1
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
  have test := fun x h1 h2 => tie_does T H N hG he hl hV (col x h1 h2)
  have ties : ∀ x, y.2.1 ≤ x → x ≤ y.2.2 → (Ties A i β Z G y x ↔ V x = G x) := fun x h1 h2 =>
    ⟨fun h => h.2 V hV, fun h => ⟨⟨h1, h2⟩, fun V' hV' => by
      rw [← h]
      exact top_same hV' hV (term_rows L (col x h1 h2))⟩⟩
  have wide : y.2.1 ≤ y.2.2 → y.2.2 - y.2.1 ≤ A.q.n ∧ A.q.b < y.2.2 + 1 + A.q.n := fun h => by
    have h1 := rows_col.1 (term_rows L (col _ le_rfl h))
    have h2 := rows_col.1 (term_rows L (col _ h le_rfl))
    omega
  have ev : o.val = Meet.seek (fun x => decide (V x = G x)) (fun x => (ask K A.q A.I s g v x).val.2.1) (max (A.W.lo i) y.1.term.l) y.2.1 (y.2.2 + 1) := by
    rw [← N.name.lo_eq]
    exact seekS_val fun x h1 h2 => (test x h1 (Int.lt_add_one_iff.1 h2)).2
  refine ⟨seekS_cost _ _ _ ?_ fun x h1 h2 => (test x h1 (Int.lt_add_one_iff.1 h2)).1, ?_⟩
  · have : ((A.q.n + 2 : ℕ) : ℤ) < ((2 ^ lg A.q.n : ℕ) : ℤ) := by exact_mod_cast K3.lt_two_pow_lg A.q.n
    push_cast at this
    by_cases h : y.2.1 ≤ y.2.2
    · have := wide h; omega
    · omega
  rw [ev]
  rcases hs : Meet.seek (fun x => decide (V x = G x)) (fun x => (ask K A.q A.I s g v x).val.2.1) (max (A.W.lo i) y.1.term.l) y.2.1 (y.2.2 + 1) with _ | m
  · intro x hx
    have h := hJ (hx.1.1.trans hx.1.2)
    have a1 := (term_col.1 h.1).1
    have a2 := (term_col.1 h.2).2
    have top := L.top
    have lt := Meet.seek_none S rows_lo (rows_hi L) M hG hV (fun x _ => decide_eq_true_iff) (fun x hx => by
      have hx := rows_col.1 hx
      exact (ask_does T H N hG ((le_max_left _ _).trans hx.1) hx.2).2.2.1.1) (show max (A.W.lo i) y.1.term.l ≤ y.2.1 by omega) (show y.2.2 + 1 ≤ A.q.b + 1 by omega) hs hx.1.1
      (Int.lt_add_one_iff.2 hx.1.2)
    exact lt.ne ((ties x hx.1.1 hx.1.2).1 hx)
  · obtain ⟨m1, m2, m3⟩ := Meet.seek_some hs
    have m2 := Int.lt_add_one_iff.1 m2
    have w := wide (m1.trans m2)
    have pv : ∀ x, y.2.1 ≤ x → x ≤ y.2.2 → (((do let r ← tie K A.q A.I s g v y.1 x; return r.1) : Steps Bool).val = true ↔ V x = G x) := fun x h1 h2 => by
      simp only [val_bind, val_pure, (test x h1 h2).2, decide_eq_true_eq]
    have pm := (pv m m1 m2).2 (of_decide_eq_true m3)
    have conv : ∀ a b c, y.2.1 ≤ a → a ≤ b → b ≤ c → c ≤ y.2.2 → ((do let r ← tie K A.q A.I s g v y.1 a; return r.1) : Steps Bool).val = true →
        ((do let r ← tie K A.q A.I s g v y.1 c; return r.1) : Steps Bool).val = true → ((do let r ← tie K A.q A.I s g v y.1 b; return r.1) : Steps Bool).val = true := by
      intro a b c h1 h2 h3 h4 ta tc
      refine (pv b (h1.trans h2) (h3.trans h4)).2 ?_
      exact Meet.ties_convex S rows_lo (rows_hi L) M hG hV (term_rows L (col a h1 (h2.trans (h3.trans h4)))) (term_rows L (col c (h1.trans (h2.trans h3)) h4)) h2 h3
        ((pv a h1 (h2.trans (h3.trans h4))).1 ta) ((pv c (h1.trans (h2.trans h3)) h4).1 tc)
    have sp := fun x h1 h2 => (around_spec m1 m2 pm conv (i := x) h1 h2).symm.trans ((pv x h1 h2).trans (ties x h1 h2).symm)
    have in1 := (around_spec m1 m2 pm conv m1 m2).1 pm
    generalize hJ' : around y.2.1 y.2.2 m (fun j => do let r ← tie K A.q A.I s g v y.1 j; return r.1) = J at sp in1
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
theorem unite_does : ∀ xs : List (Entry × (ℤ × ℤ)), (∀ y ∈ xs, Inside A s i y) →
    (unite K A.q A.I s g v xs).cost ≤ unionC P Pt Pv A.q κ * xs.length + 1 ∧ Hulls (fun x => ∃ y ∈ xs, Ties A i β Z G y x) (unite K A.q A.I s g v xs).val
  | [], _ => ⟨by simp [unite], fun x ⟨y, h, _⟩ => by simp at h, fun h => absurd h (by simp [unite])⟩
  | y :: xs, h => by
    obtain ⟨a1, a2⟩ := unite_does xs fun z hz => h z (List.mem_cons_of_mem _ hz)
    obtain ⟨b1, b2⟩ := seek_does T H N hG (h y List.mem_cons_self)
    have uc : unionC P Pt Pv A.q κ = (tieC P Pt Pv A.q κ + 1) * lg A.q.n + 1 + findC A.q (tieC P Pt Pv A.q κ) + 1 := rfl
    have r : unionC P Pt Pv A.q κ * (xs.length + 1) = unionC P Pt Pv A.q κ * xs.length + unionC P Pt Pv A.q κ := by ring
    have ex : ∀ x, (∃ z ∈ y :: xs, Ties A i β Z G z x) ↔ Ties A i β Z G y x ∨ ∃ z ∈ xs, Ties A i β Z G z x := fun x => by simp
    generalize hU : unite K A.q A.I s g v xs = U at a1 a2
    generalize hO : seekS (tie K A.q A.I s g v y.1) (max v.lo y.1.term.l) y.2.1 (y.2.2 + 1) = O at b1 b2
    rcases hv : O.val with _ | m <;> rw [hv] at b2 <;> simp only at b2
    · constructor
      · simp only [unite, cost_bind, cost_tick, hU, hO, hv, cost_pure, List.length_cons, r]
        omega
      · simp only [unite, val_bind, hU, hO, hv, val_pure]
        exact ⟨fun x hx => a2.1 x (((ex x).1 hx).resolve_left (b2 x)), fun c => ⟨(ex _).2 (Or.inr (a2.2 c).1), (ex _).2 (Or.inr (a2.2 c).2)⟩⟩
    · obtain ⟨c1, c2, c3⟩ := b2
      constructor
      · simp only [unite, cost_bind, cost_tick, hU, hO, hv, cost_pure, List.length_cons, r]
        omega
      · simp only [unite, val_bind, hU, hO, hv, val_pure]
        generalize (around y.2.1 y.2.2 m fun j => do let r ← tie K A.q A.I s g v y.1 j; return r.1).val = J at c2 c3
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

end RangeLIS.BelowHalf.Piece
