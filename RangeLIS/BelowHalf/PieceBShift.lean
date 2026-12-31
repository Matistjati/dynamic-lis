module

public import RangeLIS.BelowHalf.PieceBPass

/-!
# Part 7, the names: an edit of the input

* `gains_does`: `gains` with the sites `c … d` finds the terminals whose maximum grows, from the first and the last winner of the higher state (`Meet.gain_ends`).
* **`shift_does`**: `shift` gives a right version for the new vector, and the interval of the changed outputs.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open Meet (Shape Mat Rising Top Wins Edit Raised)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock

variable {σs σl : Type}

/-- The steps of a search over the terminals with two tests of `C` steps. -/
def findC (q : Spot) (C : ℕ) : ℕ := 2 * (lg q.n * (C + 1) + 1)

theorem gains_does {q : Spot} {Z : List Point} {l c e : ℤ} {β β' L U : ℤ → ℤ} {C : ℕ} {ext : ℤ → Steps (ℤ × ℤ)} (hq : q.x₀ ≤ q.x₁) (hZ : Sorted Z) (hl : l ≤ q.b)
    (hn : q.b - l ≤ q.n) (hL : Top (q.whole l) β (q.H Z) L) (hU : Top (q.whole l) β' (q.H Z) U)
    (hR : Raised (q.whole l) β (q.H Z) β' (q.H Z) fun z _ => c ≤ z ∧ z < e)
    (hext : ∀ j, l ≤ j → j ≤ q.b → (ext j).cost ≤ C ∧ IsLeast {z | Wins (q.whole l) β' (q.H Z) U z j} (ext j).val.1 ∧
      IsGreatest {z | Wins (q.whole l) β' (q.H Z) U z j} (ext j).val.2) :
    let r := gains l q.b ext fun _ => return (c, e)
    r.cost ≤ findC q C ∧ (l ≤ r.val.1 ∧ r.val.2 ≤ q.b) ∧ ∀ j, l ≤ j → j ≤ q.b → (U j = L j ∨ U j = L j + 1) ∧ (U j = L j + 1 ↔ r.val.1 ≤ j ∧ j ≤ r.val.2) := by
  have S := whole_good (q := q) (l := l)
  have M := whole_rising (l := l) hq hZ
  have up : K3.Up l q.b fun j => do let w ← ext j; let x ← (return (c, e) : Steps (ℤ × ℤ)); return decide (x.1 ≤ w.1) := fun i j h1 h2 h3 h => by
    simp only [val_bind, val_pure, decide_eq_true_eq] at h ⊢
    exact h.trans (Meet.least_up S M hU h2 (hext i h1 (h2.trans h3)).2.1 (hext j (h1.trans h2) h3).2.1)
  have down : K3.Down l q.b fun j => do let w ← ext j; let x ← (return (c, e) : Steps (ℤ × ℤ)); return decide (w.2 < x.2) := fun i j h1 h2 h3 h => by
    simp only [val_bind, val_pure, decide_eq_true_eq] at h ⊢
    exact (Meet.greatest_up S M hU h2 (hext i h1 (h2.trans h3)).2.2 (hext j (h1.trans h2) h3).2.2).trans_lt h
  refine ⟨both_cost hn fun i h1 h2 => ⟨?_, ?_⟩, ⟨(K3.first_range _ (by omega)).1, (K3.last_range _ (by omega)).2⟩, fun j h1 h2 => ?_⟩
  · simp only [cost_bind, cost_pure]; exact (hext i h1 h2).1
  · simp only [cost_bind, cost_pure]; exact (hext i h1 h2).1
  · have hx := whole_col.2 ⟨h1, h2⟩
    refine ⟨Meet.gain_unit S hR hL hU hx, ?_⟩
    rw [Meet.gain_ends S hR hL hU hx (fun z _ => Iff.rfl) (hext j h1 h2).2.1 (hext j h1 h2).2.2]
    have := both_spec up down h1 h2
    simp only [val_bind, val_pure, decide_eq_true_eq] at this
    exact this

/-- The steps of `shift`. -/
def moveC (P Pt Pv : Price) (q : Spot) (κ : ℕ) : ℕ :=
  2 * ((shiftC P Pt q κ + 1) * nearC q.n + 1 + 3 * nearC q.n) + Pv.unit q.n κ + findC q (askC P Pt Pv q κ)

section Shift

variable {K : Inner σs σl} {A : Setup} {κ : ℕ} {s : Inst σs σl} {i : ℤ} {Q P Pt Pv : Price} {β : ℤ → ℤ} {Z : List Point} {v : Name} {g : Geo σs σl}

/-- The vector with one more on `c … d` is raised there. -/
theorem raised_up (S : Shape) (M : Mat) (c d : ℤ) : Raised S β M (shifted true c d β) M fun z _ => c ≤ z ∧ z < d + 1 := by
  intro z x _
  constructor
  · intro h
    have h : c ≤ z ∧ z ≤ d := ⟨h.1, Int.lt_add_one_iff.1 h.2⟩
    simp only [shifted, ite_eq_left h, sign, if_true]; ring
  · intro h
    have h : ¬ (c ≤ z ∧ z ≤ d) := fun h' => h ⟨h'.1, Int.lt_add_one_iff.2 h'.2⟩
    simp only [shifted, ite_eq_right h]; ring

theorem raised_down (S : Shape) (M : Mat) (c d : ℤ) : Raised S (shifted false c d β) M β M fun z _ => c ≤ z ∧ z < d + 1 := by
  intro z x _
  constructor
  · intro h
    have h : c ≤ z ∧ z ≤ d := ⟨h.1, Int.lt_add_one_iff.1 h.2⟩
    simp only [shifted, ite_eq_left h, sign, Bool.false_eq_true, if_false]; ring
  · intro h
    have h : ¬ (c ≤ z ∧ z ≤ d) := fun h' => h ⟨h'.1, Int.lt_add_one_iff.2 h'.2⟩
    simp only [shifted, ite_eq_right h]; ring

theorem shifted_none {up : Bool} {c d : ℤ} (h : ¬ c ≤ d) : shifted up c d β = β := funext fun z => by
  simp only [shifted]; rw [ite_eq_right (show ¬ (c ≤ z ∧ z ≤ d) by omega), add_zero]

variable (T : Tools Q P Pt Pv) (H : Scene K A κ s i) (N : Now K Q A κ s i g Z β v)
include T H N

/-- **One more or one less on `c … d`.** -/
theorem shift_does (up : Bool) (c d : ℤ) : let r := shift K A.q A.I s g v up c d
    r.cost ≤ moveC P Pt Pv A.q κ ∧ NameAt K Q A κ s i (shifted up c d β) Z r.val.1 ∧ A.q.Moves (A.W.lo i) up Z Z β (shifted up c d β) r.val.2 := by
  intro r
  obtain ⟨l1, l2⟩ := H.low
  have hgt := H.good.spot.heights
  have hq := H.good.spot.cols.1
  have hZ := N.holds.sorted
  obtain ⟨G, hG⟩ := whole_exists l2 β (A.q.H Z)
  obtain ⟨G', hG'⟩ := whole_exists l2 (shifted up c d β) (A.q.H Z)
  by_cases hcd : c ≤ d
  swap
  · have e : r = (return (v, (1, 0))) := by simp only [r, shift, ite_eq_right hcd]
    rw [e, shifted_none hcd]
    refine ⟨Nat.zero_le _, N.name, moves_of hG hG (fun h => absurd h (by simp)) fun j _ _ => ?_⟩
    simp only [val_pure]
    rw [ite_eq_right (show ¬ ((1 : ℤ) ≤ j ∧ j ≤ 0) by omega), add_zero]
  obtain ⟨F₀, t1, t2⟩ := N.name.tab
  obtain ⟨a1, F₁, a2, a3⟩ := shiftAll_does (up := up) T H N hcd (Or.inl rfl) (nearS c s.p).val v.t F₀ (near_sub c s.p) t1
  obtain ⟨b1, F₂, b2, b3⟩ := shiftAll_does (up := up) T H N hcd (Or.inr rfl) (nearS (d + 1) s.p).val _ F₁ (near_sub _ s.p) a2
  have vv := ((T.vec A.q.n κ (A.W.lo i) A.q.b (v.cold A.I) (A.W.F i) l2 (by omega) (H.cold v N.name.i_eq)).2 False v.b β (fun h => h.elim) N.name.vec).2.1 c d (sign up)
  obtain ⟨v1, v2⟩ := vv
  -- the new version
  generalize hT₁ : (shiftAll K A.q A.I s g v up c d c (nearS c s.p).val v.t) = R₁ at a1 a2 b1 b2
  generalize hT₂ : (shiftAll K A.q A.I s g v up c d (d + 1) (nearS (d + 1) s.p).val R₁.val) = R₂ at b1 b2
  generalize hb : v.b.add (v.cold A.I) c d (sign up) = Rb at v1 v2
  have new : NameAt K Q A κ s i (shifted up c d β) Z ⟨v.i, v.lo, Rb.val, R₂.val⟩ := by
    refine ⟨N.name.i_eq, N.name.lo_eq, v1.congr fun z _ _ => ?_, F₂, b2, both_ends H hcd t2 a3 b3⟩
    simp only [shifted]; split_ifs <;> ring
  have now' : Now K Q A κ s i g Z (shifted up c d β) ⟨v.i, v.lo, Rb.val, R₂.val⟩ := ⟨N.holds, N.shows_, new, N.sure⟩
  set v' : Name := ⟨v.i, v.lo, Rb.val, R₂.val⟩ with hv'
  set J := gains v.lo A.q.b (fun j => do let r ← ask K A.q A.I s g (if up then v' else v) j; return r.2) fun _ => return (c, d + 1) with hJ
  have ev : r.val = (v', J.val) := by
    simp only [r, shift, ite_eq_left hcd, val_bind, val_pure, hT₁, hT₂, hb]
    rfl
  have ec : r.cost = (nearS c s.p).cost + (R₁.cost + ((nearS (d + 1) s.p).cost + (R₂.cost + (Rb.cost + (J.cost + 0))))) := by
    simp only [r, shift, ite_eq_left hcd, cost_bind, cost_pure, hT₁, hT₂, hb]
    rfl
  have fin : J.cost ≤ findC A.q (askC P Pt Pv A.q κ) ∧ A.q.Moves (A.W.lo i) up Z Z β (shifted up c d β) J.val := by
    rw [hJ, N.name.lo_eq]
    cases up with
    | true =>
      obtain ⟨g1, g2, g3⟩ := gains_does (c := c) (e := d + 1) (C := askC P Pt Pv A.q κ) (ext := fun j => do let r ← ask K A.q A.I s g v' j; return r.2) hq hZ l2
        (by omega) hG hG' (raised_up _ _ c d) fun j h1 h2 => by
          have := ask_does T H now' hG' h1 h2
          simp only [cost_bind, cost_pure, val_bind, val_pure]
          exact ⟨this.1, this.2.2⟩
      exact ⟨g1, moves_low hG hG' (fun _ => g2) g3⟩
    | false =>
      obtain ⟨g1, g2, g3⟩ := gains_does (c := c) (e := d + 1) (C := askC P Pt Pv A.q κ) (ext := fun j => do let r ← ask K A.q A.I s g v j; return r.2) hq hZ l2
        (by omega) hG' hG (raised_down _ _ c d) fun j h1 h2 => by
          have := ask_does T H N hG h1 h2
          simp only [cost_bind, cost_pure, val_bind, val_pure]
          exact ⟨this.1, this.2.2⟩
      exact ⟨g1, moves_low hG hG' (fun _ => g2) g3⟩
  rw [ev]
  refine ⟨?_, new, fin.2⟩
  have n1 := H.near_few c
  have n2 := H.near_few (d + 1)
  have n3 := H.near_cost c
  have n4 := H.near_cost (d + 1)
  have m1 : (shiftC P Pt A.q κ + 1) * (nearS c s.p).val.length ≤ (shiftC P Pt A.q κ + 1) * nearC A.q.n := Nat.mul_le_mul_left _ n1
  have m2 : (shiftC P Pt A.q κ + 1) * (nearS (d + 1) s.p).val.length ≤ (shiftC P Pt A.q κ + 1) * nearC A.q.n := Nat.mul_le_mul_left _ n2
  have := fin.1
  rw [ec, moveC]
  omega

end Shift

end RangeLIS.BelowHalf.Piece
