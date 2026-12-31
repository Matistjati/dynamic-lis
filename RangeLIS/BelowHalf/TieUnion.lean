module

public import RangeLIS.BelowHalf.TieSearch
public import RangeLIS.BelowHalf.MeetGain

/-!
# The union lemma: the change of the whole from the changes of the terms

The weights are fixed and the matrix gets one event, lower state `M`, higher state `M'` (after an insertion the lower state is the old one,
after a deletion the new one). `G`, `G'` are the maxima over all rows, `V`, `V'` those over the rows `s ≤ z < e` of a term.

* `gain_of_term`: the term alone gains at `x` exactly if some lower winner **of the term** is raised.
* **`tie_gain`**: it ties in the lower state and gains exactly if some lower winner **of the whole** in the term is raised.
* **`union_iff`**: if at every terminal each feasible row belongs to some term present there, the whole gains exactly at the union over the
  terms of `ties ∩ gains`. That the terms are disjoint is not needed.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Meet

variable {S : Shape} {M M' : Mat} {A : ℤ → ℤ → Prop} {b G G' V V' : ℤ → ℤ} {s e : ℤ}

/-- An event is one for the rows of a term; the mask is restricted to them. -/
theorem Raised.cut {b' : ℤ → ℤ} {R : ℤ → ℤ → Prop} (h : Raised S b M b' M' R) (hs : S.lo ≤ s) (he : e ≤ S.hi) :
    Raised (S.cut s e) b M b' M' R := fun z x f => h z x ((Shape.feas_cut hs he).1 f).1

/-- The change of the term alone. -/
theorem gain_of_term (hS : S.Good) (hs : S.lo ≤ s) (he : e ≤ S.hi) (hE : Edit S M M' A) (hV : Top (S.cut s e) b M V)
    (hV' : Top (S.cut s e) b M' V') {x : ℤ} (hx : (S.cut s e).Col x) :
    V' x = V x + 1 ↔ ∃ z, Wins (S.cut s e) b M V z x ∧ A z x :=
  gain_low (hS.cut hs he) ((raised_edit b hE).cut hs he) hV hV' hx

/-- **Tie and gain**: some winner of the whole lies in the term and gains. All in the lower state. -/
theorem tie_gain (hS : S.Good) (hs : S.lo ≤ s) (he : e ≤ S.hi) (hE : Edit S M M' A) (hG : Top S b M G)
    (hV : Top (S.cut s e) b M V) (hV' : Top (S.cut s e) b M' V') {x : ℤ} (hx : (S.cut s e).Col x) :
    (V x = G x ∧ V' x = V x + 1) ↔ ∃ z, s ≤ z ∧ z < e ∧ Wins S b M G z x ∧ A z x := by
  rw [gain_of_term hS hs he hE hV hV' hx]
  constructor
  · rintro ⟨t, z, ⟨fz, ez⟩, a⟩
    obtain ⟨f, h1, h2⟩ := (Shape.feas_cut hs he).1 fz
    exact ⟨z, h1, h2, ⟨f, ez.trans t⟩, a⟩
  · rintro ⟨z, h1, h2, ⟨f, ez⟩, a⟩
    have f' := (Shape.feas_cut hs he).2 ⟨f, h1, h2⟩
    have t : V x = G x := le_antisymm (term_le hs he hG hV hx) (by linarith [hV.le z x f'])
    exact ⟨t, z, ⟨f', by rw [t]; exact ez⟩, a⟩

/-- **The union lemma.** The terms `i` have the rows `s i ≤ z < e i` and are present at the terminals `J i`. At the terminal `x` each feasible
row is in some term present there. -/
theorem union_iff {ι : Type*} (hS : S.Good) (hE : Edit S M M' A) (hG : Top S b M G) (hG' : Top S b M' G') {s e : ι → ℤ}
    {J : ι → ℤ → Prop} {V V' : ι → ℤ → ℤ} (hs : ∀ i, S.lo ≤ s i) (he : ∀ i, e i ≤ S.hi)
    (hJ : ∀ i x, J i x → (S.cut (s i) (e i)).Col x) (hV : ∀ i, Top (S.cut (s i) (e i)) b M (V i))
    (hV' : ∀ i, Top (S.cut (s i) (e i)) b M' (V' i)) {x : ℤ} (hx : S.Col x)
    (cover : ∀ z, S.Feas z x → ∃ i, J i x ∧ s i ≤ z ∧ z < e i) :
    G' x = G x + 1 ↔ ∃ i, J i x ∧ V i x = G x ∧ V' i x = V i x + 1 := by
  rw [gain_low hS (raised_edit b hE) hG hG' hx]
  constructor
  · rintro ⟨z, hz, a⟩
    obtain ⟨i, ji, h1, h2⟩ := cover z hz.1
    exact ⟨i, ji, (tie_gain hS (hs i) (he i) hE hG (hV i) (hV' i) (hJ i x ji)).2 ⟨z, h1, h2, hz, a⟩⟩
  · rintro ⟨i, ji, h⟩
    obtain ⟨z, _, _, hz, a⟩ := (tie_gain hS (hs i) (he i) hE hG (hV i) (hV' i) (hJ i x ji)).1 h
    exact ⟨z, hz, a⟩

end RangeLIS.BelowHalf.Meet
