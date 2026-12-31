module

public import RangeLIS.BelowHalf.MeetOrder

/-!
# One live weighted maximum: the cold minimum over a range of rows

`Z` is the range `a ≤ z < e` of rows, `V x` the maximum over the rows of `Z` only, and the bracket is `G x - V x`, on the suffix `adm a ≤
x < stop` where some row of `Z` is feasible.

* `cold_exchange`: the least value of `h(z) - b(z)` over `Z` is the least value of the bracket.
* `bracket_falls`, `bracket_zero`, `bracket_rises`: the bracket does not rise while a winner of the whole lies before `Z`, is zero where
  one lies in `Z`, and does not fall once one lies after `Z`.
* `cold_probe`: so it is enough to read the bracket at the first argument whose least winner is not before `Z`, and at the argument
  before it.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Meet

variable {S : Shape} {M : Mat} {b G V : ℤ → ℤ} {a e : ℤ}

theorem cut_col {x : ℤ} : (S.cut a e).Col x ↔ S.adm a ≤ x ∧ x < S.stop := Iff.rfl

/-- **Exchange of the minima.** -/
theorem cold_exchange (hS : S.Good) (ha : S.lo ≤ a) (he : e ≤ S.hi) (hV : Top (S.cut a e) b M V) (m : ℤ) :
    IsLeast {m | ∃ z x, a ≤ z ∧ z < e ∧ Sits S M G z x ∧ m = G x - M z x - b z} m ↔
      IsLeast {m | ∃ x, (S.cut a e).Col x ∧ m = G x - V x} m := by
  have down : ∀ x, (S.cut a e).Col x → ∃ m, (∃ z x, a ≤ z ∧ z < e ∧ Sits S M G z x ∧ m = G x - M z x - b z) ∧ m ≤ G x - V x := by
    intro x hx
    obtain ⟨z, fz, ez⟩ := hV.hit x hx
    obtain ⟨fz, z1, z2⟩ := (Shape.feas_cut ha he).1 fz
    obtain ⟨y, hy⟩ := exists_sits hS fz.1 M G
    exact ⟨_, ⟨z, y, z1, z2, hy, rfl⟩, by linarith [hy.2 x fz]⟩
  have up : ∀ m, (∃ z x, a ≤ z ∧ z < e ∧ Sits S M G z x ∧ m = G x - M z x - b z) → ∃ x, (S.cut a e).Col x ∧ G x - V x ≤ m := by
    rintro m ⟨z, x, z1, z2, hx, rfl⟩
    have f : (S.cut a e).Feas z x := (Shape.feas_cut ha he).2 ⟨hx.1, z1, z2⟩
    exact ⟨x, (hS.cut ha he).first f, by linarith [hV.le z x f]⟩
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨x, cx, hx⟩ := up m h1
    obtain ⟨m', h3, h4⟩ := down x cx
    refine ⟨⟨x, cx, le_antisymm ((h2 h3).trans h4) hx⟩, ?_⟩
    rintro _ ⟨y, cy, rfl⟩
    obtain ⟨m', h3, h4⟩ := down y cy
    exact (h2 h3).trans h4
  · rintro ⟨⟨x, cx, rfl⟩, h2⟩
    obtain ⟨m', h3, h4⟩ := down x cx
    obtain ⟨y, cy, hy⟩ := up m' h3
    have := h2 ⟨y, cy, rfl⟩
    have e : m' = G x - V x := le_antisymm h4 (this.trans hy)
    refine ⟨e ▸ h3, fun m'' h5 => ?_⟩
    obtain ⟨y, cy, hy⟩ := up m'' h5
    exact (h2 ⟨y, cy, rfl⟩).trans hy

/-- The bracket is not negative. -/
theorem bracket_nonneg (ha : S.lo ≤ a) (he : e ≤ S.hi) (hG : Top S b M G) (hV : Top (S.cut a e) b M V) {x : ℤ}
    (hx : (S.cut a e).Col x) : 0 ≤ G x - V x := by
  obtain ⟨z, fz, ez⟩ := hV.hit x hx
  linarith [hG.le z x ((Shape.feas_cut ha he).1 fz).1]

/-- A winner before `Z` at the later argument: the bracket does not rise. -/
theorem bracket_falls (ha : S.lo ≤ a) (he : e ≤ S.hi) (hM : Rising S M) (hG : Top S b M G)
    (hV : Top (S.cut a e) b M V) (hS : S.Good) {x y g : ℤ} (hx : (S.cut a e).Col x) (hxy : x ≤ y) (hg : Wins S b M G g y) (hga : g < a) :
    G y - V y ≤ G x - V x := by
  obtain ⟨r, fr, er⟩ := hV.hit x hx
  obtain ⟨fr, r1, r2⟩ := (Shape.feas_cut ha he).1 fr
  have h1 := hM g r x y hg.1.1 (hga.le.trans r1) fr hxy hg.1.2.2
  have h2 := hG.le g x (hS.up fr hg.1.1 (hga.le.trans r1))
  have h3 := hV.le r y ((Shape.feas_cut ha he).2 ⟨fr.right hxy hg.1.2.2, r1, r2⟩)
  linarith [hg.2]

/-- A winner in `Z`: the bracket is zero. -/
theorem bracket_zero (ha : S.lo ≤ a) (he : e ≤ S.hi) (hG : Top S b M G) (hV : Top (S.cut a e) b M V) (hS : S.Good) {x g : ℤ}
    (hg : Wins S b M G g x) (h1 : a ≤ g) (h2 : g < e) : G x - V x = 0 := by
  have f := (Shape.feas_cut ha he).2 ⟨hg.1, h1, h2⟩
  have := bracket_nonneg ha he hG hV ((hS.cut ha he).first f)
  linarith [hV.le g x f, hg.2]

/-- A winner after `Z` at the earlier argument: the bracket does not fall. -/
theorem bracket_rises (ha : S.lo ≤ a) (he : e ≤ S.hi) (hM : Rising S M) (hG : Top S b M G)
    (hV : Top (S.cut a e) b M V) (hS : S.Good) {x y g : ℤ} (hy : (S.cut a e).Col y) (hxy : x ≤ y) (hg : Wins S b M G g x) (hge : e ≤ g) :
    G x - V x ≤ G y - V y := by
  obtain ⟨r, fr, er⟩ := hV.hit y hy
  obtain ⟨fr, r1, r2⟩ := (Shape.feas_cut ha he).1 fr
  have hr : r ≤ g := r2.le.trans hge
  have h1 := hM r g x y fr.1 hr hg.1 hxy hy.2
  have h2 := hG.le g y (hg.1.right hxy hy.2)
  have h3 := hV.le r x ((Shape.feas_cut ha he).2 ⟨hS.up hg.1 fr.1 hr, r1, r2⟩)
  linarith [hg.2]

/-- **Two reads are enough.** `L` gives least winners of the whole. `m` is the first argument of the suffix whose least winner is not
before `Z` (`stop` if there is none). Then every value of the bracket is at least that at `m - 1` or that at `m`, whichever exists. -/
theorem cold_probe (hS : S.Good) (ha : S.lo ≤ a) (he : e ≤ S.hi) (hM : Rising S M) (hG : Top S b M G)
    (hV : Top (S.cut a e) b M V) {L : ℤ → ℤ} (hL : ∀ x, S.Col x → IsLeast {z | Wins S b M G z x} (L x)) {m : ℤ}
    (hm : S.adm a ≤ m) (hm' : m ≤ S.stop) (before : ∀ x, (S.cut a e).Col x → x < m → L x < a)
    (after : ∀ x, (S.cut a e).Col x → m ≤ x → a ≤ L x) {y : ℤ} (hy : (S.cut a e).Col y) :
    ∃ x, (x = m ∨ x = m - 1) ∧ (S.cut a e).Col x ∧ G x - V x ≤ G y - V y := by
  have col : ∀ x, (S.cut a e).Col x → S.Col x := fun x hx => by
    obtain ⟨z, fz, _⟩ := hV.hit x hx
    exact hS.first ((Shape.feas_cut ha he).1 fz).1
  rcases lt_or_ge y m with h | h
  · have hx : (S.cut a e).Col (m - 1) := ⟨by have := cut_col.1 hy; change S.adm a ≤ m - 1; omega, show m - 1 < S.stop by omega⟩
    exact ⟨m - 1, .inr rfl, hx, bracket_falls ha he hM hG hV hS hy (by omega) (hL _ (col _ hx)).1 (before _ hx (by omega))⟩
  · have hx : (S.cut a e).Col m := ⟨hm, h.trans_lt hy.2⟩
    refine ⟨m, .inl rfl, hx, ?_⟩
    have hw := (hL _ (col _ hx)).1
    rcases lt_or_ge (L m) e with c | c
    · rw [bracket_zero ha he hG hV hS hw (after _ hx le_rfl) c]
      exact bracket_nonneg ha he hG hV hy
    · exact bracket_rises ha he hM hG hV hS hy h hw c

end RangeLIS.BelowHalf.Meet
