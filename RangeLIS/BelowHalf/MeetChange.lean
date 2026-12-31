module

public import RangeLIS.BelowHalf.MeetRows
public import RangeLIS.BelowHalf.MeetGain

/-!
# One live weighted maximum: the change of the row minima

`J x`: the output grew at `x`. `A`: the mask of the matrix, empty for an event on the weights. The lower state is `M`, `G`, the higher one
`M'`, `G'`; which one is old does not matter. For one row, `x ∈ I_z` in the lower and `x' ∈ I_z` in the higher state, so the minima are `G x -
M z x` and `G' x' - M' z x'`.

* `delta`: the row function changes by `1_J - 1_A`.
* **`change_unit`**, **`change_down`**, **`change_up`**: the minimum changes by at most one; from the lower to the higher state it falls exactly if a
  minimizer of the **lower** state is on the mask and outside of `J`, and rises exactly if one of the **higher** state is in `J` and off the mask.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Meet

variable {S : Shape} {M M' : Mat} {G G' : ℤ → ℤ} {A : ℤ → ℤ → Prop} {J : ℤ → Prop}

/-- The output grows by one where `J` holds, and stays elsewhere. -/
def Grows (S : Shape) (G G' : ℤ → ℤ) (J : ℤ → Prop) : Prop := ∀ x, S.Col x → (J x → G' x = G x + 1) ∧ (¬ J x → G' x = G x)

/-- The change of the row function at one entry. -/
theorem delta (hS : S.Good) (hE : Edit S M M' A) (hJ : Grows S G G' J) {z x : ℤ} (f : S.Feas z x) :
    (J x ∧ ¬ A z x ∧ G' x - M' z x = G x - M z x + 1) ∨ (¬ J x ∧ A z x ∧ G' x - M' z x = G x - M z x - 1) ∨
      ((J x ↔ A z x) ∧ G' x - M' z x = G x - M z x) := by
  have c := hS.first f
  by_cases a : A z x <;> by_cases j : J x
  · exact .inr (.inr ⟨by simp [a, j], by rw [(hJ x c).1 j, hE.gain z x a]; ring⟩)
  · exact .inr (.inl ⟨j, a, by rw [(hJ x c).2 j, hE.gain z x a]; ring⟩)
  · exact .inl ⟨j, a, by rw [(hJ x c).1 j, hE.same z x f a]; ring⟩
  · exact .inr (.inr ⟨by simp [a, j], by rw [(hJ x c).2 j, hE.same z x f a]⟩)

theorem delta_le (hS : S.Good) (hE : Edit S M M' A) (hJ : Grows S G G' J) {z x : ℤ} (f : S.Feas z x) :
    G x - M z x - 1 ≤ G' x - M' z x ∧ G' x - M' z x ≤ G x - M z x + 1 := by
  rcases delta hS hE hJ f with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> constructor <;> linarith

/-- The minimum changes by at most one. -/
theorem change_unit (hS : S.Good) (hE : Edit S M M' A) (hJ : Grows S G G' J) {z x x' : ℤ} (hx : Sits S M G z x)
    (hx' : Sits S M' G' z x') : G x - M z x - 1 ≤ G' x' - M' z x' ∧ G' x' - M' z x' ≤ G x - M z x + 1 := by
  constructor
  · linarith [hx.2 x' hx'.1, (delta_le hS hE hJ hx'.1).1]
  · linarith [hx'.2 x hx.1, (delta_le hS hE hJ hx.1).2]

/-- **From the lower to the higher state the minimum falls exactly if a lower minimizer is on the mask and outside of `J`.** -/
theorem change_down (hS : S.Good) (hE : Edit S M M' A) (hJ : Grows S G G' J) {z x x' : ℤ} (hx : Sits S M G z x)
    (hx' : Sits S M' G' z x') : G' x' - M' z x' = G x - M z x - 1 ↔ ∃ y, Sits S M G z y ∧ A z y ∧ ¬ J y := by
  constructor
  · intro e
    have h1 := hx.2 x' hx'.1
    have h2 := (delta_le hS hE hJ hx'.1).1
    have m : Sits S M G z x' := ⟨hx'.1, fun v hv => by linarith [hx.2 v hv]⟩
    rcases delta hS hE hJ hx'.1 with ⟨_, _, h⟩ | ⟨j, a, _⟩ | ⟨_, h⟩
    · linarith
    · exact ⟨x', m, a, j⟩
    · linarith
  · rintro ⟨y, hy, a, j⟩
    have h1 := hx'.2 y hy.1
    have h2 := hy.2 x hx.1
    have h3 := (change_unit hS hE hJ hx hx').1
    rcases delta hS hE hJ hy.1 with ⟨j', _, _⟩ | ⟨_, _, h⟩ | ⟨h, _⟩
    · exact absurd j' j
    · linarith
    · exact absurd (h.2 a) j

/-- **It rises exactly if a higher minimizer is in `J` and off the mask.** -/
theorem change_up (hS : S.Good) (hE : Edit S M M' A) (hJ : Grows S G G' J) {z x x' : ℤ} (hx : Sits S M G z x)
    (hx' : Sits S M' G' z x') : G' x' - M' z x' = G x - M z x + 1 ↔ ∃ y, Sits S M' G' z y ∧ J y ∧ ¬ A z y := by
  constructor
  · intro e
    have h1 := hx'.2 x hx.1
    have h2 := (delta_le hS hE hJ hx.1).2
    have m : Sits S M' G' z x := ⟨hx.1, fun v hv => by linarith [hx'.2 v hv]⟩
    rcases delta hS hE hJ hx.1 with ⟨j, a, _⟩ | ⟨_, _, h⟩ | ⟨_, h⟩
    · exact ⟨x, m, j, a⟩
    · linarith
    · linarith
  · rintro ⟨y, hy, j, a⟩
    have h1 := hx.2 y hy.1
    have h2 := hy.2 x' hx'.1
    have h3 := (change_unit hS hE hJ hx hx').2
    rcases delta hS hE hJ hy.1 with ⟨_, _, h⟩ | ⟨j', _, _⟩ | ⟨h, _⟩
    · linarith
    · exact absurd j j'
    · exact absurd (h.1 j) a

end RangeLIS.BelowHalf.Meet
