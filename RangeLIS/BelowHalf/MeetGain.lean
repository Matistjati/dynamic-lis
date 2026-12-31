module

public import RangeLIS.BelowHalf.MeetMask

/-!
# One live weighted maximum: where the output changes

One event raises some entries of the weighted matrix by one. `R z x`: the row `z` is raised at `x`. An event on the weights raises the rows
`u ≤ z < v` everywhere, one on the matrix raises the mask (`raised_weight`, `raised_edit`). The state without the raise is the **lower**
one, whether it is the old or the new state.

* `gain_unit`: the maximum grows by 0 or 1. `gain_low`: it grows exactly where **some lower** winner is raised. `gain_high`: exactly where
  **every higher** winner is raised.
* `gain_ends`: so it is a test of the least and the greatest higher winner. **`gain_convex`**: the output changes on one interval.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Meet

variable {S : Shape} {M M' : Mat} {b b' G G' : ℤ → ℤ} {R A : ℤ → ℤ → Prop}

/-- The entries of `b' + M'` are those of `b + M`, plus one where `R` holds. -/
def Raised (S : Shape) (b : ℤ → ℤ) (M : Mat) (b' : ℤ → ℤ) (M' : Mat) (R : ℤ → ℤ → Prop) : Prop :=
  ∀ z x, S.Feas z x → (R z x → b' z + M' z x = b z + M z x + 1) ∧ (¬ R z x → b' z + M' z x = b z + M z x)

theorem raised_edit (b : ℤ → ℤ) (h : Edit S M M' A) : Raised S b M b M' A :=
  fun z x f => ⟨fun a => by rw [h.gain z x a]; ring, fun a => by rw [h.same z x f a]⟩

theorem raised_weight (S : Shape) (b : ℤ → ℤ) (M : Mat) (u v : ℤ) :
    Raised S b M (fun z => if u ≤ z ∧ z < v then b z + 1 else b z) M fun z _ => u ≤ z ∧ z < v :=
  fun z x _ => ⟨fun a => by
    have a : u ≤ z ∧ z < v := a
    simp only [if_pos a]; ring, fun a => by
    have a : ¬ (u ≤ z ∧ z < v) := a
    simp only [if_neg a]⟩

/-- The maximum grows by 0 or 1. -/
theorem gain_unit (hS : S.Good) (h : Raised S b M b' M' R) (hG : Top S b M G) (hG' : Top S b' M' G') {x : ℤ} (hx : S.Col x) :
    G' x = G x ∨ G' x = G x + 1 := by
  obtain ⟨z, fz, ez⟩ := hG.hit x hx
  obtain ⟨w, fw, ew⟩ := hG'.hit x hx
  have a1 := hG'.le z x fz
  have a2 := hG.le w x fw
  have h1 : b z + M z x ≤ b' z + M' z x := by
    by_cases c : R z x
    · linarith [(h z x fz).1 c]
    · linarith [(h z x fz).2 c]
  have h2 : b' w + M' w x ≤ b w + M w x + 1 := by
    by_cases c : R w x
    · linarith [(h w x fw).1 c]
    · linarith [(h w x fw).2 c]
  omega

/-- **Some lower winner is raised.** -/
theorem gain_low (hS : S.Good) (h : Raised S b M b' M' R) (hG : Top S b M G) (hG' : Top S b' M' G') {x : ℤ} (hx : S.Col x) :
    G' x = G x + 1 ↔ ∃ z, Wins S b M G z x ∧ R z x := by
  constructor
  · intro e
    obtain ⟨w, fw, ew⟩ := hG'.hit x hx
    have a2 := hG.le w x fw
    have hr : R w x := by
      by_contra c
      linarith [(h w x fw).2 c]
    exact ⟨w, ⟨fw, by linarith [(h w x fw).1 hr]⟩, hr⟩
  · rintro ⟨z, ⟨fz, ez⟩, hr⟩
    have h1 := hG'.le z x fz
    have h2 := (h z x fz).1 hr
    rcases gain_unit hS h hG hG' hx with h3 | h3
    · linarith
    · exact h3

/-- **Every higher winner is raised.** -/
theorem gain_high (hS : S.Good) (h : Raised S b M b' M' R) (hG : Top S b M G) (hG' : Top S b' M' G') {x : ℤ} (hx : S.Col x) :
    G' x = G x + 1 ↔ ∀ z, Wins S b' M' G' z x → R z x := by
  constructor
  · rintro e z ⟨fz, ez⟩
    by_contra c
    linarith [(h z x fz).2 c, hG.le z x fz]
  · intro a
    obtain ⟨w, fw, ew⟩ := hG.hit x hx
    rcases gain_unit hS h hG hG' hx with h3 | h3
    · -- the lower winner would be a higher winner that is not raised
      have hr : R w x := by
        by_contra c
        exact c (a w ⟨fw, by linarith [(h w x fw).2 c]⟩)
      linarith [(h w x fw).1 hr, hG'.le w x fw]
    · exact h3

/-- With the raised rows `a x ≤ z < e x` at `x`: a test of the least and the greatest higher winner. -/
theorem gain_ends (hS : S.Good) (h : Raised S b M b' M' R) (hG : Top S b M G) (hG' : Top S b' M' G') {x a e l r : ℤ} (hx : S.Col x)
    (hR : ∀ z, S.Feas z x → (R z x ↔ a ≤ z ∧ z < e)) (hl : IsLeast {z | Wins S b' M' G' z x} l)
    (hr : IsGreatest {z | Wins S b' M' G' z x} r) : G' x = G x + 1 ↔ a ≤ l ∧ r < e := by
  rw [gain_high hS h hG hG' hx]
  constructor
  · exact fun c => ⟨((hR l hl.1.1).1 (c l hl.1)).1, ((hR r hr.1.1).1 (c r hr.1)).2⟩
  · rintro ⟨h1, h2⟩ z hz
    exact (hR z hz.1).2 ⟨h1.trans (hl.2 hz), (hr.2 hz).trans_lt h2⟩

/-- **The output changes on one interval**, if the ends of the raised rows do not increase with the argument. -/
theorem gain_convex (hS : S.Good) (h : Raised S b M b' M' R) (hM' : Rising S M') (hG : Top S b M G) (hG' : Top S b' M' G')
    {a e : ℤ → ℤ} (ha : Antitone a) (he : Antitone e) (hR : ∀ z x, S.Feas z x → (R z x ↔ a x ≤ z ∧ z < e x)) {x y w : ℤ}
    (hx : S.Col x) (hw : S.Col w) (h1 : x ≤ y) (h2 : y ≤ w) (gx : G' x = G x + 1) (gw : G' w = G w + 1) : G' y = G y + 1 := by
  have hy : S.Col y := ⟨hx.1.trans h1, h2.trans_lt hw.2⟩
  rw [gain_high hS h hG hG' hy]
  intro z hz
  obtain ⟨s, fs, es⟩ := hG'.hit x hx
  obtain ⟨t, ft, et⟩ := hG'.hit w hw
  have gx' := (gain_high hS h hG hG' hx).1 gx
  have gw' := (gain_high hS h hG hG' hw).1 gw
  have rz := hz.1.1
  refine (hR z y hz.1).2 ⟨?_, ?_⟩
  · -- the winner at the earlier argument gives the lower end
    have hs := (hR s x fs).1 (gx' s ⟨fs, es⟩)
    rcases le_total s z with c | c
    · exact (ha h1).trans (hs.1.trans c)
    · have := (wins_swap hS hM' hG' ⟨fs, es⟩ hz c h1).1
      exact (ha h1).trans ((hR z x this.1).1 (gx' z this)).1
  · have ht := (hR t w ft).1 (gw' t ⟨ft, et⟩)
    rcases le_total z t with c | c
    · exact (c.trans_lt ht.2).trans_le (he h2)
    · have := (wins_swap hS hM' hG' hz ⟨ft, et⟩ c h2).2
      exact ((hR z w this.1).1 (gw' z this)).2.trans_le (he h2)

/-- **Finding a hit.** The zeros of the gap tree are the rows whose minimum is their weight. Such a row with a minimizer on a raised entry
is a hit there, and without such a row nothing changes. -/
theorem hit_iff (hS : S.Good) (h : Raised S b M b' M' R) (hG : Top S b M G) (hG' : Top S b' M' G') {x : ℤ} (hx : S.Col x) :
    G' x = G x + 1 ↔ ∃ z, Sits S M G z x ∧ G x - M z x = b z ∧ R z x := by
  rw [gain_low hS h hG hG' hx]
  exact exists_congr fun z => by rw [wins_iff hG, and_assoc]

end RangeLIS.BelowHalf.Meet
