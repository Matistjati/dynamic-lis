import RangeLIS.Curve.QRaw

/-!
# The raw test of a group: taking a part away

**Paper:** `lem:dates`.

`Factor.less f m`: the factor `f` without the part `m` of its change.  A test for `f.less m`, where `m` is zero on the listed high cells, and a constant value of `m` on both date boxes give a test for `f` (`TestAt.add`).  Cells and contacts are the same for both factors (`Cell.Good.agree`, `hits_agree`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.BelowHalf.Store (Splits)

/-- `f` without the part `m` of its change. -/
def Factor.less (f : Factor) (m : Mat) : Factor := ⟨f.F, fun d x j => f.M d x j - if d then m x j else 0⟩

theorem less_gain (f : Factor) (m : Mat) (x j : ℤ) : (f.less m).gain x j = f.gain x j - m x j := by
  simp only [Factor.gain, Factor.less, if_true, Bool.false_eq_true, if_false]; ring

theorem less_at {f : Factor} {m : Mat} {x j : ℤ} (h : m x j = 0) (d : Bool) : (f.less m).M d x j = f.M d x j := by
  simp only [Factor.less, h, ite_self, sub_zero]

theorem hits_agree {f f' : Factor} {l : Layer} {d : Bool} {x j p : ℤ} (h : f'.M d x j = f.M d x j) : l.Hits f' d x j p ↔ l.Hits f d x j p := by
  unfold Layer.Hits; rw [h]

theorem Cell.Good.agree {c : Cell} {f f' : Factor} (hF : ∀ x j, f'.F x j ↔ f.F x j) (h : ∀ d x j, c.box.Has x j → f'.M d x j = f.M d x j) (g : c.Good f) : c.Good f' where
  full x j hx := (hF x j).2 (g.full x j hx)
  some := g.some
  first := g.first
  last := g.last
  offer γ d x p j hx h1 h2 := by rw [h d x j hx]; exact g.offer γ d x p j hx h1 h2
  cover d x j hx := by simp only [hits_agree (h d x j hx)]; exact g.cover d x j hx

theorem splits_agree {g g' : ℤ → ℤ} {hi : ℤ} : ∀ {L : List (ℤ × ℤ × ℤ)} {lo : ℤ}, (∀ p, lo ≤ p → p ≤ hi → g' p = g p) → Splits g hi lo L → Splits g' hi lo L
  | [], _, _, h => h
  | r :: L, lo, e, h => ⟨h.1, fun p h5 h6 => (e p h5 (h6.trans h.1.2.2)).trans (h.2.1 p h5 h6), splits_agree (fun p h5 h6 => e p (by have := h.1.2.1; omega) h6) h.2.2⟩

theorem runs_agree {g g' : ℤ → ℤ} {lo hi : ℤ} {L : List Piece} (e : ∀ p, lo ≤ p → p ≤ hi → g' p = g p) (h : Runs g lo hi L) : Runs g' lo hi L := ⟨splits_agree e h.1, h.2⟩

theorem FlatOn.add {F : ℤ → ℤ → Prop} {D D' m : Mat} {b : Box} (e : ∀ x j, D x j = D' x j + m x j) (h : FlatOn F D' b) (h' : FlatOn F m b) : FlatOn F D b := by
  obtain ⟨c, hc⟩ := h; obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', fun x j hx hF => by rw [e, hc x j hx hF, hc' x j hx hF]⟩

/-- A box with feasible corners that is inside a rectangle on feasible pairs is inside it. -/
theorem Ends.inside {F : ℤ → ℤ → Prop} {b z : Box} (h : Ends F b) (hi : Inside F b z) : (z.r₁ ≤ b.r₁ ∧ b.r₂ ≤ z.r₂) ∧ z.c₁ ≤ b.c₁ ∧ b.c₂ ≤ z.c₂ := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have a := hi b.r₁ b.c₁ ⟨⟨le_rfl, h1⟩, le_rfl, h2⟩ h3
  have b := hi b.r₂ b.c₂ ⟨⟨h1, le_rfl⟩, h2, le_rfl⟩ h4
  unfold Box.Has at a b
  omega

theorem Lines.add {F : ℤ → ℤ → Prop} {D D' m : Mat} {b z : Box} (e : ∀ x j, D x j = D' x j + m x j) (hz : ∀ x j, z.Has x j → m x j = 0) (hb : Ends F b) (hi : Inside F b z) (h : Lines D' b z) : Lines D b z := by
  have w := hb.inside hi
  obtain ⟨⟨h1, h2⟩, -⟩ := hb
  constructor
  · intro j hj
    obtain ⟨c, hc⟩ := h.1 j hj
    exact ⟨c, fun x h3 h4 => by rw [e, hc x h3 h4, hz x j ⟨by omega, by omega⟩, add_zero]⟩
  · intro x hx
    obtain ⟨c, hc⟩ := h.2 x hx
    exact ⟨c, fun j h3 h4 => by rw [e, hc j h3 h4, hz x j ⟨by omega, by omega⟩, add_zero]⟩

/-- **The two results add up.** -/
theorem TestAt.add {Z : Box → Prop} {f : Factor} {m : Mat} {B : Bool → Box} (hZ : ∀ z, Z z → ∀ x j, z.Has x j → m x j = 0) (hB : ∀ d, Ends f.F (B d)) (hm : ∀ d, FlatOn f.F m (B d))
    (h : TestAt Z (f.less m) B) : Test f B := by
  have e : ∀ x j, f.gain x j = (f.less m).gain x j + m x j := fun x j => by rw [less_gain]; ring
  cases h with
  | plain h => exact .plain fun d => (h d).add e (hm d)
  | same c con h0 h1 h2 h3 h4 =>
    have ag : ∀ d x j, c.box.Has x j → f.M d x j = (f.less m).M d x j := fun d x j hx => (less_at (hZ _ h0 x j hx) d).symm
    refine .same c con (Cell.Good.agree (f := f.less m) (fun _ _ => Iff.rfl) ag h1) h2 ⟨fun d e γ s hs => ?_, h3.many⟩ h4
    have h5 := h3.right d e γ s hs
    have h6 : c.box.Has (if e then (B d).r₂ else (B d).r₁) (if e then (B d).c₂ else (B d).c₁) := by
      obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hB d
      cases e
      · exact h2 d _ _ ⟨⟨le_rfl, g1⟩, le_rfl, g2⟩ g3
      · exact h2 d _ _ ⟨⟨g1, le_rfl⟩, g2, le_rfl⟩ g4
    simpa only [hits_agree (ag d _ _ h6)] using h5
  | edge d z h0 h1 h2 h3 h4 h5 =>
    refine .edge d z h1 h2 h3 (h4.add e (hZ z h0) (hB d) h2) ?_
    rcases h5 with h5 | ⟨z', g0, g1, g2, g3, g4⟩
    · exact Or.inl (h5.add e (hm _))
    · exact Or.inr ⟨z', g1, g2, g3, g4.add e (hZ z' g0) (hB _) g2⟩

end RangeLIS.Curve
