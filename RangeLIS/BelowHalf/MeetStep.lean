module

public import RangeLIS.BelowHalf.MeetClamp
public import RangeLIS.BelowHalf.MeetCold
public import Mathlib.Data.Int.Interval

/-!
# One live weighted maximum: one event, both signs

A part of a larger file of the development: only what the theorems and tests of this project use, `exists_ends`,
`grows_of`, `grows_edit`, `grows_weight`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Meet

variable {S : Shape} {M M' : Mat} {G G' : ℤ → ℤ} {A : ℤ → ℤ → Prop} {b b' p q p' q' α β u : ℤ → ℤ} {l r : ℤ}

/-- The ends of the sets `I_z` exist. -/
theorem exists_ends (hS : S.Good) (hM : Rising S M) (hG : Top S b M G) : ∃ p q, SitEnds S M G p q := by
  have : ∀ z, ∃ p q, S.Row z → ∀ x, Sits S M G z x ↔ p ≤ x ∧ x < q := fun z => by
    by_cases hz : S.Row z
    · obtain ⟨α, β, _, _, _, e⟩ := exists_band (A := fun _ x => Sits S M G z x) (c := S.adm z) (d := S.stop)
        (fun s t j k w x h h' _ _ h1 h2 => sits_convex hS hM hG h h' h1 h2) (hS.full z hz).le fun _ x h => ⟨h.1.2.1, h.1.2.2⟩
      exact ⟨α z, β z, fun _ x => e z x⟩
    · exact ⟨0, 0, fun h => absurd h hz⟩
  choose p q h using this
  exact ⟨p, q, fun z hz x => h z hz x⟩

/-- The output grows on one interval: any event whose raised rows have ends that do not increase with the argument. -/
theorem grows_of (hS : S.Good) {R : ℤ → ℤ → Prop} (hr : Raised S b M b' M' R) (hM' : Rising S M') (hG : Top S b M G)
    (hG' : Top S b' M' G') {a e : ℤ → ℤ} (ha : Antitone a) (he : Antitone e) (hR : ∀ z x, S.Feas z x → (R z x ↔ a x ≤ z ∧ z < e x)) :
    ∃ l r, Grows S G G' fun x => l ≤ x ∧ x < r := by
  by_cases hc : S.adm S.lo ≤ S.stop
  · obtain ⟨α, β, _, _, _, e⟩ := exists_band (A := fun _ x => S.Col x ∧ G' x = G x + 1) (c := S.adm S.lo) (d := S.stop)
      (fun s t j k w x h h' _ _ h1 h2 => ⟨⟨h.1.1.trans h1, h2.trans_lt h'.1.2⟩,
        gain_convex hS hr hM' hG hG' ha he hR h.1 h'.1 h1 h2 h.2 h'.2⟩) hc fun _ x h => h.1
    refine ⟨α 0, β 0, fun x hx => ⟨fun h => ((e 0 x).2 h).2, fun h => ?_⟩⟩
    exact (gain_unit hS hr hG hG' hx).resolve_right fun h' => h ((e 0 x).1 ⟨hx, h'⟩)
  · exact ⟨0, 0, fun x hx => absurd (hx.1.trans hx.2.le) hc⟩

/-- One event on the matrix. -/
theorem grows_edit (hS : S.Good) (hl : S.lo ≤ S.hi) (hE : Edit S M M' A) (hM' : Rising S M') (hG : Top S b M G) (hG' : Top S b M' G') :
    ∃ l r, Grows S G G' fun x => l ≤ x ∧ x < r := by
  obtain ⟨a, e, ha, he, h⟩ := hE.exists_cols hl
  exact grows_of hS (raised_edit b hE) hM' hG hG' ha he fun z x _ => h z x

/-- One event on the weights. -/
theorem grows_weight (hS : S.Good) (hM : Rising S M) {v w : ℤ} (hG : Top S b M G)
    (hG' : Top S (fun z => if v ≤ z ∧ z < w then b z + 1 else b z) M G') : ∃ l r, Grows S G G' fun x => l ≤ x ∧ x < r :=
  grows_of hS (raised_weight S b M v w) hM hG hG' (antitone_const (c := v)) (antitone_const (c := w)) fun _ _ _ => Iff.rfl

end RangeLIS.BelowHalf.Meet
