module

public import RangeLIS.BelowHalf.MeetChange

/-!
# One live weighted maximum: new end probes and the clamp to eight values

`u` is a witness of the old state, `u z ∈ I_z`, not decreasing. The change `δ` of the row function is constant between the four ends `l`,
`r` (output) and `α z`, `β z` (mask row): `Tame`, right in both directions of time (`tame_of_edit`, `Tame.symm`). Here `M`, `G` are the
**old** and `M'`, `G'` the **new** state.

* `clamp_min`: the witness, clamped to a part of the row, is a minimizer on that part. **`new_probe`**: so among the clamped witnesses of the
  parts there is a minimizer of the new row function, without knowing a new witness.
* `witness_up`: clamped to the new interval the witness still does not decrease.
* **`witness_eight`**: a witness that moves is one of the four ends or one less than one of them.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Meet

variable {S : Shape} {M M' : Mat} {G G' : ℤ → ℤ} {A : ℤ → ℤ → Prop} {b b' p q α β u : ℤ → ℤ} {l r : ℤ}

/-- The change of the row function is constant where no end `c ∈ {l, r, α z, β z}` has `x < c ≤ y`. -/
def Tame (S : Shape) (M : Mat) (G : ℤ → ℤ) (M' : Mat) (G' : ℤ → ℤ) (l r : ℤ) (α β : ℤ → ℤ) : Prop :=
  ∀ z x y, S.Feas z x → S.Feas z y → x ≤ y → (l ≤ x ∨ y < l) → (r ≤ x ∨ y < r) → (α z ≤ x ∨ y < α z) → (β z ≤ x ∨ y < β z) →
    (G' x - M' z x) - (G x - M z x) = (G' y - M' z y) - (G y - M z y)

theorem Tame.symm (h : Tame S M G M' G' l r α β) : Tame S M' G' M G l r α β :=
  fun z x y f g e a b c d => by linarith [h z x y f g e a b c d]

open Classical in
theorem delta_eq (hS : S.Good) {J : ℤ → Prop} (hE : Edit S M M' A) (hJ : Grows S G G' J) {z x : ℤ} (f : S.Feas z x) :
    (G' x - M' z x) - (G x - M z x) = (if J x then 1 else 0) - if A z x then 1 else 0 := by
  rcases delta hS hE hJ f with ⟨h, h', e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩
  · rw [if_pos h, if_neg h', e]; ring
  · rw [if_neg h, if_pos h', e]; ring
  · by_cases a : A z x
    · rw [if_pos (h.2 a), if_pos a, e]; ring
    · rw [if_neg fun j => a (h.1 j), if_neg a, e]; ring

theorem tame_of_edit (hS : S.Good) (hE : Edit S M M' A) (hA : MaskEnds S A α β) (hJ : Grows S G G' fun x => l ≤ x ∧ x < r) :
    Tame S M G M' G' l r α β := by
  intro z x y f g hxy h1 h2 h3 h4
  have j : (l ≤ x ∧ x < r) ↔ (l ≤ y ∧ y < r) := by omega
  have a : A z x ↔ A z y := by rw [hA.mem z f.1, hA.mem z f.1]; omega
  rw [delta_eq hS hE hJ f, delta_eq hS hE hJ g]
  by_cases c : A z x <;> by_cases d : l ≤ x ∧ x < r
  · rw [if_pos c, if_pos (a.1 c), if_pos d, if_pos (j.1 d)]
  · rw [if_pos c, if_pos (a.1 c), if_neg d, if_neg (mt j.2 d)]
  · rw [if_neg c, if_neg (mt a.2 c), if_pos d, if_pos (j.1 d)]
  · rw [if_neg c, if_neg (mt a.2 c), if_neg d, if_neg (mt j.2 d)]

/-- The point of `[a, b)` nearest to `x`. -/
def clamp (x a b : ℤ) : ℤ := max a (min x (b - 1))

theorem clamp_mem {x a b : ℤ} (h : a < b) : a ≤ clamp x a b ∧ clamp x a b < b := by unfold clamp; omega

/-- The clamped witness is a minimizer on the part `[a, c)` of the row. -/
theorem clamp_min (hS : S.Good) (hM : Rising S M) (hG : Top S b M G) {z x a c y : ℤ} (hx : Sits S M G z x) (ha : S.adm z ≤ a)
    (hc : c ≤ S.stop) (h1 : a ≤ y) (h2 : y < c) : G (clamp x a c) - M z (clamp x a c) ≤ G y - M z y := by
  have fy : S.Feas z y := ⟨hx.1.1, ha.trans h1, h2.trans_le hc⟩
  have m := clamp_mem (x := x) (h1.trans_lt h2)
  rcases le_total x (clamp x a c) with h | h
  · rcases le_total (clamp x a c) y with h' | h'
    · exact rises hS hM hG hx fy h h'
    · -- the clamp is above the witness, so it is the lower end
      have : clamp x a c = y ∨ clamp x a c = x := by unfold clamp at *; omega
      rcases this with e | e
      · rw [e]
      · rw [e]; exact hx.2 y fy
  · rcases le_total y (clamp x a c) with h' | h'
    · exact falls hS hM hG hx fy h' h
    · have : clamp x a c = y ∨ clamp x a c = x := by unfold clamp at *; omega
      rcases this with e | e
      · rw [e]
      · rw [e]; exact hx.2 y fy

/-- **New end probes.** Cut the row at the four ends. Some part `[a, c)` between neighbouring cuts has the clamped old witness as a minimizer
of the new row function; so the best of these at most five candidates is a new witness. -/
theorem new_probe (hS : S.Good) (hM : Rising S M) (hG : Top S b M G) (hT : Tame S M G M' G' l r α β) {z x : ℤ}
    (hx : Sits S M G z x) : ∃ a c, a ∈ [S.adm z, l, r, α z, β z] ∧ c ∈ [S.stop, l, r, α z, β z] ∧ S.adm z ≤ a ∧ a < c ∧ c ≤ S.stop ∧
      (∀ e ∈ [l, r, α z, β z], e ≤ a ∨ c ≤ e) ∧ Sits S M' G' z (clamp x a c) := by
  obtain ⟨y, hy⟩ := exists_sits hS hx.1.1 M' G'
  have f1 := hy.1.2.1
  have f2 := hy.1.2.2
  -- the part that contains a new minimizer
  have cut : ∀ L : List ℤ, ∃ a c, a ∈ S.adm z :: L ∧ c ∈ S.stop :: L ∧ S.adm z ≤ a ∧ a ≤ y ∧ y < c ∧ c ≤ S.stop ∧ ∀ e ∈ L, e ≤ a ∨ c ≤ e := by
    intro L
    induction L with
    | nil => exact ⟨S.adm z, S.stop, by simp, by simp, le_rfl, f1, f2, le_rfl, by simp⟩
    | cons e L ih =>
      obtain ⟨a, c, h1, h2, h3, h4, h5, h6, h7⟩ := ih
      have ma : a ∈ S.adm z :: e :: L := by simp only [List.mem_cons] at h1 ⊢; tauto
      have mc : c ∈ S.stop :: e :: L := by simp only [List.mem_cons] at h2 ⊢; tauto
      by_cases e1 : e ≤ y
      · by_cases e2 : a ≤ e
        · refine ⟨e, c, by simp, mc, h3.trans e2, e1, h5, h6, fun v hv => ?_⟩
          rcases List.mem_cons.1 hv with rfl | hv
          · exact .inl le_rfl
          · exact (h7 v hv).imp_left fun h => h.trans e2
        · refine ⟨a, c, ma, mc, h3, h4, h5, h6, fun v hv => ?_⟩
          rcases List.mem_cons.1 hv with rfl | hv
          · exact .inl (by omega)
          · exact h7 v hv
      · by_cases e2 : e ≤ c
        · refine ⟨a, e, ma, by simp, h3, h4, by omega, e2.trans h6, fun v hv => ?_⟩
          rcases List.mem_cons.1 hv with rfl | hv
          · exact .inr le_rfl
          · exact (h7 v hv).imp_right fun h => e2.trans h
        · refine ⟨a, c, ma, mc, h3, h4, h5, h6, fun v hv => ?_⟩
          rcases List.mem_cons.1 hv with rfl | hv
          · exact .inr (by omega)
          · exact h7 v hv
  obtain ⟨a, c, h1, h2, h3, h4, h5, h6, h7⟩ := cut [l, r, α z, β z]
  refine ⟨a, c, h1, h2, h3, h4.trans_lt h5, h6, h7, ?_⟩
  obtain ⟨m1, m2⟩ := clamp_mem (x := x) (h4.trans_lt h5)
  have fc : S.Feas z (clamp x a c) := ⟨hx.1.1, h3.trans m1, m2.trans_le h6⟩
  have low := clamp_min hS hM hG hx h3 h6 h4 h5
  have side : ∀ e ∈ [l, r, α z, β z], ∀ s t, a ≤ s → t < c → e ≤ s ∨ t < e := fun e he s t hs ht =>
    (h7 e he).imp (fun h => h.trans hs) fun h => ht.trans_le h
  have eq : (G' (clamp x a c) - M' z (clamp x a c)) - (G (clamp x a c) - M z (clamp x a c)) = (G' y - M' z y) - (G y - M z y) := by
    rcases le_total (clamp x a c) y with h | h
    · exact hT z _ _ fc hy.1 h (side l (by simp) _ _ m1 h5) (side r (by simp) _ _ m1 h5) (side (α z) (by simp) _ _ m1 h5)
        (side (β z) (by simp) _ _ m1 h5)
    · exact (hT z _ _ hy.1 fc h (side l (by simp) _ _ h4 m2) (side r (by simp) _ _ h4 m2) (side (α z) (by simp) _ _ h4 m2)
        (side (β z) (by simp) _ _ h4 m2)).symm
  exact ⟨fc, fun v hv => by linarith [hy.2 v hv]⟩

/-! ### The new witness -/

/-- The clamped witness does not decrease. -/
theorem witness_up (hu : Up S u) (hp : Up S p) (hq : Up S q) : Up S fun z => clamp (u z) (p z) (q z) := by
  intro s t hs ht h
  have := hu s t hs ht h
  have := hp s t hs ht h
  have := hq s t hs ht h
  simp only [clamp]
  omega

/-- It is a witness of the new state. -/
theorem witness_sits (hS : S.Good) (hI : SitEnds S M' G' p q) {z : ℤ} (hz : S.Row z) (x : ℤ) : Sits S M' G' z (clamp x (p z) (q z)) :=
  (hI z hz _).2 (clamp_mem (ends_ne hS hI hz))

/-- **A witness that moves goes to one of the four ends, or to the argument before one.** -/
theorem witness_eight (hS : S.Good) (hM : Rising S M) (hG : Top S b M G) (hT : Tame S M G M' G' l r α β) (hI : SitEnds S M' G' p q)
    {z x : ℤ} (hx : Sits S M G z x) (move : clamp x (p z) (q z) ≠ x) :
    ∃ e ∈ [l, r, α z, β z], clamp x (p z) (q z) = e ∨ clamp x (p z) (q z) = e - 1 := by
  have hz := hx.1.1
  have ne := ends_ne hS hI hz
  have sit := witness_sits hS hI hz x
  generalize hw : clamp x (p z) (q z) = w at *
  by_contra hc
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, not_or] at hc
  rcases lt_or_gt_of_ne move with h | h
  · -- one step up
    have f : S.Feas z (w + 1) := sit.1.between hx.1 (by omega) (by omega)
    have out : ¬ Sits S M' G' z (w + 1) := fun h' => by have := (hI z hz _).1 h'; unfold clamp at hw; omega
    have h1 := falls hS hM hG hx sit.1 (by omega : w ≤ w + 1) (by omega)
    have h2 := hT z w (w + 1) sit.1 f (by omega) (by omega) (by omega) (by omega) (by omega)
    exact out ⟨f, fun v hv => by linarith [sit.2 v hv]⟩
  · have f : S.Feas z (w - 1) := hx.1.between sit.1 (by omega) (by omega)
    have out : ¬ Sits S M' G' z (w - 1) := fun h' => by have := (hI z hz _).1 h'; unfold clamp at hw; omega
    have h1 := rises hS hM hG hx sit.1 (by omega : x ≤ w - 1) (by omega)
    have h2 := hT z (w - 1) w f sit.1 (by omega) (by omega) (by omega) (by omega) (by omega)
    exact out ⟨f, fun v hv => by linarith [sit.2 v hv]⟩

end RangeLIS.BelowHalf.Meet
