import RangeLIS.Curve.GCalled
import RangeLIS.Curve.HWeights

/-!
# One group: the inputs and the raw scores as H sees them

**Paper:** `thm:ordered-maxima`.

* `path_map`: masks are kept when rows are repeated or left out in order.
* `goal_first`: with both steep continuations the least winner over the whole group is the least winner on `l_i ≤ x ≤ j`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open RangeLIS.BelowHalf.Meet (Shape Mat Rising Edit)
open RangeLIS.Curve.High (mx mx_mem le_mx First low high low_rising high_rising)
open RangeLIS.Curve.Pass (Probe)

variable {Φ : Family} {M : Mat} {n k : ℕ}

/-! ### Masks -/

theorem path_more {S : Shape} {k : ℕ} {M M' : Mat} (h : Path S k M M') : ∀ d : ℕ, Path S (k + d) M M'
  | 0 => h
  | d + 1 => .step (path_more h d) ⟨fun _ _ => False, Or.inl ⟨fun _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ _ _ => rfl⟩⟩ h.rising.2

theorem path_le {S : Shape} {k k' : ℕ} {M M' : Mat} (h : Path S k M M') (hk : k ≤ k') : Path S k' M M' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; exact path_more h d

/-- The rows of `S'` are rows of `S`, in order, with the same entries. -/
structure Rowed (S S' : Shape) (φ : ℤ → ℤ) : Prop where
  row : ∀ s, S'.Row s → S.Row (φ s)
  up : ∀ s t, S'.Row s → S'.Row t → s ≤ t → φ s ≤ φ t
  adm : ∀ s, S'.Row s → S'.adm s = S.adm (φ s)
  stop : S'.stop = S.stop
  mono : ∀ s t, S.Row s → S.Row t → s ≤ t → S.adm s ≤ S.adm t

section Rows

variable {S S' : Shape} {φ : ℤ → ℤ} {T : Mat → Mat}

theorem Rowed.feas (h : Rowed S S' φ) {s x : ℤ} (f : S'.Feas s x) : S.Feas (φ s) x := ⟨h.row s f.1, h.adm s f.1 ▸ f.2.1, h.stop ▸ f.2.2⟩

theorem Rowed.rising (h : Rowed S S' φ) (hT : ∀ M s x, S'.Feas s x → T M s x = M (φ s) x) {M : Mat} (hM : Rising S M) : Rising S' (T M) := fun s t j k r1 st f jk ks => by
  have r2 := f.1
  have a : S'.adm s ≤ S'.adm t := by rw [h.adm s r1, h.adm t r2]; exact h.mono _ _ (h.row s r1) (h.row t r2) (h.up s t r1 r2 st)
  rw [hT M s k ⟨r1, by have := f.2.1; omega, ks⟩, hT M t j f, hT M s j ⟨r1, a.trans f.2.1, f.2.2⟩, hT M t k ⟨r2, f.2.1.trans jk, ks⟩]
  exact hM _ _ _ _ (h.row s r1) (h.up s t r1 r2 st) (h.feas f) jk (h.stop ▸ ks)

theorem Rowed.edit (h : Rowed S S' φ) (hT : ∀ M s x, S'.Feas s x → T M s x = M (φ s) x) {M M' : Mat} {A : ℤ → ℤ → Prop} (hM : Edit S M M' A) : Edit S' (T M) (T M') fun s x => S'.Feas s x ∧ A (φ s) x where
  sub _ _ a := a.1
  box s t j k z x a b h1 h2 h3 h4 := by
    have r : S'.Row z := ⟨a.1.1.1.trans h1, h2.trans_lt b.1.1.2⟩
    have := hM.box (φ s) (φ t) j k (φ z) x a.2 b.2 (h.up _ _ a.1.1 r h1) (h.up _ _ r b.1.1 h2) h3 h4
    exact ⟨⟨r, by rw [h.adm z r]; exact (hM.sub _ _ this).2.1, h4.trans_lt b.1.2.2⟩, this⟩
  gain s x a := by rw [hT M' s x a.1, hT M s x a.1]; exact hM.gain _ _ a.2
  same s x f a := by rw [hT M' s x f, hT M s x f]; exact hM.same _ _ (h.feas f) fun q => a ⟨f, q⟩

/-- **Masks are kept**, for any map `T` of matrices that reads the row `φ s` in the row `s`. -/
theorem path_map (h : Rowed S S' φ) (hT : ∀ M s x, S'.Feas s x → T M s x = M (φ s) x) {k : ℕ} {M M' : Mat} (hM : Path S k M M') : Path S' k (T M) (T M') := by
  induction hM with
  | refl r => exact .refl (h.rising hT r)
  | step _ o r ih =>
    obtain ⟨A, e | e⟩ := o
    · exact .step ih ⟨_, Or.inl (h.edit hT e)⟩ (h.rising hT r)
    · exact .step ih ⟨_, Or.inr (h.edit hT e)⟩ (h.rising hT r)

/-- Under a map of rows in order the rows of an interval come from an interval. -/
theorem rows_back (up : ∀ s t, S'.Row s → S'.Row t → s ≤ t → φ s ≤ φ t) (u v : ℤ) : ∃ w : ℤ × ℤ, ∀ s, (w.1 ≤ s ∧ s ≤ w.2) ↔ (S'.Row s ∧ u ≤ φ s ∧ φ s ≤ v) := by
  classical
  set A := (Finset.Ico S'.lo S'.hi).filter fun s => u ≤ φ s ∧ φ s ≤ v with hA
  have mem : ∀ s, s ∈ A ↔ (S'.Row s ∧ u ≤ φ s ∧ φ s ≤ v) := fun s => by rw [hA, Finset.mem_filter, Finset.mem_Ico]; exact Iff.rfl
  by_cases ne : A.Nonempty
  · refine ⟨(A.min' ne, A.max' ne), fun s => ⟨fun h => ?_, fun h => ⟨A.min'_le s ((mem s).2 h), A.le_max' s ((mem s).2 h)⟩⟩⟩
    have a := (mem _).1 (A.min'_mem ne)
    have b := (mem _).1 (A.max'_mem ne)
    have r : S'.Row s := ⟨a.1.1.trans h.1, h.2.trans_lt b.1.2⟩
    exact ⟨r, a.2.1.trans (up _ _ a.1 r h.1), (up _ _ r b.1 h.2).trans b.2.2⟩
  · refine ⟨(1, 0), fun s => ⟨fun h => ?_, fun h => absurd ⟨s, (mem s).2 h⟩ ne⟩⟩
    have h1 : (1 : ℤ) ≤ s := h.1
    have h2 : s ≤ 0 := h.2
    omega

/-- **Steps with several masks are kept.** -/
theorem way_map (h : Rowed S S' φ) (hT : ∀ M s x, S'.Feas s x → T M s x = M (φ s) x) {k : ℕ} {M M' : Mat} (hM : High.Way S k M M') : High.Way S' k (T M) (T M') := by
  induction hM with
  | refl r => exact .refl (h.rising hT r)
  | @step k M M' M'' ps _ o e r ih =>
    choose g hg using fun w : ℤ × ℤ => rows_back (S' := S') (φ := φ) h.up w.1 w.2
    have ed : ∀ w N N' A, Edit (High.rowsOf S w.1 w.2) N N' A → ∃ A', Edit (High.rowsOf S' (g w).1 (g w).2) (T N) (T N') A' := fun w N N' A hA => by
      have rw' : ∀ s, (High.rowsOf S' (g w).1 (g w).2).Row s → S'.Row s ∧ w.1 ≤ φ s ∧ φ s ≤ w.2 := fun s hs => (hg w s).1 ⟨hs.1, by have : s < (g w).2 + 1 := hs.2; omega⟩
      have fe : ∀ s x, (High.rowsOf S' (g w).1 (g w).2).Feas s x → S'.Feas s x ∧ (High.rowsOf S w.1 w.2).Feas (φ s) x := fun s x f => by
        obtain ⟨a, a1, a2⟩ := rw' s f.1
        have f' : S'.Feas s x := ⟨a, f.2⟩
        exact ⟨f', ⟨a1, by show φ s < w.2 + 1; omega⟩, (h.feas f').2⟩
      refine ⟨fun s x => (High.rowsOf S' (g w).1 (g w).2).Feas s x ∧ A (φ s) x, fun _ _ a => a.1, ?_, fun s x a => ?_, fun s x f a => ?_⟩
      · intro s t j k z x a b h1 h2 h3 h4
        have r : (High.rowsOf S' (g w).1 (g w).2).Row z := ⟨a.1.1.1.trans h1, h2.trans_lt b.1.1.2⟩
        have rz := (rw' z r).1
        have := hA.box (φ s) (φ t) j k (φ z) x a.2 b.2 (h.up _ _ (rw' s a.1.1).1 rz h1) (h.up _ _ rz (rw' t b.1.1).1 h2) h3 h4
        exact ⟨⟨r, by show S'.adm z ≤ x; rw [h.adm z rz]; exact (hA.sub _ _ this).2.1, h4.trans_lt b.1.2.2⟩, this⟩
      · rw [hT N' s x (fe s x a.1).1, hT N s x (fe s x a.1).1]; exact hA.gain _ _ a.2
      · rw [hT N' s x (fe s x f).1, hT N s x (fe s x f).1]; exact hA.same _ _ (fe s x f).2 fun q => a ⟨f, q⟩
    have := High.Way.step (S := S') (M'' := T M'') (ps.map g) ih (fun w' hw' => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
        obtain ⟨A, a | a⟩ := o w hw
        · obtain ⟨A', a'⟩ := ed w _ _ A a; exact ⟨A', Or.inl a'⟩
        · obtain ⟨A', a'⟩ := ed w _ _ A a; exact ⟨A', Or.inr a'⟩) (fun s x f n => by
        rw [hT M'' s x f, hT M' s x f]
        exact e _ _ (h.feas f) fun w hw c => n (g w) (List.mem_map_of_mem hw) ((hg w s).2 ⟨f.1, c⟩)) (h.rising hT r)
    rwa [List.length_map] at this

end Rows

/-! ### The raw score behind the exit -/

/-- The raw score, with a steep continuation behind the exit. -/
def tail (Λ : ℤ) (M : Mat) (x j : ℤ) : ℤ := if x ≤ j then M x j else M j j - (Λ + 1) * (x - j)

theorem tail_eq {Λ x j : ℤ} (h : x ≤ j) : tail Λ M x j = M x j := if_pos h

/-! ### The least winner -/

theorem low_above {l : ℤ → ℤ} {Λ : ℤ} {F : Mat} {i x : ℤ} (h : l i ≤ x) : low l Λ F i x = F i x := by unfold low; rw [if_neg (by omega)]

/-- Raw scores lose at most `m` in `m` labels. -/
theorem unit_steps {d e j : ℤ} (unit : ∀ x j, d ≤ x → x < j → j ≤ e → M x j ≤ M (x + 1) j + 1) (hj : j ≤ e) : ∀ (m : ℕ) (x : ℤ), d ≤ x → x + m ≤ j → M x j ≤ M (x + m) j + m
  | 0, x, _, _ => by simp
  | m + 1, x, h1, h2 => by
    push_cast at h2 ⊢
    have a := unit x j h1 (by omega) hj
    have b := unit_steps unit hj m (x + 1) (by omega) (by omega)
    rw [show x + (m + 1 : ℤ) = x + 1 + m by ring]; omega

/-- An input grows at most by `Λ` for each label. -/
theorem slope_steps {F : ℤ → ℤ} {Λ l e : ℤ} (st : ∀ x, l ≤ x → x < e → F (x + 1) - F x ≤ Λ) : ∀ (m : ℕ) (x : ℤ), l ≤ x → x + m ≤ e → F (x + m) ≤ F x + Λ * m
  | 0, x, _, _ => by simp
  | m + 1, x, h1, h2 => by
    push_cast at h2 ⊢
    have a := st (x + m) (by omega) (by omega)
    have b := slope_steps st m x h1 (by omega)
    rw [show x + (m + 1 : ℤ) = x + m + 1 by ring]; nlinarith

/-- **The least winner over all labels of the group is the least winner on `l_i ≤ x ≤ j`.** -/
theorem goal_first (hΦ : Φ.Good n k) (unit : ∀ x j, Φ.d ≤ x → x < j → j ≤ Φ.e → M x j ≤ M (x + 1) j + 1) {i j x : ℤ} (hi : Φ.Name i) (hj : Φ.l i ≤ j ∧ j ≤ Φ.e) :
    First Φ.d Φ.e (fun x => low Φ.l Φ.Λ Φ.f₁ i x + tail Φ.Λ M x j) x ↔ First (Φ.l i) j (Φ.goal M i j) x := by
  have hl := hΦ.clip i i hi.1 le_rfl hi.2
  have st := hΦ.steep
  set g := fun x => low Φ.l Φ.Λ Φ.f₁ i x + tail Φ.Λ M x j with hg
  have mid : ∀ y, Φ.l i ≤ y → y ≤ j → g y = Φ.goal M i j y := fun y h1 h2 => by simp only [hg, low_above h1, tail_eq h2, Family.goal]
  have left : ∀ y, Φ.d ≤ y → y < Φ.l i → g y < g (Φ.l i) := fun y h1 h2 => by
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ Φ.l i - y by omega)
    have a := unit_steps unit hj.2 m y h1 (by omega)
    rw [show y + (m : ℤ) = Φ.l i by omega] at a
    simp only [hg, tail_eq (show y ≤ j by omega), tail_eq hj.1, low_above le_rfl]
    rw [show low Φ.l Φ.Λ Φ.f₁ i y = Φ.f₁ i (Φ.l i) - Φ.Λ * (Φ.l i - y) by unfold low; rw [if_pos h2], hm]
    have : (2 : ℤ) * m ≤ Φ.Λ * m := by gcongr
    omega
  have right : ∀ y, j < y → y ≤ Φ.e → g y < g j := fun y h1 h2 => by
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y - j by omega)
    have a := slope_steps (F := Φ.f₁ i) (fun x x1 x2 => (hΦ.steps i x hi x1 x2).2) m j hj.1 (by omega)
    rw [show j + (m : ℤ) = y by omega] at a
    simp only [hg, tail_eq le_rfl, low_above hj.1, low_above (show Φ.l i ≤ y by omega)]
    rw [show tail Φ.Λ M y j = M j j - (Φ.Λ + 1) * (y - j) by unfold tail; rw [if_neg (by omega)], hm]
    have : (Φ.Λ + 1) * (m : ℤ) = Φ.Λ * m + m := by ring
    omega
  have up : ∀ y, High.Best (Φ.l i) j (Φ.goal M i j) y ↔ High.Best Φ.d Φ.e g y := fun y => by
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨by omega, by omega⟩, fun z z1 z2 => ?_⟩
      rw [mid y h1 h2]
      by_cases c : z < Φ.l i
      · have := h3 (Φ.l i) le_rfl hj.1
        rw [← mid _ le_rfl hj.1] at this
        exact (left z z1 c).le.trans this
      · by_cases c' : z ≤ j
        · rw [mid z (by omega) c']; exact h3 z (by omega) c'
        · have := h3 j hj.1 le_rfl
          rw [← mid _ hj.1 le_rfl] at this
          exact (right z (by omega) z2).le.trans this
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have a : Φ.l i ≤ y := by
        by_contra c
        exact absurd (h3 (Φ.l i) hl.1 (by omega)) (by have := left y h1 (by omega); omega)
      have b : y ≤ j := by
        by_contra c
        exact absurd (h3 j (by omega) hj.2) (by have := right y (by omega) h2; omega)
      exact ⟨⟨a, b⟩, fun z z1 z2 => by rw [← mid z z1 z2, ← mid y a b]; exact h3 z (by omega) (by omega)⟩
  exact ⟨fun h => ⟨(up x).2 h.1, fun y hy => h.2 y ((up y).1 hy)⟩, fun h => ⟨(up x).1 h.1, fun y hy => h.2 y ((up y).2 hy)⟩⟩

end RangeLIS.Curve.One
