module

public import RangeLIS.CubeBlock.Contracts

/-!
# Cuts: steps along a cut, `EventStmt`, `LaterStmt`, `CornerStmt`

**Proved here, with no hypotheses:** `eventStmt`, `laterStmt`, `cornerStmt`.

* *Event.* A density that vanishes on the row edges `a … b − 1` of the column edge `t` says, edge by edge, that the difference of
  neighbouring rows is the same in the columns `t` and `t + 1`. Induction along the stretch.
* *Later.* Along a cut positions fall and keys grow (`cut_mono`), so later vertices lie northwest. Two uses of `grid_monge`: one moves the
  source from `p` to `p'`, one moves the column from `t` to `t'`.
* *Corner.* A turn from west to up inside the stretch would have a point of `Z₀` in its corner, whose key labels the edge after the turn. So the
  cut goes up, then west, and `w` is its northeast corner: every vertex of the stretch is `≤` it and the first term is largest there.
  The second term does not depend on the vertex: no point lies on the crossed coordinate (`free_edge`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS CubeOuter
open DirectLIS (Grid)

namespace K2

variable {X Y : ℤ} {C P Q : ℤ → ℤ} {Z B : Grid} {p q q' u u' : Point}

/-! ### Along a cut -/

/-- Along a cut positions fall and keys grow. -/
theorem cut_mono (h : IsCut X Y C) {s t : ℤ} (hs : -X ≤ s) (st : s ≤ t) (ht : t ≤ Y) : C t ≤ C s ∧ C s + s ≤ C t + t := by
  induction t, st using Int.leInduction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ t st ih =>
    have := ih (by omega)
    have := h.step t (by omega) (by omega)
    omega

/-- Later vertices lie northwest. -/
theorem vertex_nw (h : IsCut X Y C) {s t : ℤ} (hs : -X ≤ s) (st : s ≤ t) (ht : t ≤ Y) : NW (vertex C s) (vertex C t) :=
  cut_mono h hs st ht

theorem between_sorted (h : Sorted Z) (P Q : ℤ → ℤ) : Sorted (between P Q Z) := h.filter _

theorem mem_between {z : Point} : z ∈ between P Q Z ↔ z ∈ Z ∧ Past P z ∧ ¬ Past Q z := by
  simp [between]

theorem mat_of_le {s t : ℤ} (h : vertex P s ≤ vertex Q t) : mat P Q Z s t = score (between P Q Z) (vertex P s) (vertex Q t) :=
  ite_eq_left h

/-! ### Labels -/

theorem pos_label {x : ℤ} : (false, x) ∈ labels B ↔ ∃ z ∈ B, z.1 = x := by
  simp [labels]

theorem key_label {y : ℤ} : (true, y) ∈ labels B ↔ ∃ z ∈ B, z.2 = y := by
  simp [labels]

/-- Moving the start of a chain matters only if some point sees the difference. -/
theorem score_start (h : ∀ r ∈ B, Dom u r ↔ Dom u' r) : score B u q = score B u' q := by
  have e : B.filter (WaveLIS.interior u q) = B.filter (WaveLIS.interior u' q) := by
    apply List.filter_congr
    intro r hr
    have := h r hr
    unfold Dom at this
    simp only [WaveLIS.interior, decide_eq_decide]
    omega
  unfold score
  rw [e]

/-- Crossing a coordinate that no point has changes no score. -/
theorem free_edge (h : IsCut X Y C) {e : ℤ} (he : IsE X Y e) (free : label C e ∉ labels B) :
    score B (vertex C e) q = score B (vertex C (e + 1)) q := by
  apply score_start
  intro r hr
  unfold label at free
  simp only [Dom, vertex]
  rcases h.step e he.1 he.2 with k | k
  · rw [ite_eq_right (by omega), key_label] at free
    have : r.2 ≠ C e + e + 1 := fun a => free ⟨r, hr, a⟩
    omega
  · rw [ite_eq_left (by omega), pos_label] at free
    have : r.1 ≠ C e := fun a => free ⟨r, hr, a⟩
    omega

theorem score_end_mono (hZ : Sorted Z) (h : q ≤ q') : score Z p q ≤ score Z p q' := by
  obtain ⟨D, hD, e⟩ := realize hZ p q
  rw [e]
  exact fits_le hZ ⟨hD.1, fun a ha => ⟨(hD.2 a ha).1, (hD.2 a ha).2.1, (hD.2 a ha).2.2.trans h⟩⟩

end K2

open K2

/-! ### The statements -/

theorem eventStmt : EventStmt := by
  intro X Y P Q Z a b t w w' _ _ _ _ _ _ _ zero aw ww wb
  induction w', ww using Int.leInduction with
  | base => omega
  | succ k wk ih =>
    have h := zero k (by omega) (by omega)
    have := ih (by omega)
    unfold raw at h
    omega

theorem laterStmt : LaterStmt := by
  intro X Y P Q Z p p' w w' t t' hZ hP hQ _ pp ww tt hw hw' ht ht' h₁ h₂ _ _ h₅ h₆ h₇ h₈ win
  have hB := between_sorted hZ.sorted P Q
  have a := (grid_monge hZ.sorted pp (vertex_nw hP hw.1 ww hw'.2) h₂ h₁).2.2
  have b := (grid_monge hB (vertex_nw hP hw.1 ww hw'.2) (vertex_nw hQ ht.1 tt ht'.2) h₅ h₆).2.2
  rw [mat_of_le h₇, mat_of_le h₆] at win
  rw [mat_of_le h₅, mat_of_le h₈]
  omega

theorem cornerStmt : CornerStmt := by
  intro X Y P Q Z₀ Z p a b w t hZ hP _ _ tight ha hb _ free ok aw wb wa out w' aw' wb'
  unfold IsV at ha hb
  have const : ∀ k, a ≤ k → k ≤ b →
      score (between P Q Z) (vertex P k) (vertex Q t) = score (between P Q Z) (vertex P a) (vertex Q t) := by
    intro k ak kb
    induction k, ak using Int.leInduction with
    | base => rfl
    | succ k ak ih => rw [← free_edge hP ⟨by omega, by omega⟩ (free k ak (by omega)).2, ih (by omega)]
  have west : ∀ k, w ≤ k → k ≤ b → P k = P w - (k - w) ∧ (w < k → P k < P (k - 1)) := by
    intro k wk kb
    induction k, wk using Int.leInduction with
    | base => exact ⟨by omega, fun h => absurd h (lt_irrefl _)⟩
    | succ k wk ih =>
      obtain ⟨val, turn⟩ := ih (by omega)
      have st := hP.step k (by omega) (by omega)
      have down : P (k + 1) ≠ P k := by
        intro up
        rcases wk.eq_or_lt with rfl | lt
        · omega
        · have mem := tight k (by omega) (by omega) (turn lt) up
          apply (free k (by omega) (by omega)).1
          unfold label
          rw [ite_eq_right (by omega)]
          exact key_label.mpr ⟨_, mem, rfl⟩
      rw [add_sub_cancel_right]
      omega
  have below : vertex P w' ≤ vertex P w := by
    rw [Prod.le_def]
    simp only [vertex]
    rcases le_total w' w with h | h
    · have := cut_mono hP ha.1 aw' (by omega)
      have := cut_mono hP (s := w') (t := w) (by omega) h (by omega)
      omega
    · have := (west w' h wb').1
      omega
  rw [mat_of_le (ok w' aw' wb').2, mat_of_le (ok w aw wb).2, const w' aw' wb', const w aw wb]
  have := score_end_mono (p := p) hZ.sorted below
  omega

end DynLIS.CubeBlock
