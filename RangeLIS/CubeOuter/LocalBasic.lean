module

public import RangeLIS.CubeOuter.Contracts

/-!
# Local events: one column before and after, `ConvexStmt`, `InsideStmt`, `BandStmt`

**Proved here, with no hypotheses:** `convexStmt`, `insideStmt`, `bandStmt`.

* *Uncrossing.* Two winners at two columns that stand in the wrong order can be exchanged (`grid_monge`): the winner of the lower column that lies
  above a winner of the higher column is a winner there too (`stay_right`), and the other way round (`stay_left`).
* *A column grew* if and only if every winner after the change uses the new point (`gain_all`, `gain_of_all`); then all of them lie below the
  new value and were winners before.
* *Convex.* A winner in the middle is between a winner on the left and a winner on the right, after an exchange if necessary. Both use the new
  point, so the middle one does (`point_box`).
* *Band.* The least winner after the change at a changed column was a winner before, so the window and one of its bands see it. At an earlier
  key of that band which passes the test all winners lie in the rows of the band: not below its first row by the test, not above its last
  row, because a winner above the one of the later column is a winner there too and hence in the same band.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS

namespace S6

variable {a : Option ℤ} {D : ℤ → ℤ} {X lo hi : Grid} {z q : Point} {l r i i' j j' j'' g g' : ℤ}

/-! ### The best value -/

theorem best_ge (h : IsBest none D X l q g) (iq : i ≤ q.2) : entry D X l i q ≤ g := by
  obtain ⟨k, w, e⟩ := h
  exact (w.2 i (by simp) iq).trans e.le

theorem win_eq (w : Winner a D X l q i) (h : IsBest a D X l q g) : entry D X l i q = g := by
  obtain ⟨k, w', e⟩ := h
  exact le_antisymm ((w'.2 i w.1.1 w.1.2).trans e.le) (e.ge.trans (w.2 k w'.1.1 w'.1.2))

theorem win_of_eq (h : IsBest none D X l q g) (iq : i ≤ q.2) (e : entry D X l i q = g) : Winner none D X l q i :=
  ⟨⟨by simp, iq⟩, fun _ _ kq => (best_ge h kq).trans e.ge⟩

theorem best_unique (h : IsBest a D X l q g) (h' : IsBest a D X l q g') : g = g' := by
  obtain ⟨k, w, e⟩ := h
  exact e.symm.trans (win_eq w h')

theorem ends_best {V : Finset ℤ} {f : Found} (h : Ends a V D X l q f) : IsBest a D X l q f.value :=
  ⟨f.lo, h.1, h.2.2.1⟩

/-! ### Two columns -/

theorem cross (hX : Sorted X) (lr : l ≤ r) (ii : i ≤ i') (ij : i' ≤ j) (jj : j ≤ j') :
    entry D X l i (r, j') + entry D X l i' (r, j) ≤ entry D X l i (r, j) + entry D X l i' (r, j') := by
  have := (grid_monge hX (p := (l, i)) (u := (l, i')) (q := (r, j)) (v := (r, j')) ⟨le_rfl, ii⟩ ⟨le_rfl, jj⟩
    ⟨lr, ii.trans (ij.trans jj)⟩ ⟨lr, ij⟩).2.2
  unfold entry
  omega

/-- A winner of the later column below a winner of the earlier one is a winner there too. -/
theorem stay_left (hX : Sorted X) (lr : l ≤ r) (jj : j ≤ j') (w : Winner none D X l (r, j) i) (w' : Winner none D X l (r, j') i')
    (le : i' ≤ i) : Winner none D X l (r, j) i' := by
  have c := cross (D := D) (j := j) (j' := j') hX lr le w.1.2 jj
  have b := w'.2 i (by simp) (w.1.2.trans jj)
  exact ⟨⟨by simp, le.trans w.1.2⟩, fun k _ kj => (w.2 k (by simp) kj).trans (by omega)⟩

/-- A winner of the earlier column above a winner of the later one is a winner there too. -/
theorem stay_right (hX : Sorted X) (lr : l ≤ r) (jj : j ≤ j') (w : Winner none D X l (r, j) i) (w' : Winner none D X l (r, j') i')
    (le : i' ≤ i) : Winner none D X l (r, j') i := by
  have c := cross (D := D) (j := j) (j' := j') hX lr le w.1.2 jj
  have b := w.2 i' (by simp) (le.trans w.1.2)
  exact ⟨⟨by simp, w.1.2.trans jj⟩, fun k _ kj => (w'.2 k (by simp) kj).trans (by omega)⟩

/-! ### One column before and after a point appears -/

theorem sorted_lo (h : Grew lo hi z l r) : Sorted lo := h.eq ▸ sorted_erase h.sorted z

theorem lo_le (h : Grew lo hi z l r) (p q : Point) : score lo p q ≤ score hi p q := h.eq ▸ score_erase_le h.sorted z p q

theorem hi_le (h : Grew lo hi z l r) (p q : Point) : score hi p q ≤ score lo p q + 1 := h.eq ▸ score_erase_unit h.sorted z p q

theorem changed_of (h : Grew lo hi z l r) {p q : Point} (c : score lo p q < score hi p q) : Changed hi z p q := by
  rw [h.eq] at c; exact c

theorem of_changed (h : Grew lo hi z l r) {p q : Point} (c : Changed hi z p q) : score lo p q < score hi p q := by
  rw [h.eq]; exact c

theorem unit (h : Grew lo hi z l r) (b : IsBest none D lo l q g) (b' : IsBest none D hi l q g') : g' = g ∨ g' = g + 1 := by
  obtain ⟨i, w, e⟩ := b
  obtain ⟨i', w', e'⟩ := b'
  have h₁ := w.2 i' (by simp) w'.1.2
  have h₂ := w'.2 i (by simp) w.1.2
  have h₃ := lo_le h (l, i) q
  have h₄ := hi_le h (l, i') q
  unfold entry at *
  omega

/-- Where the value grew, every winner after the change uses the new point and was a winner before. -/
theorem gain_all (h : Grew lo hi z l r) (b : IsBest none D lo l q g) (b' : IsBest none D hi l q g') (c : g < g')
    (w : Winner none D hi l q i) : Changed hi z (l, i) q ∧ Winner none D lo l q i := by
  have e := win_eq w b'
  have k := best_ge b w.1.2
  have u := hi_le h (l, i) q
  have s : entry D lo l i q = g := by unfold entry at *; omega
  exact ⟨changed_of h (by unfold entry at *; omega), win_of_eq b w.1.2 s⟩

/-- If every winner after the change uses the new point, then the value grew. -/
theorem gain_of_all (h : Grew lo hi z l r) (b : IsBest none D lo l q g) (b' : IsBest none D hi l q g')
    (c : ∀ i, Winner none D hi l q i → Changed hi z (l, i) q) : g < g' := by
  rcases unit h b b' with e | e
  · obtain ⟨i, w, k⟩ := b
    have k' := lo_le h (l, i) q
    have u := best_ge b' w.1.2
    have s : entry D hi l i q = g' := by unfold entry at *; omega
    have := of_changed h (c i (win_of_eq b' w.1.2 s))
    unfold entry at *
    omega
  · omega

end S6

open S6

theorem convexStmt : ConvexStmt := by
  intro D lo hi z l r g g' _ h b
  have lr : l ≤ r := h.left.le.trans h.right
  refine ⟨fun j => unit h (b j).1 (b j).2, ?_⟩
  intro j j' j'' jj jk c c''
  apply gain_of_all h (b j').1 (b j').2
  intro i' w'
  obtain ⟨i₁, w₁, _⟩ := (b j).2
  obtain ⟨i₂, w₂, _⟩ := (b j'').2
  have left : ∃ i ≤ i', Winner none D hi l (r, j) i := by
    rcases le_total i₁ i' with le | le
    · exact ⟨i₁, le, w₁⟩
    · exact ⟨i', le_rfl, stay_left h.sorted lr jj w₁ w' le⟩
  have right : ∃ i, i' ≤ i ∧ Winner none D hi l (r, j'') i := by
    rcases le_total i' i₂ with le | le
    · exact ⟨i₂, le, w₂⟩
    · exact ⟨i', le_rfl, stay_right h.sorted lr jk w' w₂ le⟩
  obtain ⟨i, le, w⟩ := left
  obtain ⟨k, le', v⟩ := right
  exact point_box h.sorted (gain_all h (b j).1 (b j).2 c w).1 (gain_all h (b j'').1 (b j'').2 c'' v).1
    ⟨le_rfl, le⟩ ⟨le_rfl, le'⟩ ⟨le_rfl, jj⟩ ⟨le_rfl, jk⟩

theorem insideStmt : InsideStmt := by
  intro V D lo hi z l r j f f' _ h rows e e' c
  have all := fun {i} (w : Winner none D hi l (r, j) i) => gain_all h (ends_best e) (ends_best e') c w
  have top := changed_dom h.sorted (all e'.2.1).1
  have low := (all e'.1).2
  have up := (e'.2.2.2 _ e'.1).1
  have zV := rows z h.mem h.left h.right
  exact ⟨top.2.2, (e.2.2.2 _ low).2 _ zV (up.trans_lt top.1.2), top.1.2, low⟩

theorem bandStmt : BandStmt := by
  intro V S D lo hi z l r j w bs f f' _ h rows bands wa e jS c cov
  have lr : l ≤ r := h.left.le.trans h.right
  have all := fun {i} (w : Winner none D hi l (r, j) i) => gain_all h (ends_best (e j).1) (ends_best (e j).2) c w
  obtain ⟨ch, low⟩ := all (e j).2.1
  have cov' : w.Covers (f' j).lo j := by
    refine ⟨fun a ha => ?_, cov.2⟩
    by_contra! lt
    have := ((e j).1.2.2.2 _ low).2 a (wa a ha) lt
    have := cov.1 a ha
    omega
  obtain ⟨b, hb, col, row⟩ := (bands.1 _ _ (e j).2.1.1.2 cov').mp (of_changed h ch).ne'
  refine ⟨b, hb, ⟨col, row.1⟩, ?_⟩
  intro s sS ok first
  have sj : s ≤ j := first j jS ⟨col, row.1⟩
  apply gain_of_all h (ends_best (e s).1) (ends_best (e s).2)
  intro x hx
  have r0 : ∀ v ∈ b.r0, v ≤ x := by
    intro v hv
    have vV : v ∈ V := by
      rcases (bands.2.2 b hb).2 v hv with k | ⟨_, y, my, ly, ry, rfl⟩
      · exact wa v k
      · exact rows y my ly ry
    by_contra! lt
    have := ((e s).2.2.2.2 x hx).2 v vV lt
    have := ok.2 v hv
    omega
  have r1 : x ≤ b.r1 := by
    rcases le_total x (f' j).lo with le | le
    · exact le.trans row.2
    · have wx := stay_right h.sorted lr sj hx (e j).2.1 le
      have xc : w.Covers x j := ⟨fun a ha => (cov'.1 a ha).trans le, cov.2⟩
      obtain ⟨b', hb', col', row'⟩ := (bands.1 _ _ wx.1.2 xc).mp (of_changed h (all wx).1).ne'
      have eq : b = b' := by
        let R := fun b b' : Band => b.Col j → b'.Col j → b = b'
        have dis : bs.Pairwise R := bands.2.1.imp fun ⟨c, hc, lt⟩ k k' => absurd (k.2 c hc) (by have := k'.1; omega)
        haveI : Std.Symm R := ⟨fun _ _ h k k' => (h k' k).symm⟩
        exact dis.forall_of_forall (fun _ _ _ _ => rfl) hb hb' col col'
      exact eq ▸ row'.2
  have xw : w.Covers x s := by
    refine ⟨fun a ha => ?_, fun v hv => sj.trans (cov.2 v hv)⟩
    cases hr : b.r0 with
    | none => rw [(bands.2.2 b hb).1 hr] at ha; cases ha
    | some v =>
      have vx := r0 v hr
      rcases (bands.2.2 b hb).2 v hr with k | ⟨k, _⟩
      · rw [k] at ha; cases ha; exact vx
      · exact (k.1 a ha).le.trans vx
  exact changed_of h (lt_of_le_of_ne (lo_le h _ _) ((bands.1 x s hx.1.2 xw).mpr ⟨b, hb, ok.1, r0, r1⟩).symm)

end DynLIS.CubeOuter
