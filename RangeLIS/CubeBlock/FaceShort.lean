module

public import RangeLIS.CubeBlock.FaceMoves

/-!
# A short window: the extreme cuts, the invariant, readings, the build, and what the bands mean

Lemmas for `faceShort` in `FaceShortMain.lean`.

The state is a strip between the lowest and the highest cut, so all points of the window are between them. The row `key i` starts at
`(0, key i)` and the column `key j - X` ends at `(X, key j)`: the entry is the score of the whole strip (`entry_eq`). The height is at most
`800 T` at the build and grows by at most one in an event, so `O(T)` cells move, and there are `O(T)` bands. The bands are those of
`sweep_spec`; at the lower end `x` of a band some column starts to gain, so the row of `x` differs from the row of `x - 1`, and there is a
point with the value `x` (`edge_point`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS CubeOuter
open DirectLIS (Grid)

namespace K9

open RangeLIS Steps K3

variable {F : Frame}

/-! ### The extreme cuts -/

def lowC (s : ℤ) : ℤ := max 0 (-s)
def highC (F : Frame) (s : ℤ) : ℤ := min F.X (F.Y - s)

theorem lowS_reads : Reads lowC lowS 1 := fun _ => ⟨rfl, le_rfl⟩
theorem highS_reads : Reads (highC F) (highS F) 1 := fun _ => ⟨rfl, le_rfl⟩

variable {Z : Grid}

theorem lowC_cut (hX : 0 ≤ F.X) (hY : 0 ≤ F.Y) : IsCut F.X F.Y lowC := by
  refine ⟨?_, ?_, fun s _ _ => ?_⟩ <;> unfold lowC <;> omega

theorem highC_cut (hX : 0 ≤ F.X) (hY : 0 ≤ F.Y) : IsCut F.X F.Y (highC F) := by
  refine ⟨?_, ?_, fun s _ _ => ?_⟩ <;> unfold highC <;> omega

theorem low_high (hX : 0 ≤ F.X) (hY : 0 ≤ F.Y) : Under F.X F.Y lowC (highC F) := fun s hs => by
  have := hs.1; have := hs.2; unfold lowC highC; omega

theorem past_low {z : Point} (h : 1 ≤ z.1 ∧ z.1 ≤ F.X ∧ 1 ≤ z.2 ∧ z.2 ≤ F.Y) : Past lowC z ∧ ¬ Past (highC F) z := by
  unfold Past lowC highC; omega

theorem all_between (h : InGrid F.X F.Y Z) : between lowC (highC F) Z = Z :=
  List.filter_eq_self.2 fun z hz => decide_eq_true (past_low (h.box z hz))

theorem low_vertex {s : ℤ} (h : 0 ≤ s) : vertex lowC s = (0, s) := by
  have : lowC s = 0 := by unfold lowC; omega
  unfold vertex; rw [this, zero_add]

theorem high_vertex {y : ℤ} (h : y ≤ F.Y) : vertex (highC F) (y - F.X) = (F.X, y) := by
  have : highC F (y - F.X) = F.X := by unfold highC; omega
  unfold vertex; rw [this]; exact Prod.ext rfl (by dsimp only; ring)

theorem entry_eq (hX : 0 ≤ F.X) (h : InGrid F.X F.Y Z) {s y : ℤ} (h0 : 0 ≤ s) (h1 : s ≤ y) (h2 : y ≤ F.Y) :
    mat lowC (highC F) Z s (y - F.X) = score Z (0, s) (F.X, y) := by
  have le : vertex lowC s ≤ vertex (highC F) (y - F.X) := by rw [low_vertex h0, high_vertex h2]; exact ⟨hX, h1⟩
  rw [K2.mat_of_le le, all_between h, low_vertex h0, high_vertex h2]

/-! ### The invariant -/

variable {τ : Type}

abbrev StripInv (τ : Type) := ℕ → ℕ → ℤ → ℤ → (ℤ → ℤ) → (ℤ → ℤ) → τ → Grid → Prop

/-- The coded points of the window. -/
def coded (F : Frame) (w : Win) (X : Grid) (l r : ℤ) : Grid := (w.pts X l r).map F.point

/-- The invariant of a short window. -/
def shortInv (inv : StripInv τ) (T n : ℕ) (l r : ℤ) (s : Whole τ) (w : Win) (X : Grid) (age : ℕ) : Prop :=
  let F := frame n l r
  Wide n l r ∧ Pts n l r (w.pts X l r) ∧ s.a = w.a ∧ inv (size n) 1 F.X F.Y lowC (highC F) s.strip (coded F w X l r) ∧
    lis ((coded F w X l r).map Prod.snd) ≤ 800 * T + age

section

variable {O : StripOps τ} {inv : StripInv τ} {R : Price} {T n : ℕ} {l r : ℤ} {w : Win} {X : Grid} {s : Whole τ} {age : ℕ}

theorem coded_grid (h : Pts n l r (w.pts X l r)) : InGrid (frame n l r).X (frame n l r).Y (coded (frame n l r) w X l r) := code_grid h.sorted h.held

/-- `StripGood` between the extreme cuts. -/
theorem strip_good (h : StripGood O inv R) (b : Wide n l r) :
    type_of% (h (size n) 1 (frame n l r).X (frame n l r).Y lowC (highC (frame n l r)) b.zeroX b.zeroY b.fits (lowC_cut b.zeroX b.zeroY)
      (highC_cut b.zeroX b.zeroY) (low_high b.zeroX b.zeroY)) :=
  h _ _ _ _ _ _ b.zeroX b.zeroY b.fits (lowC_cut b.zeroX b.zeroY) (highC_cut b.zeroX b.zeroY) (low_high b.zeroX b.zeroY)

theorem short_read (h : StripGood O inv R) (hs : shortInv inv T n l r s w X age) {i j : ℤ} (hij : i ≤ j) (hc : w.Covers i j) :
    ((shortOps O n l r).read s i j).val = score X (l, i) (r, j) ∧ ((shortOps O n l r).read s i j).cost ≤ R.unit (size n) 1 + 1 := by
  obtain ⟨b, pts, _, st, _⟩ := hs
  have hU : 0 ≤ (frame n l r).U := by simp only [frame]; omega
  have ri := row_valid b.M hU i; have rj := row_valid b.M hU j
  have le : (frame n l r).key ((frame n l r).clamp i) ≤ (frame n l r).key ((frame n l r).clamp j) := key_mono b.M (by unfold Frame.clamp; omega)
  have hX := b.zeroX
  have := ((strip_good h b).2 _ _ st).1 _ ((frame n l r).key ((frame n l r).clamp j) - (frame n l r).X) ⟨by omega, ri.2⟩ ⟨by omega, by omega⟩
  rw [entry_eq hX (coded_grid pts) ri.1 le rj.2] at this
  simp only [shortOps, shortReadS, val_bind, cost_bind, cost_tick]
  exact ⟨this.1.trans (whole_eq pts hc).symm, by omega⟩

theorem short_build (h : StripGood O inv R) {Y : Grid} (hY : Sorted Y) (sm : Small n l r Y) (k0 : w.k = 0) (low : Low T w Y l r) :
    let out := (shortOps O n l r).build w (w.pts Y l r)
    shortInv inv T n l r out.val w Y 0 ∧ out.cost ≤ (w.pts Y l r).length + 2 + R.unit (size n) 1 * ((w.pts Y l r).length + 1) := by
  have fit : ∀ z ∈ w.pts Y l r, Fit n z.2 := fun z hz => by
    obtain ⟨m, a, _⟩ := mem_pts.1 hz; exact sm.2.2 z m a.1 a.2
  have pts := pts_of hY fit
  have b : Wide n l r := ⟨sm.1, sm.2.1⟩
  have g := coded_grid pts
  have := (strip_good h b).1 lowS (highS (frame n l r)) (coded (frame n l r) w Y l r) lowS_reads highS_reads g (all_between g)
  have hl : lis ((coded (frame n l r) w Y l r).map Prod.snd) ≤ 800 * T := by
    have a := lis_part pts fun _ => true
    rw [List.filter_eq_self.2 fun _ _ => rfl] at a
    unfold Low at low; rw [k0, pow_zero, mul_one] at low
    exact a.trans low
  simp only [shortOps, shortBuildS, val_bind, cost_bind, cost_tick, val_mapL, cost_mapL, val_pure, cost_pure]
  have c := this.2.2
  have e : (coded (frame n l r) w Y l r).length = (w.pts Y l r).length := List.length_map ..
  rw [e] at c
  exact ⟨⟨b, pts, rfl, this.1, by omega⟩, by unfold coded at c; omega⟩

/-! ### Events -/

variable {lo hi : Grid} {z : Point} {add : Bool}

theorem short_scene (b : Wide n l r) (hz : w.Holds z.2) (hf : Fit n z.2) (g : Grew lo hi z l r) (ph : Pts n l r (w.pts hi l r)) : let F := frame n l r
    Scene F.X F.Y lowC (highC F) (coded F w lo l r) (coded F w hi l r) (F.point z) := by
  intro F
  have t := pts_turn (w := w) g hz
  have gr := coded_grid ph
  have box := past_low (F := F) (K9.held ⟨g.left, g.right⟩ hf).box
  exact ⟨gr, List.mem_map_of_mem t.mem, by unfold coded; rw [t.eq]; exact List.map_erase point_inj _,
    lowC_cut b.zeroX b.zeroY, highC_cut b.zeroX b.zeroY, low_high b.zeroX b.zeroY, box.1, box.2, all_between gr⟩

theorem height_step {X Y : ℤ} {P Q : ℤ → ℤ} {lo hi : Grid} {z : Point} (S : Scene X Y P Q lo hi z) :
    lis (lo.map Prod.snd) ≤ lis (hi.map Prod.snd) ∧ lis (hi.map Prod.snd) ≤ lis (lo.map Prod.snd) + 1 := by
  have all : ∀ {Z : Grid}, InGrid X Y Z → score Z (0, 0) (X, Y) = lis (Z.map Prod.snd) := fun {Z} h => by
    unfold score
    rw [List.filter_eq_self.2 fun z hz => by have := h.box z hz; simp only [WaveLIS.interior, decide_eq_true_eq]; omega]
  have a := score_erase_le S.grid.sorted z (0, 0) (X, Y)
  have b := score_erase_unit S.grid.sorted z (0, 0) (X, Y)
  rw [← S.eq, all S.grid, all S.lo_grid] at a b
  omega

/-- Where a column starts to gain there is a point. -/
theorem edge_point (b : Wide n l r) (ph : Pts n l r (w.pts hi l r)) (G : ToggleStmt) {x : ℤ}
    (S : Scene (frame n l r).X (frame n l r).Y lowC (highC (frame n l r)) (coded (frame n l r) w lo l r) (coded (frame n l r) w hi l r) z)
    (e : Edge (frame n l r) (gain lowC (highC (frame n l r)) (coded (frame n l r) w lo l r) (coded (frame n l r) w hi l r)) x) :
    w.Holds x ∧ ∃ y ∈ hi, l < y.1 ∧ y.1 ≤ r ∧ y.2 = x := by
  obtain ⟨⟨x1, x2⟩, t, ht, g1, g0⟩ := e
  have hM := b.M
  have hX := b.zeroX
  have held := ph.held
  generalize frame n l r = F at *
  suffices h : ∃ y ∈ w.pts hi l r, y.2 = x by
    obtain ⟨y, hy, rfl⟩ := h
    obtain ⟨m, a, k⟩ := mem_pts.1 hy
    exact ⟨k, y, m, a.1, a.2, rfl⟩
  by_contra no
  push Not at no
  have k0 := key_nonneg (F := F) hM (i := x - 1) (by omega)
  have k1 := key_mono (F := F) hM (show x - 1 ≤ x by omega)
  have k2 := key_le_top (F := F) hM x2
  have le := ((S.toggle G (s := F.key x) ⟨by omega, k2⟩ ht).2 (by omega))
  have le1 : vertex lowC (F.key x) ≤ vertex (highC F) t := ⟨le.1.1.le.trans le.2.1, le.1.2.le.trans le.2.2⟩
  have le0 : vertex lowC (F.key (x - 1)) ≤ vertex (highC F) t := by
    rw [low_vertex (by omega)] at le1 ⊢; exact ⟨le1.1, k1.trans le1.2⟩
  have free : ∀ Z : Grid, (∀ y ∈ Z, y ∈ coded F w hi l r) →
      score Z (vertex lowC (F.key (x - 1))) (vertex (highC F) t) = score Z (vertex lowC (F.key x)) (vertex (highC F) t) := fun Z hZ => by
    refine score_congr fun y hy => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (hZ y hy)
    have h1 := (held q hq).value_lt x
    have h2 := (held q hq).value_lt (x - 1)
    have h3 := no q hq
    rw [low_vertex (by omega), low_vertex (by omega)]
    simp only [WaveLIS.interior, decide_eq_decide]
    unfold Frame.key Frame.point; omega
  rw [S.gain_eq le1] at g1; rw [S.gain_eq le0] at g0
  have f1 := free _ fun y hy => hy
  have f2 := free ((coded F w hi l r).erase z) fun y hy => List.mem_of_mem_erase hy
  omega

/-- The bands of the sweep are the bands of the interface. -/
theorem short_bands (b : Wide n l r) (hz : w.Holds z.2) (hf : Fit n z.2) (g : Grew lo hi z l r) (pl : Pts n l r (w.pts lo l r))
    (ph : Pts n l r (w.pts hi l r)) (G : ToggleStmt) {bs : List Band}
    (h : Swept (frame n l r) w.a
      (gain lowC (highC (frame n l r)) (coded (frame n l r) w lo l r) (coded (frame n l r) w hi l r)) (-(frame n l r).X) bs) :
    IsBands w lo hi l r bs := by
  have S := short_scene (w := w) b hz hf g ph
  dsimp only at S
  have hU : 0 ≤ (frame n l r).U := by simp only [frame]; omega
  have hX := b.zeroX
  refine ⟨fun i j hij hc => ?_, h.order,
    fun x hx => ⟨(h.each x hx).2.1, fun y hy => ((h.each x hx).2.2 y hy).imp id fun e => edge_point b ph G S e.2⟩⟩
  have ri := row_valid b.M hU i; have rj := row_valid b.M hU j
  have le : (frame n l r).key ((frame n l r).clamp i) ≤ (frame n l r).key ((frame n l r).clamp j) := key_mono b.M (by unfold Frame.clamp; omega)
  have empty : ∀ {Z : Grid}, Pts n l r (w.pts Z l r) → (j < -(frame n l r).U ∨ (frame n l r).U < i) → score Z (l, i) (r, j) = 0 := by
    intro Z pz out
    rw [whole_eq pz hc]
    unfold score
    rw [List.filter_eq_nil_iff.2 fun y hy => ?_]
    · rfl
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
      have h1 := (pz.held q hq).value_lt ((frame n l r).clamp i)
      have h2 := (pz.held q hq).le_value ((frame n l r).clamp j)
      have h3 := (pz.mem q hq).2
      unfold Fit at h3
      simp only [WaveLIS.interior, decide_eq_true_eq]
      rintro ⟨_, a1, _, a2⟩
      have b1 := h1.1 a1
      have b2 := h2.1 a2
      unfold Frame.clamp at b1 b2
      simp only [frame] at b1 b2 out
      omega
  by_cases out : j < -(frame n l r).U ∨ (frame n l r).U < i
  · rw [empty ph out, empty pl out]
    refine iff_of_false (by simp) ?_
    rintro ⟨x, hx, col, row⟩
    have := (h.each x hx).1.2.1
    have := col.1
    rcases out with o | o
    · omega
    · exact (h.top x hx).not_gt (o.trans_le row.2)
  · rw [← h.covers i j (by omega) (by omega) hc.1 (by omega), whole_eq ph hc, whole_eq pl hc]
    unfold gain
    rw [entry_eq hX (coded_grid ph) ri.1 le rj.2, entry_eq hX (coded_grid pl) ri.1 le rj.2]
    have a := score_erase_le S.grid.sorted ((frame n l r).point z) (0, (frame n l r).key ((frame n l r).clamp i))
      ((frame n l r).X, (frame n l r).key ((frame n l r).clamp j))
    have c := score_erase_unit S.grid.sorted ((frame n l r).point z) (0, (frame n l r).key ((frame n l r).clamp i))
      ((frame n l r).X, (frame n l r).key ((frame n l r).clamp j))
    rw [← S.eq] at a c
    unfold coded at a c ⊢
    omega

end

end K9

end DynLIS.CubeBlock
