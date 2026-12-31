import RangeLIS.Machine.BlocksSafeK5b

/-!
# The numbers of an operation fit: the selector of a strip, the operations that change it

`sel_build`, `sel_source`, `sel_strip`: the conditions of the three operations. The state has numbers up to `B` (`K5.Held`); the point, the moves and the cells in `sel_strip` are arbitrary, only the number of the
cells has to fit. What the state is afterwards: `K5.build_held`, `K5.source_held`, `K5.strip_held` (`CubeBlock/SizeSel.lean`).
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS.CubeBlock DynLIS.CubeOuter RangeLIS RangeLIS.Steps
open C.DynLIS.CubeBlock

variable {σ : Setting} {A B V : ℤ} {g : DynLIS.CubeBlock.K5.Base}

theorem const_new (R : Room σ B A) (hg : g.Fits B) : Dom.sel.M_dom0 σ g.N 0 := fun _ => const_safe (by have := hg.num; have := R.lin; have := R.one; have := far_top σ; omega)

theorem kids_safe (R : Room σ B A) (hg : g.Fits B) (T : DynLIS.CubeBlock.K5.Node SegMap) : Own.K5.kids σ g T := fun _ => const_new R hg

/-- The columns of a stretch, and the one after them. -/
theorem cols_col {J : ℤ × ℤ} (hJ : DynLIS.CubeBlock.K5.Cols g J) : DynLIS.CubeBlock.K5.Col g J.1 ∧ DynLIS.CubeBlock.K5.Col g J.2 ∧ DynLIS.CubeBlock.K5.Col g (J.2 + 1) := by
  unfold DynLIS.CubeBlock.K5.Cols at hJ; unfold DynLIS.CubeBlock.K5.Col; omega

/-- The columns after the cells between `c₁` and `c₂`: they fit. -/
theorem after_safe (R : Room σ B A) (hg : g.Fits B) {c₁ c₂ : ℤ} (h1 : DynLIS.CubeBlock.K5.Col g c₁) (h2 : DynLIS.CubeBlock.K5.Col g c₂) (cs : Cells) :
    C.RangeLIS.Steps.mapL.Safe σ (ℤ × ℤ) ℤ (fun z => z.2 + 1) (filterL (fun z => decide (c₁ ≤ z.2 ∧ z.2 < c₂)) cs).val fun x => σ.fits (x.2 + 1) = true := by
  have hB := R.one
  have l := R.lin
  have f := far_top σ
  have b1 := abs_le.1 (hg.col h1)
  have b2 := abs_le.1 (hg.col h2)
  refine mapL_safe σ fun z hz => ?_
  rw [val_filterL] at hz
  have := of_decide_eq_true (List.mem_filter.1 hz).2
  fits

theorem after_near (hg : g.Fits B) {c₁ c₂ : ℤ} (h1 : DynLIS.CubeBlock.K5.Col g c₁) (h2 : DynLIS.CubeBlock.K5.Col g c₂) (cs : Cells) :
    ∀ c ∈ c₁ :: (mapL (fun z : ℤ × ℤ => z.2 + 1) (filterL (fun z => decide (c₁ ≤ z.2 ∧ z.2 < c₂)) cs).val).val, |c| ≤ B := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact hg.col h1
  · rw [val_mapL, val_filterL] at hc; exact hg.col (DynLIS.CubeBlock.K5.events_near h1 h2 _ c hc)

/-! ### Build -/

theorem bld_safe (R : Room σ B A) {o : Eyes} (e : Sees σ V o) (hg : g.Fits B) (cs : Cells) {a b : ℤ} (h : Rows B a b) : Own.K5.bld σ o g cs a b := by
  have hB := R.one
  have l := R.lin
  have f := far_top σ
  refine ⟨fun g' _ a b => g' = g ∧ Rows B a b, ⟨rfl, h⟩, ?_⟩
  rintro g cs a b ⟨rfl, h⟩
  have ab := h
  unfold Rows at ab
  have hJ := DynLIS.CubeBlock.K5.cols_near o g a b
  have hI := srcs_near o g a b
  have n := hg.src.1
  obtain ⟨c1, c2, c3⟩ := cols_col hJ
  repeat' apply And.intro
  all_goals intros
  all_goals subst_vars
  all_goals first
    | exact ⟨rfl, h.left⟩
    | exact ⟨rfl, h.right⟩
    | exact cols_safe R e hg h
    | exact srcs_safe R e hg h
    | exact const_new R hg
    | exact after_safe R hg c1 c2 _
    | (have := abs_le.1 (hg.col c3); fits)
    | exact filterL_safe σ fun _ _ => True.intro
    | exact filterL_safe σ fun _ _ => by fits
    | skip
  have after := after_near hg c1 c2 cs
  have ln := DynLIS.CubeBlock.K5.bld_nums o hg _ a ((a + b) / 2) (filterL (fun z => decide (z.1 < (a + b) / 2)) cs).val le_rfl
  have rn := DynLIS.CubeBlock.K5.bld_nums o hg _ ((a + b) / 2 + 1) b (filterL (fun z => decide ((a + b) / 2 < z.1)) cs).val le_rfl
  have zero := Nums.const_map (v := 0) hg.wide (by rw [abs_zero]; omega)
  have i1 : -B + 1 ≤ (DynLIS.CubeBlock.K5.srcsOf o g a b).val.1 ∧ (DynLIS.CubeBlock.K5.srcsOf o g a b).val.1 ≤ B ∧ (g.src.size : ℤ) - 1 ≤ B ∧ -B ≤ (DynLIS.CubeBlock.K5.srcsOf o g a b).val.2 := by omega
  exact sweep_safe R (N := g.src.size - 1) i1.1 i1.2.1 i1.2.2.1 (hg.col c3)
    (fun c hc => ⟨after c hc, fun i hi _ => wins_safe R e (small_far R (hi.trans (by omega))) (small_far R ((after c hc).trans (by omega))) ln rn h⟩) i1.2.2.2 hI.2.2.2 zero

/-- Sorting by column: only the number of the cells. -/
theorem byCol_safe {cs : Cells} (h : (cs.length : ℤ) ≤ Top σ) : K5.byCol.Safe σ cs := lenL_safe σ (by unfold Top at h; exact_mod_cast h)

theorem sel_build (R : Room σ B A) {o : Eyes} (e : Sees σ V o) (n : ℕ) {X Y : ℤ} {src : List WaveLIS.Point} {cs : Cells} (hX : |X| + 1 ≤ B) (hY : |Y| + 1 ≤ B) (hw : 2 * max (X + Y) src.length + 3 ≤ B)
    (hs : ∀ p ∈ src, Nums.pt B p) (hc : (cs.length : ℤ) ≤ Top σ) : Own.selBuild σ n X Y o src cs := by
  have hB := R.one
  have l := R.lin
  have f := far_top σ
  have hg : (⟨X, Y, max (X + Y).toNat src.toArray.size, src.toArray⟩ : DynLIS.CubeBlock.K5.Base).Fits B :=
    ⟨hX, hY, by dsimp only; rw [List.size_toArray]; omega, Nums.wide_of (by dsimp only; rw [List.size_toArray]; omega), by rw [List.size_toArray]; omega, fun p hp => hs p (by simpa using hp)⟩
  have x := abs_le.1 (show |X| ≤ B by omega)
  have y := abs_le.1 (show |Y| ≤ B by omega)
  rintro - - - - -
  repeat' apply And.intro
  all_goals intros
  all_goals subst_vars
  all_goals first
    | fits
    | exact byCol_safe hc
    | exact bld_safe R e hg _ (rows_of hg)

/-! ### Repair -/

theorem shift5_safe (R : Room σ B A) {o : Eyes} (e : Sees σ V o) (hg : g.Fits B) {i : ℕ} (hi : (i : ℤ) ≤ Far σ) (x y : ℤ) {T : DynLIS.CubeBlock.K5.Node SegMap} (hT : Nums.node B T) {a b : ℤ} (h : Rows B a b) :
    Own.K5.shift σ o g i x y T a b := by
  have hB := R.one
  have l := R.lin
  have f := far_top σ
  refine ⟨fun g' i' x' y' T a b => g' = g ∧ i' = i ∧ x' = x ∧ y' = y ∧ Nums.node B T ∧ Rows B a b, ⟨rfl, rfl, rfl, rfl, hT, h⟩, ?_⟩
  rintro g i x y T a b ⟨rfl, rfl, rfl, rfl, hT, h⟩
  have ab := h
  unfold Rows at ab
  have hJ := DynLIS.CubeBlock.K5.cols_near o g a b
  have hI := srcs_near o g a b
  have n := hg.src.1
  obtain ⟨c1, c2, c3⟩ := cols_col hJ
  repeat' apply And.intro
  all_goals rintro θ l r rfl
  all_goals intros
  all_goals subst_vars
  all_goals obtain ⟨t1, t2, t3⟩ := hT
  all_goals first
    | fits
    | exact cols_safe R e hg h
    | exact srcs_safe R e hg h
    | exact ⟨rfl, rfl, rfl, rfl, t2, h.left⟩
    | exact ⟨rfl, rfl, rfl, rfl, t3, h.right⟩
    | exact fun _ _ _ => set_safe (by omega) t1 _ _ (abs_le.2 (by omega))
    | skip
  have w1 := abs_le.1 (hg.col c1)
  have w2 := abs_le.1 (hg.col c2)
  exact first_safe (σ := σ) (B := B) (by omega) (hg.col c1) (hg.col c2) fun t u v => wins_safe R e (by rwa [abs_of_nonneg (Nat.cast_nonneg i)]) (small_far R (abs_le.2 (by omega)))
    (DynLIS.CubeBlock.K5.shift_nums o hg i x y l _ _ t2) (DynLIS.CubeBlock.K5.shift_nums o hg i x y r _ _ t3) h

theorem sel_source (R : Room σ B A) {o : Eyes} (e : Sees σ V o) {s : DynLIS.CubeBlock.K5.Sel SegMap} (h : DynLIS.CubeBlock.K5.Held B s) {i : ℕ} {a : ℤ} (hi : (i : ℤ) ≤ Far σ) (ha : |a| ≤ Far σ) (b : ℤ) :
    Own.selSource σ o s i a b := by
  have hB := R.one
  have l := R.lin
  have f := far_top σ
  rw [abs_le] at ha
  exact fun _ _ _ _ => ⟨by fits, shift5_safe R e h.1 hi _ _ h.2 (rows_of h.1)⟩

theorem locate_safe (R : Room σ B A) {o : Eyes} (e : Sees σ V o) (hg : g.Fits B) (z : WaveLIS.Point) : Own.K5.locate σ o g z := by
  have hB := R.one
  have l := R.lin
  have f := far_top σ
  have w := rows_of hg
  unfold Rows at w
  have row : ∀ x, -g.X ≤ x → x ≤ g.Y → |x| ≤ Far σ := fun x h1 h2 => small_far R (abs_le.2 (by omega))
  have cutP : ∀ x, |x| ≤ Far σ → σ.fits ((o.P x).val + x) = true := fun x hx => fit_abs ((abs_add_le _ _).trans (by have := e.p x hx; omega))
  have cutQ : ∀ x, |x| ≤ Far σ → σ.fits ((o.Q x).val + x) = true := fun x hx => fit_abs ((abs_add_le _ _).trans (by have := e.q x hx; omega))
  have a1 : |-g.X| ≤ B + 2 := abs_le.2 (by omega)
  have a2 : |g.Y| ≤ B + 2 := abs_le.2 (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact first_safe (σ := σ) (B := B + 2) (by omega) a1 a2 fun x h1 h2 => R.half.2 (row x h1 h2)
  · exact last_safe (σ := σ) (B := B + 2) (by omega) a1 a2 fun x h1 h2 => ⟨R.half.2 (row x h1 h2), by rintro _ rfl; exact cutP x (row x h1 h2)⟩
  · exact first_safe (σ := σ) (B := B + 2) (by omega) a1 a2 fun x h1 h2 => ⟨R.half.2 (row x h1 h2), by rintro _ rfl; exact cutQ x (row x h1 h2)⟩
  · exact last_safe (σ := σ) (B := B + 2) (by omega) a1 a2 fun x h1 h2 => R.half.2 (row x h1 h2)
  · rintro _ rfl
    have := DynLIS.CubeBlock.K3.first_near (fun w => do let p ← o.P w; return decide (p < z.1)) (-g.X) g.Y
    fits

theorem fix_safe (R : Room σ B A) {o : Eyes} (e : Sees σ V o) (hg : g.Fits B) {d : DynLIS.CubeBlock.K5.Edit} (d1 : DynLIS.CubeBlock.K5.Col g d.c₁) (d2 : DynLIS.CubeBlock.K5.Col g d.c₂)
    (d3 : DynLIS.CubeBlock.K5.Col g (d.c₂ + 1)) (mv : List (ℤ × ℤ × ℤ)) (box : Cells) {T : DynLIS.CubeBlock.K5.Node SegMap} (hT : Nums.node B T) {a b : ℤ} (h : Rows B a b) : Own.K5.fix σ o g d mv box T a b := by
  have hB := R.one
  have l := R.lin
  have f := far_top σ
  refine ⟨fun g' d' _ _ T a b => g' = g ∧ d' = d ∧ Nums.node B T ∧ Rows B a b, ⟨rfl, rfl, hT, h⟩, ?_⟩
  rintro g d mv box T a b ⟨rfl, rfl, hT, h⟩
  have ab := h
  unfold Rows at ab
  have hJ := DynLIS.CubeBlock.K5.cols_near o g a b
  have hI := srcs_near o g a b
  have n := hg.src.1
  obtain ⟨c1, c2, c3⟩ := cols_col hJ
  obtain ⟨k1, k2, k3⟩ := DynLIS.CubeBlock.K5.kids_nums hg hT
  have after := after_near hg d1 d2 box
  have ln := DynLIS.CubeBlock.K5.fix_nums o hg d1 d2 d3 _ a ((a + b) / 2) (filterL (fun z => decide (z.1 < (a + b) / 2)) mv).val (filterL (fun z => decide (z.1 < (a + b) / 2)) box).val _ le_rfl k2
  have rn := DynLIS.CubeBlock.K5.fix_nums o hg d1 d2 d3 _ ((a + b) / 2 + 1) b (filterL (fun z => decide ((a + b) / 2 < z.1)) mv).val (filterL (fun z => decide ((a + b) / 2 < z.1)) box).val _ le_rfl k3
  repeat' apply And.intro
  all_goals intros
  all_goals subst_vars
  all_goals first
    | exact ⟨rfl, rfl, k2, h.left⟩
    | exact ⟨rfl, rfl, k3, h.right⟩
    | exact cols_safe R e hg h
    | exact srcs_safe R e hg h
    | exact kids_safe R hg _
    | exact after_safe R hg d1 d2 _
    | fits
    | exact filterL_safe σ fun _ _ => True.intro
    | exact filterL_safe σ fun _ _ => by fits
    | exact anew_safe R hg hJ (fun i x hi hx _ => wins_safe R e (small_far R (hi.trans (by omega))) (small_far R (hx.trans (by omega))) ln rn h) (by omega) (by omega) k1
    | exact patch_safe (I := (DynLIS.CubeBlock.K5.srcsOf o g a b).val) R hg hJ (fun i x hi hx _ => wins_safe R e (small_far R (hi.trans (by omega))) (small_far R (hx.trans (by omega))) ln rn h) (by omega) d1 d3 after k1

theorem sel_strip (R : Room σ B A) {o : Eyes} (e : Sees σ V o) {s : DynLIS.CubeBlock.K5.Sel SegMap} (h : DynLIS.CubeBlock.K5.Held B s) (z : WaveLIS.Point) (mv : List (ℤ × ℤ × ℤ)) {box : Cells}
    (hb : (box.length : ℤ) ≤ Top σ) : Own.selStrip σ o s z mv box := by
  rintro - - - -
  refine ⟨fun _ => locate_safe R e h.1 z, fun _ => byCol_safe hb, ?_⟩
  rintro _ _ rfl _ rfl
  refine fix_safe R e h.1 ?_ ?_ ?_ _ _ h.2 (rows_of h.1) <;> simp only [DynLIS.CubeBlock.K5.locate, val_bind, val_pure] <;> unfold DynLIS.CubeBlock.K5.Col
  · have := DynLIS.CubeBlock.K3.first_near (fun t => do let q ← o.Q t; return decide (z.2 ≤ q + t)) (-s.base.X) s.base.Y; omega
  · have := DynLIS.CubeBlock.K3.last_near (fun t => do let q ← o.Q t; return decide (z.1 ≤ q)) (-s.base.X) s.base.Y; omega
  · have := DynLIS.CubeBlock.K3.last_near (fun t => do let q ← o.Q t; return decide (z.1 ≤ q)) (-s.base.X) s.base.Y; omega

end RangeLIS.Machine.BlocksSafe
