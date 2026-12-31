module

public import RangeLIS.BelowHalf.SizeHighSpan
public import RangeLIS.CubeBlock.SizeSel
public import RangeLIS.CubeBlock.SizeSnap
public import RangeLIS.CubeBlock.SizeStrip

/-!
# The numbers of all legs on one side of a layer

`K8.Held B A m L`: all numbers of `L` are at most `B`, the sums in its stores of weighted cells at most `A`, and there are at most `m` sources. **For any sources and points**:

* `build_held`: for a new `L`, `A` is four times the number of its points.
* `toggle_held`: one point raises `A` by at most `4 B + 4 m + 4`, and `B` stays: one strip gets the point (`SizeStrip.lean`), the store of the present points gets one addition of 1 or -1, and each log four
  for each source that has a span.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K8

open WaveLIS DirectLIS CubeOuter RangeLIS RangeLIS.Steps K3

variable {A B : ℤ}

/-- The parts of the program. -/
abbrev real : Parts K4.Snap (K6.Strip CellSum) (K5.Sel SegMap) CellSum := ⟨domOps, snapOps, K5.selOps mapOps, stripOps domOps, waveOps⟩

/-- A strip with its cuts, selector and log. -/
structure Stage.Held (B A : ℤ) (g : Nums.StageS) : Prop where
  lo : Nums.cut B g.lo
  hi : Nums.cut B g.hi
  strip : K6.Held B A g.strip
  sel : K5.Held B g.sel
  log : Nums.cellSum B A g.log

/-- All legs. -/
structure Held (B A : ℤ) (m : ℕ) (L : Nums.LegS) : Prop where
  env : Nums.env B L.env
  live : Nums.cellSum B A L.live
  hi : Nums.cut B L.hi
  strip : K6.Held B A L.strip
  rest : ∀ g ∈ L.rest, Stage.Held B A g
  log : Nums.cellSum B A L.log
  few : L.env.src.length ≤ m

theorem Held.nums {m : ℕ} : ∀ {L : Nums.LegS}, Held B A m L → Nums.leg B A L
  | ⟨_, _, _, _, _, _⟩, h => ⟨h.env, h.live, h.hi, h.strip.1, fun g hg => match g, h.rest g hg with
    | ⟨_, _, _, _, _⟩, s => ⟨s.lo, s.hi, s.strip.1, s.sel.nums, s.log⟩, h.log⟩

theorem Stage.Held.mono {A' : ℤ} (hA : A ≤ A') {g : Nums.StageS} (h : Stage.Held B A g) : Stage.Held B A' g :=
  ⟨h.lo, h.hi, h.strip.mono le_rfl hA, h.sel, Nums.cellSum_mono le_rfl hA h.log⟩

theorem Held.mono {A' : ℤ} (hA : A ≤ A') {m : ℕ} {L : Nums.LegS} (h : Held B A m L) : Held B A' m L :=
  ⟨h.env, Nums.cellSum_mono le_rfl hA h.live, h.hi, h.strip.mono le_rfl hA, fun g hg => (h.rest g hg).mono hA, Nums.cellSum_mono le_rfl hA h.log, h.few⟩

/-! ### Logs -/

/-- Four additions. -/
theorem box_cells {d : CellSum} (hA : 0 ≤ A) (h : Nums.cellSum B A d) (i : ℕ) (a b : ℤ) {v : ℤ} (hv : |v| ≤ 1) : Nums.cellSum B (A + 4) (boxS real d i a b v).val := by
  have h1 := Nums.add_cells hA h (i - 1) (a - 1) v
  have h2 := Nums.add_cells (by positivity) h1 (i - 1) b (-v)
  have h3 := Nums.add_cells (by positivity) h2 i (a - 1) (-v)
  have h4 := Nums.add_cells (by positivity) h3 i b v
  refine Nums.cellSum_mono le_rfl ?_ h4
  rw [abs_neg]; omega

theorem log_cells {v : ℤ} (hv : |v| ≤ 1) : ∀ (o : List Span) (A : ℤ) (d : CellSum) (i : ℕ), 0 ≤ A → Nums.cellSum B A d → Nums.cellSum B (A + 4 * o.length) (eachS (fun d i a b => boxS real d i a b v) d i o).val
  | [], A, d, i, _, h => by simpa [eachS] using h
  | none :: o, A, d, i, hA, h => by
    simp only [eachS, val_bind]
    exact Nums.cellSum_mono le_rfl (by push_cast [List.length_cons]; omega) (log_cells hv o A d (i + 1) hA h)
  | some I :: o, A, d, i, hA, h => by
    simp only [eachS, val_bind]
    exact Nums.cellSum_mono le_rfl (by push_cast [List.length_cons]; omega) (log_cells hv o (A + 4) _ (i + 1) (by omega) (box_cells hA h i I.1 I.2 hv))

variable (E : Env K4.Snap)

/-- The scores change along the spans. -/
theorem lift_held {v : ℤ} (hv : |v| ≤ 1) : ∀ (o : List Span) (A : ℤ) (g : Nums.StageS) (i : ℕ), 0 ≤ A → Stage.Held B A g → Stage.Held B (A + 4 * o.length) (eachS (liftS real E v) g i o).val
  | [], A, g, i, _, h => by simpa [eachS] using h
  | none :: o, A, g, i, hA, h => by
    simp only [eachS, val_bind]
    exact (lift_held hv o A g (i + 1) hA h).mono (by push_cast [List.length_cons]; omega)
  | some I :: o, A, g, i, hA, h => by
    simp only [eachS, val_bind]
    refine (lift_held hv o (A + 4) _ (i + 1) (by omega) ?_).mono (by push_cast [List.length_cons]; omega)
    exact ⟨h.lo, h.hi, h.strip.mono le_rfl (by omega), K5.source_held h.sel _ _ _ _, box_cells hA h.log i I.1 I.2 hv⟩

/-! ### Stages -/

/-- What one point may add to a sum. -/
def step (B : ℤ) (m : ℕ) : ℤ := 4 * B + 4 * m + 4

section

variable {E} {m : ℕ} (hm : E.src.length ≤ m) (hA : 0 ≤ A)
include hm hA

omit hm in
theorem cross_held (up : Bool) {g : Nums.StageS} (h : Stage.Held B A g) {o : List Span} (ho : o.length ≤ m) : Stage.Held B (A + 4 * m) (crossS real E up g o).val.1 := by
  have l : A + 4 * (o.length : ℤ) ≤ A + 4 * m := by have : (o.length : ℤ) ≤ m := (by exact_mod_cast ho); omega
  simp only [crossS, val_bind, val_ite, val_pure]
  split_ifs
  · exact (lift_held E (by simp) o A g 0 hA h).mono l
  · exact (lift_held E (by simp) o A g 0 hA h).mono l

theorem carry_held (up : Bool) : ∀ (gs : List Nums.StageS) (o : List Span), (∀ g ∈ gs, Stage.Held B A g) → o.length ≤ m → ∀ g ∈ (carryS real E up gs o).val.1, Stage.Held B (A + 4 * m) g
  | [], o, _, _, g, hg => by simp [carryS] at hg
  | x :: gs, o, h, ho, g, hg => by
    simp only [carryS, val_bind, val_pure] at hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact cross_held hA up (h x List.mem_cons_self) ho
    · exact carry_held up gs _ (fun y hy => h y (List.mem_cons_of_mem _ hy)) ((cross_length real E up x o).trans hm) g hg

omit hm in
theorem edit_held (up : Bool) (z : Point) {g : Nums.StageS} (h : Stage.Held B A g) : Stage.Held B (A + (4 * B + 4)) (editS real E up z g).val.1 := by
  have b : 0 ≤ B := le_trans (by have := h.sel.1.x; have := abs_nonneg g.sel.base.X; omega) le_rfl
  have key : ∀ (o : Eyes) (mv : List (ℤ × ℤ × ℤ)) (box : Cells), Stage.Held B (A + (4 * B + 4)) { g with strip := ((stripOps domOps).toggle g.strip z).val.1, sel := (K5.stripS mapOps o g.sel z mv box).val } := fun o mv box =>
    ⟨h.lo, h.hi, K6.toggle_held hA h.strip z, K5.strip_held h.sel o z mv box, Nums.cellSum_mono le_rfl (by omega) h.log⟩
  simp only [editS, val_bind, val_ite, val_pure]
  split_ifs <;> exact key _ _ _

/-- The stage of the point and all later ones. -/
theorem enter_held (hB : 0 ≤ B) (up : Bool) (z : Point) : ∀ (gs : List Nums.StageS), (∀ g ∈ gs, Stage.Held B A g) → ∀ g ∈ (enterS real E up z gs).val.1, Stage.Held B (A + step B m) g
  | [], _, g, hg => by simp [enterS] at hg
  | x :: gs, h, g, hg => by
    have m0 : (0 : ℤ) ≤ m := Nat.cast_nonneg m
    simp only [enterS, val_bind, val_ite, val_pure] at hg
    split_ifs at hg
    · rcases List.mem_cons.1 hg with rfl | hg
      · exact (h _ List.mem_cons_self).mono (by unfold step; omega)
      · exact enter_held hB up z gs (fun y hy => h y (List.mem_cons_of_mem _ hy)) g hg
    · rcases List.mem_cons.1 hg with rfl | hg
      · exact (edit_held hA up z (h x List.mem_cons_self)).mono (by unfold step; omega)
      · exact (carry_held hm hA up gs _ (fun y hy => h y (List.mem_cons_of_mem _ hy)) ((strip_length E K9.parts_even up z x).trans_le hm) g hg).mono (by unfold step; omega)

omit hm hA in
/-- **A point comes or goes**, any point. -/
theorem toggle_held (hA : 0 ≤ A) (hB : 0 ≤ B) {L : Nums.LegS} (h : Held B A m L) (z : Point) : Held B (A + step B m) m (toggleS real L z).val.1 := by
  have m0 : (0 : ℤ) ≤ m := Nat.cast_nonneg m
  obtain ⟨le, lo⟩ := toggle_length K9.parts_even L z
  have sgn : ∀ b : Bool, |(if b then 1 else -1 : ℤ)| ≤ 1 := by decide
  have out : (stripsS real (isNewS real L.live z).val z L).val.2.2.length ≤ m := by
    refine le_trans ?_ h.few
    simpa only [toggleS, val_bind, val_pure, val_mapL, List.length_map] using lo
  have st : K6.Held B (A + step B m) (stripsS real (isNewS real L.live z).val z L).val.1 ∧ ∀ g ∈ (stripsS real (isNewS real L.live z).val z L).val.2.1, Stage.Held B (A + step B m) g := by
    simp only [stripsS, val_bind, val_ite, val_pure]
    split_ifs
    · exact ⟨h.strip.mono le_rfl (by unfold step; omega), enter_held h.few hA hB _ z _ h.rest⟩
    · refine ⟨?_, fun g hg => (carry_held h.few hA _ _ _ h.rest ((head_length L.env _ z L.strip).trans_le h.few) g hg).mono (by unfold step; omega)⟩
      simp only [headS, val_bind, val_pure]
      exact (K6.toggle_held hA h.strip z).mono le_rfl (by unfold step; omega)
  simp only [toggleS, val_bind, val_pure]
  refine ⟨h.env, ?_, h.hi, st.1, st.2, ?_, h.few⟩
  · exact Nums.cellSum_mono le_rfl (by have := sgn (isNewS real L.live z).val; unfold step; omega) (Nums.add_cells hA h.live z.1 z.2 _)
  · refine Nums.cellSum_mono le_rfl ?_ (log_cells (sgn _) _ A L.log 0 hA h.log)
    have : ((stripsS real (isNewS real L.live z).val z L).val.2.2.length : ℤ) ≤ m := by exact_mod_cast out
    unfold step; omega

end

/-! ### Build -/

/-- The corners have the coordinates of the sources, plus one. -/
theorem corners_nums {C : ℤ} (hC : C + 1 ≤ B) (h1 : 1 ≤ B) : ∀ (ps : List Point) (y : ℤ) (acc : List Point), |y| ≤ C → (∀ p ∈ ps, Nums.pt C p) → (∀ p ∈ acc, Nums.pt B p) → ∀ p ∈ (cornersS ps y acc).val, Nums.pt B p
  | [], y, acc, hy, _, ha, p, hp => by
    simp only [cornersS, val_bind, val_pure] at hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨by simpa using h1, (abs_add_le y 1).trans (by rw [abs_one]; omega)⟩
    · exact ha p hp
  | q :: ps, y, acc, hy, hs, ha, p, hp => by
    simp only [cornersS, val_bind] at hp
    have hq := hs q List.mem_cons_self
    refine corners_nums hC h1 ps q.2 _ hq.2 (fun p hp => hs p (List.mem_cons_of_mem _ hp)) (fun p hp => ?_) p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨(abs_add_le q.1 1).trans (by rw [abs_one]; have := hq.1; omega), (abs_add_le y 1).trans (by rw [abs_one]; omega)⟩
    · exact ha p hp

theorem getD_put {α : Type} (R : Array α) (j a : ℕ) (x d : α) : (R.setIfInBounds j x).getD a d = if a = j ∧ j < R.size then x else R.getD a d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : j = a
  · subst h
    by_cases h' : j < R.size <;> simp [h']
  · simp [h, Ne.symm h]

/-- Each piece is a part of the points. -/
theorem fill_part (T : ℕ) : ∀ (l : List Ranked) (R : Array (List Ranked)) (k : ℕ) (P : Ranked → Prop), (∀ r ∈ l, P r) → (∀ a, (R.getD a []).length ≤ k ∧ ∀ r ∈ R.getD a [], P r) →
    ∀ a, ((fillS T l R).val.getD a []).length ≤ k + l.length ∧ ∀ r ∈ (fillS T l R).val.getD a [], P r
  | [], R, k, P, _, h, a => by simpa [fillS] using h a
  | x :: l, R, k, P, hl, h, a => by
    have ih := fill_part T l R k P (fun r hr => hl r (List.mem_cons_of_mem _ hr)) h
    simp only [fillS, val_bind, val_writeA, getD_put]
    split_ifs
    · refine ⟨by have := (ih (x.1 / T)).1; simp only [List.length_cons]; omega, fun r hr => ?_⟩
      rcases List.mem_cons.1 hr with rfl | hr
      · exact hl _ List.mem_cons_self
      · exact (ih _).2 r hr
    · exact ⟨(ih a).1.trans (by simp only [List.length_cons]; omega), (ih a).2⟩

theorem pieces_part (n T : ℕ) (Z : List Point) (a : ℕ) : ((piecesS real n T Z).val.2.getD a []).length ≤ Z.length ∧ ∀ r ∈ (piecesS real n T Z).val.2.getD a [], r.2 ∈ Z := by
  simp only [piecesS, val_bind, val_pure]
  have := fill_part T (traverseL (fun z => (do
    let r ← (real).snap.read ((real).snap.build n [(0, 0)] Z).val 0 (z.1 - 1, z.2 - 1)
    return (r.toNat, z) : Steps Ranked)) Z).val (List.replicate ((topS (traverseL (fun z => (do
    let r ← (real).snap.read ((real).snap.build n [(0, 0)] Z).val 0 (z.1 - 1, z.2 - 1)
    return (r.toNat, z) : Steps Ranked)) Z).val).val / T + 1) []).toArray 0 (fun r => r.2 ∈ Z) (fun r hr => ?_) (fun a => ?_) a
  · refine ⟨this.1.trans ?_, this.2⟩
    rw [val_traverseL, List.length_map, Nat.zero_add]
  · rw [val_traverseL] at hr
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
    exact hz
  · rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_replicate]
    split_ifs <;> simp

theorem live_cells : ∀ (Z : List Point) (A : ℤ) (d : CellSum), 0 ≤ A → Nums.cellSum B A d → Nums.cellSum B (A + Z.length) (liveS real Z d).val
  | [], A, d, _, h => by simpa [liveS] using h
  | z :: Z, A, d, hA, h => by
    simp only [liveS, val_bind]
    exact Nums.cellSum_mono le_rfl (by push_cast [List.length_cons]; rw [abs_one]; omega) (live_cells Z _ _ (by positivity) (Nums.add_cells hA h z.1 z.2 1))

theorem cornersS_length : ∀ (ps : List Point) (y : ℤ) (acc : List Point), (cornersS ps y acc).val.length = ps.length + 1 + acc.length
  | [], y, acc => by simp only [cornersS, val_bind, val_pure, List.length_cons, List.length_nil]; omega
  | p :: ps, y, acc => by simp only [cornersS, val_bind, cornersS_length ps, List.length_cons]; omega

/-- The cut below a piece. -/
theorem layer_cut (T : ℕ) (R : Array (List Ranked)) (a : ℕ) (h1 : ((R.getD a []).length : ℤ) ≤ B) (h2 : ∀ r ∈ R.getD a [], Nums.pt B r.2) : Nums.cut B (layerS T R a).val := by
  simp only [layerS, val_bind, val_filterL, val_mapL, val_toArrayL]
  refine ⟨le_trans ?_ h1, fun v hv => ?_⟩
  · rw [List.size_toArray, List.length_map]; exact_mod_cast List.length_filter_le _ _
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_toArray.1 hv)
    exact h2 r (List.mem_filter.1 hr).1

/-- What the build gets. -/
structure Args (B : ℤ) (m n : ℕ) (X Y : ℤ) (src : List Point) : Prop where
  num : (n : ℤ) ≤ B
  wide : Nums.Wide B n
  wide' : Nums.Wide B (n + 1)
  x : |X| + 1 ≤ B
  y : |Y| + 1 ≤ B
  room : 2 * max (X + Y) src.length + 3 ≤ B
  few : (m : ℤ) ≤ B
  src : ∀ p ∈ src, Nums.pt B p

section
variable {m n T : ℕ} {X Y : ℤ} {src : List Point} (h : Args B m n X Y src)
include h

theorem Args.eye {a : Cut} (ha : Nums.cut B a) : Nums.eye B (cutS X Y a) := .inr (.inr ⟨X, Y, a, by have := h.x; omega, by have := h.y; omega, ha, rfl⟩)

theorem stages_held {R : Array (List Ranked)} {S : K4.Snap} (hR : ∀ a, (R.getD a []).length ≤ m ∧ ∀ r ∈ R.getD a [], Nums.pt B r.2) :
    ∀ (c a : ℕ) (lo : Cut), Nums.cut B lo → ∀ g ∈ (stagesS real ⟨n, X, Y, src, S⟩ T R c a lo).val, Stage.Held B (4 * m) g
  | 0, a, lo, _, g, hg => by simp [stagesS] at hg
  | c + 1, a, lo, hlo, g, hg => by
    have hh : Nums.cut B (layerS T R (a + 1)).val := layer_cut T R (a + 1) (le_trans (by exact_mod_cast (hR (a + 1)).1) h.few) (hR (a + 1)).2
    simp only [stagesS, val_bind, val_pure] at hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact ⟨hlo, hh, K6.build_held h.num h.wide (by have := h.x; omega) (by have := h.y; omega) (h.eye hlo) (h.eye hh) (by rw [val_mapL, List.length_map]; exact (hR a).1),
        K5.build_held _ _ _ h.x h.y h.room h.src, Nums.cellSum_mono le_rfl (by positivity) (Nums.empty_cells (A := 0) h.wide')⟩
    · exact stages_held hR c (a + 1) _ hh g hg

end

/-- **All legs, new**, for any sources and points. -/
theorem build_held {m n : ℕ} (T : ℕ) {X Y C : ℤ} (cut : ℤ → Steps ℤ) {src Z : List Point} (hn : (n : ℤ) ≤ C) (hX : |X| ≤ C) (hY : |Y| ≤ C) (hp : ∀ p ∈ src ++ Z, Nums.pt C p) (hs : src.length ≤ m) (hZ : Z.length ≤ m)
    (h1 : 4 * C + 2 * m + 8 ≤ B) (h2 : ((3 * m * (n + 2) : ℕ) : ℤ) ≤ B) : Held B (4 * m) m (buildS real n T X Y cut src Z).val := by
  have hs' : (src.length : ℤ) ≤ m := by exact_mod_cast hs
  have hZ' : (Z.length : ℤ) ≤ m := by exact_mod_cast hZ
  have C0 := (abs_nonneg X).trans hX
  have xs := le_abs_self X
  have ys := le_abs_self Y
  have CB : C ≤ B := by omega
  have args : Args B m n X Y src := ⟨by omega, Nums.wide_of (by omega), Nums.wide_of (by push_cast; omega), by omega, by omega, by omega, by omega, fun p h => Nums.pt_mono CB (hp p (List.mem_append_left _ h))⟩
  have hR : ∀ a, ((piecesS real n T Z).val.2.getD a []).length ≤ m ∧ ∀ r ∈ (piecesS real n T Z).val.2.getD a [], Nums.pt B r.2 := fun a =>
    ⟨(pieces_part n T Z a).1.trans hZ, fun r hr => Nums.pt_mono CB (hp _ (List.mem_append_right _ ((pieces_part n T Z a).2 r hr)))⟩
  have hh : ∀ a, Nums.cut B (layerS T (piecesS real n T Z).val.2 a).val := fun a => layer_cut T _ a (le_trans (by exact_mod_cast (hR a).1) (show (m : ℤ) ≤ B by omega)) (hR a).2
  have hlo : Nums.cut B (cornersS src 0 []).val.toArray := ⟨by rw [List.size_toArray, cornersS_length]; push_cast; simp only [List.length_nil]; omega, fun v hv =>
    corners_nums (C := C) (by omega) (by omega) src 0 [] (by simpa using C0) (fun p h => hp p (List.mem_append_left _ h)) (fun p h => by simp at h) v (by simpa using hv)⟩
  simp only [buildS, val_bind, val_pure, val_toArrayL]
  refine ⟨⟨args.num, by omega, by omega, args.src, K4.build_nums hn hp (by omega) (le_trans ?_ h2)⟩, ?_, hh 1, ?_, stages_held args hR _ _ _ (hh 1), Nums.cellSum_mono le_rfl (by positivity) (Nums.empty_cells (A := 0) args.wide'), hs⟩
  · exact_mod_cast Nat.mul_le_mul_right (n + 2) (by omega)
  · exact Nums.cellSum_mono le_rfl (by omega) (live_cells Z 0 _ le_rfl (Nums.empty_cells args.wide'))
  · exact K6.build_held args.num args.wide (by omega) (by omega) (args.eye hlo) (args.eye (hh 1)) (by rw [val_mapL, List.length_map]; exact (hR 0).1)

end DynLIS.CubeBlock.K8
