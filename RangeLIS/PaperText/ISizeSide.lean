import RangeLIS.PaperText.NSide
import RangeLIS.CubeBlock.SizeLegs

/-!
# The size of the numbers in one side of a layer, for the programs of the text (`legsT`, `NSide.lean`)

The state is that of the library (`K8.Leg`), so the condition is the library's `K8.Held B A m L`: all numbers are at most `B`, the sums in the stores of weighted cells at most `A`, and there are at most `m` sources.

* `newT_held`: a new structure; `A` is four times the number of its points.
* `toggleT_held`: one point, at any place, raises `A` by at most `K8.step B m`; `B` stays.
* `toggleT_length`: at most one interval for each source is reported, and the sources stay.
* `newT_reads`: the values of a new structure, for any arguments.

The bounds are those of the library (`SizeLegs.lean`).  New are the build of a selector with one array of the sources (`makeT`), the strips of the build (`stagesT`) and the strip of the point (`firstT`, `laterT`).
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS RangeLIS.Steps WaveLIS DynLIS.CubeOuter DynLIS.CubeBlock DynLIS.CubeBlock.K3 DynLIS.CubeBlock.K8
open RangeLIS.PaperText.Cube (legsT)
open RangeLIS.PaperText.Cube.Layer
open DirectLIS (Grid)

variable {A B : ℤ}

/-! ### Lengths -/

theorem eachT_length (X Y t₀ t₁ : ℤ) (z : Point) (pr : ℕ → Point → ℤ → ℤ → ℤ → Steps (Option ℤ)) (look : ℤ → Steps K7.Guide) :
    ∀ (ps : List Point) (i : ℕ), (Cube.Layer.eachT X Y t₀ t₁ z pr look i ps).val.length = ps.length
  | [], _ => rfl
  | p :: ps, i => by
    simp only [Cube.Layer.eachT, val_bind, val_pure, List.length_cons, eachT_length X Y t₀ t₁ z pr look ps (i + 1)]

theorem editT_length (X Y : ℤ) (z : Point) (pr : ℕ → Point → ℤ → ℤ → ℤ → Steps (Option ℤ)) (src : List Point) (q : ℤ → Steps ℤ) (mv : List (ℤ × ℤ × ℤ)) :
    (Cube.Layer.editT X Y z pr src q mv).val.length = src.length := by
  simp only [Cube.Layer.editT, val_bind]; exact eachT_length ..

variable (E : Env K4.Snap)

theorem firstT_length (up : Bool) (z : Point) (hi : Cut) (s : K6.Strip CellSum) : (firstT real E up z hi s).val.2.length = E.src.length := by
  simp only [firstT, val_bind, val_ite]
  split_ifs <;> simp only [val_pure, editT_length]

theorem laterT_length (up : Bool) (z : Point) (g : Nums.StageS) : (laterT real E up z g).val.2.length = E.src.length := by
  simp only [laterT, val_bind, val_ite]
  split_ifs <;> simp only [val_pure, editT_length]

theorem enterT_length (up : Bool) (z : Point) : ∀ gs : List Nums.StageS, (enterT real E up z gs).val.2.length ≤ E.src.length
  | [] => by simp [enterT]
  | g :: gs => by
    simp only [enterT, val_bind, val_ite]
    split_ifs
    · exact enterT_length up z gs
    · exact carry_length real E up gs _ (laterT_length E up z g).le

/-- **One event**: the sources stay, and there is at most one interval for each source. -/
theorem toggleT_length (L : Nums.LegS) (z : Point) : (toggleT real L z).val.1.env = L.env ∧ (toggleT real L z).val.2.length ≤ L.env.src.length := by
  simp only [toggleT, val_bind, val_pure, val_mapL, List.length_map]
  refine ⟨trivial, ?_⟩
  simp only [stripsT, val_bind, val_ite]
  split_ifs
  · exact enterT_length _ _ _ _
  · exact carry_length real _ _ _ _ (firstT_length _ _ _ _ _).le

/-! ### An event -/

/-- The strip of the point, not the first one. -/
theorem laterT_held (hA : 0 ≤ A) (up : Bool) (z : Point) {g : Nums.StageS} (h : Stage.Held B A g) : Stage.Held B (A + (4 * B + 4)) (laterT real E up z g).val.1 := by
  have b : 0 ≤ B := le_trans (by have := h.sel.1.x; have := abs_nonneg g.sel.base.X; omega) le_rfl
  have key : ∀ (o : Eyes) (mv : List (ℤ × ℤ × ℤ)) (box : Cells), Stage.Held B (A + (4 * B + 4)) { g with strip := ((stripOps domOps).toggle g.strip z).val.1, sel := (K5.stripS mapOps o g.sel z mv box).val } := fun o mv box =>
    ⟨h.lo, h.hi, K6.toggle_held hA h.strip z, K5.strip_held h.sel o z mv box, Nums.cellSum_mono le_rfl (by omega) h.log⟩
  simp only [laterT, val_bind, val_ite, val_pure]
  split_ifs <;> exact key _ _ _

variable {E} {m : ℕ}

theorem enterT_held (hm : E.src.length ≤ m) (hA : 0 ≤ A) (hB : 0 ≤ B) (up : Bool) (z : Point) :
    ∀ (gs : List Nums.StageS), (∀ g ∈ gs, Stage.Held B A g) → ∀ g ∈ (enterT real E up z gs).val.1, Stage.Held B (A + step B m) g
  | [], _, g, hg => by simp [enterT] at hg
  | x :: gs, h, g, hg => by
    have m0 : (0 : ℤ) ≤ m := Nat.cast_nonneg m
    simp only [enterT, val_bind, val_ite, val_pure] at hg
    split_ifs at hg
    · rcases List.mem_cons.1 hg with rfl | hg
      · exact (h _ List.mem_cons_self).mono (by unfold step; omega)
      · exact enterT_held hm hA hB up z gs (fun y hy => h y (List.mem_cons_of_mem _ hy)) g hg
    · rcases List.mem_cons.1 hg with rfl | hg
      · exact (laterT_held E hA up z (h x List.mem_cons_self)).mono (by unfold step; omega)
      · exact (carry_held hm hA up gs _ (fun y hy => h y (List.mem_cons_of_mem _ hy)) ((laterT_length E up z x).trans_le hm) g hg).mono (by unfold step; omega)

/-- **A point appears or disappears**, any point. -/
theorem toggleT_held (hA : 0 ≤ A) (hB : 0 ≤ B) {L : Nums.LegS} (h : Held B A m L) (z : Point) : Held B (A + step B m) m (toggleT real L z).val.1 := by
  have m0 : (0 : ℤ) ≤ m := Nat.cast_nonneg m
  obtain ⟨le, lo⟩ := toggleT_length L z
  have sgn : ∀ b : Bool, |(if b then 1 else -1 : ℤ)| ≤ 1 := by decide
  have out : (stripsT real (isNewS real L.live z).val z L).val.2.2.length ≤ m := by
    refine le_trans ?_ h.few
    simpa only [toggleT, val_bind, val_pure, val_mapL, List.length_map] using lo
  have st : K6.Held B (A + step B m) (stripsT real (isNewS real L.live z).val z L).val.1 ∧ ∀ g ∈ (stripsT real (isNewS real L.live z).val z L).val.2.1, Stage.Held B (A + step B m) g := by
    simp only [stripsT, val_bind, val_ite, val_pure]
    split_ifs
    · exact ⟨h.strip.mono le_rfl (by unfold step; omega), enterT_held h.few hA hB _ z _ h.rest⟩
    · refine ⟨?_, fun g hg => (carry_held h.few hA _ _ _ h.rest ((firstT_length L.env _ z L.hi L.strip).trans_le h.few) g hg).mono (by unfold step; omega)⟩
      have t := (K6.toggle_held hA h.strip z).mono (B' := B) le_rfl (show A + (4 * B + 4) ≤ A + step B m by unfold step; omega)
      simp only [firstT, val_bind, val_ite]
      split_ifs <;> exact t
  simp only [toggleT, val_bind, val_pure]
  refine ⟨h.env, ?_, h.hi, st.1, st.2, ?_, h.few⟩
  · exact Nums.cellSum_mono le_rfl (by have := sgn (isNewS real L.live z).val; unfold step; omega) (Nums.add_cells hA h.live z.1 z.2 _)
  · refine Nums.cellSum_mono le_rfl ?_ (log_cells (sgn _) _ A L.log 0 hA h.log)
    have : ((stripsT real (isNewS real L.live z).val z L).val.2.2.length : ℤ) ≤ m := by exact_mod_cast out
    unfold step; omega

/-! ### The build -/

/-- **A new selector**, with the array of the sources given. -/
theorem makeT_held {X Y : ℤ} (o : Eyes) (src : List Point) (cs : Cells) (hX : |X| + 1 ≤ B) (hY : |Y| + 1 ≤ B) (hw : 2 * max (X + Y) src.length + 3 ≤ B) (hs : ∀ p ∈ src, Nums.pt B p) :
    K5.Held B (makeT mapOps src.toArray X Y o cs).val := by
  have hg : (⟨X, Y, max (X + Y).toNat src.toArray.size, src.toArray⟩ : K5.Base).Fits B :=
    ⟨hX, hY, by dsimp only; rw [List.size_toArray]; omega, Nums.wide_of (by dsimp only; rw [List.size_toArray]; omega), by rw [List.size_toArray]; omega, fun p hp => hs p (by simpa using hp)⟩
  simp only [makeT, val_bind, val_ite]
  split_ifs
  · exact ⟨hg, trivial⟩
  · exact ⟨hg, K5.bld_nums o hg _ _ _ _ le_rfl⟩

theorem stagesT_held {n T : ℕ} {X Y : ℤ} {src : List Point} (h : Args B m n X Y src) {R : Array (List Ranked)} {S : K4.Snap} (hR : ∀ a, (R.getD a []).length ≤ m ∧ ∀ r ∈ R.getD a [], Nums.pt B r.2) :
    ∀ (c a : ℕ) (lo : Cut), Nums.cut B lo → ∀ g ∈ (stagesT real ⟨n, X, Y, src, S⟩ (makeT mapOps) T R src.toArray c a lo).val, Stage.Held B (4 * m) g
  | 0, a, lo, _, g, hg => by simp [stagesT] at hg
  | c + 1, a, lo, hlo, g, hg => by
    have hh : Nums.cut B (layerS T R (a + 1)).val := layer_cut T R (a + 1) (le_trans (by exact_mod_cast (hR (a + 1)).1) h.few) (hR (a + 1)).2
    simp only [stagesT, val_bind, val_pure] at hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact ⟨hlo, hh, K6.build_held h.num h.wide (by have := h.x; omega) (by have := h.y; omega) (h.eye hlo) (h.eye hh) (by rw [val_mapL, List.length_map]; exact (hR a).1),
        makeT_held _ _ _ h.x h.y h.room h.src, Nums.cellSum_mono le_rfl (by positivity) (Nums.empty_cells (A := 0) h.wide')⟩
    · exact stagesT_held h hR c (a + 1) _ hh g hg

/-- **A new structure**, for any sources and points. -/
theorem newT_held {n : ℕ} (T : ℕ) {X Y C : ℤ} (cut : ℤ → Steps ℤ) {src Z : List Point} (hn : (n : ℤ) ≤ C) (hX : |X| ≤ C) (hY : |Y| ≤ C) (hp : ∀ p ∈ src ++ Z, Nums.pt C p) (hs : src.length ≤ m) (hZ : Z.length ≤ m)
    (h1 : 4 * C + 2 * m + 8 ≤ B) (h2 : ((3 * m * (n + 2) : ℕ) : ℤ) ≤ B) : Held B (4 * m) m (buildT real (makeT mapOps) n T X Y cut src Z).val := by
  have hs' : (src.length : ℤ) ≤ m := by exact_mod_cast hs
  have hZ' : (Z.length : ℤ) ≤ m := by exact_mod_cast hZ
  have C0 := (abs_nonneg X).trans hX
  have xs := le_abs_self X
  have ys := le_abs_self Y
  have CB : C ≤ B := by omega
  have args : Args B m n X Y src := ⟨by omega, Nums.wide_of (by omega), Nums.wide_of (by push_cast; omega), by omega, by omega, by omega, by omega, fun p h => Nums.pt_mono CB (hp p (List.mem_append_left _ h))⟩
  have hR : ∀ a, ((piecesT real n T Z).val.2.getD a []).length ≤ m ∧ ∀ r ∈ (piecesT real n T Z).val.2.getD a [], Nums.pt B r.2 := fun a => by
    rw [(piecesT_same real n T Z).2.1 a]
    exact ⟨(pieces_part n T Z a).1.trans hZ, fun r hr => Nums.pt_mono CB (hp _ (List.mem_append_right _ ((pieces_part n T Z a).2 r hr)))⟩
  have hh : ∀ a, Nums.cut B (layerS T (piecesT real n T Z).val.2 a).val := fun a => layer_cut T _ a (le_trans (by exact_mod_cast (hR a).1) (show (m : ℤ) ≤ B by omega)) (hR a).2
  have hlo : Nums.cut B (cornersS src 0 []).val.toArray := ⟨by rw [List.size_toArray, cornersS_length]; push_cast; simp only [List.length_nil]; omega, fun v hv =>
    corners_nums (C := C) (by omega) (by omega) src 0 [] (by simpa using C0) (fun p h => hp p (List.mem_append_left _ h)) (fun p h => by simp at h) v (by simpa using hv)⟩
  simp only [buildT, val_bind, val_pure, val_toArrayL]
  refine ⟨⟨args.num, by omega, by omega, args.src, K4.build_nums hn hp (by omega) (le_trans ?_ h2)⟩, ?_, hh 1, ?_, stagesT_held args hR _ _ _ (hh 1), Nums.cellSum_mono le_rfl (by positivity) (Nums.empty_cells (A := 0) args.wide'), hs⟩
  · exact_mod_cast Nat.mul_le_mul_right (n + 2) (by omega)
  · exact Nums.cellSum_mono le_rfl (by omega) (live_cells Z 0 _ le_rfl (Nums.empty_cells args.wide'))
  · exact K6.build_held args.num args.wide (by omega) (by omega) (args.eye hlo) (args.eye (hh 1)) (by rw [val_mapL, List.length_map]; exact (hR 0).1)

/-- **The values of a new structure**, for any arguments: they are read from the static scores. -/
theorem newT_reads (n T : ℕ) (X Y : ℤ) (cut : ℤ → Steps ℤ) (src Z : List Point) (i : ℕ) (j : ℤ) :
    |(legsT.read (legsT.build n T X Y cut src Z).val i j).val| ≤ (src.length + 2 * Z.length) * (n + 2) := by
  have e : (legsT.read (legsT.build n T X Y cut src Z).val i j).val = (sideOps.read (sideOps.build n T X Y cut src Z).val i j).val := rfl
  rw [e]; exact K9.side_reads n T X Y cut src Z i j

end RangeLIS.PaperText.Below
