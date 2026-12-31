import RangeLIS.Machine.BlocksSafeLegsBuild
import RangeLIS.Machine.BlocksSafeFrame

/-!
# The numbers of an operation fit: a leg index

`P` bounds the coordinates, `n + 1` and the width of the strip; there are at most `m` points and at most `m` marks. All numbers in the index are at most `B = K9.cap P m`, the sums after `k` events at most `K9.grown P m k`
(`K9.Leg` in `SizeFace.lean`). `Room σ (K9.cap P m) (K9.grown P m k)` is the only hypothesis on the machine. For any points and marks up to `P`, in any order, also on a bad tape:

* **`leg_build`**: a new index. The hypotheses are those of `K9.leg_new`, and `T ≤ K9.cap P m`.
* **`leg_front`, `leg_back`**: reading, for any threshold. **`leg_near`**: the bound of the answer, for all arguments.
* **`leg_event`**: a point comes or goes. **`leg_event_near`**: how many bands and intervals it returns, and their numbers.

They do not say that the caller has `K9.Leg` at the moment of the call; that is `leg_new`, `leg_change`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS C.DynLIS.CubeBlock RangeLIS.Steps
open DynLIS.CubeBlock.K9 (cap grown edge cap_room size_edge)

variable {σ : Setting} {A B D P : ℤ} {m n k T : ℕ} {l r : ℤ} {F : DynLIS.CubeBlock.K9.Frame}

/-! ### The loops -/

theorem side_safe (R : Room σ B A) {a : Array Point} (h : (a.size : ℤ) ≤ B) (z : Point) : K9.sideS.Safe σ a z := by
  have := R.lin; have := far_top σ; have := R.one
  exact ⟨by far, first_safe (B := B) (by omega) (by rw [abs_zero]; omega) (abs_le.2 (by omega)) fun _ _ _ => trivial⟩

theorem split_safe (R : Room σ B A) (G : FrameIn σ P F) {a : Array Point} (h : (a.size : ℤ) ≤ B) {Z acc : List Point} (hZ : ∀ z ∈ Z, Nums.pt P z) : K9.splitS.Safe σ F a Z acc := by
  refine ⟨fun F' a' Z _ => F' = F ∧ (a'.size : ℤ) ≤ B ∧ ∀ z ∈ Z, Nums.pt P z, ⟨rfl, h, hZ⟩, ?_⟩
  rintro _ a Z acc ⟨rfl, h, hZ⟩
  have f := G.far
  have key : ∀ (z : Point) (xs : List Point), Z = z :: xs → Nums.pt P z ∧ ∀ y ∈ xs, Nums.pt P y := by
    rintro z xs rfl; exact ⟨hZ z List.mem_cons_self, fun y hy => hZ y (List.mem_cons_of_mem _ hy)⟩
  exact ⟨fun z _ _ => side_safe R h z, fun z xs e => ⟨rfl, h, (key z xs e).2⟩, fun z xs e => G.point_safe (key z xs e).1, fun z xs e _ _ _ => ⟨rfl, h, (key z xs e).2⟩, fun z xs e _ _ _ => G.point_safe (key z xs e).1,
    fun z xs e _ _ _ => (G.turn_safe (Nums.pt_mono (by have := sq_nonneg P; omega) (G.point_near (key z xs e).1).1)).1⟩

theorem back_safe (G : FrameIn σ P F) {ps acc : List Point} (hp : ∀ p ∈ ps, Nums.pt P p) : K9.backS.Safe σ F ps acc := by
  refine ⟨fun F' ps _ => F' = F ∧ ∀ p ∈ ps, Nums.pt P p, ⟨rfl, hp⟩, ?_⟩
  rintro _ ps acc ⟨rfl, hp⟩
  have f := G.far
  have key : ∀ (z : Point) (xs : List Point), ps = z :: xs → Nums.pt P z ∧ ∀ y ∈ xs, Nums.pt P y := by
    rintro z xs rfl; exact ⟨hp z List.mem_cons_self, fun y hy => hp y (List.mem_cons_of_mem _ hy)⟩
  exact ⟨fun z xs e => ⟨rfl, (key z xs e).2⟩, fun z xs e => G.pivot_safe (key z xs e).1, fun z xs e => (G.turn_safe (Nums.pt_mono (by have := sq_nonneg P; omega) (G.point_near (key z xs e).1).2)).2⟩

/-- The cut through the marks, and the turned one, for all arguments up to `Far σ`. `s` may be larger here, because the turned cut asks at `Y - X - s`. -/
theorem roof_safe (G : FrameIn σ P F) {s : ℤ} (hs : |s| ≤ 2 * Far σ) {ps : List Point} (hp : ∀ p ∈ ps, Nums.pt (22 * P ^ 2) p) : K9.roofS.Safe σ F s ps := by
  refine ⟨fun F' s ps => F' = F ∧ |s| ≤ 2 * Far σ ∧ ∀ p ∈ ps, Nums.pt (22 * P ^ 2) p, ⟨rfl, hs, hp⟩, ?_⟩
  rintro _ s ps ⟨rfl, hs, hp⟩
  have f := G.far; have := far_top σ; have := far_pos (σ := σ); have y := abs_le.1 G.Y_near; have := G.sq; have s' := abs_le.1 hs
  refine ⟨fun _ => G.X_safe, fun _ => G.Y_safe, fun _ => by far, ?_, ?_⟩
  · rintro p xs rfl; exact ⟨rfl, hs, fun q hq => hp q (List.mem_cons_of_mem _ hq)⟩
  · rintro p xs rfl; have := abs_le.1 (hp p List.mem_cons_self).2; far

theorem roof_near (F : DynLIS.CubeBlock.K9.Frame) (s : ℤ) : ∀ ps : List Point, (∀ p ∈ ps, |p.1| ≤ D ∧ |p.2| ≤ D) → |F.X| ≤ D → |F.Y| ≤ D → |(DynLIS.CubeBlock.K9.roofS F s ps).val| ≤ D + |s|
  | [], _, hX, hY => by
    have := abs_le.1 hX; have := abs_le.1 hY; have := abs_le.1 (le_refl |s|)
    simp only [DynLIS.CubeBlock.K9.roofS, val_bind, val_pure]; rw [abs_le]; omega
  | p :: ps, h, hX, hY => by
    have ih := abs_le.1 (roof_near F s ps (fun q hq => h q (List.mem_cons_of_mem _ hq)) hX hY)
    have := abs_le.1 (h p List.mem_cons_self).1; have := abs_le.1 (h p List.mem_cons_self).2; have := abs_le.1 (le_refl |s|)
    simp only [DynLIS.CubeBlock.K9.roofS, val_bind, val_pure]; rw [abs_le]; omega

theorem turned_safe (G : FrameIn σ P F) {s : ℤ} (hs : |s| ≤ Far σ) {ps : List Point} (hp : ∀ p ∈ ps, Nums.pt (22 * P ^ 2) p) : K9.turnS.Safe σ F ps s := by
  have f := G.far; have := far_top σ; have := far_pos (σ := σ); have y := abs_le.1 G.Y_near; have x := abs_le.1 G.X_near; have := G.sq; have := G.one; have s' := abs_le.1 hs
  have a : |F.Y - F.X - s| ≤ 2 * Far σ := abs_le.2 (by omega)
  refine ⟨G.Y_safe, G.X_safe, by far, by far, roof_safe G a hp, G.X_safe, ?_⟩
  rintro x hx
  have b := roof_near (D := 22 * P ^ 2) F (F.Y - F.X - s) ps hp (G.X_near.trans (by omega)) (G.Y_near.trans (by omega))
  have c : |x| ≤ 5 * Far σ := by
    rw [hx]
    simp only [DynLIS.CubeBlock.K9.cutS, val_bind, val_pure]
    have := abs_le.1 (b.trans (add_le_add_right a _)); have := abs_le.1 a
    rw [abs_le]; omega
  have := abs_le.1 c
  far

/-! ### Build -/

/-- **A new leg index.** -/
theorem leg_build (R : Room σ (cap P m) (4 * m)) (h : DynLIS.CubeBlock.K9.Room P n l r) (W : Win) {Z ps : List WaveLIS.Point} (hZ : ∀ z ∈ Z, Nums.pt P z) (hp : ∀ p ∈ ps, Nums.pt P p)
    (lZ : Z.length ≤ m) (lp : ps.length ≤ m) (hT : (T : ℤ) ≤ cap P m) : Own.legBuild σ T n l r W Z ps := by
  rintro _ rfl _ _
  have G := R.frame h
  have lin := R.lin; have f := far_top σ; have sq := G.sq; have p1 := G.one; have gf := G.far
  obtain ⟨c1, c2⟩ := cap_room (P := P) (m := m) h.num
  have g1 := (DynLIS.CubeBlock.K9.cap_ge (m := m) p1).1
  have s1 := size_edge h.num
  have n1 : (DynLIS.CubeBlock.K9.size n : ℤ) ≤ edge P := by unfold edge; omega
  have x1 : |(DynLIS.CubeBlock.K9.frame n l r).X| ≤ edge P := G.X_near.trans (by unfold edge; omega)
  have y1 : |(DynLIS.CubeBlock.K9.frame n l r).Y| ≤ edge P := G.Y_near.trans (by unfold edge; omega)
  have lp' : (ps.length : ℤ) ≤ m := by exact_mod_cast lp
  have e0 : 0 ≤ edge P := (abs_nonneg _).trans x1
  have len := DynLIS.CubeBlock.K9.split_length (DynLIS.CubeBlock.K9.frame n l r) ps.toArray Z []
  have b := DynLIS.CubeBlock.K9.back_length (DynLIS.CubeBlock.K9.frame n l r) ps []
  simp only [List.length_nil, add_zero] at len b
  have q := DynLIS.CubeBlock.K9.split_part (DynLIS.CubeBlock.K9.frame n l r) ps.toArray (Nums.pt (edge P)) Z [] (fun z hz => ⟨(h.codes (hZ z hz)).1, (h.codes (hZ z hz)).2.2.1⟩) (by simp)
  have t := DynLIS.CubeBlock.K9.back_part (DynLIS.CubeBlock.K9.frame n l r) (Nums.pt (edge P)) ps [] (fun z hz => (h.codes (hp z hz)).2.2.2) (by simp)
  have src : ∀ p ∈ (mapL (DynLIS.CubeBlock.K9.frame n l r).pivot ps).val, Nums.pt (22 * P ^ 2) p := fun p hq => by
    rw [val_mapL] at hq
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hq
    exact (G.point_near (hp z hz)).2
  have key : ∀ (cut : ℤ → Run ℤ) (src Z : List Point), (∀ p ∈ src ++ Z, Nums.pt (edge P) p) → src.length ≤ m → Z.length ≤ m →
      Own.K8.buildS σ (DynLIS.CubeBlock.K9.size n) T (DynLIS.CubeBlock.K9.frame n l r).X (DynLIS.CubeBlock.K9.frame n l r).Y cut src Z := fun cut src Z a b c => legs_build R cut n1 x1 y1 a b c c1 c2 hT
  have size := size_safe R h
  have arr : ∀ x : Array Point, x = (toArrayL ps).val → (x.size : ℤ) ≤ cap P m := by rintro _ rfl; rw [val_toArrayL, List.size_toArray]; omega
  refine ⟨mapL_safe σ fun p hq => G.pivot_safe (hp p hq), back_safe G hp, fun x hx => split_safe R G (arr x hx) hZ, size, G.X_safe, G.Y_safe, ?_, ?_, size, G.X_safe, G.Y_safe, ?_, ?_⟩
  · rintro _ rfl _ _ _ a ha; exact roof_safe G ((R.half.1 ha).trans (by have := far_pos (σ := σ); omega)) src
  · rintro _ rfl _ rfl _ rfl _ rfl _ _ _ _ _ _
    rw [val_mapL, val_toArrayL]
    refine key _ _ _ (fun p hq => ?_) (by rw [List.length_map]; exact lp) (by omega)
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hq
      exact (h.codes (hp z hz)).2.1
    · exact q p (List.mem_append_left _ hq)
  · rintro _ rfl _ _ _ a ha; exact turned_safe G (R.half.1 ha) src
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl _ _ _ _ _ _
    rw [val_toArrayL]
    refine key _ _ _ (fun p hq => ?_) (by omega) (by omega)
    rcases List.mem_append.1 hq with hq | hq
    · exact t p hq
    · exact q p (List.mem_append_right _ hq)

end RangeLIS.Machine.BlocksSafe
