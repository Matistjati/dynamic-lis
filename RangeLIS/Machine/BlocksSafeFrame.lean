import RangeLIS.Machine.BlocksRoom
import RangeLIS.CubeBlock.SizeFace

/-!
# The numbers of an operation fit: the coordinates of a strip

For both halves of K9. `FrameNear P F`: the numbers of the frame `F` are at most `P`. `FrameIn σ P F`: also `2 ^ 28 P ^ 2` is at most `Far σ`; `Room.frame` gives it for the frame of a strip (`K9.Room P n l r`). For each function of a frame:
its condition (`…_safe`), and how large its result is (`…_near`, `…_in`).

* From the grid: `point`, `pivot`, `key` of a clamped threshold; then `turn`, `back`. All results are at most `22 P ^ 2` (`Nums.pt`).
* Back to the grid: `ceil`, `strip`. If the arguments are at most `D`, the results are at most `D` plus a few `P`; the division makes no number larger.

`size_safe`: the size of the grid.

`M = r - l` may be negative here. `BandIn C b`, `JumpIn C I`: all numbers of an answer are at most `C`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS C.DynLIS.CubeBlock

variable {σ : Setting} {A D P : ℤ} {m n : ℕ} {l r : ℤ} {F : DynLIS.CubeBlock.K9.Frame}

/-- All numbers of a band, or of an interval of thresholds, are at most `C`. -/
def BandIn (C : ℤ) (b : Band) : Prop := |b.c0| ≤ C ∧ (∀ c, b.c1 = some c → |c| ≤ C) ∧ (∀ c, b.r0 = some c → |c| ≤ C) ∧ |b.r1| ≤ C
def JumpIn (C : ℤ) (I : Jump) : Prop := |I.first| ≤ C ∧ ∀ c, I.stop = some c → |c| ≤ C

abbrev LegT := DynLIS.CubeBlock.K9.Face Nums.LegS
abbrev ShortT := DynLIS.CubeBlock.K9.Whole (DynLIS.CubeBlock.K6.Strip CellSum)

theorem BandIn.mono {C C' : ℤ} (h : C ≤ C') {b : Band} (hb : BandIn C b) : BandIn C' b := ⟨hb.1.trans h, fun c e => (hb.2.1 c e).trans h, fun c e => (hb.2.2.1 c e).trans h, hb.2.2.2.trans h⟩
theorem JumpIn.mono {C C' : ℤ} (h : C ≤ C') {I : Jump} (hI : JumpIn C I) : JumpIn C' I := ⟨hI.1.trans h, fun c e => (hI.2 c e).trans h⟩

/-! ### The frame -/

structure FrameNear (P : ℤ) (F : DynLIS.CubeBlock.K9.Frame) : Prop where
  one : 1 ≤ P
  m : |F.M| ≤ P
  u0 : 0 ≤ F.U
  u : F.U ≤ P
  l : |F.l| ≤ P

structure FrameIn (σ : Setting) (P : ℤ) (F : DynLIS.CubeBlock.K9.Frame) : Prop extends FrameNear P F where
  far : 2 ^ 28 * P ^ 2 ≤ Far σ

theorem cap_sq : 280 * P ^ 2 ≤ DynLIS.CubeBlock.K9.cap P m := by
  have := mul_nonneg (Nat.cast_nonneg (α := ℤ) m) (sq_nonneg P)
  unfold DynLIS.CubeBlock.K9.cap; nlinarith

theorem frame_near (h : DynLIS.CubeBlock.K9.Room P n l r) : FrameNear P (DynLIS.CubeBlock.K9.frame n l r) := by
  have := h.num
  exact ⟨by omega, h.wide, by change (0 : ℤ) ≤ n + 1; omega, h.num, h.left⟩

theorem Room.frame (R : Room σ (DynLIS.CubeBlock.K9.cap P m) A) (h : DynLIS.CubeBlock.K9.Room P n l r) : FrameIn σ P (DynLIS.CubeBlock.K9.frame n l r) := by
  have c := cap_sq (P := P) (m := m)
  have lin := R.lin
  have q := sq_nonneg P
  exact ⟨frame_near h, by omega⟩

theorem FrameNear.sq (G : FrameNear P F) : P ≤ P ^ 2 := by have := G.one; nlinarith

theorem FrameNear.X_near (G : FrameNear P F) : |F.X| ≤ 2 * P := by have := abs_le.1 G.m; unfold DynLIS.CubeBlock.K9.Frame.X; rw [abs_le]; omega

theorem odd_mul {a b E : ℤ} (hE : 0 ≤ E) (ha : |a| ≤ E) (hb : |b| ≤ 2 * P + 1) : |a * b| ≤ E * (2 * P + 1) := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hE

theorem FrameNear.width (G : FrameNear P F) : |2 * F.M + 1| ≤ 2 * P + 1 := by have := abs_le.1 G.m; rw [abs_le]; omega

theorem FrameNear.Y_near (G : FrameNear P F) : |F.Y| ≤ 8 * P ^ 2 + 8 * P + 2 := by
  have p := G.one; have u := G.u; have u0 := G.u0; have w := abs_le.1 G.width
  have := odd_mul (P := P) (a := 2 * (2 * F.M + 1)) (b := 2 * F.U + 1) (E := 4 * P + 2) (by omega) (abs_le.2 (by omega)) (abs_le.2 (by omega))
  unfold DynLIS.CubeBlock.K9.Frame.Y
  exact this.trans (by nlinarith)

theorem FrameIn.X_safe (G : FrameIn σ P F) : K9.Frame.X.Safe σ F := by
  have := G.far; have := G.sq; have := far_top σ; have := abs_le.1 G.m; have := G.one
  exact (by fits : σ.fits (2 * F.M) = true)

theorem FrameIn.Y_safe (G : FrameIn σ P F) : K9.Frame.Y.Safe σ F := by
  have := G.far; have := G.sq; have := far_top σ; have := abs_le.1 G.m; have := G.one; have := G.u; have := G.u0
  have y := G.Y_near
  unfold DynLIS.CubeBlock.K9.Frame.Y at y
  exact ⟨by fits, by fits, by fits, by fits, by fits, fit_abs (y.trans (by omega))⟩

/-! ### Codes -/

theorem FrameNear.slot_near (G : FrameNear P F) {v s : ℤ} (hv : |v| ≤ P) (hs : |s| ≤ 4 * P) : |(v + F.U) * (2 * F.M + 1)| ≤ 4 * P ^ 2 + 2 * P ∧ |DynLIS.CubeBlock.slot F.M F.U v s| ≤ 8 * P ^ 2 + 12 * P + 2 := by
  have p := G.one; have u := G.u; have u0 := G.u0; have v' := abs_le.1 hv; have s' := abs_le.1 hs
  have a : |(v + F.U) * (2 * F.M + 1)| ≤ 4 * P ^ 2 + 2 * P := (odd_mul (P := P) (E := 2 * P) (by omega) (abs_le.2 (by omega)) G.width).trans (by nlinarith)
  have a' := abs_le.1 a
  refine ⟨a, ?_⟩
  unfold DynLIS.CubeBlock.slot
  rw [abs_le]; omega

theorem FrameIn.slot_safe (G : FrameIn σ P F) {v s : ℤ} (hv : |v| ≤ P) (hs : |s| ≤ 4 * P) : slot.Safe σ F.M F.U v s := by
  have := G.far; have := G.sq; have := far_top σ; have := abs_le.1 G.m; have := G.one; have := G.u; have := G.u0; have v' := abs_le.1 hv; have s' := abs_le.1 hs
  have a := abs_le.1 (G.slot_near hv hs).1
  exact ⟨by fits, by fits, by fits, by fits, by fits, by fits, by fits⟩

theorem FrameIn.point_safe (G : FrameIn σ P F) {z : Point} (hz : Nums.pt P z) : K9.Frame.point.Safe σ F z := by
  have := G.far; have := G.sq; have := far_top σ; have m := abs_le.1 G.m; have := G.one; have l := abs_le.1 G.l; have z' := abs_le.1 hz.1
  exact ⟨by fits, by fits, by fits, by fits, G.slot_safe hz.2 (abs_le.2 (by omega))⟩

theorem FrameIn.pivot_safe (G : FrameIn σ P F) {z : Point} (hz : Nums.pt P z) : K9.Frame.pivot.Safe σ F z := by
  have := G.far; have := G.sq; have := far_top σ; have m := abs_le.1 G.m; have := G.one; have l := abs_le.1 G.l; have z' := abs_le.1 hz.1
  exact ⟨by fits, by fits, by fits, by fits, by fits, G.slot_safe hz.2 (abs_le.2 (by omega))⟩

theorem FrameNear.point_near (G : FrameNear P F) {z : Point} (hz : Nums.pt P z) : Nums.pt (22 * P ^ 2) (F.point z) ∧ Nums.pt (22 * P ^ 2) (F.pivot z) := by
  have := G.sq; have m := abs_le.1 G.m; have := G.one; have l := abs_le.1 G.l; have z' := abs_le.1 hz.1
  have a := (G.slot_near hz.2 (s := F.M - (z.1 - F.l)) (abs_le.2 (by omega))).2
  have b := (G.slot_near hz.2 (s := 2 * F.M - (z.1 - F.l)) (abs_le.2 (by omega))).2
  exact ⟨⟨by change |2 * (z.1 - F.l)| ≤ _; rw [abs_le]; omega, a.trans (by omega)⟩, by change |2 * (z.1 - F.l)| ≤ _; rw [abs_le]; omega, b.trans (by omega)⟩

/-- Any threshold: it is clamped. -/
theorem FrameNear.clamp_near (G : FrameNear P F) (i : ℤ) : |F.clamp i| ≤ P := by
  have := G.u; have := G.u0; unfold DynLIS.CubeBlock.K9.Frame.clamp; rw [abs_le]; omega

theorem FrameNear.key_near (G : FrameNear P F) (i : ℤ) : |F.key (F.clamp i)| ≤ 22 * P ^ 2 := by
  have := G.sq; have m := abs_le.1 G.m; have := G.one
  exact (G.slot_near (G.clamp_near i) (s := 2 * F.M) (abs_le.2 (by omega))).2.trans (by omega)

theorem FrameIn.key_safe (G : FrameIn σ P F) (i : ℤ) : K9.Frame.key.Safe σ F (F.clamp i) := by
  have := G.far; have := G.sq; have := far_top σ; have m := abs_le.1 G.m; have := G.one
  exact ⟨by fits, G.slot_safe (G.clamp_near i) (abs_le.2 (by omega))⟩

theorem FrameIn.turn_safe (G : FrameIn σ P F) {z : Point} (hz : Nums.pt (Far σ) z) : K9.Frame.turn.Safe σ F z ∧ K9.Frame.back.Safe σ F z := by
  have := G.far; have := G.sq; have := far_top σ; have x := abs_le.1 G.X_near; have y := abs_le.1 G.Y_near; have := G.one; have z1 := abs_le.1 hz.1; have z2 := abs_le.1 hz.2
  exact ⟨⟨G.X_safe, by fits, by fits, G.Y_safe, by fits, by fits⟩, G.X_safe, by fits, G.Y_safe, by fits⟩

theorem FrameNear.turn_near (G : FrameNear P F) {z : Point} (hz : Nums.pt (22 * P ^ 2) z) : Nums.pt (41 * P ^ 2) (F.turn z) ∧ Nums.pt (41 * P ^ 2) (F.back z) := by
  have := G.sq; have x := abs_le.1 G.X_near; have y := abs_le.1 G.Y_near; have := G.one; have z1 := abs_le.1 hz.1; have z2 := abs_le.1 hz.2
  simp only [Nums.pt, DynLIS.CubeBlock.K9.Frame.turn, DynLIS.CubeBlock.K9.Frame.back, abs_le]
  omega

/-! ### Back to thresholds -/

theorem quot_near (a b : ℤ) : |a / b| ≤ |a| := Int.abs_ediv_le_abs a b

theorem FrameNear.ceil_near (G : FrameNear P F) {x : ℤ} (hx : |x| ≤ D) : |F.ceil x| ≤ D + P + 1 := by
  have := G.u; have := G.u0
  have q := abs_le.1 ((quot_near (-x) (4 * F.M + 2)).trans ((abs_neg x).le.trans hx))
  unfold DynLIS.CubeBlock.K9.Frame.ceil; rw [abs_le]; omega

theorem FrameIn.ceil_safe (G : FrameIn σ P F) {x : ℤ} (hx : |x| ≤ 4 * Far σ) : K9.Frame.ceil.Safe σ F x := by
  have := G.far; have := G.sq; have := far_top σ; have m := abs_le.1 G.m; have := G.one; have := G.u; have := G.u0
  have q := abs_le.1 ((quot_near (-x) (4 * F.M + 2)).trans ((abs_neg x).le.trans hx))
  exact ⟨by fits, by fits, by fits, by fits⟩

theorem FrameIn.strip_safe (G : FrameIn σ P F) (a : Option ℤ) {c t u v : ℤ} (hc : |c| ≤ Far σ) (ht : |t| ≤ Far σ) (hu : |u| ≤ Far σ) (hv : |v| ≤ Far σ) : K9.Frame.strip.Safe σ F a c t u v := by
  have := G.far; have := G.sq; have := far_top σ; have x := abs_le.1 G.X_near; have := G.one
  rw [abs_le] at hc ht hu hv
  have n1 := abs_le.1 (G.ceil_near (D := 4 * Far σ) (x := t + 1 + F.X) (abs_le.2 (by omega)))
  have n2 := abs_le.1 (G.ceil_near (D := 4 * Far σ) (x := v + 1) (abs_le.2 (by omega)))
  exact ⟨G.X_safe, by fits, G.ceil_safe (abs_le.2 (by omega)), by fits, G.X_safe, by fits, G.ceil_safe (abs_le.2 (by omega)), by fits, by fits, G.ceil_safe (abs_le.2 (by omega)), by fits, G.ceil_safe (abs_le.2 (by omega)), by fits⟩

theorem FrameNear.strip_in (G : FrameNear P F) {a : Option ℤ} (ha : ∀ x, a = some x → |x| ≤ D) {c t u v : ℤ} (hc : |c| ≤ D) (ht : |t| ≤ D) (hu : |u| ≤ D) (hv : |v| ≤ D) : ∀ b, F.strip a c t u v = some b → BandIn (D + 3 * P + 3) b := by
  have x := abs_le.1 G.X_near; have := G.one; have := G.u; have := G.u0
  rw [abs_le] at hc ht hu hv
  have n0 := abs_le.1 (G.ceil_near (D := D + 2 * P) (x := c + F.X) (abs_le.2 (by omega)))
  have n1 := abs_le.1 (G.ceil_near (D := D + 1 + 2 * P) (x := t + 1 + F.X) (abs_le.2 (by omega)))
  have n2 := abs_le.1 (G.ceil_near (D := D + 1) (x := u + 1) (abs_le.2 (by omega)))
  have n3 := abs_le.1 (G.ceil_near (D := D + 1) (x := v + 1) (abs_le.2 (by omega)))
  intro b e
  simp only [DynLIS.CubeBlock.K9.Frame.strip] at e
  split_ifs at e
  all_goals
    obtain rfl := Option.some.inj e
    refine ⟨by dsimp only; rw [abs_le]; omega, fun c e => ?_, fun c e => ?_, by dsimp only; rw [abs_le]; omega⟩
    · first
        | (obtain rfl := Option.some.inj e; rw [abs_le]; omega)
        | cases e
    · dsimp only at e
      first
        | exact (ha c e).trans (by omega)
        | (cases a with
          | none => obtain rfl := Option.some.inj e; rw [abs_le]; omega
          | some y => have := abs_le.1 (ha y rfl); obtain rfl := Option.some.inj e; rw [abs_le]; omega)

/-! ### The size of the grid -/

theorem size_safe (R : Room σ (DynLIS.CubeBlock.K9.cap P m) A) (h : DynLIS.CubeBlock.K9.Room P n l r) : K9.size.Safe σ n := by
  have G := R.frame h
  have := G.far; have := G.sq; have := far_top σ; have := G.one; have := h.num
  have n0 : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  have a : (n : ℤ) * n ≤ P ^ 2 := by rw [pow_two]; exact mul_le_mul (by omega) (by omega) n0 (by omega)
  have e : (26 * n * n : ℤ) = 26 * (n * n) := by ring
  have a0 : (0 : ℤ) ≤ n * n := mul_nonneg n0 n0
  refine ⟨?_, ?_, ?_⟩ <;> push_cast
  · fits
  · rw [e]; fits
  · rw [e]; fits

end RangeLIS.Machine.BlocksSafe
