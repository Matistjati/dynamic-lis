import RangeLIS.Machine.BlocksSafeK9leg

/-!
# The numbers of an operation fit: a leg index, reading and events

For `K9.Leg P m k s`, with `B = K9.cap P m`:

* `FrameIn.jump_safe`, `FrameIn.band_safe`, `FrameNear.jump_in`, `FrameNear.band_in`: from spans of keys to intervals of thresholds and to bands. `bands_safe`, `bands_mem`: the loop over the spans.
* **`leg_front`, `leg_back`**: reading, for any threshold. **`leg_near`**: the bound of the answer, for all arguments.
* **`leg_event`**: a point comes or goes. **`leg_event_length`, `leg_event_near`**: how many bands and intervals it returns, and their numbers.

They do not say that the caller has `K9.Leg` at the moment of the call; that is `leg_new`, `leg_change` of `SizeFace.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS C.DynLIS.CubeBlock RangeLIS.Steps
open DynLIS.CubeBlock.K9 (cap grown)

variable {σ : Setting} {A B D P : ℤ} {m n k T : ℕ} {l r : ℤ} {F : DynLIS.CubeBlock.K9.Frame}

/-! ### From keys to thresholds -/

theorem FrameIn.jump_safe (G : FrameIn σ P F) {o : Span} (h : Span.In (Far σ) o) : K9.Frame.jump.Safe σ F o := by
  have := far_top σ; have := far_pos (σ := σ)
  refine ⟨fun I e => G.ceil_safe ((h I e).1.trans (by omega)), fun I e => ?_, fun I e => G.ceil_safe ?_⟩ <;> have := abs_le.1 (h I e).2
  · far
  · exact abs_le.2 (by omega)

theorem FrameNear.jump_in (G : FrameNear P F) {o : Span} (h : Span.In D o) : ∀ I, F.jump o = some I → JumpIn (D + P + 2) I := fun J e => by
  rcases o with _ | I
  · simp [DynLIS.CubeBlock.K9.Frame.jump] at e
  have a := G.ceil_near (h I rfl).1
  have b := G.ceil_near (D := D + 1) (x := I.2 + 1) (by have := abs_le.1 (h I rfl).2; exact abs_le.2 (by omega))
  simp only [DynLIS.CubeBlock.K9.Frame.jump] at e
  split_ifs at e <;> obtain rfl := Option.some.inj e
  · exact ⟨a.trans (by omega), fun c e => by rw [← Option.some.inj e]; exact b.trans (by omega)⟩
  · exact ⟨a.trans (by omega), fun c e => by cases e⟩

theorem FrameIn.band_safe (G : FrameIn σ P F) {y : ℤ} (hy : |y| ≤ Far σ) {o : Span} (h : Span.In (Far σ) o) : K9.Frame.band.Safe σ F y o := by
  have := far_top σ; have := far_pos (σ := σ); have f := G.far; have sq := G.sq; have p := G.one
  have Y := abs_le.1 G.Y_near; have y' := abs_le.1 hy
  have n1 : ∀ I : ℤ × ℤ, o = some I → |F.Y - I.2| ≤ 2 * Far σ ∧ |F.Y - I.1| ≤ 2 * Far σ ∧ |F.Y - I.1 + 1| ≤ 3 * Far σ := fun I e => by
    have := abs_le.1 (h I e).1; have := abs_le.1 (h I e).2
    exact ⟨abs_le.2 (by omega), abs_le.2 (by omega), abs_le.2 (by omega)⟩
  refine ⟨fun _ _ => G.Y_safe, fun I e => ?_, fun I e => G.ceil_safe ((n1 I e).1.trans (by omega)), fun _ _ => G.Y_safe, fun I e => ?_, fun I e => ?_, fun I e => G.ceil_safe ((n1 I e).2.2.trans (by omega)), fun I e => ?_, fun _ _ => by far⟩
  · have := abs_le.1 (n1 I e).1; far
  · have := abs_le.1 (n1 I e).2.1; far
  · have := abs_le.1 (n1 I e).2.2; far
  · have := abs_le.1 (G.ceil_near (n1 I e).2.2); far

theorem FrameNear.band_in (G : FrameNear P F) {y : ℤ} (hy : |y| ≤ D) {o : Span} (h : Span.In D o) : ∀ b, F.band y o = some b → BandIn (D + (8 * P ^ 2 + 8 * P + 2) + P + 3) b := fun b e => by
  rcases o with _ | I
  · simp [DynLIS.CubeBlock.K9.Frame.band] at e
  have p := G.one; have Y := abs_le.1 G.Y_near; have y' := abs_le.1 hy; have := sq_nonneg P
  have i1 := abs_le.1 (h I rfl).1; have i2 := abs_le.1 (h I rfl).2
  have a := abs_le.1 (G.ceil_near (D := D + (8 * P ^ 2 + 8 * P + 2)) (x := F.Y - I.2) (abs_le.2 (by omega)))
  have c := abs_le.1 (G.ceil_near (D := D + (8 * P ^ 2 + 8 * P + 2) + 1) (x := F.Y - I.1 + 1) (abs_le.2 (by omega)))
  simp only [DynLIS.CubeBlock.K9.Frame.band] at e
  split_ifs at e <;> obtain rfl := Option.some.inj e
  · exact ⟨by rw [abs_zero]; omega, fun c e => (by cases e), fun c e => (by cases e), by change |min (F.ceil (F.Y - I.1 + 1) - 1) (y - 1)| ≤ _; rw [abs_le]; omega⟩
  · exact ⟨by rw [abs_zero]; omega, fun c e => (by cases e), fun c e => by rw [← Option.some.inj e]; exact abs_le.2 (by omega), by change |min (F.ceil (F.Y - I.1 + 1) - 1) (y - 1)| ≤ _; rw [abs_le]; omega⟩

theorem bands_safe (G : FrameIn σ P F) {a : Array Point} (ha : ∀ i, |(a.getD i (0, 0)).2| ≤ Far σ) {os : List Span} (h : ∀ o ∈ os, Span.In (Far σ) o) (t : ℕ) (acc : List (Option Band × Option Jump)) : K9.bandsS.Safe σ F a os t acc := by
  refine ⟨fun F' a' os _ _ => F' = F ∧ a' = a ∧ ∀ o ∈ os, Span.In (Far σ) o, ⟨rfl, rfl, h⟩, ?_⟩
  rintro _ _ os t acc ⟨rfl, rfl, h⟩
  constructor
  · rintro o xs rfl; exact ⟨rfl, rfl, fun o ho => h o (List.mem_cons_of_mem _ ho)⟩
  · rintro o xs rfl; exact G.band_safe (ha _) (h o List.mem_cons_self)

theorem bands_mem (F : DynLIS.CubeBlock.K9.Frame) (a : Array Point) : ∀ (os : List Span) (t : ℕ) (acc : List (Option Band × Option Jump)), ∀ x ∈ (DynLIS.CubeBlock.K9.bandsS F a os t acc).val,
    x ∈ acc ∨ ∃ i, ∃ o ∈ os, x = (F.band (a.getD i (0, 0)).2 o, none)
  | [], t, acc, x, h => .inl (by simpa only [DynLIS.CubeBlock.K9.bandsS, val_bind, val_pure] using h)
  | o :: os, t, acc, x, h => by
    simp only [DynLIS.CubeBlock.K9.bandsS, val_bind] at h
    rcases bands_mem F a os (t - 1) _ x h with h | ⟨i, o', h1, h2⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr ⟨_, o, List.mem_cons_self, rfl⟩
      · exact .inl h
    · exact .inr ⟨i, o', List.mem_cons_of_mem _ h1, h2⟩

/-! ### Reading -/

theorem leg_front (R : Room σ (cap P m) (grown P m k)) (h : DynLIS.CubeBlock.K9.Room P n l r) {s : LegT} (hs : DynLIS.CubeBlock.K9.Leg P m k s) (t : ℕ) (i : ℤ) : Own.legFront σ T n l r s t i := by
  rintro _ rfl _ _
  have G := R.frame h
  have lin := R.lin; have f := far_top σ; have sq := G.sq; have p1 := G.one; have gf := G.far; have y := abs_le.1 G.Y_near; have z := abs_le.1 (G.key_near i)
  have size := hs.piv.1
  refine ⟨fun _ => G.Y_safe, fun _ => G.key_safe i, fun _ => by far, fun _ => ?_⟩
  rintro _ rfl _ _
  exact legs_read R hs.dn (by omega) (abs_le.2 (by omega))

theorem leg_back (R : Room σ (cap P m) (grown P m k)) (h : DynLIS.CubeBlock.K9.Room P n l r) {s : LegT} (hs : DynLIS.CubeBlock.K9.Leg P m k s) {t : ℕ} (ht : (t : ℤ) ≤ Far σ) (i : ℤ) : Own.legBack σ T n l r s t i := by
  rintro _ rfl _ _
  have G := R.frame h
  have gf := G.far; have := sq_nonneg P
  refine ⟨G.key_safe i, ?_⟩
  rintro _ rfl _ _
  exact legs_read R hs.up ht ((G.key_near i).trans (by omega))

/-- **What the two reads return**, for all arguments. -/
theorem leg_near {s : LegT} (hs : DynLIS.CubeBlock.K9.Leg P m k s) (t : ℕ) (i : ℤ) :
    |((legsAt T n l r).readF s t i).val| ≤ (cap P m + 1) ^ 2 * (grown P m k + 1) ∧ |((legsAt T n l r).readB s t i).val| ≤ (cap P m + 1) ^ 2 * (grown P m k + 1) := by
  have b := DynLIS.CubeBlock.K9.cap_pos (P := P) (m := m)
  have a := DynLIS.CubeBlock.K9.grown_pos (P := P) (m := m) (k := k)
  constructor
  · simp only [legsAt, legOps, DynLIS.CubeBlock.K9.legFrontS, val_bind, val_ite]
    split_ifs
    · rw [val_pure, abs_zero]; positivity
    · exact legs_read_near b a hs.dn _ _
  · simp only [legsAt, legOps, DynLIS.CubeBlock.K9.legBackS, val_bind]
    exact legs_read_near b a hs.up _ _

/-! ### Events -/

/-- The spans that one half returns. -/
theorem half_spans {L : Nums.LegS} (h : DynLIS.CubeBlock.K8.Held B A m L) (z : Point) : ∀ o ∈ (sideOps.toggle L z).val.2, Span.In (2 * B + 4) o := by
  rintro _ ho I rfl; exact legs_spans h z I ho

/-- **A point comes or goes.** -/
theorem leg_event (R : Room σ (cap P m) (grown P m (k + 1))) (h : DynLIS.CubeBlock.K9.Room P n l r) {s : LegT} (hs : DynLIS.CubeBlock.K9.Leg P m k s) {z : WaveLIS.Point} (hz : Nums.pt P z) (add : Bool) :
    Own.legEvent σ T n l r s z add := by
  rintro _ rfl _ _
  have G := R.frame h
  have lin := R.lin; have gf := G.far; have sq := sq_nonneg P; have p1 := G.one
  have g0 := DynLIS.CubeBlock.K9.grown_pos (P := P) (m := m) (k := k)
  have c := cap_sq (P := P) (m := m)
  have m1 : (m : ℤ) ≤ cap P m := by
    have : (m : ℤ) * 1 ≤ m * P ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg m)
    unfold DynLIS.CubeBlock.K9.cap; nlinarith
  have big : 2 * cap P m + 4 ≤ Far σ := by omega
  rw [DynLIS.CubeBlock.K9.grown_succ] at R
  have q1 := (G.point_near hz).1
  have q2 := (G.turn_near q1).1
  have go : ∀ {L : Nums.LegS} {w : Point}, DynLIS.CubeBlock.K8.Held (cap P m) (grown P m k) m L → Nums.pt (cap P m) w → Own.K8.toggleS σ L w := fun hL hw => legs_toggle R g0 m1 hL hw
  have a := side_safe R hs.piv.1 z
  refine ⟨a, G.point_safe hz, ?_, ?_, fun _ _ _ => G.point_safe hz, fun _ _ _ => (G.turn_safe (Nums.pt_mono (by omega) q1)).1, ?_, ?_⟩
  · rintro _ rfl _; exact go hs.up (Nums.pt_mono (by omega) q1)
  · rintro _ rfl; exact mapL_safe σ fun o ho => G.jump_safe ((half_spans hs.up _ o ho).mono big)
  · rintro _ _ _ _ rfl _; exact go hs.dn (Nums.pt_mono (by omega) q2)
  · rintro _ _ _ _ rfl
    exact bands_safe G (fun i => (cut_at (by omega) hs.piv i).2.trans (by omega)) (fun o ho => (half_spans hs.dn _ o ho).mono big) _ _

/-- **How many bands and intervals it returns.** -/
theorem leg_event_length {s : LegT} (hs : DynLIS.CubeBlock.K9.Leg P m k s) (z : WaveLIS.Point) (add : Bool) : (((legsAt T n l r).event s z add).val.2.2.length : ℤ) ≤ m := by
  exact_mod_cast (DynLIS.CubeBlock.K9.leg_event_few (T := T) (n := n) (l := l) (r := r) (m := m) ⟨hs.up.few, hs.dn.few⟩ z add).2

/-- **Their numbers.** -/
theorem leg_event_near (h : DynLIS.CubeBlock.K9.Room P n l r) {s : LegT} (hs : DynLIS.CubeBlock.K9.Leg P m k s) (z : WaveLIS.Point) (add : Bool) : ∀ o ∈ ((legsAt T n l r).event s z add).val.2.2,
    (∀ b, o.1 = some b → BandIn (3 * cap P m) b) ∧ ∀ I, o.2 = some I → JumpIn (3 * cap P m) I := by
  have p1 : (1 : ℤ) ≤ P := by have := h.num; omega
  have c := cap_sq (P := P) (m := m)
  have sq : P ≤ P ^ 2 := by nlinarith
  have G := frame_near h
  change ∀ o ∈ (DynLIS.CubeBlock.K9.legEventS sideOps (DynLIS.CubeBlock.K9.frame n l r) s z).val.2.2, _
  simp only [DynLIS.CubeBlock.K9.legEventS, val_bind, val_ite]
  split_ifs
  · simp only [val_pure, val_mapL]
    intro o ho
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ho
    exact ⟨fun b e => (by cases e), fun I e => (G.jump_in (half_spans hs.up _ x hx) I e).mono (by omega)⟩
  · simp only [val_pure]
    intro o ho
    rcases bands_mem _ _ _ _ _ o ho with ho | ⟨i, x, hx, rfl⟩
    · cases ho
    · exact ⟨fun b e => (G.band_in ((cut_at (by omega) hs.piv i).2.trans (by omega)) (half_spans hs.dn _ x hx) b e).mono (by omega), fun I e => by cases e⟩

end RangeLIS.Machine.BlocksSafe
