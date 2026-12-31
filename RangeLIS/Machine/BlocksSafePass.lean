import RangeLIS.Machine.BlocksSafeLegs

/-!
# The numbers of an operation fit (9): a change passes the later stages; reading

* `passes_safe`, `passes_in`: the spans at the upper cut of a stage. The spans that come in are in `-B-3 … B+3`, those that go out in `-B … B`.
* `cross_safe`, `cross_in`, `carry_safe`, `carry_in`: one stage, all later ones; each log and selector changes too.
* **`legs_read`, `legs_read_near`**: the score from a source, for all arguments up to `Far σ`; the bound of the answer needs no hypothesis on the arguments.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS C.DynLIS.CubeBlock RangeLIS.Steps
open DynLIS.CubeBlock.K8 (real)

variable {σ : Setting} {A B : ℤ} {m : ℕ} {E : DynLIS.CubeBlock.K8.Env DynLIS.CubeBlock.K4.Snap}

theorem Span.In.mono {C : ℤ} (h : B ≤ C) {o : Span} (ho : Span.In B o) : Span.In C o := fun I e => ⟨(ho I e).1.trans h, (ho I e).2.trans h⟩

theorem clip_in {X Y : ℤ} (hX : |X| ≤ B) (hY : |Y| ≤ B) : ∀ o : Span, Span.In B (DynLIS.CubeBlock.K8.clip X Y o)
  | none => fun I e => by simp [DynLIS.CubeBlock.K8.clip] at e
  | some J => fun I e => by
    have x := abs_le.1 hX; have y := abs_le.1 hY
    simp only [DynLIS.CubeBlock.K8.clip] at e
    split_ifs at e with h
    rw [← Option.some.inj e]
    exact ⟨abs_le.2 (by dsimp only; omega), abs_le.2 (by dsimp only; omega)⟩

/-! ### The spans at the upper cut -/

theorem cut_calm (R : Room σ B A) {X Y : ℤ} (hX : |X| ≤ B) (hY : |Y| ≤ B) {a : DynLIS.CubeBlock.K8.Cut} (h : Nums.cut B a) {U : ℤ} (hU : U ≤ Far σ) : Calm σ U (DynLIS.CubeBlock.K8.cutS X Y a) := fun s hs => by
  have := cut_near R hX hY h (hs.trans hU)
  have := far_pos (σ := σ)
  omega

theorem passes_safe (R : Room σ B A) (hE : Nums.env B E) {g : Nums.StageS} (h : DynLIS.CubeBlock.K8.Stage.Held B A g) {i : ℕ} {ps : List Point} {o : List Span} (hi : (i : ℤ) + ps.length ≤ Far σ) (ho : ∀ s ∈ o, Span.In (B + 3) s) :
    Own.K8.passesS σ E g i ps o := by
  refine ⟨fun E' g' i ps o => E' = E ∧ g' = g ∧ (i : ℤ) + ps.length ≤ Far σ ∧ ∀ s ∈ o, Span.In (B + 3) s, ⟨rfl, rfl, hi, ho⟩, ?_⟩
  rintro _ _ i ps o ⟨rfl, rfl, hi, ho⟩
  have l := R.lin; have f := far_top σ; have o1 := R.one
  have key : ∀ (p : Point) (xs : List Point), ps = p :: xs → (i : ℤ) + xs.length + 1 ≤ Far σ := by
    rintro p xs rfl; rw [List.length_cons] at hi; push_cast at hi; omega
  have tl : ∀ (s : Span) (xs : List Span), o = s :: xs → ∀ s ∈ xs, Span.In (B + 3) s := by
    rintro s xs rfl t ht; exact ho t (List.mem_cons_of_mem _ ht)
  have next : ∀ (p : Point) (xs : List Point), ps = p :: xs → σ.fits ((i + 1 : ℕ) : ℤ) = true := fun p xs e => fit_nat (by have := key p xs e; push_cast; omega)
  refine ⟨fun p xs e s ys e' _ => ⟨rfl, rfl, by have := key p xs e; push_cast; omega, tl s ys e'⟩, fun p xs e _ _ _ _ => next p xs e, ?_, ?_, ?_,
    fun p xs e s ys e' _ _ => ⟨rfl, rfl, by have := key p xs e; push_cast; omega, tl s ys e'⟩, fun p xs e _ _ _ _ _ => next p xs e⟩
  · exact fun p xs e _ _ _ _ _ _ _ _ t _ _ _ a _ _ _ b hh => probe_safe R hE h (by have := key p xs e; omega) (R.half.1 hh.1) (R.half.1 hh.2.1) (R.half.1 hh.2.2)
  · exact fun _ _ _ _ _ _ _ _ _ _ _ t hh => cut_safe R _ hE.2.2.1 h.hi (R.half.1 hh)
  · rintro p xs _ s ys rfl I rfl
    have J := ho _ List.mem_cons_self I rfl
    exact wave_pass (U := B + 3) _ (hE.2.1.trans (by omega)) (hE.2.2.1.trans (by omega)) J.1 J.2 (by omega) (cut_calm R hE.2.1 hE.2.2.1 h.hi (by omega))

theorem passes_in (hE : Nums.env B E) (g : Nums.StageS) : ∀ (ps : List Point) (i : ℕ) (o : List Span), ∀ s ∈ (DynLIS.CubeBlock.K8.passesS real E g i ps o).val, Span.In B s
  | [], i, o, s, h => by simp [DynLIS.CubeBlock.K8.passesS] at h
  | _ :: _, i, [], s, h => by simp [DynLIS.CubeBlock.K8.passesS] at h
  | p :: ps, i, none :: o, s, h => by
    simp only [DynLIS.CubeBlock.K8.passesS, val_bind, val_pure] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact fun I e => by cases e
    · exact passes_in hE g ps _ o s h
  | p :: ps, i, some I :: o, s, h => by
    simp only [DynLIS.CubeBlock.K8.passesS, val_bind, val_pure] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact clip_in hE.2.1 hE.2.2.1 _
    · exact passes_in hE g ps _ o s h

/-! ### One stage, all later stages -/

section
variable (R : Room σ B (A + 4 * m)) (hA : 0 ≤ A) (hm : (m : ℤ) ≤ B) (hE : Nums.env B E) (hs : E.src.length ≤ m)
include R hA hm hE

/-- The loop of `cross`: the stage is held with the sums that the spans before have added. -/
theorem lifts_safe {v : ℤ} (hv : |v| ≤ 1) {g : Nums.StageS} (h : DynLIS.CubeBlock.K8.Stage.Held B A g) {o : List Span} (hl : o.length ≤ m) (ho : ∀ s ∈ o, Span.In (B + 3) s) {D : Nums.StageS → ℕ → ℤ → ℤ → Prop}
    (hD : ∀ x i a b, Own.K8.liftS σ E v x i a b → D x i a b) : K8.eachS.Safe σ Nums.StageS (DynLIS.CubeBlock.K8.liftS real E v) g 0 o D := by
  have l := R.lin; have o1 := R.one
  have hl' : (o.length : ℤ) ≤ m := by exact_mod_cast hl
  refine each_safe (I := fun x k => k ≤ m ∧ DynLIS.CubeBlock.K8.Stage.Held B (A + 4 * (m - k)) x) ?_ ?_ ⟨hl, h.mono (by omega)⟩ (by push_cast; omega) fun s hs => (ho s hs).mono (by omega)
  · rintro x k ⟨h1, h2⟩; exact ⟨by omega, h2.mono (by push_cast; omega)⟩
  · rintro x k i a b ⟨h1, h2⟩ hi ha
    have h1' : ((k + 1 : ℕ) : ℤ) ≤ m := by exact_mod_cast h1
    push_cast at h1'
    have p : (0 : ℤ) ≤ A + 4 * (m - ((k + 1 : ℕ) : ℤ)) := by push_cast; omega
    refine ⟨hD _ _ _ _ (lift_safe (R.mono o1 le_rfl (by omega) (by push_cast; omega)) p hE h2 hi ha hv), by omega, ?_⟩
    refine DynLIS.CubeBlock.K8.Stage.Held.mono (A := A + 4 * (m - ((k + 1 : ℕ) : ℤ)) + 4) (by push_cast; omega) ?_
    exact ⟨h2.lo, h2.hi, h2.strip.mono le_rfl (by omega), DynLIS.CubeBlock.K5.source_held h2.sel _ _ _ _, DynLIS.CubeBlock.K8.box_cells p h2.log i a b hv⟩

include hs

theorem cross_safe (up : Bool) {g : Nums.StageS} (h : DynLIS.CubeBlock.K8.Stage.Held B A g) {o : List Span} (hl : o.length ≤ m) (ho : ∀ s ∈ o, Span.In (B + 3) s) : Own.K8.crossS σ E up g o := by
  have l := R.lin; have o1 := R.one
  have hl' : (o.length : ℤ) ≤ m := by exact_mod_cast hl
  have hs' : (E.src.length : ℤ) ≤ m := by exact_mod_cast hs
  have R0 : Room σ B A := R.mono o1 le_rfl hA (by omega)
  refine ⟨fun _ => lifts_safe R hA hm hE (by simp) h hl ho fun _ _ _ _ h _ _ _ => h, ?_, fun _ => passes_safe R0 hE h (by push_cast; omega) ho, fun _ => lifts_safe R hA hm hE (by simp) h hl ho fun _ _ _ _ h _ _ _ => h⟩
  rintro _ _ rfl
  exact passes_safe R hE ((DynLIS.CubeBlock.K8.lift_held E (by simp) o A g 0 hA h).mono (by omega)) (by push_cast; omega) ho

omit R hA hm hs in
theorem cross_in (up : Bool) (g : Nums.StageS) (o : List Span) : ∀ s ∈ (DynLIS.CubeBlock.K8.crossS real E up g o).val.2, Span.In B s := by
  simp only [DynLIS.CubeBlock.K8.crossS, val_bind, val_ite]
  split_ifs <;> exact passes_in hE _ _ _ _

theorem carry_safe (up : Bool) {gs : List Nums.StageS} (h : ∀ g ∈ gs, DynLIS.CubeBlock.K8.Stage.Held B A g) {o : List Span} (hl : o.length ≤ m) (ho : ∀ s ∈ o, Span.In (B + 3) s) : Own.K8.carryS σ E up gs o := by
  refine ⟨fun E' _ gs o => E' = E ∧ (∀ g ∈ gs, DynLIS.CubeBlock.K8.Stage.Held B A g) ∧ o.length ≤ m ∧ ∀ s ∈ o, Span.In (B + 3) s, ⟨rfl, h, hl, ho⟩, ?_⟩
  rintro _ up gs o ⟨rfl, h, hl, ho⟩
  refine ⟨?_, ?_⟩
  · rintro g gs rfl; exact cross_safe R hA hm hE hs up (h g List.mem_cons_self) hl ho
  · rintro g gs rfl _ rfl
    exact ⟨rfl, fun g' hg => h g' (List.mem_cons_of_mem _ hg), (DynLIS.CubeBlock.K8.cross_length real _ up g o).trans hs, fun s hs => (cross_in hE up g o s hs).mono (by omega)⟩

end

theorem carry_in (hE : Nums.env B E) (up : Bool) : ∀ (gs : List Nums.StageS) (o : List Span), (∀ s ∈ o, Span.In (B + 3) s) → ∀ s ∈ (DynLIS.CubeBlock.K8.carryS real E up gs o).val.2, Span.In (B + 3) s
  | [], o, ho => by simpa [DynLIS.CubeBlock.K8.carryS] using ho
  | g :: gs, o, _ => by
    simp only [DynLIS.CubeBlock.K8.carryS, val_bind, val_pure]
    exact carry_in hE up gs _ fun s hs => (cross_in hE up g o s hs).mono (by omega)

/-! ### Reading -/

theorem legs_read (R : Room σ B A) {L : Nums.LegS} (h : DynLIS.CubeBlock.K8.Held B A m L) {i : ℕ} {j : ℤ} (hi : (i : ℤ) ≤ Far σ) (hj : |j| ≤ Far σ) : Own.K8.readS σ L i j := by
  have l := R.lin; have f := far_top σ; have j' := abs_le.1 hj; have o := R.one; have x : -B ≤ L.env.X ∧ L.env.X ≤ B := abs_le.1 h.env.2.1
  refine ⟨snap_read R h.env.2.2.2.2 i (h.env.2.1.trans (by omega)) (hj.trans (by omega)), by far, fun _ _ => sum_safe R.sums (by omega) (by nlinarith) h.log i _, ?_⟩
  rintro y hy z hz
  have a : |y| ≤ (B + 1) ^ 2 := by rw [hy]; exact snap_read_near (by omega) h.env.2.2.2.2 i _
  have b : |z| ≤ (B + 1) ^ 2 * A := by rw [hz]; exact sum_near R.sums h.log i _
  rw [abs_le] at a b
  have : (B + 1) ^ 2 * A ≤ (B + 1) ^ 2 * (A + 1) := by nlinarith [sq_nonneg (B + 1)]
  far

theorem legs_read_near (hB : 0 ≤ B) (hA : 0 ≤ A) {L : Nums.LegS} (h : DynLIS.CubeBlock.K8.Held B A m L) (i : ℕ) (j : ℤ) : |(DynLIS.CubeBlock.K8.readS DynLIS.CubeBlock.K8.real L i j).val| ≤ (B + 1) ^ 2 * (A + 1) := by
  have a := snap_read_near hB h.env.2.2.2.2 i (L.env.X, j)
  have b := sum_near hA h.log i (j - L.env.X)
  simp only [DynLIS.CubeBlock.K8.readS, val_bind, val_pure]
  refine (abs_add_le _ _).trans ?_
  have e : (B + 1) ^ 2 * (A + 1) = (B + 1) ^ 2 + (B + 1) ^ 2 * A := by ring
  rw [e]
  exact add_le_add a b

end RangeLIS.Machine.BlocksSafe
