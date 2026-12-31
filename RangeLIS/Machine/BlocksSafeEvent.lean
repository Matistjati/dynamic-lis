import RangeLIS.Machine.BlocksSafeToggle

/-!
# The numbers of an operation fit (11): a point comes or goes

* `new_safe`: is the point present? `enter_safe`, `strips_safe`: the strip of the point and all later ones.
* **`legs_toggle`**: the operation, for any point with coordinates up to `B`. `A` is the bound of the sums before; `Room` is asked for the sums after it (`K8.step`).
* **`legs_spans`**: the numbers in the spans that it returns, for any point.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS C.DynLIS.CubeBlock RangeLIS.Steps
open DynLIS.CubeBlock.K8 (real)

variable {σ : Setting} {A B : ℤ} {m : ℕ} {E : DynLIS.CubeBlock.K8.Env DynLIS.CubeBlock.K4.Snap}

theorem new_safe (R : Room σ B A) {d : CellSum} (h : Nums.cellSum B A d) {z : Point} (hz : Nums.pt B z) : Own.K8.isNewS σ d z := by
  have l := R.lin; have f := far_top σ; have o := R.one; have z1 := abs_le.1 hz.1; have z2 := abs_le.1 hz.2
  have s : ∀ a b : ℤ, True → True → CellSum.sum.Safe σ d a b := fun a b _ _ => sum_safe R.sums (by omega) (by nlinarith) h a b
  have e : (B + 1) ^ 2 * A ≤ (B + 1) ^ 2 * (A + 1) := by nlinarith [sq_nonneg (B + 1)]
  have v : ∀ (a b x : ℤ), x = (real.dom.sum d a b).val → -(2 ^ 20 * x) ≤ Far σ ∧ 2 ^ 20 * x ≤ Far σ := fun a b x hx => by
    have : |x| ≤ (B + 1) ^ 2 * A := by rw [hx]; exact sum_near R.sums h a b
    have := abs_le.1 this
    omega
  refine ⟨by far, by far, s _ _, by far, s _ _, by far, s _ _, s _ _, ?_, ?_, ?_⟩
  · intro a ha b hb; have := v _ _ a ha; have := v _ _ b hb; far
  · intro a ha b hb c hc; have := v _ _ a ha; have := v _ _ b hb; have := v _ _ c hc; far
  · intro a ha b hb c hc d hd; have := v _ _ a ha; have := v _ _ b hb; have := v _ _ c hc; have := v _ _ d hd; far

section
variable (R : Room σ B (A + DynLIS.CubeBlock.K8.step B m)) (hA : 0 ≤ A) (hm : (m : ℤ) ≤ B)
include R hA hm

omit hm in
theorem step_rooms : Room σ B A ∧ Room σ B (A + 4 * m) ∧ Room σ B (A + (4 * B + 4)) := by
  have o := R.one
  unfold DynLIS.CubeBlock.K8.step at R
  exact ⟨R.mono o le_rfl hA (by omega), R.mono o le_rfl (by omega) (by omega), R.mono o le_rfl (by omega) (by omega)⟩

theorem enter_safe (hE : Nums.env B E) (hs : E.src.length ≤ m) (up : Bool) {z : Point} (hz : Nums.pt B z) {gs : List Nums.StageS} (h : ∀ g ∈ gs, DynLIS.CubeBlock.K8.Stage.Held B A g) : Own.K8.enterS σ E up z gs := by
  obtain ⟨R0, R1, R2⟩ := step_rooms R hA
  have l := R.lin; have f := far_top σ; have o := R.one
  have hs' : (E.src.length : ℤ) ≤ B := le_trans (by exact_mod_cast hs) hm
  refine ⟨fun E' _ z' gs => E' = E ∧ Nums.pt B z' ∧ ∀ g ∈ gs, DynLIS.CubeBlock.K8.Stage.Held B A g, ⟨rfl, hz, h⟩, ?_⟩
  rintro _ up z gs ⟨rfl, hz, h⟩
  have z1 := abs_le.1 hz.1; have z2 := abs_le.1 hz.2
  refine ⟨fun _ _ _ => by far, ?_, ?_, ?_, ?_⟩
  · rintro g xs rfl; exact cut_safe R _ hE.2.2.1 (h g List.mem_cons_self).hi (abs_le.2 (by omega))
  · rintro g xs rfl _ _ _; exact ⟨rfl, hz, fun g' hg => h g' (List.mem_cons_of_mem _ hg)⟩
  · rintro g xs rfl _ _ _; exact edit_safe R2 hA hE hs' up hz.2 (h g List.mem_cons_self)
  · rintro g xs rfl _ _ _ _ rfl
    exact carry_safe R1 hA hm hE hs up (fun g' hg => h g' (List.mem_cons_of_mem _ hg)) ((DynLIS.CubeBlock.K8.strip_length _ DynLIS.CubeBlock.K9.parts_even up z g).trans_le hs)
      fun s hs => (edit_in hE up z g s hs).mono (by omega)

theorem strips_safe {L : Nums.LegS} (h : DynLIS.CubeBlock.K8.Held B A m L) (up : Bool) {z : Point} (hz : Nums.pt B z) : Own.K8.stripsS σ up z L := by
  obtain ⟨R0, R1, R2⟩ := step_rooms R hA
  have l := R.lin; have f := far_top σ; have o := R.one; have z1 := abs_le.1 hz.1; have z2 := abs_le.1 hz.2
  refine ⟨by far, cut_safe R _ h.env.2.2.1 h.hi (abs_le.2 (by omega)), fun _ _ _ => enter_safe R hA hm h.env h.few up hz h.rest, fun _ _ _ => head_safe R2 hA h.env up hz.2 h.strip, ?_⟩
  rintro _ _ _ _ rfl
  exact carry_safe R1 hA hm h.env h.few up h.rest ((DynLIS.CubeBlock.K8.head_length L.env up z L.strip).trans_le h.few) fun s hs => (head_in h.strip up z s hs).mono (by omega)

end

/-- All spans on the way are in `-B-3 … B+3`. -/
theorem enter_in (hE : Nums.env B E) (up : Bool) (z : Point) : ∀ gs : List Nums.StageS, ∀ s ∈ (DynLIS.CubeBlock.K8.enterS real E up z gs).val.2, Span.In (B + 3) s
  | [], s, h => by simp [DynLIS.CubeBlock.K8.enterS] at h
  | g :: gs, s, h => by
    simp only [DynLIS.CubeBlock.K8.enterS, val_bind, val_ite] at h
    split_ifs at h
    · exact enter_in hE up z gs s h
    · exact carry_in hE up gs _ (fun s hs => (edit_in hE up z g s hs).mono (by omega)) s h

theorem strips_in {L : Nums.LegS} (h : DynLIS.CubeBlock.K8.Held B A m L) (up : Bool) (z : Point) : ∀ s ∈ (DynLIS.CubeBlock.K8.stripsS real up z L).val.2.2, Span.In (B + 3) s := by
  simp only [DynLIS.CubeBlock.K8.stripsS, val_bind, val_ite]
  split_ifs
  · exact enter_in h.env up z L.rest
  · exact carry_in h.env up L.rest _ fun s hs => (head_in h.strip up z s hs).mono (by omega)

theorem strips_few {L : Nums.LegS} (h : DynLIS.CubeBlock.K8.Held B A m L) (z : Point) : (DynLIS.CubeBlock.K8.stripsS real (DynLIS.CubeBlock.K8.isNewS real L.live z).val z L).val.2.2.length ≤ m := by
  have := (DynLIS.CubeBlock.K8.toggle_length DynLIS.CubeBlock.K9.parts_even L z).2.trans h.few
  simpa only [DynLIS.CubeBlock.K8.toggleS, val_bind, val_pure, val_mapL, List.length_map] using this

/-- **A point comes or goes.** -/
theorem legs_toggle (R : Room σ B (A + DynLIS.CubeBlock.K8.step B m)) (hA : 0 ≤ A) (hm : (m : ℤ) ≤ B) {L : Nums.LegS} (h : DynLIS.CubeBlock.K8.Held B A m L) {z : WaveLIS.Point} (hz : Nums.pt B z) : Own.K8.toggleS σ L z := by
  obtain ⟨R0, R1, R2⟩ := step_rooms R hA
  have l := R.lin; have f := far_top σ; have o := R.one
  have sgn : ∀ (b : Bool) (v : ℤ), v = (if b = true then 1 else -1) → |v| ≤ 1 := by rintro b _ rfl; split_ifs <;> simp
  have few := strips_few h z
  have s0 : 0 ≤ DynLIS.CubeBlock.K8.step B m := by unfold DynLIS.CubeBlock.K8.step; omega
  refine ⟨new_safe R0 h.live hz, fun b _ v hv _ _ _ => add_safe hA (by omega) h.live _ _ (by have := sgn b v hv; have := far_pos (σ := σ); omega), fun b _ => strips_safe R hA hm h b hz, ?_, ?_⟩
  · rintro _ rfl v hv r hr
    have hr1 : r.2.2.length ≤ m := by rw [hr]; exact few
    have hr2 : (r.2.2.length : ℤ) ≤ m := by exact_mod_cast hr1
    have hr3 : ∀ s ∈ r.2.2, Span.In (B + 3) s := by rw [hr]; exact strips_in h _ z
    refine each_safe (I := fun d k => k ≤ m ∧ Nums.cellSum B (A + 4 * (m - k)) d) ?_ ?_ ⟨hr1, Nums.cellSum_mono le_rfl (by omega) h.log⟩ (by push_cast; omega) fun s hs => (hr3 s hs).mono (by omega)
    · rintro d k ⟨h1, h2⟩; exact ⟨by omega, Nums.cellSum_mono le_rfl (by push_cast; omega) h2⟩
    · rintro d k i a b ⟨h1, h2⟩ hi ha
      have h1' : ((k + 1 : ℕ) : ℤ) ≤ m := by exact_mod_cast h1
      push_cast at h1'
      have p : (0 : ℤ) ≤ A + 4 * (m - ((k + 1 : ℕ) : ℤ)) := by push_cast; omega
      exact ⟨fun _ _ _ => box_safe (R1.mono o le_rfl (by omega) (by push_cast; omega)) p h2 hi ha (sgn _ v hv), by omega,
        Nums.cellSum_mono (A := A + 4 * (m - ((k + 1 : ℕ) : ℤ)) + 4) le_rfl (by push_cast; omega) (DynLIS.CubeBlock.K8.box_cells p h2 i a b (sgn _ v hv))⟩
  · rintro _ rfl _ rfl
    refine mapL_safe σ fun s hs => ?_
    have x : -B ≤ L.env.X ∧ L.env.X ≤ B := abs_le.1 h.env.2.1
    have t := strips_in h _ z s hs
    constructor <;> intro I e <;> have := abs_le.1 (t I e).1 <;> have := abs_le.1 (t I e).2 <;> far

/-- **The spans that it returns.** -/
theorem legs_spans {L : Nums.LegS} (h : DynLIS.CubeBlock.K8.Held B A m L) (z : WaveLIS.Point) : ∀ I : ℤ × ℤ, some I ∈ (DynLIS.CubeBlock.K8.toggleS DynLIS.CubeBlock.K8.real L z).val.2 → |I.1| ≤ 2 * B + 4 ∧ |I.2| ≤ 2 * B + 4 := by
  intro I hI
  simp only [DynLIS.CubeBlock.K8.toggleS, val_bind, val_pure, val_mapL] at hI
  obtain ⟨s, hs, e⟩ := List.mem_map.1 hI
  have x : -B ≤ L.env.X ∧ L.env.X ≤ B := abs_le.1 h.env.2.1
  have t := strips_in h _ z s hs
  rcases s with _ | J
  · simp [DynLIS.CubeBlock.K8.toKeys] at e
  · have a := abs_le.1 (t J rfl).1; have b := abs_le.1 (t J rfl).2
    simp only [DynLIS.CubeBlock.K8.toKeys, Option.some.injEq] at e
    subst e
    exact ⟨abs_le.2 (by dsimp only; omega), abs_le.2 (by dsimp only; omega)⟩

end RangeLIS.Machine.BlocksSafe
