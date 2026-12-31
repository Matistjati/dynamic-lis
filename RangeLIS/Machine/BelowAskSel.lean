import RangeLIS.Machine.BelowAskSpace

/-!
# A query of the n^(4/9) structure fits into words (4): the selector of a term

The conditions of `SelDefs.lean` for a selector with bounded numbers (`SelOk`): one path (`full_safe`), an interval of sites (`part_safe`), the sites that are there (`clip_safe`), the best value (`best_ok`) and its first and last site (`read_safe`).
A search asks its test only between its ends, so every site is at most `Y + 2`; names are at most `Y`; arguments of the matrix are arbitrary.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Below.Ask

open RangeLIS RangeLIS.BelowHalf RangeLIS.Steps
open BlocksSafe (Far Top far_top far_pos fit_far first_safe last_safe)
open RangeLIS.BelowHalf.Dual (first_near last_near)
open C.RangeLIS.BelowHalf

variable {σ : Setting} {Y V W M₀ c₀ : ℤ} {S : Sel.Src} {B : Sel.Frame} {T : Sel.Tree} {s : Sel.Seed} {d0 : ℤ → ℤ → Prop} {d1 : ℤ → Prop} {d2 : ℤ → ℤ → Prop} {d3 : ℤ → Prop}

/-- Values up to a multiple of `V` fit. -/
theorem Space.fits (R : Space σ Y V) {z : ℤ} (h : |z| ≤ 2 ^ 10 * V + 2 ^ 20) : σ.fits z = true := fit_far (by have := R.val; have := far_pos (σ := σ); omega)

theorem Space.top (R : Space σ Y V) : 2 * (2 ^ 10 * V + 2 ^ 20) + 1 ≤ Top σ := by have := R.val; have := far_pos (σ := σ); have := far_top σ; omega

/-- A search between two numbers of this size. -/
theorem Space.first (R : Space σ Y V) {lo hi : ℤ} {p : ℤ → Steps Bool} {D : ℤ → Prop} (h1 : |lo| ≤ V) (h2 : |hi| ≤ V) (hD : ∀ i, lo ≤ i → i ≤ hi → D i) :
    C.DynLIS.CubeBlock.K3.first.Safe σ lo hi p D := by
  have := R.one; have := R.le
  exact first_safe R.top (by omega) (by omega) hD

theorem Space.last (R : Space σ Y V) {lo hi : ℤ} {p : ℤ → Steps Bool} {D : ℤ → Prop} (h1 : |lo| ≤ V) (h2 : |hi| ≤ V) (hD : ∀ i, lo ≤ i → i ≤ hi → D i) :
    C.DynLIS.CubeBlock.K3.last.Safe σ lo hi p D := by
  have := R.one; have := R.le
  exact last_safe R.top (by omega) (by omega) hD

variable (R : Space σ Y V)
include R

theorem turn_safe {sw : Array (ℤ × ℤ)} (h : (sw.size : ℤ) ≤ 2 * Y + 3) (x : ℤ) : Sel.Tree.turn.Safe σ sw x := by
  have := R.one; have := R.le
  exact ⟨R.fits (by rw [abs_le]; omega), R.last (by simp; omega) (by rw [abs_le]; omega) fun _ _ _ => trivial⟩

section
variable (h : SelOk Y W M₀ S B T d0 d1 d2 d3) (hV : W + M₀ ≤ V)
include h hV

theorem bid_safe {i z : ℤ} (hi : |i| ≤ Y) (hz : |z| ≤ Y + 2) (x : ℤ) : Sel.Tree.bid.Safe σ S i x z d0 d1 d2 d3 := by
  refine ⟨h.safe.F i z hi hz, h.safe.M z x hz, ?_⟩
  rintro _ rfl _ rfl
  have a := abs_le.1 (h.small.F i z); have b := abs_le.1 (h.small.M z x)
  have := R.one; have := R.le
  exact R.fits (by rw [abs_le]; omega)

omit h in
theorem full_safe (h : SelOk Y W M₀ S B T d0 d1 d2 d3) {i : ℤ} (hi : |i| ≤ Y) (x : ℤ) {U : Sel.Tree} (h1 : U.In (Y + 2)) (h2 : U.Thin (2 * Y + 3)) : Sel.Tree.full.Safe σ S i x U d0 d1 d2 d3 := by
  refine ⟨fun i _ U => |i| ≤ Y ∧ U.In (Y + 2) ∧ U.Thin (2 * Y + 3), ⟨hi, h1, h2⟩, ?_⟩
  rintro i x U ⟨hi, h1, h2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro l r rfl; exact bid_safe R h hV hi h1.2 x
  · rintro l r sw p q rfl; exact turn_safe R h2.1 x
  · rintro l r sw p q rfl _ _ _; exact ⟨hi, h1.2.2.2.2, h2.2.2⟩
  · rintro l r sw p q rfl _ _ _; exact ⟨hi, h1.2.2.2.1, h2.2.1⟩

/-- **An interval of sites.** -/
theorem part_safe {i : ℤ} (hi : |i| ≤ Y) (x a : ℤ) {b : ℤ} (hb : |b| ≤ Y + 2) : Sel.Tree.part.Safe σ S i x a b T d0 d1 d2 d3 := by
  refine ⟨fun i _ _ b U => |i| ≤ Y ∧ |b| ≤ Y + 2 ∧ U.In (Y + 2) ∧ U.Thin (2 * Y + 3), ⟨hi, hb, h.tree, h.thin⟩, ?_⟩
  rintro i x a b U ⟨hi, hb, h1, h2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro l r rfl; exact bid_safe R h hV hi (abs_min_le_max_abs_abs.trans (max_le hb h1.2)) x
  · rintro l r sw p q rfl _; exact full_safe R hV h hi x h1 h2
  · rintro l r sw p q rfl _ _; exact ⟨hi, hb, h1.2.2.2.1, h2.2.1⟩
  · rintro l r sw p q rfl _ _ _; exact ⟨hi, hb, h1.2.2.2.2, h2.2.2⟩
  · rintro l r sw p q rfl _ _ _; exact ⟨hi, hb, h1.2.2.2.1, h2.2.1⟩
  · rintro l r sw p q rfl _ _ _; exact ⟨hi, hb, h1.2.2.2.2, h2.2.2⟩

omit hV in
theorem clip_safe {i : ℤ} (hi : |i| ≤ Y) (x a b : ℤ) : Sel.Tree.clip.Safe σ S B i x a b d0 d1 d2 d3 := by
  have := R.one; have := R.le
  have s0 := h.frame.s0; have s1 := h.frame.s1
  refine ⟨h.safe.low i hi, R.last (by omega) (by omega) fun z h1 h2 => h.safe.adm z ?_⟩
  rw [abs_le] at *; omega

omit R hV in
/-- What is left of an interval is small. -/
theorem clip_in {i x a b : ℤ} {c : ℤ × ℤ} (e : c = (Sel.Tree.clip S B i x a b).val) (h1 : c.1 ≤ c.2) : -Y ≤ c.1 ∧ c.2 ≤ Y := by
  subst e
  have s0 := abs_le.1 h.frame.s0; have s1 := abs_le.1 h.frame.s1
  simp only [Sel.Tree.clip, val_bind, val_pure] at h1 ⊢
  have key : ∀ p : ℤ → Steps Bool, (DynLIS.CubeBlock.K3.last B.s0 B.s1 p).val ≤ B.s1 ∨ (DynLIS.CubeBlock.K3.last B.s0 B.s1 p).val < B.s0 := fun p => by have := last_near p B.s0 B.s1; omega
  have k := key fun z => do let t ← S.adm z; return decide (t ≤ x)
  omega

/-- **The best value over the sites `a … b`.** -/
theorem best_ok {i : ℤ} (hi : |i| ≤ Y) (x a b : ℤ) : Sel.Tree.best.Safe σ S B T i x a b d0 d1 d2 d3 := by
  refine ⟨clip_safe R h hi x a b, fun c e h1 => part_safe R h hV hi x _ ?_⟩
  have := clip_in h e h1
  rw [abs_le]; omega

/-- **The best value with its first and its last site.** -/
theorem read_safe {i : ℤ} (hi : |i| ≤ Y) (x a b : ℤ) : Sel.Tree.read.Safe σ S B T i x a b d0 d1 d2 d3 := by
  have := R.one; have := R.le
  refine ⟨clip_safe R h hi x a b, fun c e h1 => part_safe R h hV hi x _ ?_, fun c e h1 _ _ => R.first ?_ ?_ fun z z1 z2 => part_safe R h hV hi x _ ?_, fun c e h1 _ _ => R.last ?_ ?_ fun z z1 z2 => part_safe R h hV hi x _ ?_⟩
  all_goals have := clip_in h e h1; rw [abs_le]; omega

end

end RangeLIS.Machine.Below.Ask
