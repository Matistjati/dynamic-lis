import RangeLIS.Machine.BlocksRoom
import RangeLIS.CubeBlock.SizeSel

/-!
# The numbers of an operation fit: the selector of a strip

`Sees σ V o`: what the selector needs to know about the four programs `o` that read the strip and the scores. For all arguments up to `Far σ` the cuts are at most `2 Far σ`, and a score or an entry of the
matrix is at most `V`. That these programs are safe themselves is not said here: in the conditions below their domain is `σ.Half`, where `parts_safe` (`BlocksSafeLegs.lean`) proves them safe.

* `sel_probe`: the condition of a probe. The state has numbers up to `B` (`K5.Held`), the arguments are up to `Far σ`.
* `sel_probe_near`: the answer is at most `2 V`.

The operations that change the selector are in `BlocksSafeK5b.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS.CubeBlock DynLIS.CubeOuter RangeLIS RangeLIS.Steps
open C.DynLIS.CubeBlock

variable {σ : Setting} {A B V : ℤ}

structure Sees (σ : Setting) (V : ℤ) (o : Eyes) : Prop where
  p : ∀ s : ℤ, |s| ≤ Far σ → |(o.P s).val| ≤ 2 * Far σ
  q : ∀ s : ℤ, |s| ≤ Far σ → |(o.Q s).val| ≤ 2 * Far σ
  f : ∀ (i : ℕ) (w : ℤ), (i : ℤ) ≤ Far σ → |w| ≤ Far σ → |(o.f i w).val| ≤ V
  a : ∀ w t : ℤ, |w| ≤ Far σ → |t| ≤ Far σ → |(o.A w t).val| ≤ V
  top : V ≤ 2 ^ 50 * Far σ

/-! ### The arguments that occur -/

/-- A stretch of rows, also an empty one. -/
def Rows (B a b : ℤ) : Prop := (-B ≤ a ∧ a ≤ B + 1) ∧ -B - 1 ≤ b ∧ b ≤ B

theorem Rows.left {a b : ℤ} (h : Rows B a b) : Rows B a ((a + b) / 2) := by unfold Rows at *; omega
theorem Rows.right {a b : ℤ} (h : Rows B a b) : Rows B ((a + b) / 2 + 1) b := by unfold Rows at *; omega

theorem small_far (R : Room σ B A) {z : ℤ} (h : |z| ≤ B + 2) : |z| ≤ Far σ := h.trans (by have := R.lin; have := R.one; omega)

theorem rows_of {g : DynLIS.CubeBlock.K5.Base} (h : g.Fits B) : Rows B (-g.X) g.Y := by
  have := abs_le.1 (show |g.X| ≤ B by have := h.x; omega)
  have := abs_le.1 (show |g.Y| ≤ B by have := h.y; omega)
  unfold Rows; omega

/-! ### Reading -/

theorem corner_near (o : Eyes) {a b : ℤ} (h : Rows B a b) : |(DynLIS.CubeBlock.K5.corner o a b).val| ≤ B + 2 := by
  have := DynLIS.CubeBlock.K3.last_near (fun w => do let y ← o.P w; return decide (y = (o.P a).val)) a b
  simp only [DynLIS.CubeBlock.K5.corner, val_bind]
  unfold Rows at h
  rw [abs_le]; omega

theorem flat_safe (R : Room σ B A) {o : Eyes} (e : Sees σ V o) {i : ℕ} {t a b : ℤ} (hi : (i : ℤ) ≤ Far σ) (ht : |t| ≤ Far σ) (h : Rows B a b) : Own.K5.flatAt σ o i t a b := by
  have hB := R.one
  have l := R.lin
  have f := far_top σ
  have ab := h
  unfold Rows at ab
  have w := small_far R (corner_near o h)
  have hi' : |(i : ℤ)| ≤ Far σ := by rwa [abs_of_nonneg (Nat.cast_nonneg i)]
  refine ⟨⟨R.half.2 (small_far R (abs_le.2 (by omega))), ?_⟩, ?_, ?_, ?_⟩
  · rintro _ rfl
    exact last_safe (B := B + 2) (by omega) (abs_le.2 (by omega)) (abs_le.2 (by omega)) fun x _ _ => R.half.2 (small_far R (abs_le.2 (by omega)))
  · rintro _ rfl; exact ⟨R.half.2 hi', R.half.2 w⟩
  · rintro _ rfl; exact ⟨R.half.2 w, R.half.2 ht⟩
  · rintro _ rfl _ rfl _ rfl
    exact fit_abs ((abs_add_le _ _).trans (by have := e.f i _ hi w; have := e.a _ t w ht; have := e.top; omega))

theorem flat_near (R : Room σ B A) {o : Eyes} (e : Sees σ V o) {i : ℕ} {t a b : ℤ} (hi : (i : ℤ) ≤ Far σ) (ht : |t| ≤ Far σ) (h : Rows B a b) : |(DynLIS.CubeBlock.K5.flatAt o i t a b).val| ≤ 2 * V := by
  have w := small_far R (corner_near o h)
  simp only [DynLIS.CubeBlock.K5.flatAt, val_bind, val_pure]
  exact (abs_add_le _ _).trans (by have := e.f i _ hi w; have := e.a _ t w ht; omega)

theorem env_safe (R : Room σ B A) {o : Eyes} (e : Sees σ V o) {i : ℕ} {t : ℤ} (hi : (i : ℤ) ≤ Far σ) (ht : |t| ≤ Far σ) {T : DynLIS.CubeBlock.K5.Node SegMap} (hT : Nums.node B T) {a b : ℤ} (h : Rows B a b) :
    Own.K5.env σ o i t T a b := by
  have hB := R.one
  have l := R.lin
  have f := far_top σ
  refine ⟨fun i' t' T a b => i' = i ∧ t' = t ∧ Nums.node B T ∧ Rows B a b, ⟨rfl, rfl, hT, h⟩, ?_⟩
  rintro i t T a b ⟨rfl, rfl, hT, h⟩
  have ab := h
  unfold Rows at ab
  refine ⟨fun _ => flat_safe R e hi ht h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro θ l r rfl _; exact get_safe (B := B) (by omega) hT.1 _
  · rintro θ l r rfl _ _ _; exact ⟨rfl, rfl, hT.2.2, h.right⟩
  · rintro θ l r rfl _ _ _; fits
  · rintro θ l r rfl _ _ _; fits
  · rintro θ l r rfl _ _ _; exact ⟨rfl, rfl, hT.2.1, h.left⟩
  · rintro θ l r rfl _ _ _; fits

theorem env_near (R : Room σ B A) {o : Eyes} (e : Sees σ V o) {i : ℕ} {t : ℤ} (hi : (i : ℤ) ≤ Far σ) (ht : |t| ≤ Far σ) :
    ∀ (T : DynLIS.CubeBlock.K5.Node SegMap) (a b : ℤ), Rows B a b → |(DynLIS.CubeBlock.K5.env mapOps o i t T a b).val| ≤ 2 * V
  | .flat, a, b, h => by simpa [DynLIS.CubeBlock.K5.env] using flat_near R e hi ht h
  | .fork θ l r, a, b, h => by
    simp only [DynLIS.CubeBlock.K5.env, val_bind, val_ite]
    split_ifs
    · exact env_near R e hi ht r _ _ h.right
    · exact env_near R e hi ht l _ _ h.left

theorem wins_safe (R : Room σ B A) {o : Eyes} (e : Sees σ V o) {i t : ℤ} (hi : |i| ≤ Far σ) (ht : |t| ≤ Far σ) {l r : DynLIS.CubeBlock.K5.Node SegMap} (hl : Nums.node B l) (hr : Nums.node B r) {a b : ℤ}
    (h : Rows B a b) : Own.K5.wins σ o l r a b i t := by
  have hB := R.one
  have := R.lin
  have f := far_top σ
  have ab := h
  unfold Rows at ab
  have i' : ((i.toNat : ℕ) : ℤ) ≤ Far σ := by have := abs_le.1 hi; have := far_pos (σ := σ); omega
  exact ⟨by fits, env_safe R e i' ht hl h.left, by fits, by fits, env_safe R e i' ht hr h.right⟩

theorem ask5_safe (R : Room σ B A) {o : Eyes} (e : Sees σ V o) {i : ℕ} {t lo hi : ℤ} (hi' : (i : ℤ) ≤ Far σ) (ht : |t| ≤ Far σ) (hlo : lo ≤ B + 1) {T : DynLIS.CubeBlock.K5.Node SegMap} (hT : Nums.node B T) {a b : ℤ}
    (h : Rows B a b) : Own.K5.ask σ o i t lo hi T a b := by
  have hB := R.one
  have := R.lin
  have f := far_top σ
  refine ⟨fun i' t' lo' hi' T a b => i' = i ∧ t' = t ∧ lo' = lo ∧ hi' = hi ∧ Nums.node B T ∧ Rows B a b, ⟨rfl, rfl, rfl, rfl, hT, h⟩, ?_⟩
  rintro i t lo hi T a b ⟨rfl, rfl, rfl, rfl, hT, h⟩
  have ab := h
  unfold Rows at ab
  refine ⟨fun _ c => flat_safe R e hi' ht (by unfold Rows; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro θ l r rfl _; exact env_safe R e hi' ht hT h
  · rintro θ l r rfl _ _; exact ⟨rfl, rfl, rfl, rfl, hT.2.1, h.left⟩
  · rintro θ l r rfl _ _; fits
  · rintro θ l r rfl _ _; exact ⟨rfl, rfl, rfl, rfl, hT.2.2, h.right⟩
  · rintro θ l r rfl _ _; fits
  · rintro θ l r rfl _ _; fits

theorem ask5_near (R : Room σ B A) {o : Eyes} (e : Sees σ V o) {i : ℕ} {t lo hi : ℤ} (hi' : (i : ℤ) ≤ Far σ) (ht : |t| ≤ Far σ) (hlo : lo ≤ B + 1) :
    ∀ (T : DynLIS.CubeBlock.K5.Node SegMap) (a b : ℤ), Rows B a b → ∀ x, (DynLIS.CubeBlock.K5.ask mapOps o i t lo hi T a b).val = some x → |x| ≤ 2 * V
  | .flat, a, b, h, x => by
    simp only [DynLIS.CubeBlock.K5.ask, val_bind, val_ite]
    split_ifs with c
    · rintro ⟨⟩; exact flat_near R e hi' ht (by unfold Rows at *; omega)
    · rintro ⟨⟩
  | .fork θ l r, a, b, h, x => by
    simp only [DynLIS.CubeBlock.K5.ask, val_bind, val_ite]
    split_ifs
    · rintro ⟨⟩; exact env_near R e hi' ht _ _ _ h
    · rintro ⟨⟩
    · have p := ask5_near (hi := hi) R e hi' ht hlo l _ _ h.left
      have q := ask5_near (hi := hi) R e hi' ht hlo r _ _ h.right
      simp only [val_pure]
      generalize (DynLIS.CubeBlock.K5.ask mapOps o i t lo hi l a ((a + b) / 2)).val = u at *
      generalize (DynLIS.CubeBlock.K5.ask mapOps o i t lo hi r ((a + b) / 2 + 1) b).val = v at *
      cases u <;> cases v <;> rintro ⟨⟩
      · exact q _ rfl
      · exact p _ rfl
      · exact abs_max_le_max_abs_abs.trans (max_le (p _ rfl) (q _ rfl))

theorem sel_probe (R : Room σ B A) {o : Eyes} (e : Sees σ V o) {s : DynLIS.CubeBlock.K5.Sel SegMap} (h : DynLIS.CubeBlock.K5.Held B s) {i : ℕ} {t a b : ℤ} (hi : (i : ℤ) ≤ Far σ) (ht : |t| ≤ Far σ)
    (ha : |a| ≤ Far σ) (hb : |b| ≤ Far σ) : Own.selProbe σ o s i t a b := by
  have hB := R.one
  have l := R.lin
  have f := far_top σ
  have w := rows_of h.1
  have w' := w
  unfold Rows at w'
  rw [abs_le] at ha hb
  have lo : ∀ p, (DynLIS.CubeBlock.K3.first (max a (-s.base.X)) (min b s.base.Y) p).val ≤ B + 1 := fun p => (DynLIS.CubeBlock.K3.first_near p _ _).2.trans (by omega)
  have row : ∀ x, max a (-s.base.X) ≤ x → x ≤ min b s.base.Y → |x| ≤ Far σ := fun x h1 h2 => small_far R (abs_le.2 (by omega))
  have cut : ∀ x, |x| ≤ Far σ → σ.fits ((o.P x).val + x) = true := fun x hx => fit_abs ((abs_add_le _ _).trans (by have := e.p x hx; omega))
  have end' : |max a (-s.base.X)| ≤ Far σ ∧ |min b s.base.Y| ≤ Far σ := by constructor <;> rw [abs_le] <;> omega
  have hq := e.q t ht
  rintro - - - - -
  refine ⟨R.half.2 ht, ?_, ?_, ?_⟩
  · intros; subst_vars
    exact first_safe (σ := σ) (B := Far σ) (by omega) end'.1 end'.2 fun x h1 h2 => ⟨R.half.2 (row x h1 h2), by rintro _ rfl; exact cut x (row x h1 h2)⟩
  · intros; subst_vars
    exact last_safe (σ := σ) (B := Far σ) (by omega) end'.1 end'.2 fun x h1 h2 => ⟨R.half.2 (row x h1 h2), by rintro _ rfl; exact cut x (row x h1 h2), fit_abs ((abs_add_le _ _).trans (by omega))⟩
  · intros; subst_vars
    exact ask5_safe R e hi ht (lo _) h.2 w

/-- **The answer of a probe.** -/
theorem sel_probe_near (R : Room σ B A) {o : Eyes} (e : Sees σ V o) {s : DynLIS.CubeBlock.K5.Sel SegMap} (h : DynLIS.CubeBlock.K5.Held B s) {i : ℕ} {t : ℤ} (hi : (i : ℤ) ≤ Far σ) (ht : |t| ≤ Far σ) (a b : ℤ) :
    ∀ x, (DynLIS.CubeBlock.K5.probeS mapOps o s i t a b).val = some x → |x| ≤ 2 * V := by
  have w := rows_of h.1
  have w' := w
  unfold Rows at w'
  intro x
  simp only [DynLIS.CubeBlock.K5.probeS, val_bind, val_ite]
  split_ifs
  · exact ask5_near R e hi ht ((DynLIS.CubeBlock.K3.first_near _ _ _).2.trans (by omega)) _ _ _ w x
  · rintro ⟨⟩

end RangeLIS.Machine.BlocksSafe
