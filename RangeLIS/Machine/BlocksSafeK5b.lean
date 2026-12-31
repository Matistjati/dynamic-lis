import RangeLIS.Machine.BlocksSafeK5

/-!
# The numbers of an operation fit: the selector of a strip, build and repair

The parts: the columns and sources of a stretch, and the changes of a table for **any** test `q` with the domain `D`. The operations are in `BlocksSafeK5c.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS.CubeBlock DynLIS.CubeOuter RangeLIS RangeLIS.Steps
open C.DynLIS.CubeBlock

variable {σ : Setting} {A B V : ℤ} {g : DynLIS.CubeBlock.K5.Base}

/-! ### The columns and the sources of a stretch -/

theorem cols_safe (R : Room σ B A) {o : Eyes} (e : Sees σ V o) (hg : g.Fits B) {a b : ℤ} (h : Rows B a b) : Own.K5.colsOf σ o g a b := by
  have hB := R.one
  have l := R.lin
  have f := far_top σ
  have w := rows_of hg
  unfold Rows at h w
  have ha := small_far R (z := a) (abs_le.2 (by omega))
  have hb := small_far R (z := b) (abs_le.2 (by omega))
  have pb := abs_le.1 (e.p b hb)
  have b' := abs_le.1 hb
  have row : ∀ x, -g.X ≤ x → x ≤ g.Y → |x| ≤ Far σ := fun x h1 h2 => small_far R (abs_le.2 (by omega))
  refine ⟨R.half.2 ha, R.half.2 hb, ?_, ?_⟩
  · rintro _ rfl
    refine first_safe (σ := σ) (B := B + 2) (by omega) (abs_le.2 (by omega)) (abs_le.2 (by omega)) fun x h1 h2 => ⟨R.half.2 (row x h1 h2), by fits, ?_⟩
    rintro _ rfl
    have := abs_le.1 (e.q x (row x h1 h2)); have := abs_le.1 (row x h1 h2); fits
  · rintro _ rfl
    exact last_safe (σ := σ) (B := B + 2) (by omega) (abs_le.2 (by omega)) (abs_le.2 (by omega)) fun x h1 h2 => R.half.2 (row x h1 h2)

theorem srcs_safe (R : Room σ B A) {o : Eyes} (e : Sees σ V o) (hg : g.Fits B) {a b : ℤ} (h : Rows B a b) : Own.K5.srcsOf σ o g a b := by
  have hB := R.one
  have l := R.lin
  have f := far_top σ
  have n := hg.src.1
  have n0 : (0 : ℤ) ≤ g.src.size := Nat.cast_nonneg _
  unfold Rows at h
  have ha := small_far R (z := a) (abs_le.2 (by omega))
  have hb := small_far R (z := b) (abs_le.2 (by omega))
  have pa := abs_le.1 (e.p a ha)
  have a' := abs_le.1 ha
  refine ⟨R.half.2 ha, R.half.2 hb, ?_, ?_, ?_, ?_⟩
  all_goals intros; subst_vars
  all_goals first
    | fits
    | exact first_safe (σ := σ) (B := B + 2) (by omega) (abs_le.2 (by omega)) (abs_le.2 (by omega)) fun _ _ _ => trivial
    | exact last_safe (σ := σ) (B := B + 2) (by omega) (abs_le.2 (by omega)) (abs_le.2 (by omega)) fun _ _ _ => by fits

theorem srcs_near (o : Eyes) (g : DynLIS.CubeBlock.K5.Base) (a b : ℤ) :
    0 ≤ (DynLIS.CubeBlock.K5.srcsOf o g a b).val.1 ∧ (DynLIS.CubeBlock.K5.srcsOf o g a b).val.1 ≤ g.src.size ∧ -1 ≤ (DynLIS.CubeBlock.K5.srcsOf o g a b).val.2 ∧ (DynLIS.CubeBlock.K5.srcsOf o g a b).val.2 ≤ g.src.size - 1 := by
  simp only [DynLIS.CubeBlock.K5.srcsOf, val_bind, val_pure]
  have := DynLIS.CubeBlock.K3.first_near (fun i => do tick; return decide ((g.point i).1 ≤ (o.P b).val)) 0 (g.src.size - 1)
  have := DynLIS.CubeBlock.K3.last_near (fun i => do tick; return decide ((g.point i).2 ≤ (o.P a).val + a)) 0 (g.src.size - 1)
  omega

/-! ### Tables, for any test `q` that is safe where `D` holds -/

variable {q : ℤ → ℤ → Run Bool} {D : ℤ → ℤ → Prop}

theorem sweep_safe (R : Room σ B A) {i₁ d N : ℤ} (h1 : -B + 1 ≤ i₁) (h2 : i₁ ≤ B) (hN : N ≤ B) (hd : |d| ≤ B) {cs : List ℤ} (hc : ∀ c ∈ cs, |c| ≤ B ∧ ∀ i, |i| ≤ B → D i c) {cur : ℤ} (c1 : -B ≤ cur) (c2 : cur ≤ N)
    {θ : SegMap} (hθ : Nums.segMap B θ) : K5.sweep.Safe σ SegMap mapOps q i₁ d cs cur θ (Dom.sel.M_dom0 σ) (Dom.sel.M_dom1 σ) (Dom.sel.M_dom2 σ) D := by
  have hB := R.one
  have l := R.lin
  have f := far_top σ
  refine ⟨fun i' d' cs cur θ => i' = i₁ ∧ d' = d ∧ (∀ c ∈ cs, |c| ≤ B ∧ ∀ i, |i| ≤ B → D i c) ∧ (-B ≤ cur ∧ cur ≤ N) ∧ Nums.segMap B θ, ⟨rfl, rfl, hc, ⟨c1, c2⟩, hθ⟩, ?_⟩
  rintro i₁ d cs cur θ ⟨rfl, rfl, hc, ⟨c1, c2⟩, hθ⟩
  have near := fun p => DynLIS.CubeBlock.K3.first_near p i₁ cur
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl - - -; exact set_safe (by omega) hθ _ _ (abs_le.2 (by omega))
  · rintro c cs rfl
    exact first_safe (σ := σ) (B := B) (by omega) (abs_le.2 (by omega)) (abs_le.2 (by omega)) fun i a b => (hc c List.mem_cons_self).2 i (abs_le.2 (by omega))
  · rintro c cs rfl _ rfl - - -; exact set_safe (by omega) hθ _ _ (abs_le.2 (by omega))
  · rintro c cs rfl _ rfl _ rfl
    have := near fun i => q i c
    exact ⟨rfl, rfl, fun x hx => hc x (List.mem_cons_of_mem _ hx), by omega, Nums.set_map hθ _ _ (hc c List.mem_cons_self).1⟩
  · rintro c cs rfl _ rfl
    have := near fun i => q i c
    fits

theorem anew_safe (R : Room σ B A) (hg : g.Fits B) {J : ℤ × ℤ} (hJ : DynLIS.CubeBlock.K5.Cols g J) (hD : ∀ i x : ℤ, |i| ≤ B → |x| ≤ B → D i x) {k : ℕ} {i : ℤ} (h1 : -B ≤ i) (h2 : i + k ≤ B)
    {θ : SegMap} (hθ : Nums.segMap B θ) : K5.anew.Safe σ SegMap mapOps q J.1 J.2 k i θ (Dom.sel.M_dom0 σ) (Dom.sel.M_dom1 σ) (Dom.sel.M_dom2 σ) D := by
  have hB := R.one
  have l := R.lin
  have f := far_top σ
  have j := hJ
  unfold DynLIS.CubeBlock.K5.Cols at j
  have gx' := hg.x; have gy' := hg.y
  have ax := abs_le.1 (le_refl |g.X|); have ay := abs_le.1 (le_refl |g.Y|)
  refine ⟨fun a b k i θ => a = J.1 ∧ b = J.2 ∧ (-B ≤ i ∧ i + k ≤ B) ∧ Nums.segMap B θ, ⟨rfl, rfl, ⟨h1, h2⟩, hθ⟩, ?_⟩
  rintro _ _ k i θ ⟨rfl, rfl, ⟨h1, h2⟩, hθ⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro k rfl
    push_cast at h2
    exact first_safe (σ := σ) (B := B) (by omega) (abs_le.2 (by omega)) (abs_le.2 (by omega)) fun x a b => hD i x (abs_le.2 (by omega)) (abs_le.2 (by omega))
  · rintro k rfl _ rfl - - -
    push_cast at h2
    exact set_safe (by omega) hθ _ _ (abs_le.2 (by omega))
  · rintro k rfl _ rfl _ rfl
    push_cast at h2
    exact ⟨rfl, rfl, by omega, Nums.set_map hθ _ _ (hg.col (hJ.first _))⟩
  · rintro k rfl
    push_cast at h2
    fits

theorem patch_safe (R : Room σ B A) (hg : g.Fits B) {J : ℤ × ℤ} (hJ : DynLIS.CubeBlock.K5.Cols g J) (hD : ∀ i x : ℤ, |i| ≤ B → |x| ≤ B → D i x) {I : ℤ × ℤ} (hI : 0 ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ B - 1) {c₁ c₂ : ℤ}
    (d1 : DynLIS.CubeBlock.K5.Col g c₁) (d3 : DynLIS.CubeBlock.K5.Col g (c₂ + 1)) {ev : List ℤ} (hev : ∀ c ∈ ev, |c| ≤ B) {θ : SegMap} (hθ : Nums.segMap B θ) :
    K5.patch.Safe σ SegMap mapOps q ev c₁ c₂ I J θ (Dom.sel.M_dom0 σ) (Dom.sel.M_dom1 σ) (Dom.sel.M_dom2 σ) D := by
  have hB := R.one
  have l := R.lin
  have f := far_top σ
  have b1 := hg.col d1
  have b3 := hg.col d3
  have a1 := abs_le.1 b1
  have a3 := abs_le.1 b3
  have near : ∀ (c : Prop) [Decidable c] (p : ℤ → Run Bool), I.1 ≤ (if c then DynLIS.CubeBlock.K3.first I.1 I.2 p else pure I.1 : Run ℤ).val ∧ (if c then DynLIS.CubeBlock.K3.first I.1 I.2 p else pure I.1 : Run ℤ).val ≤ I.2 + 1 := by
    intro c _ p
    have := DynLIS.CubeBlock.K3.first_near p I.1 I.2
    split_ifs
    · omega
    · simp only [val_pure]; omega
  have near' : ∀ (c : Prop) [Decidable c] (p : ℤ → Run Bool), I.1 ≤ (if c then DynLIS.CubeBlock.K3.first I.1 I.2 p else pure (I.2 + 1) : Run ℤ).val ∧ (if c then DynLIS.CubeBlock.K3.first I.1 I.2 p else pure (I.2 + 1) : Run ℤ).val ≤ I.2 + 1 := by
    intro c _ p
    have := DynLIS.CubeBlock.K3.first_near p I.1 I.2
    split_ifs
    · omega
    · simp only [val_pure]; omega
  have one : ∀ {p : ℤ → Run Bool} {E : ℤ → Prop}, (∀ x : ℤ, |x| ≤ B → E x) → K3.first.Safe σ I.1 I.2 p E := fun h =>
    first_safe (B := B) (by omega) (abs_le.2 (by omega)) (abs_le.2 (by omega)) fun x _ _ => h x (abs_le.2 (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact one fun x hx => ⟨by fits, hD x _ hx b3⟩
  · intro h
    have : |c₁ - 1| ≤ B := by unfold DynLIS.CubeBlock.K5.Cols at hJ; have := abs_le.1 (show |g.X| ≤ B by have := hg.x; omega); have := abs_le.1 (show |g.Y| ≤ B by have := hg.y; omega); rw [abs_le]; omega
    exact one fun x hx => ⟨by fits, hD x _ hx this⟩
  · intro _; fits
  · fits
  · rintro _ rfl
    have := near' (J.1 < c₁) fun i => q i (c₁ - 1)
    fits
  · rintro _ rfl _ rfl
    have u := near (c₂ < J.2) fun i => q i (c₂ + 1)
    have v := near' (J.1 < c₁) fun i => q i (c₁ - 1)
    exact sweep_safe R (N := I.2) (by omega) (by omega) (by omega) b3 (fun c hc => ⟨hev c hc, fun i hi => hD i c hi (hev c hc)⟩) (by omega) (by omega) hθ

end RangeLIS.Machine.BlocksSafe
