import RangeLIS.Machine.BlocksSafeK6

/-!
# The numbers of an operation fit: the kernels of a strip, moving the cells at a box

`Reads N V f D`: the table `f` is safe (domain `D`) and at most `V` for rows and columns up to `N`. For any two such tables the change of a kernel in a box is safe (`patch6_safe`). The parts: `rows_safe`,
`strand_safe`, `shift6_safe`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS.CubeBlock DynLIS.CubeOuter RangeLIS RangeLIS.Steps
open C.DynLIS.CubeBlock

variable {σ : Setting} {A B E N V : ℤ}

structure Reads (N V : ℤ) (f : ℤ → ℤ → Run ℤ) (D : ℤ → ℤ → Prop) : Prop where
  ok : ∀ s t, |s| ≤ N → |t| ≤ N → D s t
  near : ∀ s t, |s| ≤ N → |t| ≤ N → |(f s t).val| ≤ V

variable {f old new : ℤ → ℤ → Run ℤ} {D D' : ℤ → ℤ → Prop}

theorem Reads.dom (h : Reads N V f D) (hD : ∀ s t, D s t → D' s t) : Reads N V f D' := ⟨fun s t a b => hD s t (h.ok s t a b), h.near⟩

/-- Rows and columns change their places. -/
theorem Reads.flip (h : Reads N V f D) : Reads N V (fun s t => f (-t) (-s)) fun s t => True → D (-t) (-s) :=
  ⟨fun s t a b _ => h.ok _ _ (by rwa [abs_neg]) (by rwa [abs_neg]), fun s t a b => h.near _ _ (by rwa [abs_neg]) (by rwa [abs_neg])⟩

/-! ### The rows at a box -/

theorem rows_safe (hf : Reads N V f D) (hV : 4 * V ≤ Top σ) (hN : 2 * N + 1 ≤ Top σ) {a b c d : ℤ} (ha : |a| ≤ N) (hb : |b| ≤ N) (hc : |c| ≤ N) (hd : |d| ≤ N) : K6.rowsIn.Safe σ f c d a b D := by
  refine ⟨fun c' d' a b => c' = c ∧ d' = d ∧ |a| ≤ N ∧ |b| ≤ N, ⟨rfl, rfl, ha, hb⟩, ?_⟩
  rintro c d a b ⟨rfl, rfl, ha, hb⟩
  have n1 := abs_le.1 (hf.near b d hb hd)
  have n2 := abs_le.1 (hf.near a c ha hc)
  have n3 := abs_le.1 (hf.near a d ha hd)
  have n4 := abs_le.1 (hf.near b c hb hc)
  have a' := abs_le.1 ha
  have b' := abs_le.1 hb
  repeat' apply And.intro
  all_goals intros
  all_goals subst_vars
  all_goals first
    | fits
    | exact hf.ok _ _ (by assumption) (by assumption)
    | exact ⟨rfl, rfl, by first | assumption | (rw [abs_le]; omega), by first | assumption | (rw [abs_le]; omega)⟩

theorem rows_range (f : ℤ → ℤ → Run ℤ) (c d : ℤ) : ∀ (k : ℕ) (a b : ℤ), (b - a).toNat ≤ k → ∀ e ∈ (DynLIS.CubeBlock.K6.rowsIn f c d a b).val, a ≤ e ∧ e < b := by
  intro k
  induction k with
  | zero => intro a b h; rw [DynLIS.CubeBlock.K6.rowsIn]; simp [show ¬ a < b by omega]
  | succ k ih =>
    intro a b h e
    rw [DynLIS.CubeBlock.K6.rowsIn]
    simp only [val_bind]
    split
    · simp only [val_bind, val_ite]
      split
      · simp
      split
      · simp only [val_pure, List.mem_singleton]; omega
      · simp only [val_bind, val_appendL, List.mem_append]
        rintro (h | h)
        · have := ih a ((a + b) / 2) (by omega) e h; omega
        · have := ih ((a + b) / 2) b (by omega) e h; omega
    · simp

/-! ### The column of a row -/

theorem strand_safe (hf : Reads N V f D) (hV : 4 * V ≤ Top σ) (hN : 2 * N + 1 ≤ Top σ) {c d e : ℤ} (hc : |c| ≤ N) (hd : |d| + 1 ≤ N) (he : |e| + 1 ≤ N) : K6.strand.Safe σ f c d e D := by
  have c' := abs_le.1 hc
  have d' := abs_le.1 (show |d| ≤ N - 1 by omega)
  have e' := abs_le.1 (show |e| ≤ N - 1 by omega)
  have e0 : |e| ≤ N := by omega
  have e1 : |e + 1| ≤ N := abs_le.2 (by omega)
  have n1 := abs_le.1 (hf.near (e + 1) c e1 hc)
  have n2 := abs_le.1 (hf.near e c e0 hc)
  refine ⟨by fits, hf.ok _ _ e1 hc, hf.ok _ _ e0 hc, by fits, ?_⟩
  rintro _ rfl _ rfl
  refine first_safe (σ := σ) (B := N) hN hc (abs_le.2 (by omega)) fun j h1 h2 => ?_
  have j1 : |j + 1| ≤ N := abs_le.2 (by omega)
  refine ⟨by fits, by fits, hf.ok _ _ e1 j1, by fits, hf.ok _ _ e0 j1, by fits, ?_⟩
  rintro _ rfl _ rfl
  have := abs_le.1 (hf.near (e + 1) (j + 1) e1 j1)
  have := abs_le.1 (hf.near e (j + 1) e0 j1)
  fits

/-! ### Moving cells -/

theorem shift6_safe (hB : 2 * B + 1 ≤ Top σ) {l : DynLIS.CubeBlock.K6.Moves} {w : CellSum} (hA : 0 ≤ A) (hl : A + 2 * l.length + 1 ≤ Top σ) (h : Nums.cellSum B A w) : Own.K6.shift σ l w := by
  refine ⟨fun l w => ∃ A : ℤ, 0 ≤ A ∧ A + 2 * l.length + 1 ≤ Top σ ∧ Nums.cellSum B A w, ⟨A, hA, hl, h⟩, ?_⟩
  rintro l w ⟨A, hA, hl, h⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro m l rfl _ _ _
    rw [List.length_cons] at hl; push_cast at hl
    exact add_safe hA hB h _ _ (by rw [abs_neg, abs_one]; omega)
  · rintro m l rfl _ rfl _ _ _
    rw [List.length_cons] at hl; push_cast at hl
    have a := Nums.add_cells hA h m.1 m.2.1 (-1)
    rw [abs_neg, abs_one] at a
    exact add_safe (by omega) hB a _ _ (by rw [abs_one]; omega)
  · rintro m l rfl _ rfl _ rfl
    rw [List.length_cons] at hl; push_cast at hl
    have a := Nums.add_cells hA h m.1 m.2.1 (-1)
    rw [abs_neg, abs_one] at a
    have b := Nums.add_cells (by omega) a m.1 m.2.2 1
    rw [abs_one] at b
    exact ⟨A + 1 + 1, by omega, by omega, b⟩

/-! ### The change in a box -/

theorem box_reads (h : Reads N V old D) (h' : Reads N V new D') (r₀ r₁ s₀ s₁ : ℤ) : Reads N V (DynLIS.CubeBlock.K6.inBox old new r₀ r₁ s₀ s₁) fun s t => True → K6.inBox.Safe σ old new r₀ r₁ s₀ s₁ s t D D' :=
  ⟨fun s t a b _ => ⟨fun _ => h'.ok s t a b, fun _ => h.ok s t a b⟩, fun s t a b => by
    unfold DynLIS.CubeBlock.K6.inBox
    split_ifs
    · exact h'.near s t a b
    · exact h.near s t a b⟩

theorem patch6_safe (h : Reads N V old D) (h' : Reads N V new D') (hV : 4 * V ≤ Top σ) (hN : 2 * N + 1 ≤ Top σ) (hB : 2 * B + 1 ≤ Top σ) (hA : 0 ≤ A) (hS : A + 4 * N + 1 ≤ Top σ) {r₀ r₁ s₀ s₁ : ℤ} (a₀ : |r₀| + 2 ≤ N)
    (a₁ : |r₁| + 2 ≤ N) (b₀ : |s₀| + 2 ≤ N) (b₁ : |s₁| + 2 ≤ N) {w : CellSum} (hw : Nums.cellSum B A w) : Own.K6.patch σ old new r₀ r₁ s₀ s₁ w D D' := by
  have r0 := abs_le.1 (show |r₀| ≤ N - 2 by omega)
  have r1 := abs_le.1 (show |r₁| ≤ N - 2 by omega)
  have s0 := abs_le.1 (show |s₀| ≤ N - 2 by omega)
  have s1 := abs_le.1 (show |s₁| ≤ N - 2 by omega)
  have c0 : |s₀ - 1| ≤ N := abs_le.2 (by omega)
  have c1 : |s₁ + 1| ≤ N - 1 := abs_le.2 (by omega)
  have d0 : |r₀ - 1| ≤ N := abs_le.2 (by omega)
  have d1 : |r₁ + 1| ≤ N := abs_le.2 (by omega)
  have rng := rows_range old (s₀ - 1) (s₁ + 1) _ (r₀ - 1) (r₁ + 1) le_rfl
  have len := DynLIS.CubeBlock.K6.rows_length old (s₀ - 1) (s₁ + 1) _ (r₀ - 1) (r₁ + 1) le_rfl
  refine ⟨by fits, by fits, by fits, by fits, rows_safe h hV hN d0 d1 c0 (by omega), ?_, ?_, ?_, ?_⟩
  · rintro _ rfl
    refine traverseL_safe σ fun e he => ?_
    have := rng e he
    have he' : |e| ≤ N - 1 := abs_le.2 (by omega)
    exact ⟨by fits, by fits, strand_safe h hV hN c0 (by omega) (by omega), by fits, by fits, strand_safe (box_reads h h' _ _ _ _) hV hN c0 (by omega) (by omega)⟩
  · rintro _ rfl _ rfl; exact filterL_safe σ fun _ _ => True.intro
  · rintro _ rfl _ rfl; exact mapL_safe σ fun _ _ => True.intro
  · rintro _ rfl _ rfl _ rfl
    refine shift6_safe hB hA ?_ hw
    rw [val_filterL, val_traverseL]
    refine le_trans (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 ((List.length_filter_le _ _).trans ((List.length_map _).le.trans len))) (by norm_num)) A) 1) ?_
    omega

end RangeLIS.Machine.BlocksSafe
