import RangeLIS.Machine.BlocksSafeK6f

/-!
# The numbers of an operation fit: the kernels of a strip, a new strip

`strip_build`: the condition of the build. The grid is at most `B`, the captured numbers of the two cuts too (`Nums.eye`), and there are at most `B` points; **the points are arbitrary**. What the new strip holds
is `K6.build_held`. The depth `bits n` of the products needs `2 ^ bits n` to fit; since `2 ^ bits n ≤ 2 n + 1` (`bits_pow`) it does, and the fact `Paid`, which the certificate offers here, is not used.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS.CubeBlock DynLIS.CubeOuter RangeLIS RangeLIS.Steps Hand
open C.DynLIS.CubeBlock

variable {σ : Setting} {A B E X Y : ℤ} {n b : ℕ} {p q : ℤ → Run ℤ} {P Q : ℤ → Prop}

/-! ### The digits of the size -/

theorem bits_pow (n : ℕ) : 2 ^ (DynLIS.CubeBlock.K6.bits n).val ≤ 2 * n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [DynLIS.CubeBlock.K6.bits]
    by_cases h : n = 0
    · simp [h]
    · simp only [h, dite_false, val_bind, val_pure, pow_succ]
      have := ih (n / 2) (by omega)
      by_cases h1 : n = 1
      · subst h1; norm_num at this ⊢; rw [DynLIS.CubeBlock.K6.bits]; simp
      · by_cases e : 2 ^ (DynLIS.CubeBlock.K6.bits (n / 2)).val = 2 * (n / 2) + 1
        · exfalso
          rcases hb : (DynLIS.CubeBlock.K6.bits (n / 2)).val with _ | k
          · rw [hb] at e; omega
          · rw [hb, pow_succ] at e; omega
        · omega

theorem bits_safe (h : 2 * (n : ℤ) + 1 ≤ Top σ) : K6.bits.Safe σ n := by
  refine ⟨fun n => 2 * (n : ℤ) + 1 ≤ Top σ, h, ?_⟩
  intro n h
  refine ⟨fun _ => by push_cast; omega, fun _ => ?_⟩
  have h1 := bits_pow (n / 2)
  have h2 := (Nat.lt_two_pow_self (n := (DynLIS.CubeBlock.K6.bits (n / 2)).val))
  have : (((DynLIS.CubeBlock.K6.bits (n / 2)).val : ℕ) : ℤ) ≤ 2 * (n / 2 : ℕ) := by omega
  rintro _ rfl
  push_cast at this ⊢
  fits

/-! ### The stores -/

theorem twin_safe (G : Edges σ B E X Y) (hp : Cut σ E p P) (hq : Cut σ E q Q) {e : ℤ} (he : |e| ≤ B + 1) : K6.twin.Safe σ X Y p q e P Q := by
  have := G.pos; have := G.ex; have := G.far; have l := far_top σ
  have e' := abs_le.1 he
  have a := abs_le.1 (hp.near e)
  have e1 : |e + 1| ≤ B + 2 := abs_le.2 (by omega)
  repeat' apply And.intro
  all_goals intros
  all_goals subst_vars
  all_goals first
    | fits
    | exact hp.ok _ (by omega)
    | exact edgeX_safe G hq _
    | exact edgeY_safe G hq _

theorem fill_safe (G : Edges σ B E X Y) (hp : Cut σ E p P) (hq : Cut σ E q Q) {cs : Cells} (hc : In B cs) {w : CellSum} (hA : 0 ≤ A) (hl : A + 2 * cs.length + 1 ≤ Top σ) (hw : Nums.cellSum B A w) :
    Own.K6.fill σ X Y p q cs w P Q := by
  have hB : 2 * B + 1 ≤ Top σ := by have := G.pos; have := G.ex; have := G.far; have l := far_top σ; omega
  refine ⟨fun X' Y' cs w => X' = X ∧ Y' = Y ∧ In B cs ∧ ∃ A : ℤ, 0 ≤ A ∧ A + 2 * cs.length + 1 ≤ Top σ ∧ Nums.cellSum B A w, ⟨rfl, rfl, hc, A, hA, hl, hw⟩, ?_⟩
  rintro X Y cs w ⟨rfl, rfl, hc, A, hA, hl, hw⟩
  have step : ∀ {x : ℤ × ℤ} {l : Cells}, cs = x :: l → A + 2 * l.length + 3 ≤ Top σ := by rintro x l rfl; rw [List.length_cons] at hl; push_cast at hl; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x l rfl; exact twin_safe G hp hq (hc x List.mem_cons_self).1
  · rintro x l e
    have := step e
    exact fun _ _ _ => add_safe hA hB hw _ _ (by rw [abs_one]; omega)
  · rintro x l e; intros; subst_vars
    have := step rfl
    have a := Nums.add_cells hA hw x.1 x.2 1
    rw [abs_one] at a
    exact fun _ _ _ => add_safe (by omega) hB a _ _ (by rw [abs_neg, abs_one]; omega)
  · rintro x l e; intros; subst_vars
    have := step rfl
    have a := Nums.add_cells hA hw x.1 x.2 1
    rw [abs_one] at a
    have b := Nums.add_cells (by omega) a x.1 (DynLIS.CubeBlock.K6.twin X Y p q x.1).val (-1)
    rw [abs_neg, abs_one] at b
    exact ⟨rfl, rfl, fun c h => hc c (List.mem_cons_of_mem _ h), A + 1 + 1, by omega, by omega, b⟩

theorem kerB_safe (G : Edges σ B E X Y) (wide : 2 ^ 6 * (B + (B + E) + 5) ≤ Far σ) (hn : (n : ℤ) ≤ B) (hW : Nums.Wide B n) (hb : Tiny σ (2 ^ b)) (hp : Cut σ E p P) (hq : Cut σ E q Q) {Z : List WaveLIS.Point} (hZ : (Z.length : ℤ) ≤ B) :
    Own.K6.kerB σ n b X Y p q Z P Q := by
  have := G.pos; have := G.ex; have := G.far; have l := far_top σ
  have len := DynLIS.CubeBlock.K6.stat_length b X Y p q _ 0 X Z le_rfl
  refine ⟨stat_safe G wide hb hp hq (by rw [abs_zero]; omega) G.hX hZ, ?_, ?_⟩
  · exact empty_safe (by omega)
  · intros; subst_vars
    exact fill_safe G hp hq (stat_in G _ _ _ _ le_rfl) le_rfl (by omega) (Nums.empty_cells hW)

/-! ### The tree -/

theorem buildT_safe (S : Scale σ B A E) (hn : (n : ℤ) ≤ B) (hW : Nums.Wide B n) (hX : |X| ≤ B) (hY : |Y| ≤ B) (hb : Tiny σ (2 ^ b)) (hp : Cut σ E p P) (hq : Cut σ E q Q) {l r : ℤ} (hl : |l| ≤ B) (hr : |r| ≤ B)
    {Z : List WaveLIS.Point} (hZ : (Z.length : ℤ) ≤ B) : Own.K6.buildT σ n b X Y p q l r Z P Q := by
  have b1 := S.one; have k := S.lin; have e := S.far2; have w := S.wide
  have G : Edges σ B E X Y := ⟨by omega, by omega, hX, hY, by omega⟩
  have wide : 2 ^ 6 * (B + (B + E) + 5) ≤ Far σ := by omega
  refine ⟨fun n' b' X' Y' l r Z => n' = n ∧ b' = b ∧ X' = X ∧ Y' = Y ∧ (|l| ≤ B ∧ |r| ≤ B) ∧ (Z.length : ℤ) ≤ B, ⟨rfl, rfl, rfl, rfl, ⟨hl, hr⟩, hZ⟩, ?_⟩
  rintro n b X Y l r Z ⟨rfl, rfl, rfl, rfl, ⟨hl, hr⟩, hZ⟩
  have l' := abs_le.1 hl
  have r' := abs_le.1 hr
  have hm : |(l + r) / 2| ≤ B := abs_le.2 (by omega)
  have few : ∀ (f : WaveLIS.Point → Bool), ((Z.filter f).length : ℤ) ≤ B := fun f => (Nat.cast_le.2 (List.length_filter_le _ _)).trans hZ
  have top := S.top hX hY
  repeat' apply And.intro
  all_goals intros
  all_goals subst_vars
  all_goals first
    | fits
    | exact kerB_safe G wide hn hW hb hp hq hZ
    | exact kerB_safe G wide hn hW hb hp top hZ
    | exact kerB_safe G wide hn hW hb S.bot hq hZ
    | exact kerB_safe G wide hn hW hb S.bot top hZ
    | exact filterL_safe σ fun _ _ => by fits
    | exact ⟨rfl, rfl, rfl, rfl, ⟨hl, hm⟩, by rw [val_filterL]; exact few _⟩
    | exact ⟨rfl, rfl, rfl, rfl, ⟨hm, hr⟩, by rw [val_filterL]; exact few _⟩

/-- **A new strip**, for any points. -/
theorem strip_build (R : Room σ B A) (hn : 2 * (n : ℤ) + 3 ≤ B) (hX : |X| ≤ B) (hY : |Y| ≤ B) (hp : Nums.eye B p) (hq : Nums.eye B q) {Z : List WaveLIS.Point} (hZ : (Z.length : ℤ) ≤ B) : Own.stripBuild σ n X Y p q Z := by
  have S := R.scale
  have k := S.lin; have b1 := S.one; have w := S.wide; have e := S.far2
  have hW := DynLIS.CubeBlock.Nums.wide_of hn
  have hb : Tiny σ (2 ^ (DynLIS.CubeBlock.K6.bits n).val) := by
    have h := bits_pow n
    have : (2 * n + 1 : ℤ) ≤ Top σ := by omega
    unfold Top at this
    exact h.trans (by exact_mod_cast this)
  have G : Edges σ B (8 * (B + 1) ^ 2) X Y := ⟨by omega, by omega, hX, hY, by omega⟩
  have z : |(0 : ℤ)| ≤ B := by rw [abs_zero]; omega
  refine ⟨fun _ _ _ _ _ => bits_safe (by omega), ?_, ?_⟩
  · rintro - - - - - _ rfl -
    exact stat_safe G (by omega) hb (Scale.half R hp) (Scale.half R hq) z hX hZ
  · rintro - - - - - _ rfl -
    exact buildT_safe S (by omega) hW hX hY hb (Scale.half R hp) (Scale.half R hq) z hX hZ

end RangeLIS.Machine.BlocksSafe
