import RangeLIS.PaperText.SweepLine
import RangeLIS.PaperText.UniformIndel

/-!
# cor:single for ranges, for one program that computes its period

**Paper 1, cor:single for cor:indel (a)**: "In cor:indel the bounds for insertions and deletions also hold for *every single* one of them."  In `cor_single` the period `E` is given to the program; here `lineT n₀ p r` (`UniformLine.lean`) computes it with counted steps from the number of positions.

| text | Lean |
|---|---|
| cor:single, ranges | `cor_single_uniform` |
| for any program for the period with the bounds of cor:line | `single_per`: the proof of `cor_single`, with `LineP` in the place of `Headline.CorridorWorst` |
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Sweep
open Steps Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.PaperText.XGap
open RangeLIS.PaperText.B (LineP lineT line_per)

/-- The bounds of `CorSingle` for one `a`, `n`, with the program `per` for the period. -/
def SingleP (ε K a : ℝ) (per : ℕ → Steps ℕ) (n : ℕ) : Prop := let V := sweepV (worP per) n
  ∀ xs : Arr, xs.length ≤ n → ∀ (adv : Adv Edit) (t : ℕ), let run := play V (listW n) adv t (V.start () xs).val xs []
    LineBounds V (memS (memP per) n) K ε a n xs run ∧
    ∀ x ∈ run, ∀ e, x.op = .edit e → (x.steps : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 - a + ε)

theorem single_per (K : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, ∀ (a : ℝ) (per : ℕ → Steps ℕ), 0 ≤ a → a ≤ 1 → LineP (ε / 2) K a per → ∀ n : ℕ, 1 ≤ n → SingleP ε R a per n := by
  obtain ⟨R, hR⟩ := sweep_sizes K hε
  refine ⟨R, fun a per h0 h1 h n hn => ?_⟩
  intro xs hx adv t
  have up : ∀ x : ℝ, K * ((sizeW n : ℝ) + 1) ^ x ≤ |K| * ((sizeW n : ℝ) + 1) ^ x := fun x => mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
  obtain ⟨g1, g2⟩ := startW_spec hx
  set G := (startW n xs).val with hGdef
  have hA : (cellsOf G).length = sizeW n := g1.length_cells
  have H := h (cellsOf G) _ hA
  set U : ℝ := |K| * ((sizeW n : ℝ) + 1) ^ (1 - a + ε / 2) with hU
  set Q : ℝ := |K| * ((sizeW n : ℝ) + 1) ^ (a + ε / 2) with hQ
  set Z : ℝ := |K| * ((sizeW n : ℝ) + 1) ^ (1 + ε / 2) with hZ
  have U0 : 0 ≤ U := by positivity
  have Q0 : 0 ≤ Q := by positivity
  have Z0 : 0 ≤ Z := by positivity
  have l1 : (1 : ℝ) ≤ lg n := by exact_mod_cast (show 1 ≤ lg n by have := two_le_lg n; omega)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have M1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have p6 : ∀ e : ℕ, e ≤ 6 → (lg n : ℝ) ^ e ≤ (lg n : ℝ) ^ 6 := fun e he => pow_le_pow_right₀ l1 he
  have p1 : (1 : ℝ) ≤ (lg n : ℝ) ^ 6 := one_le_pow₀ l1
  have r1 := hR (1 - a) n (by linarith) (by linarith)
  have r2 := hR a n h0 h1
  have r3 := hR 1 n (by linarith) le_rfl
  rw [← hU] at r1; rw [← hQ] at r2; rw [← hZ, Real.rpow_one] at r3
  have m1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (1 - a) := Real.one_le_rpow M1 (by linarith)
  have m2 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ a := Real.one_le_rpow M1 h0
  have szR : (sizeW n : ℝ) ≤ 768 * (lg n : ℝ) ^ 2 * ((n : ℝ) + 1) := by exact_mod_cast sizeW_le n
  have run0 := run_all (worP per) (n := n) (a := cellsOf G) (U := U) (Q := Q) (W := 910 * (lg n : ℝ) ^ 4) (c := 750000 * (lg n : ℝ) ^ 6) (d := 2701 * (lg n : ℝ) ^ 3)
    (fun hG e => by obtain ⟨a1, a2⟩ := editT_cost hG e; exact ⟨by exact_mod_cast a2, by exact_mod_cast a1⟩) (fun hG l r => by exact_mod_cast rangeW_cost hG l r) U0 Q0
    (fun ops o => ((H.2 ops).2.1 o.1 o.2).trans (up _)) (fun ops l r => ⟨((H.2 ops).1 l r).1, ((H.2 ops).1 l r).2.trans (up _)⟩)
  have st : ((sweepV (worP per) n).start () xs).val = (G, afterV (worP per) (cellsOf G) []) ∧ ((sweepV (worP per) n).start () xs).cost = 1 + ((startW n xs).cost + ((arrW G).cost + (((worP per).start () (cellsOf G)).cost + 0))) := by
    rw [← g2]; exact ⟨rfl, rfl⟩
  have pe := play_eq (sweepV (worP per) n) (listW n) adv t ((sweepV (worP per) n).start () xs).val xs []
  rw [st.1] at pe
  obtain ⟨t1, t2, t3⟩ := run0 (List.map Done.op (play (sweepV (worP per) n) (listW n) adv t (G, afterV (worP per) (cellsOf G) []) xs [])) G [] xs g1 rfl
  rw [← pe] at t1 t2 t3
  have eU := (sum_edit (p6 4 (by norm_num)) p1 U0 m1).trans r1
  have eQ := (sum_ask (p6 3 (by norm_num)) p1 Q0 m2).trans r2
  have run_eq : play (sweepV (worP per) n) (listW n) adv t ((sweepV (worP per) n).start () xs).val xs [] = play (sweepV (worP per) n) (listW n) adv t (G, afterV (worP per) (cellsOf G) []) xs [] := by
    show play (sweepV (worP per) n) (listW n) adv t ((sweepV (worP per) n).start () xs).val xs [] = _
    rw [st.1]
  rw [run_eq]
  refine ⟨⟨t1, ?_, ?_, fun x hx l r hl => (t3 x hx l r hl).trans eQ⟩, fun x hx e he => (t2 x hx e he).trans eU⟩
  · have s1 : ((startW n xs).cost : ℝ) ≤ 2300 * (lg n : ℝ) ^ 3 * ((n : ℝ) + 1) := by exact_mod_cast startW_cost hx
    have s2 : ((arrW G).cost : ℝ) ≤ 10 * sizeW n := by exact_mod_cast arrW_cost g1
    have s3 : (((worP per).start () (cellsOf G)).cost : ℝ) ≤ Z := H.1.trans (up _)
    show (((sweepV (worP per) n).start () xs).cost : ℝ) ≤ _
    refine le_trans ?_ ((sum_start (p6 2 (by norm_num)) (p6 3 (by norm_num)) p1 Z0 M1 szR s1 s2).1.trans r3)
    rw [st.2]; push_cast; linarith
  · obtain ⟨xs', g3⟩ := layS_holds (List.map Done.op (play (sweepV (worP per) n) (listW n) adv t (G, afterV (worP per) (cellsOf G) []) xs [])) G xs g1
    refine ⟨⌊Z⌋₊ + (4 * sizeW n + 6 + 750000 * lg n ^ 6), ?_, fun e ms _ => ⟨⌊Z⌋₊, ?_, ?_⟩⟩
    · refine le_trans ?_ ((sum_start (p6 2 (by norm_num)) (p6 3 (by norm_num)) p1 Z0 M1 szR (c := 0) (c' := 10 * sizeW n) (by positivity) le_rfl).2.trans r3)
      have := Nat.floor_le Z0
      push_cast; linarith
    · rw [g2]
      exact Nat.le_floor (((H.2 _).2.2).trans (up _))
    · have c1 := (editT_cost g3 e).1
      have c2 := g3.words_le
      exact (Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_right c2 6) _) c1).trans (by omega)

/-- **cor:single for ranges, for a program that computes its period.** The statement is that of `CorSingle` (`SweepSpec.lean`): all answers are right, and **every single** operation, insertions and deletions included, takes `O((n+1)^(1-a+ε))` time. The program `sweepV (worP (lineT n₀ p r)) n` gets `n`, the list, and three natural
numbers: `n₀`, `r` depend on `ε` only, and `p ≤ r` on `a`, too. -/
theorem cor_single_uniform : ∀ ε : ℝ, 0 < ε → ∃ (n₀ r : ℕ) (K : ℝ), ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∃ p ≤ r, ∀ n : ℕ, 1 ≤ n → let V := sweepV (worP (lineT n₀ p r)) n
    ∀ xs : Arr, xs.length ≤ n → ∀ (adv : Adv Edit) (t : ℕ), let run := play V (listW n) adv t (V.start () xs).val xs []
      LineBounds V (memS (memP (lineT n₀ p r)) n) K ε a n xs run ∧
      ∀ x ∈ run, ∀ e, x.op = .edit e → (x.steps : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 - a + ε) := by
  intro ε hε
  obtain ⟨n₀, r, K, h⟩ := line_per (half_pos hε)
  obtain ⟨R, hR⟩ := single_per K hε
  refine ⟨n₀, r, R, fun a h0 h1 => ?_⟩
  obtain ⟨p, hp, h⟩ := h a h0 h1
  exact ⟨p, hp, hR a _ h0 h1 h⟩

end RangeLIS.PaperText.Sweep

#print axioms RangeLIS.PaperText.Sweep.cor_single_uniform
