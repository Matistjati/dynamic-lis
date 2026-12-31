import RangeLIS.PaperText.XGrowLine
import RangeLIS.PaperText.UniformLine

/-!
# `cor:indel` (a) for one program that computes its period

**Paper:** `cor:indel`\ref{indel:ranges} (a section of an earlier version of the text).  In `cor_indel` the period `E = ⌈(N+1)^a⌉`, `N = slotN n`, is given to the program.  Here the structure for the array computes it itself (`lineT`, `UniformLine.lean`) from the number `N` of its cells.

* **`cor_indel_uniform`**; the constants `n₀`, `r` depend on `ε` only, and `p ≤ r` on `a`, too.
* `inner_per`: what lists of any length need of it (`UniformGrow.lean`).

The proofs are those of `cor_indel` (`XGapLine.lean`) and `inner_line` (`XGrowLine.lean`), with `LineP` in the place of `Headline.CorridorWorst`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.XGap
open Steps Gap B
open RangeLIS.Corridor hiding lg
open RangeLIS.PivotAlg (lg)
open RangeLIS.Headline (prob)

/-- `worV` with a program for the period. -/
def worP (per : ℕ → Steps ℕ) : Dyn Unit Arr (ℕ × Option ℤ) := ⟨Worst.State corridor, fun _ a => Worst.build corridor per (Worst.phiS 149) a, fun σ e => Worst.assign corridor σ e.1 e.2, Worst.query corridor⟩
/-- `memW` with a program for the period. -/
def memP (per : ℕ → Steps ℕ) : Mem Unit Arr (ℕ × Option ℤ) := fun _ a qs M => Worst.memory corridor per (Worst.phiS 149) a (editsOf qs) ≤ M
/-- `listWorst` with a program for the period. -/
def listPer (per : ℕ → Steps ℕ) (n : ℕ) : Dyn Unit Arr Edit := gapV (worP per) n

theorem per_fixed (E n : ℕ) : worP (Wrap.fixed E) = worV E ∧ memP (Wrap.fixed E) = memW E ∧ listPer (Wrap.fixed E) n = listWorst E n := ⟨rfl, rfl, rfl⟩

/-- The bounds of `CorIndel` for one `a`, `n`. -/
def IndelP (ε K a : ℝ) (per : ℕ → Steps ℕ) (n : ℕ) : Prop := let V := listPer per n
  ∀ xs : Arr, xs.length ≤ n → ∀ (adv : Adv Edit) (t : ℕ), let run := play V (listW n) adv t (V.start () xs).val xs []
    LineBounds V (memG (fun _ => True) (memP per) n) K ε a n xs run ∧
    (∀ x ∈ run, ∀ i c, x.op = .edit (.set i c) → (x.steps : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 - a + ε)) ∧
    ∀ k : ℕ, (((moveTimes run).take k).sum : ℝ) ≤ k * (K * ((n : ℝ) + 1) ^ (1 - a + ε))

/-- From the array to the list. -/
theorem indel_per (K : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, ∀ (a : ℝ) (per : ℕ → Steps ℕ), 0 ≤ a → a ≤ 1 → LineP (ε / 2) K a per → ∀ n : ℕ, 1 ≤ n → IndelP ε R a per n := by
  obtain ⟨R, hR⟩ := line_sizes K hε
  refine ⟨R, fun a per h0 h1 h n hn => ?_⟩
  intro xs hx adv t
  obtain ⟨r1, r2, -, r4, r5⟩ := hR a n h0 h1 hn
  have up : ∀ x : ℝ, K * ((slotN n : ℝ) + 1) ^ x ≤ |K| * ((slotN n : ℝ) + 1) ^ x := fun x => mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
  have single : ∀ A : Arr, A.length = slotN n → ∀ qs, EditsLe (playOn (worP per) cellsW ((worP per).start () A).val A qs) (|K| * ((slotN n : ℝ) + 1) ^ (1 - a + ε / 2)) := fun A hA qs =>
    det_single (worP per) (a := A) (fun ops o => (((h A _ hA).2 ops).2.1 o.1 o.2).trans (up _)) qs []
  have F : Fixed (worP per) cellsW (fun a => a.length = slotN n ∧ Vals (fun _ => True) a) (CellsOk (fun _ => True) (slotN n)) {()} (t * (5 * lg n ^ 2 + 1)) 0
      (|K| * ((slotN n : ℝ) + 1) ^ (1 + ε / 2)) (|K| * ((slotN n : ℝ) + 1) ^ (1 - a + ε / 2)) (|K| * ((slotN n : ℝ) + 1) ^ (a + ε / 2)) := by
    refine det_fixed (worP per) (fun A hA => (h A _ hA).1.trans (up _)) (fun A hA ops l r => ?_) (fun A hA qs => sum_edits (single A hA qs))
    obtain ⟨g1, g2⟩ := ((h A _ hA).2 ops).1 l r
    exact ⟨g1, g2.trans (up _)⟩
  obtain ⟨b1, -⟩ := line_common (worP per) (T := t) (R := R) (ε := ε) (a := a) (Z := |K| * ((slotN n : ℝ) + 1) ^ (1 + ε / 2)) (mem := memP per) hn (by positivity) (by positivity) F
    (fun A hA rs => ⟨_, ((h A _ hA).2 (editsOf rs)).2.2.trans (up _), le_rfl⟩) r1 r1 r2 hx adv
  -- the single operations, for any fixed requests
  have key := fun qs : List (Op Edit) => gap_single (worP per) (n := n) (U := |K| * ((slotN n : ℝ) + 1) ^ (1 - a + ε / 2)) (by positivity) qs (startG n xs).val ((worP per).start () (cellsOf (startG n xs).val)).val xs (startG_spec hn hx).1
    (single _ (startG_spec hn hx).1.length_cells _)
  have st : ((listPer per n).start () xs).val = ((startG n xs).val, ((worP per).start () (cellsOf (startG n xs).val)).val) := (gap_start (worP per) hn hx ()).1
  have c0 : credit n (startG n xs).val = 0 := (startG_spec hn hx).2.2.1
  refine ⟨b1, fun x hx' i c hc => ?_, fun k => ?_⟩
  · rw [play_eq (listPer per n) (listW n) adv, st] at hx'
    exact ((key _).1 x hx' i c hc).trans r4
  · obtain ⟨m, hm⟩ := times_take (fun e : Done Arr Edit => match e.op with
      | .edit d => d.moves
      | .ask _ _ => false) (play (listPer per n) (listW n) adv t ((listPer per n).start () xs).val xs []) k
    have hm' : (moveTimes (play (listPer per n) (listW n) adv t ((listPer per n).start () xs).val xs [])).take k = moveTimes ((play (listPer per n) (listW n) adv t ((listPer per n).start () xs).val xs []).take m) := hm
    have len : ((moveTimes (play (listPer per n) (listW n) adv t ((listPer per n).start () xs).val xs [])).take k).length ≤ k := List.length_take_le _ _
    change (((moveTimes (play (listPer per n) (listW n) adv t ((listPer per n).start () xs).val xs [])).take k).sum : ℝ) ≤ _
    rw [hm', play_eq (listPer per n) (listW n) adv, playOn_take, st] at len ⊢
    have g := (key ((List.map Done.op (play (listPer per n) (listW n) adv t ((startG n xs).val, ((worP per).start () (cellsOf (startG n xs).val)).val) xs [])).take m)).2
    rw [c0, Nat.cast_zero, mul_zero, zero_add] at g
    have g' := (le_add_of_nonneg_right (by positivity)).trans g
    refine g'.trans ?_
    calc _ ≤ (k : ℝ) * (5 * lg n ^ 2 * (|K| * ((slotN n : ℝ) + 1) ^ (1 - a + ε / 2) + 17) + 4 * lg n + 6) := mul_le_mul_of_nonneg_right (by exact_mod_cast len) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left r5 (Nat.cast_nonneg k)

/-- **`cor:indel` (a) for a program that computes its period**: "`cor:line` holds with places instead of positions. *Every single* query takes `O((n+1)^(a+ε))` time, and *every single* operation that assigns to a place or empties it `O((n+1)^(1-a+ε))`. For every `k` the first `k` insertions and deletions take `k O((n+1)^(1-a+ε))`
time together."  The statement is that of `CorIndel` (`XGapSpec.lean`), for the program `listPer (lineT n₀ p r) n`. -/
theorem cor_indel_uniform : ∀ ε : ℝ, 0 < ε → ∃ (n₀ r : ℕ) (K : ℝ), ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∃ p ≤ r, ∀ n : ℕ, 1 ≤ n → let V := listPer (lineT n₀ p r) n
    ∀ xs : Arr, xs.length ≤ n → ∀ (adv : Adv Edit) (t : ℕ), let run := play V (listW n) adv t (V.start () xs).val xs []
      LineBounds V (memG (fun _ => True) (memP (lineT n₀ p r)) n) K ε a n xs run ∧
      (∀ x ∈ run, ∀ i c, x.op = .edit (.set i c) → (x.steps : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 - a + ε)) ∧
      ∀ k : ℕ, (((moveTimes run).take k).sum : ℝ) ≤ k * (K * ((n : ℝ) + 1) ^ (1 - a + ε)) := by
  intro ε hε
  obtain ⟨n₀, r, K, h⟩ := line_per (half_pos hε)
  obtain ⟨R, hR⟩ := indel_per K hε
  refine ⟨n₀, r, R, fun a h0 h1 => ?_⟩
  obtain ⟨p, hp, h⟩ := h a h0 h1
  exact ⟨p, hp, hR a _ h0 h1 h⟩

/-- `inner_line` with a program for the period. -/
theorem inner_per {K R ε a : ℝ} {per : ℕ → Steps ℕ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (hε : 0 < ε)
    (h : LineP (ε / 2) K a per)
    {N : ℕ} (hN : 1 ≤ N) (T : ℕ)
    (hR : let U := |K| * ((slotN N : ℝ) + 1) ^ (1 - a + ε / 2)
      |K| * ((slotN N : ℝ) + 1) ^ (1 + ε / 2) + 240 * N ≤ R * ((N : ℝ) + 1) ^ (1 + ε) ∧ |K| * ((slotN N : ℝ) + 1) ^ (a + ε / 2) + 2 * lg N + 4 ≤ R * ((N : ℝ) + 1) ^ (a + ε) ∧
      U + 4 * lg N + 23 ≤ R * ((N : ℝ) + 1) ^ (1 - a + ε) ∧ 5 * lg N ^ 2 * (U + 17) + 4 * lg N + 6 ≤ R * ((N : ℝ) + 1) ^ (1 - a + ε)) :
    Inner (gapV (quietV (worP per)) N) (fun _ => True) Edit.moves N 0 T 0 (R * ((N : ℝ) + 1) ^ (1 + ε)) (R * ((N : ℝ) + 1) ^ (1 - a + ε)) (R * ((N : ℝ) + 1) ^ (a + ε)) := by
  obtain ⟨r1, r2, r4, r5⟩ := hR
  have up : ∀ x : ℝ, K * ((slotN N : ℝ) + 1) ^ x ≤ |K| * ((slotN N : ℝ) + 1) ^ x := fun x => mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
  have single : ∀ A : Arr, A.length = slotN N → ∀ qs, EditsLe (playOn (worP per) cellsW ((worP per).start () A).val A qs) (|K| * ((slotN N : ℝ) + 1) ^ (1 - a + ε / 2)) := fun A hA qs =>
    det_single (worP per) (a := A) (fun ops o => (((h A _ hA).2 ops).2.1 o.1 o.2).trans (up _)) qs []
  have F := quiet_fixed (k := 0) (det_fixed (worP per) (N := slotN N) (T := T * (5 * lg N ^ 2 + 1)) (P := |K| * ((slotN N : ℝ) + 1) ^ (1 + ε / 2)) (U := |K| * ((slotN N : ℝ) + 1) ^ (1 - a + ε / 2)) (Q := |K| * ((slotN N : ℝ) + 1) ^ (a + ε / 2))
    (fun A hA => (h A _ hA).1.trans (up _)) (fun A hA ops l r => ⟨(((h A _ hA).2 ops).1 l r).1, (((h A _ hA).2 ops).1 l r).2.trans (up _)⟩) (fun A hA qs => sum_edits (single A hA qs)))
  have G := gap_fixed (quietV (worP per)) hN (by positivity) (by positivity) F
  have key : ∀ (u : List Bool) (xs : Arr), xs.length ≤ N → ∀ qs : List (Op Edit), let L := playOn (gapV (quietV (worP per)) N) (listW N) ((gapV (quietV (worP per)) N).start u xs).val xs qs
      SetsLe L (|K| * ((slotN N : ℝ) + 1) ^ (1 - a + ε / 2) + 4 * lg N + 23) ∧ ((moveTimes L).sum : ℝ) ≤ (moveTimes L).length * (5 * lg N ^ 2 * (|K| * ((slotN N : ℝ) + 1) ^ (1 - a + ε / 2) + 17) + 4 * lg N + 6) := fun u xs hx qs => by
    have g := gap_single (quietV (worP per)) (n := N) (U := |K| * ((slotN N : ℝ) + 1) ^ (1 - a + ε / 2)) (by positivity) qs (startG N xs).val ((worP per).start () (cellsOf (startG N xs).val)).val xs (startG_spec hN hx).1
      (by rw [quiet_play]; exact single _ (startG_spec hN hx).1.length_cells _)
    have st : ((gapV (quietV (worP per)) N).start u xs).val = ((startG N xs).val, ((worP per).start () (cellsOf (startG N xs).val)).val) := (gap_start (quietV (worP per)) hN hx u).1
    intro L
    have e : L = playOn (gapV (quietV (worP per)) N) (listW N) ((startG N xs).val, ((worP per).start () (cellsOf (startG N xs).val)).val) xs qs := congrArg (fun s => playOn (gapV (quietV (worP per)) N) (listW N) s xs qs) st
    rw [e]
    refine ⟨g.1, ?_⟩
    have g2 := g.2
    rw [show credit N (startG N xs).val = 0 from (startG_spec hN hx).2.2.1, Nat.cast_zero, mul_zero, zero_add] at g2
    exact (le_add_of_nonneg_right (by positivity)).trans g2
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine ⟨fun xs hx hv qs hq hl => G.right xs ⟨hx, hv⟩ qs hq hl, fun u hu xs hx hv => (G.start u hu xs ⟨hx, hv⟩).trans (by linarith), fun u hu xs hx hv qs hq d hd l r hl => (G.asks u hu xs ⟨hx, hv⟩ qs hq d hd l r hl).trans r2, fun u _ xs hx _ qs _ d hd e he hp => ?_, fun u _ xs hx _ qs _ => ?_⟩
  · cases e with
    | ins i c => cases hp
    | del i => cases hp
    | set i c => exact ((key u xs hx qs).1 d hd i c he).trans r4
  · intro L
    rw [psum_steps, psum_one]
    exact (key u xs hx qs).2.trans (mul_le_mul_of_nonneg_left r5 (Nat.cast_nonneg _))

end RangeLIS.PaperText.XGap

#print axioms RangeLIS.PaperText.XGap.cor_indel_uniform
