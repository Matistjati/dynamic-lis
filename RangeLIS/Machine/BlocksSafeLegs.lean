import RangeLIS.Machine.BlocksSafeK5c
import RangeLIS.Machine.BlocksSafeK6e
import RangeLIS.Machine.BlocksSafeSnap
import RangeLIS.Machine.BlocksSafeWave
import RangeLIS.CubeBlock.SizeFace

/-!
# The numbers of an operation fit (8): the legs on one side, reading and passing a change

* `cut_safe`: a cut is read safely at all places up to `Far σ`. `cut_eye`: it is one of the programs of `eye_near`, so the answer is near the place.
* `parts_safe`: the four programs that a stage gives to its selector and to the wave are safe for all arguments up to `Far σ`. `parts_see`: what they answer (`Sees`, with `7 * Far σ`).
* `probe_safe`, `box_safe`, `lift_safe`: one question, one change of a log, one change of a stage.
* `cross_safe`, `carry_safe`: a change passes one stage, and all later ones. The spans on the way are in `-B-3 … B+3`: `passes_in`, `carry_in`.
* `legs_read`, `legs_read_near`: the scores.

The invariant is `K8.Held` of `SizeLegs.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS C.DynLIS.CubeBlock RangeLIS.Steps
open DynLIS.CubeBlock.K8 (real)

variable {σ : Setting} {A B : ℤ} {m : ℕ} {E : DynLIS.CubeBlock.K8.Env DynLIS.CubeBlock.K4.Snap}

/-! ### Cuts -/

theorem cut_at (hB : 0 ≤ B) {a : DynLIS.CubeBlock.K8.Cut} (h : Nums.cut B a) (i : ℕ) : |(a.getD i (0, 0)).1| ≤ B ∧ |(a.getD i (0, 0)).2| ≤ B := by
  rw [Array.getD_eq_getD_getElem?]
  by_cases hi : i < a.size
  · rw [Array.getElem?_eq_getElem hi]; exact h.2 _ (Array.getElem_mem hi)
  · rw [Array.getElem?_eq_none (not_lt.1 hi)]; exact ⟨by simpa using hB, by simpa using hB⟩

theorem cut_safe (R : Room σ B A) (X : ℤ) {Y : ℤ} (hY : |Y| ≤ B) {a : DynLIS.CubeBlock.K8.Cut} (h : Nums.cut B a) {s : ℤ} (hs : |s| ≤ Far σ) : K8.cutS.Safe σ X Y a s := by
  have g := cut_at (by have := R.one; omega) h
  have l := R.lin; have o := R.one; have f := far_top σ; have s1 := h.1; have y := abs_le.1 hY; have s' := abs_le.1 hs
  refine ⟨by far, first_safe (B := B + 1) (by omega) (by rw [abs_zero]; omega) (abs_le.2 (by omega)) fun i _ _ => ?_, by far, fun x _ _ => ?_, fun x _ _ => ?_, fun x _ _ => ?_⟩
  · have := abs_le.1 (g i.toNat).1; far
  · have := abs_le.1 (g x.toNat).1; far
  · have := abs_le.1 (g (x.toNat - 1)).2; far
  · have := abs_le.1 (g (x.toNat - 1)).2; far

theorem cut_eye {X Y : ℤ} (hX : |X| ≤ B) (hY : |Y| ≤ B) {a : DynLIS.CubeBlock.K8.Cut} (h : Nums.cut B a) : Nums.eye B (DynLIS.CubeBlock.K8.cutS X Y a) := .inr (.inr ⟨X, Y, a, hX, hY, h, rfl⟩)

theorem cut_near (R : Room σ B A) {X Y : ℤ} (hX : |X| ≤ B) (hY : |Y| ≤ B) {a : DynLIS.CubeBlock.K8.Cut} (h : Nums.cut B a) {s : ℤ} (hs : |s| ≤ Far σ) : |(DynLIS.CubeBlock.K8.cutS X Y a s).val| ≤ 2 * Far σ := by
  have := eye_near (by have := R.one; omega) (cut_eye hX hY h) s
  have := R.lin
  have := sq_nonneg (B + 1)
  omega

/-! ### The programs of a stage -/

theorem score_near (hB : 0 ≤ B) (hA : 0 ≤ A) (hE : Nums.env B E) (lo : DynLIS.CubeBlock.K8.Cut) {log : CellSum} (h : Nums.cellSum B A log) (i : ℕ) (w : ℤ) :
    |(DynLIS.CubeBlock.K8.scoreS real E lo log i w).val| ≤ (B + 1) ^ 2 * (A + 1) := by
  have a := snap_read_near hB hE.2.2.2.2 i ((DynLIS.CubeBlock.K8.cutS E.X E.Y lo w).val, (DynLIS.CubeBlock.K8.cutS E.X E.Y lo w).val + w)
  have b := sum_near hA h i w
  simp only [DynLIS.CubeBlock.K8.scoreS, val_bind, val_pure]
  refine (abs_add_le _ _).trans ?_
  have e : (B + 1) ^ 2 * (A + 1) = (B + 1) ^ 2 + (B + 1) ^ 2 * A := by ring
  rw [e]
  exact add_le_add a b

theorem score_safe (R : Room σ B A) (hE : Nums.env B E) {lo : DynLIS.CubeBlock.K8.Cut} (hl : Nums.cut B lo) {log : CellSum} (h : Nums.cellSum B A log) (i : ℕ) {w : ℤ} (hw : |w| ≤ Far σ) : Own.K8.scoreS σ E lo log i w := by
  have l := R.lin; have f := far_top σ; have w' := abs_le.1 hw; have o := R.one
  have c := abs_le.1 (cut_near R hE.2.1 hE.2.2.1 hl hw)
  have cs := fun z : ℤ => (abs_le (a := z) (b := 2 ^ 50 * Far σ)).2
  refine ⟨cut_safe R E.X hE.2.2.1 hl hw, ?_, ?_, fun _ _ => sum_safe R.sums (by omega) (by nlinarith) h i w, ?_⟩
  · rintro _ rfl; far
  · rintro _ rfl; exact snap_read R hE.2.2.2.2 i (cs _ (by dsimp only; omega)) (cs _ (by dsimp only; omega))
  · rintro x hx y hy z hz
    have a : |y| ≤ (B + 1) ^ 2 := by rw [hy]; exact snap_read_near (by omega) hE.2.2.2.2 i _
    have b : |z| ≤ (B + 1) ^ 2 * A := by rw [hz]; exact sum_near R.sums h i w
    rw [abs_le] at a b
    have : (B + 1) ^ 2 * A ≤ (B + 1) ^ 2 * (A + 1) := by nlinarith [sq_nonneg (B + 1)]
    far

/-- The four programs are safe where they may be asked. -/
theorem parts_safe (R : Room σ B A) (hE : Nums.env B E) {lo hi : DynLIS.CubeBlock.K8.Cut} (h1 : Nums.cut B lo) (h2 : Nums.cut B hi) {S : DynLIS.CubeBlock.K6.Strip CellSum} (h3 : DynLIS.CubeBlock.K6.Held B A S) {log : CellSum}
    (h4 : Nums.cellSum B A log) : (∀ a, σ.Half a → K8.cutS.Safe σ E.X E.Y lo a) ∧ (∀ a, σ.Half a → K8.cutS.Safe σ E.X E.Y hi a) ∧ (∀ (a : ℕ) (b : ℤ), σ.Half a ∧ σ.Half b → True → Own.K8.scoreS σ E lo log a b) ∧
      ∀ a b, σ.Half a ∧ σ.Half b → Own.stripRead σ S a b :=
  ⟨fun _ h => cut_safe R _ hE.2.2.1 h1 (R.half.1 h), fun _ h => cut_safe R _ hE.2.2.1 h2 (R.half.1 h), fun a _ h _ => score_safe R hE h1 h4 a (R.half.1 h.2), fun _ _ h => strip_read R h3 (R.half.1 h.1) (R.half.1 h.2)⟩

/-- What they answer. -/
theorem parts_see (R : Room σ B A) (hE : Nums.env B E) {lo hi : DynLIS.CubeBlock.K8.Cut} (h1 : Nums.cut B lo) (h2 : Nums.cut B hi) {S : DynLIS.CubeBlock.K6.Strip CellSum} (h3 : DynLIS.CubeBlock.K6.Held B A S) {log : CellSum}
    (h4 : Nums.cellSum B A log) : Sees σ (7 * Far σ) (DynLIS.CubeBlock.K8.eyes real E lo hi S log) := by
  have l := R.lin; have o := R.one; have f1 := far_pos (σ := σ)
  refine ⟨fun s h => cut_near R hE.2.1 hE.2.2.1 h1 h, fun s h => cut_near R hE.2.1 hE.2.2.1 h2 h, fun i w _ _ => (score_near (by omega) R.sums hE lo h4 i w).trans (by omega), fun w t hw ht => ?_, by omega⟩
  refine (strip_read_near (by omega) R.sums h3 w t).trans ?_
  have : (B + 1) ^ 2 * A ≤ (B + 1) ^ 2 * (A + 1) := by nlinarith [sq_nonneg (B + 1)]
  omega

theorem stage_see (R : Room σ B A) (hE : Nums.env B E) {g : Nums.StageS} (h : DynLIS.CubeBlock.K8.Stage.Held B A g) : Sees σ (7 * Far σ) (DynLIS.CubeBlock.K8.Stage.eyes real E g) := parts_see R hE h.lo h.hi h.strip h.log

theorem probe_safe (R : Room σ B A) (hE : Nums.env B E) {g : Nums.StageS} (h : DynLIS.CubeBlock.K8.Stage.Held B A g) {i : ℕ} {t a b : ℤ} (hi : (i : ℤ) ≤ Far σ) (ht : |t| ≤ Far σ) (ha : |a| ≤ Far σ) (hb : |b| ≤ Far σ) :
    Own.K8.Stage.probe σ E g i t a b := by
  obtain ⟨p1, p2, p3, p4⟩ := parts_safe R hE h.lo h.hi h.strip h.log
  exact ⟨p1, p2, p3, p4, sel_probe R (stage_see R hE h) h.sel hi ht ha hb⟩

/-! ### Changes -/

theorem box_safe (R : Room σ B (A + 4)) (hA : 0 ≤ A) {d : CellSum} (h : Nums.cellSum B A d) {i : ℕ} {a b v : ℤ} (hi : (i : ℤ) ≤ Far σ) (ha : |a| ≤ Far σ) (hv : |v| ≤ 1) : Own.K8.boxS σ d i a b v := by
  have l := R.lin; have f := far_top σ; have a' := abs_le.1 ha
  have h1 := Nums.add_cells hA h (i - 1) (a - 1) v
  have h2 := Nums.add_cells (by positivity) h1 (i - 1) b (-v)
  have h3 := Nums.add_cells (by positivity) h2 i (a - 1) (-v)
  have v0 := abs_nonneg v
  have v' : |-v| = |v| := abs_neg v
  rw [v'] at h2 h3
  refine ⟨by far, by far, fun _ _ _ => add_safe hA (by omega) h _ _ (by omega), by far, ?_, by far, ?_, ?_⟩
  · rintro _ rfl _ _ _; exact add_safe (by omega) (by omega) h1 _ _ (by omega)
  · rintro _ rfl _ rfl _ _ _; exact add_safe (by omega) (by omega) h2 _ _ (by omega)
  · rintro _ rfl _ rfl _ rfl _ _ _; exact add_safe (by omega) (by omega) h3 _ _ (by omega)

theorem lift_safe (R : Room σ B (A + 4)) (hA : 0 ≤ A) (hE : Nums.env B E) {g : Nums.StageS} (h : DynLIS.CubeBlock.K8.Stage.Held B A g) {i : ℕ} {a b v : ℤ} (hi : (i : ℤ) ≤ Far σ) (ha : |a| ≤ Far σ) (hv : |v| ≤ 1) : Own.K8.liftS σ E v g i a b := by
  have L := DynLIS.CubeBlock.K8.box_cells hA h.log i a b hv
  have S := h.strip.mono (A' := A + 4) le_rfl (by omega)
  obtain ⟨p1, p2, p3, p4⟩ := parts_safe R hE h.lo h.hi S L
  refine ⟨box_safe R hA h.log hi ha hv, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl _ rfl; exact p1
  · rintro _ rfl _ rfl; exact p2
  · rintro _ rfl _ rfl; exact p3
  · rintro _ rfl _ rfl; exact p4
  · rintro _ rfl _ rfl; exact sel_source R (parts_see R hE h.lo h.hi S L) h.sel hi ha b

/-- A loop over spans: `I x k` is what is known when `k` spans are left. -/
theorem each_safe {α : Type} {f : α → ℕ → ℤ → ℤ → Run α} {D : α → ℕ → ℤ → ℤ → Prop} (I : α → ℕ → Prop) (h0 : ∀ x k, I x (k + 1) → I x k)
    (h1 : ∀ x k (i : ℕ) (a b : ℤ), I x (k + 1) → (i : ℤ) ≤ Far σ → |a| ≤ Far σ → D x i a b ∧ I (f x i a b).val k) {x : α} {i : ℕ} {o : List Span} (hx : I x o.length) (hi : (i : ℤ) + o.length ≤ Far σ) (ho : ∀ s ∈ o, Span.In (Far σ) s) :
    K8.eachS.Safe σ α f x i o D := by
  refine ⟨fun x i o => I x o.length ∧ (i : ℤ) + o.length ≤ Far σ ∧ ∀ s ∈ o, Span.In (Far σ) s, ⟨hx, hi, ho⟩, ?_⟩
  rintro x i o ⟨hx, hi, ho⟩
  have f := far_top σ
  have key : ∀ (s : Span) (xs : List Span), o = s :: xs → I x (xs.length + 1) ∧ (i : ℤ) + xs.length + 1 ≤ Far σ ∧ Span.In (Far σ) s ∧ ∀ s ∈ xs, Span.In (Far σ) s := by
    rintro s xs rfl
    exact ⟨hx, by rw [List.length_cons] at hi; push_cast at hi; omega, ho s List.mem_cons_self, fun s hs => ho s (List.mem_cons_of_mem _ hs)⟩
  refine ⟨fun s xs e _ => ?_, fun s xs e _ => ?_, fun s xs e J eJ => ?_, fun s xs e J eJ _ e' => ?_, fun s xs e J eJ => ?_⟩ <;> obtain ⟨k1, k2, k3, k4⟩ := key s xs e
  · exact ⟨h0 _ _ k1, by push_cast; omega, k4⟩
  · exact fit_nat (by push_cast; omega)
  · exact (h1 _ _ i _ _ k1 (by omega) (k3 J eJ).1).1
  · rw [e']; exact ⟨(h1 _ _ i _ _ k1 (by omega) (k3 J eJ).1).2, by push_cast; omega, k4⟩
  · exact fit_nat (by push_cast; omega)

end RangeLIS.Machine.BlocksSafe
