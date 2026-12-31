import RangeLIS.Machine.BlocksSafePass

/-!
# The numbers of an operation fit (10): a point comes or goes in one strip

* `moves_near`: `toggle` of a strip returns at most `2 B + 2` moved cells and cells, and all their coordinates are in `-B-1 … B+1`; for any point and any strip with `K6.Held`.
* `edit_safe`, `edit_in`: the strip of the point, if it is not the first one. `head_safe`, `head_in`: the first strip, with its sweep over sources and moves.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS C.DynLIS.CubeBlock RangeLIS.Steps
open DynLIS.CubeBlock.K8 (real)

variable {σ : Setting} {A B : ℤ} {m : ℕ} {E : DynLIS.CubeBlock.K8.Env DynLIS.CubeBlock.K4.Snap}

/-! ### What a strip returns -/

def Moved (B : ℤ) (t : DynLIS.CubeBlock.K6.Moves × Cells) : Prop := (t.1.length : ℤ) ≤ 2 * B + 2 ∧ (∀ x ∈ t.1, Three (B + 1) x) ∧ (t.2.length : ℤ) ≤ 2 * B + 2

theorem strand_near (f : ℤ → ℤ → Run ℤ) {c d : ℤ} (hc : -B - 1 ≤ c ∧ c ≤ B + 1) (hd : -B - 1 ≤ d ∧ d ≤ B + 1) (e : ℤ) : |(DynLIS.CubeBlock.K6.strand f c d e).val| ≤ B + 1 := by
  simp only [DynLIS.CubeBlock.K6.strand, val_bind]
  have := DynLIS.CubeBlock.K3.first_near (fun j => do
    let u ← f (e + 1) (j + 1)
    let v ← f e (j + 1)
    return decide ((f (e + 1) c).val - (f e c).val < u - v)) c (d - 1)
  rw [abs_le]; omega

theorem kept_length {α β : Type} (p : β → Bool) (f : α → β) {l : List α} {k : ℕ} (h : l.length ≤ k) : ((l.map f).filter p).length ≤ k := (List.length_filter_le _ _).trans (by rw [List.length_map]; exact h)

theorem patch_moved (old new : ℤ → ℤ → Run ℤ) {r₀ r₁ s₀ s₁ : ℤ} (h1 : -B ≤ r₀ ∧ r₀ ≤ B + 1) (h2 : -B ≤ r₁ ∧ r₁ ≤ B + 1) (h3 : -B ≤ s₀ ∧ s₀ ≤ B + 1) (h4 : -B ≤ s₁ ∧ s₁ ≤ B + 1) (w : CellSum) :
    Moved B (DynLIS.CubeBlock.K6.patch domOps old new r₀ (r₁ - 1) s₀ (s₁ - 1) w).val.2 := by
  simp only [DynLIS.CubeBlock.K6.patch, val_bind, val_pure, val_filterL, val_mapL, val_traverseL]
  have l := DynLIS.CubeBlock.K6.rows_length old (s₀ - 1) (s₁ - 1 + 1) _ (r₀ - 1) (r₁ - 1 + 1) le_rfl
  have r := rows_range old (s₀ - 1) (s₁ - 1 + 1) _ (r₀ - 1) (r₁ - 1 + 1) le_rfl
  refine ⟨?_, fun x hx => ?_, ?_⟩
  · refine le_trans (Int.ofNat_le.2 (kept_length _ _ l)) ?_; omega
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hx).1
    have := r e he
    exact ⟨abs_le.2 (by dsimp only [val_bind, val_pure]; omega), strand_near _ (by omega) (by omega) e, strand_near _ (by omega) (by omega) e⟩
  · rw [List.length_map, List.length_map]; omega

theorem newKer_moved {n : ℕ} {X Y : ℤ} (hX : |X| ≤ B) (hY : |Y| ≤ B) (z : Point) (leaf : Bool) (d : ℤ) (p q : ℤ → Run ℤ) (w : CellSum) (L R LT RB : Option CellSum) :
    Moved B (DynLIS.CubeBlock.K6.newKer domOps n X Y z leaf d p q w L R LT RB).val.2 := by
  have x := abs_le.1 hX
  have y := abs_le.1 hY
  have g : ∀ t : ℤ → Run Bool, -B ≤ (DynLIS.CubeBlock.K3.first (-X) Y t).val ∧ (DynLIS.CubeBlock.K3.first (-X) Y t).val ≤ B + 1 := fun t => by have := DynLIS.CubeBlock.K3.first_near t (-X) Y; omega
  simp only [DynLIS.CubeBlock.K6.newKer, val_bind, val_ite]
  split_ifs <;> exact patch_moved _ _ (g _) (g _) (g _) (g _) w

theorem newKers_moved {n : ℕ} {X Y : ℤ} (hX : |X| ≤ B) (hY : |Y| ≤ B) (z : Point) (leaf : Bool) (d : ℤ) (p q : ℤ → Run ℤ) (k : DynLIS.CubeBlock.K6.Kers CellSum) (a b : DynLIS.CubeBlock.K6.Tree CellSum) :
    Moved B (DynLIS.CubeBlock.K6.newKers domOps n X Y p q z leaf d k a b).val.2 := by
  simp only [DynLIS.CubeBlock.K6.newKers, val_bind, val_pure]
  exact newKer_moved hX hY z leaf d p q _ _ _ _ _

theorem togT_moved {n : ℕ} {X Y : ℤ} (hX : |X| ≤ B) (hY : |Y| ≤ B) (z : Point) (p q : ℤ → Run ℤ) (l r : ℤ) (t : DynLIS.CubeBlock.K6.Tree CellSum) : Moved B (DynLIS.CubeBlock.K6.togT domOps n X Y p q z l r t).val.2 := by
  rw [DynLIS.CubeBlock.K6.togT]
  simp only [val_bind]
  split
  · simp only [val_ite]
    split_ifs <;> simp only [val_bind, val_pure] <;> exact newKers_moved hX hY z _ _ p q _ _ _
  · simp only [val_bind, val_pure]; exact newKers_moved hX hY z _ _ p q _ _ _

/-- **The moved cells and the new cells of a strip.** -/
theorem moves_near {S : DynLIS.CubeBlock.K6.Strip CellSum} (h : DynLIS.CubeBlock.K6.Held B A S) (z : Point) : Moved B ((stripOps domOps).toggle S z).val.2 :=
  togT_moved h.1.2.1 h.1.2.2.1 z _ _ _ _ _

theorem swap_three {l : DynLIS.CubeBlock.K6.Moves} (h : ∀ x ∈ l, Three B x) : ∀ x ∈ l.map DynLIS.CubeBlock.K8.swap, Three B x := fun x hx => by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact ⟨(h y hy).1, (h y hy).2.2, (h y hy).2.1⟩

theorem Room.nat (R : Room σ B A) {i : ℕ} (h : σ.Half i) : (i : ℤ) ≤ Far σ := (le_abs_self _).trans (R.half.1 h)

/-! ### A later strip -/

section
variable (R : Room σ B (A + (4 * B + 4))) (hA : 0 ≤ A) (hE : Nums.env B E) (hs : (E.src.length : ℤ) ≤ B)
include R hA hE hs

/-- Both calls of the wave. -/
theorem wave_safe {g : Nums.StageS} (h : Nums.cut B g.hi) {mv : DynLIS.CubeBlock.K6.Moves} (h1 : (mv.length : ℤ) ≤ 2 * B + 2) (h2 : ∀ x ∈ mv, Three (B + 1) x) (pr : ℕ → ℤ → ℤ → ℤ → Run (Option ℤ)) :
    Own.waveEdit σ E.n E.X E.Y pr E.src (DynLIS.CubeBlock.K8.cutS E.X E.Y g.hi) mv := by
  have l := R.lin; have o := R.one
  exact wave_edit (U := 2 * B + 2) _ (hE.2.1.trans (by omega)) (hE.2.2.1.trans (by omega)) (by omega) (by omega) h1 (fun x hx => ⟨(h2 x hx).1.trans (by omega), (h2 x hx).2.1.trans (by omega), (h2 x hx).2.2.trans (by omega)⟩) (by omega)
    (cut_calm R hE.2.1 hE.2.2.1 h (by omega))

theorem edit_safe (up : Bool) {z : Point} (hz : |z.2| ≤ B) {g : Nums.StageS} (h : DynLIS.CubeBlock.K8.Stage.Held B A g) : Own.K8.editS σ E up z g := by
  have l := R.lin; have o := R.one; have f := far_top σ
  have R0 : Room σ B A := R.mono o le_rfl hA (by omega)
  have S := DynLIS.CubeBlock.K6.toggle_held hA h.strip z
  have L := Nums.cellSum_mono (A' := A + (4 * B + 4)) le_rfl (by omega) h.log
  obtain ⟨n1, n2, n3⟩ := moves_near h.strip z
  obtain ⟨p1, p2, p3, p4⟩ := parts_safe R hE h.lo h.hi S L
  have sw := swap_three n2
  have new : ∀ (o : Eyes) (mv : DynLIS.CubeBlock.K6.Moves) (box : Cells), DynLIS.CubeBlock.K8.Stage.Held B (A + (4 * B + 4)) { g with strip := ((stripOps domOps).toggle g.strip z).val.1, sel := (DynLIS.CubeBlock.K5.stripS mapOps o g.sel z mv box).val } :=
    fun o mv box => ⟨h.lo, h.hi, S, DynLIS.CubeBlock.K5.strip_held h.sel o z mv box, L⟩
  refine ⟨strip_toggle R0 h.strip z hz, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ a ha => cut_safe R _ hE.2.2.1 h.hi (R.half.1 ha), ?_, ?_, ?_, ?_, fun _ _ _ _ a ha => cut_safe R _ hE.2.2.1 h.hi (R.half.1 ha), ?_, ?_⟩
  · rintro _ rfl _ rfl; exact p1
  · rintro _ rfl _ rfl; exact p2
  · rintro _ rfl _ rfl; exact p3
  · rintro _ rfl _ rfl; exact p4
  · rintro _ rfl _ rfl; exact sel_strip R (parts_see R hE h.lo h.hi S L) h.sel z _ (n3.trans (by omega))
  · rintro _ rfl _ rfl _ rfl _ rfl _ _ _ _ i _ _ _ t _ _ _ a _ _ _ b hh
    exact probe_safe R hE (new _ _ _) (R.nat hh.1) (R.half.1 hh.2.1) (R.half.1 hh.2.2.1) (R.half.1 hh.2.2.2)
  · rintro _ rfl _ rfl _ rfl _ rfl _; exact wave_safe R hA hE hs h.hi n1 n2 _
  · rintro _ rfl _ rfl _ rfl _ rfl _ _ rfl; exact mapL_safe σ fun _ _ => trivial
  · rintro _ rfl _; exact mapL_safe σ fun _ _ => trivial
  · rintro _ _ _ _ i _ _ _ t _ _ _ a _ _ _ b hh
    exact probe_safe R0 hE h (R.nat hh.1) (R.half.1 hh.2.1) (R.half.1 hh.2.2.1) (R.half.1 hh.2.2.2)
  · rintro _ rfl _ _ rfl; rw [val_mapL]; exact wave_safe R hA hE hs h.hi (by rw [List.length_map]; exact n1) sw _
  · rintro _ rfl _ _ rfl _ rfl; exact mapL_safe σ fun _ _ => trivial

end

theorem edit_in (hE : Nums.env B E) (up : Bool) (z : Point) (g : Nums.StageS) : ∀ s ∈ (DynLIS.CubeBlock.K8.editS real E up z g).val.2, Span.In B s := by
  simp only [DynLIS.CubeBlock.K8.editS, val_bind, val_ite]
  split_ifs <;> simp only [val_pure, val_mapL] <;> intro s hs <;> obtain ⟨o, -, rfl⟩ := List.mem_map.1 hs <;> exact clip_in hE.2.1 hE.2.2.1 o

/-! ### The first strip -/

theorem glue8_safe (R : Room σ B A) (o : Span) {c c' : ℤ} (h1 : |c| ≤ B + 1) (h2 : |c'| ≤ B + 1) : K8.glue.Safe σ o c c' := by
  have l := R.lin; have f := far_top σ; have := R.one; have := abs_le.1 h1; have := abs_le.1 h2
  exact ⟨fun _ _ => by far, fun _ _ _ => by far, fun _ _ _ => by far, fun _ _ _ _ _ => by far⟩

theorem glue8_in {o : Span} (ho : Span.In (B + 2) o) {c c' : ℤ} (h1 : |c| ≤ B + 1) (h2 : |c'| ≤ B + 1) : Span.In (B + 2) (DynLIS.CubeBlock.K8.glue o c c') := fun I e => by
  rw [abs_le] at h1 h2
  rcases o with _ | J
  · simp only [DynLIS.CubeBlock.K8.glue] at e
    split_ifs at e
    rw [← Option.some.inj e]; exact ⟨abs_le.2 (by dsimp only; omega), abs_le.2 (by dsimp only; omega)⟩
  · have a := abs_le.1 (ho J rfl).1; have b := abs_le.1 (ho J rfl).2
    simp only [DynLIS.CubeBlock.K8.glue] at e
    split_ifs at e <;> rw [← Option.some.inj e] <;> exact ⟨abs_le.2 (by dsimp only; omega), abs_le.2 (by dsimp only; omega)⟩

theorem sweep8_safe (R : Room σ B A) {ps : List Point} {mv : List (ℤ × ℤ × ℤ)} {o : Span} (h1 : ∀ p ∈ ps, Nums.pt B p) (h2 : ∀ x ∈ mv, Three (B + 1) x) : K8.sweepS.Safe σ ps mv o := by
  refine ⟨fun ps mv _ => (∀ p ∈ ps, Nums.pt B p) ∧ ∀ x ∈ mv, Three (B + 1) x, ⟨h1, h2⟩, ?_⟩
  rintro ps mv o ⟨h1, h2⟩
  have l := R.lin; have f := far_top σ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro p xs rfl rfl; exact ⟨fun q hq => h1 q (List.mem_cons_of_mem _ hq), h2⟩
  · rintro p xs rfl x ys rfl
    have a := abs_le.1 (h1 p List.mem_cons_self).1; have b := abs_le.1 (h1 p List.mem_cons_self).2
    far
  · rintro p xs rfl x ys rfl _; exact ⟨h1, fun y hy => h2 y (List.mem_cons_of_mem _ hy)⟩
  · rintro p xs rfl x ys rfl _
    have t := h2 x List.mem_cons_self
    exact glue8_safe R o t.2.1 t.2.2
  · rintro p xs rfl x ys rfl _; exact ⟨fun q hq => h1 q (List.mem_cons_of_mem _ hq), h2⟩

theorem sweep8_in (k : ℕ) : ∀ (ps : List Point) (mv : List (ℤ × ℤ × ℤ)) (o : Span), ps.length + mv.length ≤ k → (∀ x ∈ mv, Three (B + 1) x) → Span.In (B + 2) o → ∀ s ∈ (DynLIS.CubeBlock.K8.sweepS ps mv o).val, Span.In (B + 2) s := by
  induction k with
  | zero =>
    intro ps mv o h _ _ s hs
    obtain rfl : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [DynLIS.CubeBlock.K8.sweepS] at hs; cases hs
  | succ k ih =>
    intro ps mv o h hm ho
    match ps, mv with
    | [], mv => intro s hs; rw [DynLIS.CubeBlock.K8.sweepS] at hs; cases hs
    | p :: ps, [] =>
      rw [DynLIS.CubeBlock.K8.sweepS]
      simp only [val_bind, val_pure]
      intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact ho
      · exact ih ps [] o (by simp only [List.length_cons, List.length_nil] at h ⊢; omega) hm ho s hs
    | p :: ps, x :: mv =>
      rw [DynLIS.CubeBlock.K8.sweepS]
      simp only [val_bind, val_ite, val_pure]
      simp only [List.length_cons] at h
      have t := hm x List.mem_cons_self
      split_ifs
      · exact ih (p :: ps) mv _ (by simp only [List.length_cons]; omega) (fun y hy => hm y (List.mem_cons_of_mem _ hy)) (glue8_in ho t.2.1 t.2.2)
      · intro s hs
        rcases List.mem_cons.1 hs with rfl | hs
        · exact ho
        · exact ih ps (x :: mv) o (by simp only [List.length_cons]; omega) hm ho s hs

theorem turned (up : Bool) {l : DynLIS.CubeBlock.K6.Moves} (h : ∀ x ∈ l, Three B x) : ∀ x ∈ l.map (if up = true then id else DynLIS.CubeBlock.K8.swap), Three B x := by
  split_ifs
  · rwa [List.map_id]
  · exact swap_three h

theorem head_safe (R : Room σ B (A + (4 * B + 4))) (hA : 0 ≤ A) (hE : Nums.env B E) (up : Bool) {z : Point} (hz : |z.2| ≤ B) {S : DynLIS.CubeBlock.K6.Strip CellSum} (h : DynLIS.CubeBlock.K6.Held B A S) : Own.K8.headS σ E up z S := by
  have l := R.lin; have o := R.one; have f := far_top σ
  obtain ⟨n1, n2, -⟩ := moves_near h z
  refine ⟨strip_toggle (R.mono o le_rfl hA (by omega)) h z hz, ?_, ?_, ?_⟩
  · rintro _ rfl; exact mapL_safe σ fun _ _ => trivial
  · rintro _ rfl _ rfl
    refine lenL_safe σ ?_
    rw [val_mapL, List.length_map]
    have : (((stripOps domOps).toggle S z).val.2.1.length : ℤ) ≤ Top σ := by omega
    unfold Top at this; exact_mod_cast this
  · rintro _ rfl _ rfl _ rfl _ rfl
    refine sweep8_safe R hE.2.2.2.1 fun x hx => ?_
    rw [val_mapL] at hx
    exact turned up n2 x ((msort_perm _ _ _).subset hx)

theorem head_in {S : DynLIS.CubeBlock.K6.Strip CellSum} (h : DynLIS.CubeBlock.K6.Held B A S) (up : Bool) (z : Point) : ∀ s ∈ (DynLIS.CubeBlock.K8.headS real E up z S).val.2, Span.In (B + 2) s := by
  obtain ⟨-, n2, -⟩ := moves_near h z
  simp only [DynLIS.CubeBlock.K8.headS, val_bind, val_pure, val_mapL]
  refine sweep8_in _ _ _ _ le_rfl (fun x hx => turned up n2 x ((msort_perm _ _ _).subset hx)) fun I e => by cases e

end RangeLIS.Machine.BlocksSafe
