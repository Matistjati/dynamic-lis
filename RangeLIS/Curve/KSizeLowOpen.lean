import RangeLIS.Curve.KSizeLowRow
import RangeLIS.Curve.OOpenGood

/-!
# The size of the stored numbers, openings 3: one private opening

**Paper:** `sec:formal`, "The size of the numbers".

| here | says |
|---|---|
| `OpIn H R C D G w` | what `openT` finds: both rows (`KeptIn`), the two last families, the signed rectangles; **not** `Opening.index`: `keepT` does not store it |
| **`opening_in`** | it holds for the hypotheses of `OpenGood`, if the searches of all groups keep small versions |
| `period_in` | the index of a comparison of two openings |
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps
open RangeLIS.BelowHalf.Store (Vec Table)
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve.High (mx)
open RangeLIS.Curve.Low

variable {H R C D w : ℤ} {G : ℕ}

/-- The ends of a rectangle and its weight. -/
def RectAt (H w : ℤ) : Rect → Prop
  | (b, x) => Sized H [b.r₁, b.r₂, b.c₁, b.c₂] ∧ |x| ≤ w

/-- **What an opening finds.** `_index` has no bound here: a crossing does not store it. -/
def OpIn (H R C D : ℤ) (G : ℕ) (w : ℤ) : Opening Ver → Prop
  | ⟨back, front, exit, turn, rects, _index⟩ => ((∀ K ∈ back, KeptIn H R C D G K) ∧ ∀ K ∈ front, KeptIn H R C D G K) ∧ (SweepIn H R exit ∧ SweepIn H R turn) ∧ ∀ r ∈ rects, RectAt H w r

theorem weight_at : ∀ L : List Rect, (∀ r ∈ L, RectAt H w r) → weight L ≤ L.length * w
  | [], _ => by simp [weight]
  | r :: L, h => by
    have a := weight_at L fun x hx => h x (List.mem_cons_of_mem _ hx)
    have b := (h r List.mem_cons_self).2
    have e : weight (r :: L) = |r.2| + weight L := by simp [weight]
    rw [e, List.length_cons]; push_cast
    linarith

theorem cross_in {a μ b e : ℤ} {S : Stair} {dr : ℤ → Prop} {F : Mat} (hS : S.Is a μ a b dr F) (h : |a| ≤ H ∧ |μ| ≤ H ∧ |b| ≤ H) (o : a ≤ μ ∧ μ ≤ b) (hb : |S.base| ≤ w) (h1 : 1 ≤ w) (_he : e = b) : ∀ r ∈ (Low.crossT a μ b S).val, RectAt H w r := by
  obtain ⟨a1, a2, a3⟩ := h
  have four : ∀ {p q r s : ℤ}, |p| ≤ H → |q| ≤ H → |r| ≤ H → |s| ≤ H → Sized H [p, q, r, s] := fun a b c d => sized_cons.2 ⟨a, sized_cons.2 ⟨b, sized_cons.2 ⟨c, sized_cons.2 ⟨d, sized_nil⟩⟩⟩⟩
  intro r hr
  simp only [Low.crossT, val_bind, val_pure, val_mapL, val_appendL, val_filterL] at hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact ⟨four a1 a2 a2 a3, hb⟩
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
    have := hS.rises.2 y hy
    have q : |max y μ| ≤ H := by
      rcases max_choice y μ with e | e <;> rw [e]
      · rw [abs_le] at a1 a3 ⊢; omega
      · exact a2
    exact ⟨four a1 a2 q a3, by simpa using h1⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
    have hp := (List.mem_filter.1 hp).1
    have n := ((hS.names p.1).2 ⟨p.2, hp⟩).1
    have t := hS.drops.2 p hp
    have q1 : |p.1| ≤ H := by rw [abs_le] at a1 a2 ⊢; omega
    have q2 : |p.2| ≤ H := by rw [abs_le] at a1 a3 ⊢; omega
    exact ⟨four q1 a2 a2 q2, by simpa using h1⟩

set_option maxHeartbeats 800000 in
/-- **One private opening.** -/
theorem opening_in {n κ τ V t : ℕ} {Z : Low} {g' : ℕ} {cut' : ℕ → ℤ} {back front : List (Block Ver)} {I I' : ℕ → ℕ → Ver → (ℤ → ℤ) → Prop} {cand cand' : ℕ → ℕ → ℤ → ℤ → ℤ → Prop} {r r' : ℕ → ℕ → ℕ}
    (hZ : Z.Ok) (hT : Turned Z g' cut') (hn : Z.b - Z.a ≤ n) (hV : Z.T false Z.a Z.b ≤ V) (hB : RowBlocks (Z.back g' cut').row back I' cand' n κ τ r' (2 * V)) (hF : RowBlocks Z.row front I cand n κ τ r (2 * V))
    (sB : ∀ B ∈ back, BlockIn H B ∧ B.N ≤ t) (sF : ∀ B ∈ front, BlockIn H B ∧ B.N ≤ t) (hH : (|Z.a| ≤ H ∧ |Z.μ| ≤ H ∧ |Z.b| ≤ H) ∧ |Z.μ - Z.a| ≤ H) (hR : 3 * (V : ℤ) + 2 ≤ R) (hC : (t : ℤ) + 3 ≤ C ∧ 2 * (V : ℤ) + 3 ≤ C) (hD : 2 * (V : ℤ) ≤ D) (hG : 2 * V * t ≤ G) :
    OpIn H R C D G (V + 1) (Low.openT Z.a Z.μ Z.b back front).val := by
  obtain ⟨o1, o2⟩ := hZ.order
  obtain ⟨⟨n1, n2, n3⟩, n4⟩ := hH
  have z0 : |(0 : ℤ)| ≤ H := by rw [abs_zero]; exact (abs_nonneg _).trans n1
  -- the turned row
  have bg := (backOk Z g' cut' hZ hT).good (D := (Z.back g' cut').count (cut' 0) (cut' g')) le_rfl
  have lb : back.length = g' := hB.length
  have bb := fun (k : ℕ) (hk : k ≤ g') => back_bounds hZ hT hV hk (i := 0) (x := Z.μ - Z.a) le_rfl
  have b0 := fun (k : ℕ) (hk : k ≤ g') => back_bounds hZ hT hV hk (i := 0) (x := 0) (by omega)
  have dB : ∃ Ds : Finset ℤ, Ds.card ≤ V ∧ ∀ i, (0 : ℤ) < i → i ≤ 0 → (fun _ => False) i → i ∈ Ds := ⟨∅, by simp, fun _ _ _ h => h.elim⟩
  have shB : ∀ k ≤ back.length, Shaped 0 0 0 (Z.μ - Z.a) (fun _ => False) ((Z.back g' cut').row.F k false) ∧ (Z.back g' cut').row.F k false 0 (Z.μ - Z.a) - (Z.back g' cut').row.F k false 0 0 ≤ V := fun k hk => ⟨back_shaped k _ _ _, by
    have a1 := (bb k (by omega)).2
    have a2 := (b0 k (by omega)).1
    omega⟩
  have nxB : ∀ k < back.length, ∀ i j, (0 : ℤ) ≤ i → i ≤ 0 → 0 ≤ j → j ≤ Z.μ - Z.a → (Z.back g' cut').row.F (k + 1) false i j = mx 0 j fun x => (Z.back g' cut').row.F k false i x + (Z.back g' cut').row.M k false x j := fun k hk i j i1 i2 j1 j2 => by
    obtain rfl : i = 0 := by omega
    exact bg.next k (by rw [← lb]; exact hk) false 0 j ⟨⟨le_rfl, Int.zero_lt_one⟩, j1, Int.lt_add_one_iff.2 j2⟩
  have wdB : ∀ k < back.length, ∀ i x y, (0 : ℤ) ≤ i → i ≤ 0 → 0 ≤ x → x ≤ Z.μ - Z.a → 0 ≤ y → y ≤ Z.μ - Z.a → (Z.back g' cut').row.F k false i x - (Z.back g' cut').row.F k false i y ≤ 2 * V := fun k hk i x y _ _ x1 x2 y1 y2 => by
    have a1 := (back_bounds hZ hT hV (k := k) (by omega) (i := i) (x := x) x2).2
    have a2 := (back_bounds hZ hT hV (k := k) (by omega) (i := i) (x := y) y2).1
    omega
  have sb0 := back_start (Z := Z) (g' := g') (cut' := cut') 0 (Z.μ - Z.a) (fun _ => False) fun _ _ _ h => h
  obtain ⟨b1, b2, -, -⟩ := groupsGood.2 Ver n κ τ V 0 0 0 (Z.μ - Z.a) (2 * V) (fun _ => False) back I' cand' (fun k => (Z.back g' cut').row.M k false) (fun k => (Z.back g' cut').row.F k false) r' ⟨0, [], []⟩ le_rfl (by omega) (by omega) (by omega)
    hB.good sb0 shB dB nxB wdB
  have kB := groups_in (H := H) (C := C) (D := D) (R := R) (X := V) (G := G) (t := t) (n := n) (V := V) le_rfl (by omega) (by omega) (by omega) ⟨⟨z0, z0⟩, z0, n4⟩ dB (by omega) hC hD hG back I' cand' (fun k => (Z.back g' cut').row.M k false) (fun k => (Z.back g' cut').row.F k false) r' ⟨0, [], []⟩
    (fun k hk => ⟨⟨(hB.good k hk).1, (sB _ (List.getElem_mem hk)).2⟩, (hB.good k hk).2⟩) (fun B hB' => (sB B hB').1) sb0 shB (fun k hk => by have := b0 k (by omega); rw [abs_le]; omega) nxB wdB
  set A := groupsT 0 0 0 (Z.μ - Z.a) back ⟨0, [], []⟩ with eA
  rw [lb] at b1
  -- the inputs
  obtain ⟨e1, -⟩ := turned_entry_spec (divider_ok (Z.pts false) (Z.cut 0) (Z.cut Z.g) Z.μ) o1 o2 b1 fun x x1 x2 => backProfile Z g' cut' hZ hT false x x1 x2
  set E := entryT Z.μ A.val.2 with eE
  -- the forward row
  have fg := Low.good hZ le_rfl
  have lf : front.length = Z.g := hF.length
  have dF : ∃ Ds : Finset ℤ, Ds.card ≤ V ∧ ∀ i, Z.a < i → i ≤ Z.μ → (fun i => Z.q false i ≠ Z.q false (i - 1)) i → i ∈ Ds := ⟨_, Low.drops hZ false hV, fun i i1 i2 h => Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨i1, i2⟩, h⟩⟩
  have sf0 : E.val.Is Z.a Z.μ Z.a Z.b (fun i => Z.q false i ≠ Z.q false (i - 1)) (Z.row.F 0 false) := ⟨e1.rises, e1.drops, e1.names, fun i x i1 i2 x1 x2 => (Low.empty_prefix false x1).trans (e1.val i x i1 i2 x1 x2)⟩
  have shF : ∀ k ≤ front.length, Shaped Z.a Z.μ Z.a Z.b (fun i => Z.q false i ≠ Z.q false (i - 1)) (Z.row.F k false) ∧ Z.row.F k false Z.a Z.b - Z.row.F k false Z.a Z.a ≤ V := fun k hk =>
    ⟨⟨fun x x1 _ => Low.steps false k Z.a x1, fun i i1 i2 h x _ _ => (Low.names hZ false (by omega) ⟨i1, i2⟩).1 (not_not.1 h) x, fun i i1 i2 h => ((Low.names hZ false (by omega) ⟨i1, i2⟩).2 h).2⟩, by
      have a1 := (Low.bounds hZ false hV (k := k) (by omega) Z.a (x := Z.b) ⟨by omega, le_rfl⟩).2
      have a2 : 0 ≤ Z.row.F k false Z.a Z.a := by
        refine le_trans ?_ (le_fam (P := Z.pts false) (x₀ := Z.cut 0) (x₁ := Z.cut Z.g) (y := Z.cut k) (a := Z.a) (μ := Z.μ) (i := Z.a) le_rfl (le_refl Z.a))
        rw [tr_same]; unfold RangeLIS.PaperText.Below.art; omega
      omega⟩
  have nxF : ∀ k < front.length, ∀ i j, Z.a ≤ i → i ≤ Z.μ → Z.a ≤ j → j ≤ Z.b → Z.row.F (k + 1) false i j = mx Z.a j fun x => Z.row.F k false i x + Z.row.M k false x j := fun k hk i j i1 i2 j1 j2 => fg.next k (lt_of_lt_of_eq hk lf) false i j (feas_full.2 ⟨⟨i1, i2⟩, j1, j2⟩)
  have wdF : ∀ k < front.length, ∀ i x y, Z.a ≤ i → i ≤ Z.μ → Z.a ≤ x → x ≤ Z.b → Z.a ≤ y → y ≤ Z.b → Z.row.F k false i x - Z.row.F k false i y ≤ 2 * V := fun k hk i x y _ _ x1 x2 y1 y2 => by
    have a1 := (Low.bounds hZ false hV (k := k) (by omega) i (x := x) ⟨x1, x2⟩).2
    have a2 := (Low.bounds hZ false hV (k := k) (by omega) i (x := y) ⟨y1, y2⟩).1
    omega
  have x0 : ∀ k ≤ front.length, |Z.row.F k false Z.a Z.a| ≤ V := fun k hk => by have := Low.bounds hZ false hV (k := k) (by omega) Z.a (x := Z.a) ⟨le_rfl, by omega⟩; rw [abs_le]; omega
  obtain ⟨f1, f2, -, -⟩ := groupsGood.2 Ver n κ τ V Z.a Z.μ Z.a Z.b (2 * V) (fun i => Z.q false i ≠ Z.q false (i - 1)) front I cand (fun k => Z.row.M k false) (fun k => Z.row.F k false) r E.val o1.le (by omega) (by omega) hn hF.good sf0 shF dF nxF wdF
  have kF := groups_in (H := H) (C := C) (D := D) (R := R) (X := V) (G := G) (t := t) (n := n) (V := V) o1.le (by omega) (by omega) hn ⟨⟨n1, n2⟩, n1, n3⟩ dF (by omega) hC hD hG front I cand (fun k => Z.row.M k false) (fun k => Z.row.F k false) r E.val
    (fun k hk => ⟨⟨(hF.good k hk).1, (sF _ (List.getElem_mem hk)).2⟩, (hF.good k hk).2⟩) (fun B hB' => (sF B hB').1) sf0 shF x0 nxF wdF
  set Fr := groupsT Z.a Z.μ Z.a Z.b front E.val with eF
  have y0 := x0 _ le_rfl
  rw [← base_of f1 o1.le (by omega)] at y0
  have w0 := b0 g' le_rfl
  rw [← base_of b1 le_rfl (by omega)] at w0
  have w0' : |A.val.2.base| ≤ V := by rw [abs_le]; omega
  have ev : (Low.openT Z.a Z.μ Z.b back front).val = ⟨A.val.1, Fr.val.1, (famT Z.a Z.μ Z.a Z.b Fr.val.2).val, (famT 0 0 0 (Z.μ - Z.a) A.val.2).val, (Low.crossT Z.a Z.μ Z.b Fr.val.2).val, (rectsT Z.a Z.μ Z.μ Z.b (Low.crossT Z.a Z.μ Z.b Fr.val.2).val).val⟩ := rfl
  rw [ev]
  exact ⟨⟨kB, kF⟩, ⟨fam_in _ ⟨⟨n1, n2⟩, n1, n3⟩ (by omega), fam_in _ ⟨⟨z0, z0⟩, z0, n4⟩ (by omega)⟩, cross_in f1 ⟨n1, n2, n3⟩ ⟨o1.le, o2⟩ (by omega) (by omega) rfl⟩

/-- **The comparison of two openings.** -/
theorem period_in {a μ b : ℤ} {X X' : List Rect} {V : ℕ} (h : |a| ≤ H ∧ |μ| ≤ H ∧ |b| ≤ H) (l : X.length ≤ 2 * V + 1 ∧ X'.length ≤ 2 * V + 1) (h1 : ∀ r ∈ X, RectAt H (V + 1) r) (h2 : ∀ r ∈ X', RectAt H (V + 1) r) :
    Sized (2 * H + (4 * V + 2) * (4 * V + 12) + 5) (indexN (Low.periodT a μ b X X').val) := by
  have e : (Low.periodT a μ b X X').val = (rectsT a μ μ b (X' ++ X.map fun r : Rect => ((r.1, -r.2) : Rect))).val := by unfold Low.periodT; simp only [val_bind, val_mapL, val_appendL]
  rw [e]
  refine (rects_in ⟨⟨h.1, h.2.1⟩, h.2.1, h.2.2⟩ _).mono ?_
  have w1 := weight_at (H := H) (w := V + 1) (X' ++ X.map fun r : Rect => ((r.1, -r.2) : Rect)) fun r hr => (List.mem_append.1 hr).elim (h2 r) fun q => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 q
    have := h1 y hy
    exact ⟨this.1, by rw [abs_neg]; exact this.2⟩
  have ln : ((X' ++ X.map fun r : Rect => ((r.1, -r.2) : Rect)).length : ℤ) ≤ 4 * V + 2 := by rw [List.length_append, List.length_map]; push_cast; omega
  nlinarith

end RangeLIS.Curve.Size
