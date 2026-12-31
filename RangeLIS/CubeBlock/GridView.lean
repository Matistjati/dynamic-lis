module

public import RangeLIS.CubeBlock.GridUnit
public import RangeLIS.CubeBlock.GridProduct
public import RangeLIS.StaticAnt

/-!
# The kernel of a strip as a view, and the counted product `ant`

A strip is stored as the cells with a label in `L`, by rows (`RowView`) or by columns (`ColView`). Vertices and edges are renumbered from `−X … Y`
to natural numbers by `shift`; the numbers of the edges without a label in `L` stay unused, so nothing else is renumbered.

* `rsum_row`, `csum_col`: the sums over a view that `MinPlusAt` uses are `dom`.
* `minPlusAt_dom`: `productStmt` as `MinPlusAt`.
* `antHyp_views`: the two views satisfy the hypotheses of `ant`; what it computes is in `GridAnt`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K1

open WaveLIS DirectLIS CubeOuter RangeLIS

variable {X Y : ℤ} {P C Q : ℤ → ℤ} {L : Finset (Bool × ℤ)} {Z : Grid} {V : View}

def shift (X e : ℤ) : ℕ := (e + X).toNat

/-- The cells of the strip from `P` to `Q` whose row label is in `L`; then so is the column label (`cell_label`). -/
def Cell (X Y : ℤ) (L : Finset (Bool × ℤ)) (P Q : ℤ → ℤ) (Z : Grid) (e c : ℤ) : Prop :=
  IsE X Y e ∧ IsE X Y c ∧ label P e ∈ L ∧ raw (mat P Q Z) e c = 1

structure RowView (X Y : ℤ) (L : Finset (Bool × ℤ)) (P Q : ℤ → ℤ) (Z : Grid) (V : View) : Prop where
  sorted : (V.map Prod.fst).Pairwise (· < ·)
  mem : ∀ i o, (i, o) ∈ V ↔ ∃ e c, Cell X Y L P Q Z e c ∧ i = shift X e ∧ o = some (shift X c)

structure ColView (X Y : ℤ) (L : Finset (Bool × ℤ)) (P Q : ℤ → ℤ) (Z : Grid) (V : View) : Prop where
  sorted : (V.map Prod.fst).Pairwise (· < ·)
  mem : ∀ k o, (k, o) ∈ V ↔ ∃ e c, Cell X Y L P Q Z e c ∧ k = shift X c ∧ o = some (shift X e)

theorem shift_inj {a b : ℤ} (ha : -X ≤ a) (hb : -X ≤ b) (h : shift X a = shift X b) : a = b := by unfold shift at h; omega

/-- A cell has both labels in `L` or neither. -/
theorem cell_label (hZ : InGrid X Y Z) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (hPQ : Under X Y P Q) (hL : labels (between P Q Z) ⊆ L) {e c : ℤ}
    (he : IsE X Y e) (hc : IsE X Y c) (one : raw (mat P Q Z) e c = 1) : label P e ∈ L ↔ label Q c ∈ L := by
  by_cases h : label P e ∈ labels (between P Q Z) ∧ label Q c ∈ labels (between P Q Z)
  · exact ⟨fun _ => hL h.2, fun _ => hL h.1⟩
  · rw [labelStmt X Y P Q Z e c hZ hP hQ hPQ he hc (not_and_or.mp h)] at one
    split_ifs at one with k
    · rw [k]
    · omega

/-! ### Sums over views are `dom` -/

open Classical in
private theorem dom_card (hZ : InGrid X Y Z) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (hPQ : Under X Y P Q) {s t : ℤ} (hs : IsV X Y s) (ht : IsV X Y t) :
    dom X Y L P Q Z s t = ((Finset.Ico s Y ×ˢ Finset.Ico (-X) t).filter fun x => Cell X Y L P Q Z x.1 x.2).card := by
  unfold dom
  rw [Finset.sum_filter, Finset.card_filter]
  push_cast
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun e he => ?_
  have a := Finset.mem_Ico.mp he
  have he' : IsE X Y e := ⟨hs.1.trans a.1, a.2⟩
  split_ifs with h
  · refine Finset.sum_congr rfl fun c hc => ?_
    have b := Finset.mem_Ico.mp hc
    have hc' : IsE X Y c := ⟨b.1, b.2.trans_le ht.2⟩
    rcases (unitStmt X Y P Q Z hZ hP hQ hPQ).1 e c he' hc' with k | k <;> simp [Cell, he', hc', h, k]
  · symm
    exact Finset.sum_eq_zero fun c _ => by simp [Cell, h]

open Classical in
private theorem length_card {p : ℕ × Option ℕ → Bool} {S : Finset (ℤ × ℤ)} (f : ℤ × ℤ → ℕ × Option ℕ) (nd : V.Nodup)
    (inj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) (h : ∀ v, (v ∈ V ∧ p v = true) ↔ ∃ x ∈ S, f x = v) : (V.filter p).length = S.card := by
  rw [← List.toFinset_card_of_nodup (nd.filter _), ← Finset.card_image_of_injOn (s := S) (f := f) (fun x hx y hy k => inj x hx y hy k)]
  congr 1
  ext v
  rw [List.mem_toFinset, List.mem_filter, Finset.mem_image]
  exact h v

theorem nodup_of_fst (h : (V.map Prod.fst).Pairwise (· < ·)) : V.Nodup := (List.pairwise_map.mp h).imp fun k e => by rw [e] at k; exact lt_irrefl _ k

/-- The index of a middle column, cut off at the end of the grid. -/
def back (X Y : ℤ) (j : ℕ) : ℤ := min ((j : ℤ) - X) Y

theorem back_isV (h : -X ≤ Y) (j : ℕ) : IsV X Y (back X Y j) := by unfold IsV back; omega

theorem back_shift {t : ℤ} (ht : IsV X Y t) : back X Y (shift X t) = t := by unfold IsV at ht; unfold back shift; omega

theorem rsum_row (hZ : InGrid X Y Z) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (hPQ : Under X Y P Q) (hV : RowView X Y L P Q Z V) {s : ℤ}
    (hs : IsV X Y s) (j : ℕ) : (rsum V (shift X s) j : ℤ) = dom X Y L P Q Z s (back X Y j) := by
  classical
  rw [dom_card hZ hP hQ hPQ hs (back_isV (hs.1.trans hs.2) j)]
  unfold rsum
  rw [length_card (fun x => (shift X x.1, some (shift X x.2))) (nodup_of_fst hV.sorted)]
  · intro x hx y hy k
    have a := (Finset.mem_filter.mp hx).2
    have b := (Finset.mem_filter.mp hy).2
    simp only [Prod.mk.injEq, Option.some.injEq] at k
    exact Prod.ext (shift_inj a.1.1 b.1.1 k.1) (shift_inj a.2.1.1 b.2.1.1 k.2)
  · rintro ⟨i, o⟩
    rw [hV.mem]
    constructor
    · rintro ⟨⟨e, c, h, rfl, rfl⟩, k⟩
      have a := h.1
      have b := h.2.1
      simp only [oLt, Bool.and_eq_true, decide_eq_true_eq] at k
      refine ⟨(e, c), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ?_, Finset.mem_Ico.mpr ?_⟩, h⟩, rfl⟩
      all_goals unfold IsE at a b; unfold IsV at hs; unfold shift at k; try unfold back
      all_goals simp only; omega
    · rintro ⟨⟨e, c⟩, h, k⟩
      obtain ⟨m, h⟩ := Finset.mem_filter.mp h
      obtain ⟨m₁, m₂⟩ := Finset.mem_product.mp m
      have a := Finset.mem_Ico.mp m₁
      have b := Finset.mem_Ico.mp m₂
      simp only [Prod.mk.injEq] at k
      obtain ⟨rfl, rfl⟩ := k
      refine ⟨⟨e, c, h, rfl, rfl⟩, ?_⟩
      simp only [oLt, Bool.and_eq_true, decide_eq_true_eq]
      unfold back at b
      unfold shift
      simp only at a b
      have := hs.1
      omega

theorem csum_col (hZ : InGrid X Y Z) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (hPQ : Under X Y P Q) (hV : ColView X Y L P Q Z V) {t : ℤ}
    (ht : IsV X Y t) (j : ℕ) : (csum V j (shift X t) : ℤ) = dom X Y L P Q Z (back X Y j) t := by
  classical
  rw [dom_card hZ hP hQ hPQ (back_isV (ht.1.trans ht.2) j) ht]
  unfold csum
  rw [length_card (fun x => (shift X x.2, some (shift X x.1))) (nodup_of_fst hV.sorted)]
  · intro x hx y hy k
    have a := (Finset.mem_filter.mp hx).2
    have b := (Finset.mem_filter.mp hy).2
    simp only [Prod.mk.injEq, Option.some.injEq] at k
    exact Prod.ext (shift_inj a.1.1 b.1.1 k.2) (shift_inj a.2.1.1 b.2.1.1 k.1)
  · rintro ⟨i, o⟩
    rw [hV.mem]
    constructor
    · rintro ⟨⟨e, c, h, rfl, rfl⟩, k⟩
      have a := h.1
      have b := h.2.1
      simp only [oGe, Bool.and_eq_true, decide_eq_true_eq] at k
      refine ⟨(e, c), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ?_, Finset.mem_Ico.mpr ?_⟩, h⟩, rfl⟩
      all_goals unfold IsE at a b; unfold IsV at ht; unfold shift at k; try unfold back
      all_goals simp only; omega
    · rintro ⟨⟨e, c⟩, h, k⟩
      obtain ⟨m, h⟩ := Finset.mem_filter.mp h
      obtain ⟨m₁, m₂⟩ := Finset.mem_product.mp m
      have a := Finset.mem_Ico.mp m₁
      have b := Finset.mem_Ico.mp m₂
      simp only [Prod.mk.injEq] at k
      obtain ⟨rfl, rfl⟩ := k
      refine ⟨⟨e, c, h, rfl, rfl⟩, ?_⟩
      simp only [oGe, Bool.and_eq_true, decide_eq_true_eq]
      unfold back at a
      unfold shift
      simp only at a b
      have := ht.1
      omega

/-! ### The product -/

/-- `productStmt` for the two views of the parts. -/
theorem minPlusAt_dom (hZ : InGrid X Y Z) (hP : IsCut X Y P) (hC : IsCut X Y C) (hQ : IsCut X Y Q) (PC : Under X Y P C) (CQ : Under X Y C Q)
    (hL : labels (between P Q Z) ⊆ L) {A B : View} (hA : RowView X Y L P C Z A) (hB : ColView X Y L C Q Z B) {s t : ℤ} (hs : IsV X Y s)
    (ht : IsV X Y t) {n : ℕ} (hn : (n : ℤ) = dom X Y L P Q Z s t) : MinPlusAt A B (shift X s) (shift X t) n := by
  obtain ⟨h, k, hk, e⟩ := productStmt X Y L P C Q Z s t hZ hP hC hQ PC CQ hL hs ht
  constructor
  · intro j
    have a := rsum_row hZ hP hC PC hA hs j
    have b := csum_col hZ hC hQ CQ hB ht j
    have := h _ (back_isV (hs.1.trans hs.2) j)
    omega
  · refine ⟨shift X k, ?_⟩
    have a := rsum_row hZ hP hC PC hA hs (shift X k)
    have b := csum_col hZ hC hQ CQ hB ht (shift X k)
    rw [back_shift hk] at a b
    omega

private theorem mids_nodup (h : (V.map Prod.fst).Pairwise (· < ·)) (inj : ∀ i i' m, (i, some m) ∈ V → (i', some m) ∈ V → i = i') :
    (V.filterMap Prod.snd).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_filterMap]
  refine (List.pairwise_map.mp h).imp_of_mem ?_
  rintro ⟨i, o⟩ ⟨i', o'⟩ hx hy lt m rfl m' rfl rfl
  exact lt.ne (inj i i' m hx hy)

theorem antHyp_views (hZ : InGrid X Y Z) (hP : IsCut X Y P) (hC : IsCut X Y C) (hQ : IsCut X Y Q) (PC : Under X Y P C) (CQ : Under X Y C Q)
    {A B : View} (hA : RowView X Y L P C Z A) (hB : ColView X Y L C Q Z B) {d : ℕ} (hd : X + Y ≤ 2 ^ d) : AntHyp d 0 A B := by
  have small : ∀ e, IsE X Y e → 0 ≤ shift X e ∧ shift X e < 0 + 2 ^ d := by
    intro e he
    refine ⟨Nat.zero_le _, ?_⟩
    have : ((shift X e : ℕ) : ℤ) < ((2 ^ d : ℕ) : ℤ) := by
      push_cast
      unfold IsE at he
      unfold shift
      omega
    omega
  refine ⟨hA.sorted, hB.sorted, mids_nodup hA.sorted ?_, mids_nodup hB.sorted ?_, ?_, ?_⟩
  · intro i i' m hx hy
    obtain ⟨e, c, h, rfl, k⟩ := (hA.mem _ _).mp hx
    obtain ⟨e', c', h', rfl, k'⟩ := (hA.mem _ _).mp hy
    have cc := shift_inj h.2.1.1 h'.2.1.1 (Option.some.inj (k.symm.trans k'))
    subst cc
    rw [((unitStmt X Y P C Z hZ hP hC PC).2.2 c h.2.1).unique ⟨h.1, h.2.2.2⟩ ⟨h'.1, h'.2.2.2⟩]
  · intro i i' m hx hy
    obtain ⟨e, c, h, rfl, k⟩ := (hB.mem _ _).mp hx
    obtain ⟨e', c', h', rfl, k'⟩ := (hB.mem _ _).mp hy
    have cc := shift_inj h.1.1 h'.1.1 (Option.some.inj (k.symm.trans k'))
    subst cc
    rw [((unitStmt X Y C Q Z hZ hC hQ CQ).2.1 e h.1).unique ⟨h.2.1, h.2.2.2⟩ ⟨h'.2.1, h'.2.2.2⟩]
  · intro x hx
    obtain ⟨⟨i, o⟩, hm, rfl⟩ := List.mem_filterMap.mp hx
    obtain ⟨e, c, h, _, k⟩ := (hA.mem _ _).mp hm
    rw [Option.some.inj k]
    exact small c h.2.1
  · intro x hx
    obtain ⟨⟨i, o⟩, hm, rfl⟩ := List.mem_filterMap.mp hx
    obtain ⟨e, c, h, _, k⟩ := (hB.mem _ _).mp hm
    rw [Option.some.inj k]
    exact small e h.1

end DynLIS.CubeBlock.K1
