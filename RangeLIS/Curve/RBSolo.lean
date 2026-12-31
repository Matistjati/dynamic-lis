import RangeLIS.Curve.RJLine
import RangeLIS.Curve.RBirthStatements

/-!
# The initial functions of one live maximum from a restricted oracle: `soloGood`

**Paper:** `lem:signed`, `lem:history`, `lem:new-maxima`.

Paper 2, "Start": the least slack of an interval of pivots is found at two terminals (`cold_probe`).

* `max_top`: the maxima over an interval of pivots.
* `least_spec`: the least slack `G - V`, and a terminal where it is taken.
* `slack_sits`, `wit_least`: for one pivot: its slack, and the first terminal where it is taken.
* **`soloGood`**.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf (Dual.Base)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins Sits Up sits_convex sits_swap exists_sits cold_probe)
open RangeLIS.BelowHalf.Store (Cold IsLow)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap first first_iff first_range first_cost_le)

/-- What is given. -/
structure Solo (n κ : ℕ) (p₀ p₁ z₀ z₁ : ℤ) (C : Pick₂) (w : ℤ → Steps ℤ) (c : Entry) (W : ℤ → ℤ) (M : Mat) : Prop where
  rows : p₀ ≤ p₁ ∧ p₁ - p₀ ≤ n
  cols : z₀ ≤ z₁ ∧ z₁ - z₀ ≤ n
  rise : Rising (full p₀ p₁ z₀ z₁) M
  w : ∀ p, p₀ ≤ p → p ≤ p₁ → (w p).val = W p ∧ (w p).cost ≤ κ
  c : c.Reads (full p₀ p₁ z₀ z₁) M κ
  pick : ∀ j q q', z₀ ≤ j → j ≤ z₁ → p₀ ≤ q → q ≤ q' → q' ≤ p₁ → IsLeast (Winners q q' fun p => W p + M p j) (C j q q').val.1 ∧ (C j q q').cost ≤ κ

variable {n κ : ℕ} {p₀ p₁ z₀ z₁ : ℤ} {C : Pick₂} {w : ℤ → Steps ℤ} {c : Entry} {W : ℤ → ℤ} {M : Mat}

/-- The maximum over the pivots `s … t`. -/
theorem max_top (H : Solo n κ p₀ p₁ z₀ z₁ C w c W M) {s t : ℤ} (hs : p₀ ≤ s) (hst : s ≤ t) (ht : t ≤ p₁) :
    Top (full s t z₀ z₁) W M (fun j => (soloMax C w c j s t).val) ∧ ∀ j, z₀ ≤ j → j ≤ z₁ → (soloMax C w c j s t).cost ≤ 3 * κ := by
  have key : ∀ j, z₀ ≤ j → j ≤ z₁ → ∃ r, (s ≤ r ∧ r ≤ t) ∧ (soloMax C w c j s t).val = W r + M r j ∧ (∀ p, s ≤ p → p ≤ t → W p + M p j ≤ W r + M r j) ∧ (soloMax C w c j s t).cost ≤ 3 * κ := fun j j1 j2 => by
    obtain ⟨⟨⟨r1, r2⟩, -⟩, k⟩ := H.pick j s t j1 j2 hs hst ht
    have a := H.w _ (hs.trans r1.1) (r1.2.trans ht)
    have b := H.c _ j (feas_full.2 ⟨⟨hs.trans r1.1, r1.2.trans ht⟩, j1, j2⟩)
    refine ⟨_, r1, ?_, r2, ?_⟩
    · simp only [soloMax, val_bind, val_pure, a.1, b.1]
    · have := a.2; have := b.2
      simp only [soloMax, cost_bind, cost_pure]; omega
  refine ⟨⟨fun p j f => ?_, fun j hj => ?_⟩, fun j j1 j2 => by obtain ⟨_, _, _, _, k⟩ := key j j1 j2; exact k⟩
  · obtain ⟨f1, f2⟩ := feas_full.1 f
    obtain ⟨r, _, e, k, _⟩ := key j f2.1 f2.2
    rw [e]; exact k p f1.1 f1.2
  · have hj' := col_full.1 hj
    obtain ⟨r, r1, e, _, _⟩ := key j hj'.1 hj'.2
    exact ⟨r, feas_full.2 ⟨r1, hj'⟩, e.symm⟩

/-- The price of the least slack. -/
def leastC (n κ : ℕ) : ℕ := lg n * (κ + 1) + 1 + 12 * κ

/-- **The least slack of the pivots `s … t`.** -/
theorem least_spec (H : Solo n κ p₀ p₁ z₀ z₁ C w c W M) {s t : ℤ} (hs : p₀ ≤ s) (hst : s ≤ t) (ht : t ≤ p₁) :
    let y := soloLeast C w c p₀ p₁ z₀ z₁ s t
    (z₀ ≤ y.val.2 ∧ y.val.2 ≤ z₁) ∧ y.val.1 = (soloMax C w c y.val.2 p₀ p₁).val - (soloMax C w c y.val.2 s t).val ∧
      (∀ x, z₀ ≤ x → x ≤ z₁ → y.val.1 ≤ (soloMax C w c x p₀ p₁).val - (soloMax C w c x s t).val) ∧ y.cost ≤ leastC n κ := by
  obtain ⟨gT, gC⟩ := max_top H le_rfl H.rows.1 le_rfl
  obtain ⟨vT, vC⟩ := max_top H hs hst ht
  have hz := H.cols
  set L : ℤ → ℤ := fun j => (C j p₀ p₁).val.1 with eL
  have hL : ∀ j, (full p₀ p₁ z₀ z₁).Col j → IsLeast {p | Wins (full p₀ p₁ z₀ z₁) W M (fun j => (soloMax C w c j p₀ p₁).val) p j} (L j) := fun j hj => by
    have j' := col_full.1 hj
    rw [← winners_wins gT j']; exact (H.pick j p₀ p₁ j'.1 j'.2 le_rfl H.rows.1 le_rfl).1
  set q : ℤ → Steps Bool := fun j => do let r ← C j p₀ p₁; return decide (s ≤ r.1) with eq
  have qv : ∀ j, (q j).val = true ↔ s ≤ L j := fun j => by simp only [eq, val_bind, val_pure, decide_eq_true_eq, eL]
  have mono : ∀ i j, z₀ ≤ i → i ≤ j → j ≤ z₁ → L i ≤ L j := fun i j h1 h2 h3 =>
    extreme_up (top := false) hz.1 H.rise gT h2 (hL i (col_full.2 ⟨h1, h2.trans h3⟩)) (hL j (col_full.2 ⟨h1.trans h2, h3⟩))
  have up : DynLIS.CubeBlock.K3.Up z₀ z₁ q := fun i j h1 h2 h3 h4 => (qv j).2 (((qv i).1 h4).trans (mono i j h1 h2 h3))
  have rg := first_range q (lo := z₀) (hi := z₁) (by omega)
  have fi : ∀ j, z₀ ≤ j → j ≤ z₁ → (s ≤ L j ↔ (first z₀ z₁ q).val ≤ j) := fun j h1 h2 => (qv j).symm.trans (first_iff up h1 h2)
  have fc : (first z₀ z₁ q).cost ≤ lg n * (κ + 1) + 1 := first_cost_le (by omega) fun j h1 h2 => by
    simp only [eq, cost_bind, cost_pure, add_zero]; exact (H.pick j p₀ p₁ h1 h2 le_rfl H.rows.1 le_rfl).2
  have probe : ∀ x, z₀ ≤ x → x ≤ z₁ → ∃ y, (y = (first z₀ z₁ q).val ∨ y = (first z₀ z₁ q).val - 1) ∧ (z₀ ≤ y ∧ y ≤ z₁) ∧
      (soloMax C w c y p₀ p₁).val - (soloMax C w c y s t).val ≤ (soloMax C w c x p₀ p₁).val - (soloMax C w c x s t).val := fun x x1 x2 => by
    obtain ⟨y, y1, y2, y3⟩ := cold_probe (S := full p₀ p₁ z₀ z₁) (a := s) (e := t + 1) (V := fun j => (soloMax C w c j s t).val) (full_good hz.1) hs (by simp only [full]; omega) H.rise gT vT hL
      (m := (first z₀ z₁ q).val) rg.1 rg.2 (fun j hj hm => by
        have j' := col_full.1 (show (full s t z₀ z₁).Col j from hj)
        have := fi j j'.1 j'.2; omega) (fun j hj hm => by
        have j' := col_full.1 (show (full s t z₀ z₁).Col j from hj)
        exact (fi j j'.1 j'.2).2 hm) (y := x) (show (full s t z₀ z₁).Col x from col_full.2 ⟨x1, x2⟩)
    exact ⟨y, y1, col_full.1 (show (full s t z₀ z₁).Col y from y2), y3⟩
  have ev : soloLeast C w c p₀ p₁ z₀ z₁ s t = (first z₀ z₁ q >>= fun m =>
      if m = z₀ then (do let g ← (do let g ← soloMax C w c m p₀ p₁; let v ← soloMax C w c m s t; return g - v); return (g, m))
      else if m = z₁ + 1 then (do let g ← (do let g ← soloMax C w c z₁ p₀ p₁; let v ← soloMax C w c z₁ s t; return g - v); return (g, z₁))
      else (do
        let g ← (do let g ← soloMax C w c m p₀ p₁; let v ← soloMax C w c m s t; return g - v)
        let g' ← (do let g ← soloMax C w c (m - 1) p₀ p₁; let v ← soloMax C w c (m - 1) s t; return g - v)
        return if g' ≤ g then (g', m - 1) else (g, m))) := rfl
  intro y
  have ey : y = _ := ev
  rw [ey]
  simp only [val_bind, cost_bind]
  generalize first z₀ z₁ q = m at *
  unfold leastC
  by_cases c1 : m.val = z₀
  · simp only [if_pos c1, val_bind, val_pure, cost_bind, cost_pure]
    refine ⟨by omega, trivial, fun x x1 x2 => ?_, ?_⟩
    · obtain ⟨y, y1, y2, y3⟩ := probe x x1 x2
      obtain rfl : y = m.val := by omega
      exact y3
    · have := gC m.val (by omega) (by omega); have := vC m.val (by omega) (by omega); omega
  · by_cases c2 : m.val = z₁ + 1
    · simp only [if_neg c1, if_pos c2, val_bind, val_pure, cost_bind, cost_pure]
      refine ⟨by omega, trivial, fun x x1 x2 => ?_, ?_⟩
      · obtain ⟨y, y1, y2, y3⟩ := probe x x1 x2
        obtain rfl : y = z₁ := by omega
        exact y3
      · have := gC z₁ (by omega) (by omega); have := vC z₁ (by omega) (by omega); omega
    · simp only [if_neg c1, if_neg c2, val_bind, val_pure, cost_bind, cost_pure]
      have c3 := gC m.val (by omega) (by omega); have c4 := vC m.val (by omega) (by omega)
      have c5 := gC (m.val - 1) (by omega) (by omega); have c6 := vC (m.val - 1) (by omega) (by omega)
      split_ifs with d
      · refine ⟨by dsimp only; omega, rfl, fun x x1 x2 => ?_, by omega⟩
        obtain ⟨y, rfl | rfl, y2, y3⟩ := probe x x1 x2
        · exact d.trans y3
        · exact y3
      · refine ⟨by dsimp only; omega, rfl, fun x x1 x2 => ?_, by omega⟩
        obtain ⟨y, rfl | rfl, y2, y3⟩ := probe x x1 x2
        · exact y3
        · exact (not_le.1 d).le.trans y3

/-- The slack of one pivot is taken at the terminal that was found, and at no other value. -/
theorem slack_sits (H : Solo n κ p₀ p₁ z₀ z₁ C w c W M) {p : ℤ} (hp : p₀ ≤ p ∧ p ≤ p₁) : let y := (soloLeast C w c p₀ p₁ z₀ z₁ p p).val
    Sits (full p₀ p₁ z₀ z₁) M (fun j => (soloMax C w c j p₀ p₁).val) p y.2 ∧
      ∀ x, Sits (full p₀ p₁ z₀ z₁) M (fun j => (soloMax C w c j p₀ p₁).val) p x → y.1 = (soloMax C w c x p₀ p₁).val - M p x - W p := by
  obtain ⟨y1, y2, y3, -⟩ := least_spec H hp.1 le_rfl hp.2
  obtain ⟨vT, -⟩ := max_top H hp.1 le_rfl hp.2
  have one : ∀ x, z₀ ≤ x → x ≤ z₁ → (soloMax C w c x p p).val = W p + M p x := fun x x1 x2 => by
    obtain ⟨r, r1, r2⟩ := vT.hit x (col_full.2 ⟨x1, x2⟩)
    have := (feas_full.1 r1).1
    obtain rfl : r = p := by omega
    exact r2.symm
  have o := one _ y1.1 y1.2
  have st : Sits (full p₀ p₁ z₀ z₁) M (fun j => (soloMax C w c j p₀ p₁).val) p (soloLeast C w c p₀ p₁ z₀ z₁ p p).val.2 :=
    ⟨feas_full.2 ⟨hp, y1⟩, fun x hx => by
      have x' := (feas_full.1 hx).2
      have := y3 x x'.1 x'.2
      have := one x x'.1 x'.2
      beta_reduce; omega⟩
  refine ⟨st, fun x hx => ?_⟩
  have x' := (feas_full.1 hx.1).2
  have a := st.2 x hx.1
  have b := hx.2 _ st.1
  beta_reduce at a b
  have := one x x'.1 x'.2
  omega

/-- The first terminal of a pivot. -/
theorem wit_least (H : Solo n κ p₀ p₁ z₀ z₁ C w c W M) {p : ℤ} (hp : p₀ ≤ p ∧ p ≤ p₁) : let u := (soloBase C w c p₀ p₁ z₀ z₁).u.at' p
    IsLeast {x | Sits (full p₀ p₁ z₀ z₁) M (fun j => (soloMax C w c j p₀ p₁).val) p x} u.val ∧ u.cost ≤ leastC n κ + (lg n * (6 * κ + 1) + 1) := by
  obtain ⟨y1, -, -, y4⟩ := least_spec H hp.1 le_rfl hp.2
  obtain ⟨st, eq⟩ := slack_sits H hp
  obtain ⟨gT, gC⟩ := max_top H le_rfl H.rows.1 le_rfl
  obtain ⟨vT, vC⟩ := max_top H hp.1 le_rfl hp.2
  have hz := H.cols
  set y := soloLeast C w c p₀ p₁ z₀ z₁ p p
  set q : ℤ → Steps Bool := fun j => do let g ← soloMax C w c j p₀ p₁; let v ← soloMax C w c j p p; return decide (g - v ≤ y.val.1) with eq'
  have eu : ((soloBase C w c p₀ p₁ z₀ z₁).u.at' p) = (y >>= fun y => first z₀ (y.2 - 1) fun j => do
      let g ← soloMax C w c j p₀ p₁; let v ← soloMax C w c j p p; return decide (g - v ≤ y.1)) := rfl
  have qv : ∀ j, z₀ ≤ j → j ≤ y.val.2 → ((q j).val = true ↔ Sits (full p₀ p₁ z₀ z₁) M (fun j => (soloMax C w c j p₀ p₁).val) p j) := fun j j1 j2 => by
    have j3 := j2.trans y1.2
    have one : (soloMax C w c j p p).val = W p + M p j := by
      obtain ⟨r, r1, r2⟩ := vT.hit j (col_full.2 ⟨j1, j3⟩)
      have := (feas_full.1 r1).1
      obtain rfl : r = p := by omega
      exact r2.symm
    simp only [eq', val_bind, val_pure, decide_eq_true_eq, one]
    constructor
    · intro h
      refine ⟨feas_full.2 ⟨hp, j1, j3⟩, fun x hx => ?_⟩
      have a := st.2 x hx; have b := eq _ st
      beta_reduce at a ⊢; omega
    · intro h; have := eq j h; omega
  have up : DynLIS.CubeBlock.K3.Up z₀ (y.val.2 - 1) q := fun i j h1 h2 h3 h4 =>
    (qv j (h1.trans h2) (by omega)).2 (sits_convex (full_good hz.1) H.rise gT ((qv i h1 (by omega)).1 h4) st h2 (by omega))
  have rg := first_range q (lo := z₀) (hi := y.val.2 - 1) (by omega)
  have fi : ∀ j, z₀ ≤ j → j ≤ y.val.2 - 1 → ((q j).val = true ↔ (first z₀ (y.val.2 - 1) q).val ≤ j) := fun j h1 h2 => first_iff up h1 h2
  have fc : (first z₀ (y.val.2 - 1) q).cost ≤ lg n * (6 * κ + 1) + 1 := first_cost_le (by omega) fun j h1 h2 => by
    have := gC j h1 (by omega); have := vC j h1 (by omega)
    simp only [eq', cost_bind, cost_pure]; omega
  intro u
  have e : u = _ := eu
  rw [e]
  simp only [val_bind, cost_bind]
  change IsLeast _ (first z₀ (y.val.2 - 1) q).val ∧ y.cost + (first z₀ (y.val.2 - 1) q).cost ≤ _
  refine ⟨⟨?_, fun x hx => ?_⟩, by omega⟩
  · by_cases d : (first z₀ (y.val.2 - 1) q).val ≤ y.val.2 - 1
    · exact (qv _ rg.1 (by omega)).1 ((fi _ rg.1 d).2 le_rfl)
    · have : (first z₀ (y.val.2 - 1) q).val = y.val.2 := by omega
      rw [this]; exact st
  · by_cases d : x ≤ y.val.2 - 1
    · have x1 := (feas_full.1 hx.1).2.1
      exact (fi x x1 d).1 ((qv x x1 (by omega)).2 hx)
    · omega

/-- **The initial functions of one live maximum from a restricted oracle.** -/
def soloGood : {P // SoloGood P} := by
  obtain ⟨P, hP⟩ : Cheap fun n κ => (lg n * (κ + 1) + 1 + 12 * κ) + (lg n * (6 * κ + 1) + 1) := by cheap
  refine ⟨P, fun n κ p₀ p₁ z₀ z₁ C w c W M h1 h2 h3 h4 hM hw hc hC => ?_⟩
  have hn := hP n κ
  beta_reduce at hn
  have H : Solo n κ p₀ p₁ z₀ z₁ C w c W M := ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hM, hw, hc, hC⟩
  obtain ⟨gT, gC⟩ := max_top H le_rfl h1 le_rfl
  have lc : leastC n κ ≤ P.unit n κ := by unfold leastC; omega
  have sg : (full p₀ p₁ z₀ z₁).Good := full_good h3
  refine ⟨fun j => (soloMax C w c j p₀ p₁).val, fun p => (soloLeast C w c p₀ p₁ z₀ z₁ p p).val.1, fun p => ((soloBase C w c p₀ p₁ z₀ z₁).u.at' p).val, {
    shape := rfl
    some := h1
    begins := rfl
    good := sg
    adm := fun _ _ => ⟨rfl, Nat.zero_le _⟩
    rising := hM
    top := gT
    coldB := ⟨fun p a b => (hw p a b).1, fun p a b => (hw p a b).2.trans (by omega), fun _ _ _ _ _ => Nat.zero_le _⟩
    coldG := ⟨fun _ _ _ => rfl, fun j a b => (gC j a b).trans (by omega), fun _ _ _ _ _ => Nat.zero_le _⟩
    coldU := ⟨fun _ _ _ => rfl, fun p a b => (wit_least H ⟨a, b⟩).2.trans (by unfold leastC; omega), fun _ _ _ _ _ => Nat.zero_le _⟩
    coldZ := ⟨⟨fun _ _ _ => rfl, fun p a b => ?_, fun s t a b d => ?_⟩, fun s t a b d => ?_⟩
    gap := fun p x hx => (slack_sits H (row_full.1 hx.1.1)).2 x hx
    sit := fun p hp => (wit_least H (row_full.1 hp)).1.1
    up := fun s t hs ht hst => ?_ }⟩
  · have := (least_spec H a le_rfl b).2.2.2
    show ((soloLeast C w c p₀ p₁ z₀ z₁ p p).cost + 0) ≤ _; omega
  · have := (least_spec H a b d).2.2.2
    show ((soloLeast C w c p₀ p₁ z₀ z₁ s t).cost + 0) ≤ _; omega
  · have a : p₀ ≤ s := a
    have d : t ≤ p₁ := d
    obtain ⟨y1, y2, y3, -⟩ := least_spec H a b d
    obtain ⟨vT, -⟩ := max_top H a b d
    have ex := RangeLIS.BelowHalf.Meet.cold_exchange (S := full p₀ p₁ z₀ z₁) (a := s) (e := t + 1) sg (show p₀ ≤ s from a) (show t + 1 ≤ p₁ + 1 by omega) (G := fun j => (soloMax C w c j p₀ p₁).val) (V := fun j => (soloMax C w c j s t).val) (M := M) (b := W) vT
      (soloLeast C w c p₀ p₁ z₀ z₁ s t).val.1
    obtain ⟨⟨p, x, p1, p2, p3, p4⟩, p5⟩ := ex.2 ⟨⟨_, (show (full s t z₀ z₁).Col _ from col_full.2 y1), y2⟩, fun m ⟨x, hx, e⟩ => by
      have x' := col_full.1 (show (full s t z₀ z₁).Col x from hx)
      rw [e]; exact y3 x x'.1 x'.2⟩
    show IsLow _ s t (soloLeast C w c p₀ p₁ z₀ z₁ s t).val.1
    refine ⟨⟨p, p1, by omega, ((slack_sits H ⟨a.trans p1, by omega⟩).2 x p3).trans p4.symm⟩, fun i i1 i2 => ?_⟩
    obtain ⟨st, eq⟩ := slack_sits H (p := i) ⟨a.trans i1, i2.trans d⟩
    exact p5 ⟨i, _, i1, by omega, st, eq _ st⟩
  · have a := (wit_least H (row_full.1 hs)).1
    have b := (wit_least H (row_full.1 ht)).1
    by_contra k
    exact k (a.2 (sits_swap sg hM a.1 b.1 hst (not_le.1 k).le).1)

end RangeLIS.Curve
