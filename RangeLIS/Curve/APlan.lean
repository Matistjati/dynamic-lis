import RangeLIS.Curve.ARec
import RangeLIS.Curve.ADyad

/-!
# D2: the rule for the regions at a birth and at a split

**Paper:** `def:group`, `lem:regions`.

"apply the same rule with its new count": `plansT` gives a dyadic tree over the labels `l … h`, whose triangles have at most `S²` records and whose crossings have more; each region has its count and the points of its span.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Logs

open Steps
open WaveLIS (Point)

/-- The points in the span of `b`. -/
def ptsOf (b : Box) (Z : List Point) : List Point := Z.filter fun z => decide (b.Sees z.2)

/-- **What D2 asks of a new region.** -/
structure PlanOk (S : ℕ) (R : Finset ℤ) (Z : List Point) (P : Plan) : Prop where
  p : P.p = held R P.dom
  pts : P.pts = ptsOf P.dom Z
  small : P.dom.Small → P.p ≤ S ^ 2
  large : ¬ P.dom.Small → S ^ 2 < P.p

structure Planned (S : ℕ) (R : Finset ℤ) (Z : List Point) (l h : ℤ) (i : ℕ) (o : List Plan × Dyad × ℕ) : Prop where
  names : o.2.1.list = List.range' i o.1.length
  next : o.2.2 = i + o.1.length
  pos : 1 ≤ o.1.length
  fits : ∀ b : ℕ → Box, o.2.1.list.map b = o.1.map Plan.dom → o.2.1.Fits b l h
  rule : ∀ P ∈ o.1, PlanOk S R Z P

theorem held_point (R : Finset ℤ) (l : ℤ) : held R (tri l l) = 0 := by
  unfold held; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro y _; unfold Box.Sees tri; dsimp only; omega

theorem small_tri (l h : ℤ) : (tri l h).Small := rfl

theorem not_small_cross {l h : ℤ} (o : l < h) : ¬ (cross l h).Small := by
  have := half_bounds o; unfold Box.Small cross; dsimp only; omega

/-- The points of a part of the labels, in two steps. -/
theorem PlanOk.up {S : ℕ} {R : Finset ℤ} {Z Z' : List Point} {P : Plan} (O : PlanOk S R Z' P) (e : ∀ z ∈ Z, P.dom.Sees z.2 → z ∈ Z') (q : ∃ f : Point → Bool, Z' = Z.filter f) : PlanOk S R Z P := by
  refine ⟨O.p, ?_, O.small, O.large⟩
  obtain ⟨f, rfl⟩ := q
  rw [O.pts]; unfold ptsOf
  rw [List.filter_filter]
  refine List.filter_congr fun z hz => ?_
  by_cases c : P.dom.Sees z.2
  · have := (List.mem_filter.1 (e z hz c)).2
    simp [c, this]
  · simp [c]

theorem plans_spec {S k : ℕ} {T : Count} {R : Finset ℤ} (ok : T.Ok k 0 R) : ∀ (f : ℕ) {l h : ℤ} {Z : List Point} {i : ℕ}, 0 ≤ l → l ≤ h → h < 2 ^ k → (h - l).toNat < f → (∀ z ∈ Z, l < z.2 ∧ z.2 ≤ h) →
    Planned S R Z l h i (plansT S k T f l h Z i).val ∧ (plansT S k T f l h Z i).cost ≤ (Nat.clog 2 (h - l + 1).toNat + 1) * ((2 * k + 8) * (plansT S k T f l h Z i).val.1.length + 3 * Z.length)
  | 0, l, h, Z, i, _, _, _, c, _ => absurd c (by omega)
  | f + 1, l, h, Z, i, h0, h1, h2, hf, hZ => by
    obtain ⟨p1, p2⟩ := held_spec ok (b := tri l h) h0 h1 h2
    have p1' : (heldT k T l h).val = held R (tri l h) := p1
    have p2' : (heldT k T l h).cost = 2 * k + 2 := p2
    simp only [plansT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, p1', p2']
    by_cases c : held R (tri l h) ≤ S ^ 2
    · simp only [ite_eq_left c]
      refine ⟨⟨rfl, rfl, le_rfl, fun b e => ⟨h1, by simpa [Dyad.list] using e⟩, fun P hP => ?_⟩, ?_⟩
      · obtain rfl := List.mem_singleton.1 hP
        refine ⟨rfl, ?_, fun _ => c, fun n => absurd (small_tri l h) n⟩
        exact (List.filter_eq_self.2 fun z hz => by exact decide_eq_true (hZ z hz)).symm
      · simp only [List.length_singleton, mul_one, add_zero]
        exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    · have o : l < h := by
        rcases h1.lt_or_eq with o | rfl
        · exact o
        · rw [held_point] at c; omega
      have hm := half_bounds o
      simp only [ite_eq_right c, val_filterL, cost_filterL, val_appendL, cost_appendL]
      set Z₁ := Z.filter fun z : Point => decide (z.2 ≤ half l h) with e1
      set Z₂ := Z.filter fun z : Point => decide (half l h + 1 < z.2) with e2
      obtain ⟨A, cA⟩ := plans_spec ok f (l := l) (h := half l h) (Z := Z₁) (i := i + 1) h0 hm.1 (by omega) (by omega) fun z hz => by
        obtain ⟨z1, z2⟩ := List.mem_filter.1 hz
        exact ⟨(hZ z z1).1, of_decide_eq_true z2⟩
      set a := (plansT S k T f l (half l h) Z₁ (i + 1)).val
      obtain ⟨B, cB⟩ := plans_spec ok f (l := half l h + 1) (h := h) (Z := Z₂) (i := a.2.2) (by omega) (by omega) h2 (by omega) fun z hz => by
        obtain ⟨z1, z2⟩ := List.mem_filter.1 hz
        exact ⟨of_decide_eq_true z2, (hZ z z1).2⟩
      set b := (plansT S k T f (half l h + 1) h Z₂ a.2.2).val
      refine ⟨⟨?_, ?_, ?_, fun g e => ?_, fun P hP => ?_⟩, ?_⟩
      · simp only [Dyad.list, A.names, B.names, A.next, List.length_cons, List.length_append]
        rw [List.range'_succ, ← List.range'_append_1]
      · simp only [B.next, A.next, List.length_cons, List.length_append]; omega
      · simp
      · simp only [Dyad.list, List.map_cons, List.map_append, List.cons.injEq] at e
        obtain ⟨u, v⟩ := List.append_inj e.2 (by simp [A.names])
        exact ⟨o, e.1, A.fits g u, B.fits g v⟩
      · rcases List.mem_cons.1 hP with rfl | hP
        · refine ⟨rfl, ?_, fun n => absurd n (not_small_cross o), fun _ => not_le.1 c⟩
          exact (List.filter_eq_self.2 fun z hz => by exact decide_eq_true (hZ z hz)).symm
        · rcases List.mem_append.1 hP with hP | hP
          · have w := ((A.fits (fun n => ((a.1.map Plan.dom).getD (n - (i + 1)) (tri 0 0))) (by
              rw [A.names]; refine List.ext_getElem (by simp) fun n n1 n2 => ?_
              simp only [List.length_map] at n2
              simp [n2])).parts.mem (b := P.dom) (by
              rw [A.names]; obtain ⟨n, n1, n2⟩ := List.getElem_of_mem hP
              exact List.mem_map.2 ⟨i + 1 + n, List.mem_range'_1.2 ⟨by omega, by omega⟩, by simp [n1, n2]⟩)).2
            refine (A.rule P hP).up (fun z hz s => List.mem_filter.2 ⟨hz, decide_eq_true (w.sees s).2⟩) ⟨_, e1⟩
          · have w := ((B.fits (fun n => ((b.1.map Plan.dom).getD (n - a.2.2) (tri 0 0))) (by
              rw [B.names]; refine List.ext_getElem (by simp) fun n n1 n2 => ?_
              simp only [List.length_map] at n2
              simp [n2])).parts.mem (b := P.dom) (by
              rw [B.names]; obtain ⟨n, n1, n2⟩ := List.getElem_of_mem hP
              exact List.mem_map.2 ⟨a.2.2 + n, List.mem_range'_1.2 ⟨by omega, by omega⟩, by simp [n1, n2]⟩)).2
            refine (B.rule P hP).up (fun z hz s => List.mem_filter.2 ⟨hz, decide_eq_true (w.sees s).1⟩) ⟨_, e2⟩
      · have ek := Nat.clog_of_two_le (b := 2) (n := (h - l + 1).toNat) (by norm_num) (by omega)
        have mA : Nat.clog 2 (half l h - l + 1).toNat + 1 ≤ Nat.clog 2 (h - l + 1).toNat := by rw [ek]; exact Nat.succ_le_succ (Nat.clog_mono_right _ (by unfold half; omega))
        have mB : Nat.clog 2 (h - (half l h + 1) + 1).toNat + 1 ≤ Nat.clog 2 (h - l + 1).toNat := by rw [ek]; exact Nat.succ_le_succ (Nat.clog_mono_right _ (by unfold half; omega))
        have cA' := cA.trans (Nat.mul_le_mul_right _ mA)
        have cB' := cB.trans (Nat.mul_le_mul_right _ mB)
        have lZ : Z₁.length + Z₂.length ≤ Z.length := by
          rw [e1, e2, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter, List.length_eq_countP_add_countP (fun z : Point => decide (z.2 ≤ half l h)) (l := Z)]
          exact Nat.add_le_add_left (List.countP_mono_left fun z _ q => by simp only [decide_eq_true_eq] at q ⊢; omega) _
        generalize Nat.clog 2 (h - l + 1).toNat = e at *
        simp only [List.length_cons, List.length_append]
        have q1 : e * ((2 * k + 8) * a.1.length + 3 * Z₁.length) + e * ((2 * k + 8) * b.1.length + 3 * Z₂.length) ≤ e * ((2 * k + 8) * (a.1.length + b.1.length + 1) + 3 * Z.length) := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by nlinarith)
        have q2 : (2 * k + 8) * (a.1.length + b.1.length + 1) = 2 * k * (a.1.length + b.1.length + 1) + 8 * (a.1.length + b.1.length + 1) := by ring
        have q3 : 2 * k ≤ 2 * k * (a.1.length + b.1.length + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        rw [add_mul, one_mul]
        omega

end RangeLIS.Curve.Ind.Logs
