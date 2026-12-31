import RangeLIS.PaperText.NSearchEdit

/-! # The strip of the point, 3: the search (A) for all sources, and its steps

`editT_ok`: if the search is right for each source with `p_i < c`, then `editT` returns the intervals `H_i` of all sources, in `Õ(m + r + 1)` steps for `m` changed values of `π` and `r` sources.
"So two binary searches over `t` find `H_i`": a question costs one look-up and two questions for a maximum. -/

set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Layer

open RangeLIS RangeLIS.Steps WaveLIS DirectLIS DynLIS.CubeOuter DynLIS.CubeBlock DynLIS.CubeBlock.K7

variable {X Y t₀ t₁ : ℤ} {P Q : ℤ → ℤ} {hi : Grid} {z p : Point} {q : ℤ → Steps ℤ} {n κ ℓ : ℕ} {look : ℤ → Steps Guide}

theorem askT_cost {pr : ℤ → ℤ → ℤ → Steps (Option ℤ)} {t : ℤ} (side : Bool) (hl : (look t).cost ≤ ℓ) (hg : t ≤ (look t).val.1) (ht : -X ≤ t)
    (hpr : ∀ t a b, IsV X Y t → (pr t a b).cost ≤ κ) : (askT X Y pr look side t).cost ≤ ℓ + 2 * κ + 1 := by
  unfold askT
  simp only [cost_bind, cost_tick, cost_ite, cost_pure]
  by_cases c : Y < (look t).val.1
  · simp only [c, ite_true]; omega
  · have v : IsV X Y (look t).val.1 := ⟨ht.trans hg, not_lt.mp c⟩
    have a2 := hpr _ (-X) Y v
    have a3 := hpr _ (-X) ((look t).val.2.1 - 1) v
    have a4 := hpr _ ((look t).val.2.2 + 1) Y v
    simp only [c, ite_false]
    cases side <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega

theorem searchT_cost {pr : ℤ → ℤ → ℤ → Steps (Option ℤ)} (hn : X + Y ≤ n) (h0 : -X ≤ t₀) (h1 : t₁ ≤ Y) (hl : ∀ t, (look t).cost ≤ ℓ)
    (hg : ∀ t, t ≤ Y → t ≤ (look t).val.1) (hpr : ∀ t a b, IsV X Y t → (pr t a b).cost ≤ κ) :
    (searchT X Y t₀ t₁ pr look).cost ≤ 2 * (lg n * (ℓ + 2 * κ + 2)) + ℓ + 5 := by
  have one : ∀ side, (firstS (askT X Y pr look side) t₀ (t₁ + 1 - t₀).toNat).cost ≤ lg n * (ℓ + 2 * κ + 2) + 2 := fun side =>
    firstS_cost (c := ℓ + 2 * κ + 1) (by omega) fun t h1 h2 => askT_cost side (hl t) (hg t (by omega)) (by omega) hpr
  have a := one true
  have b := one false
  have c := hl (firstS (askT X Y pr look true) t₀ (t₁ + 1 - t₀).toNat).val
  unfold searchT
  simp only [cost_bind, cost_tick, cost_ite, cost_pure]
  split_ifs <;> omega

theorem columnsT_cost (hn : X + Y ≤ n) (hq : ∀ i, (q i).cost ≤ κ) (z : Point) : (columnsT X Y z q).cost ≤ 2 * (lg n * (κ + 2)) + 5 := by
  have a := firstS_cost (n := n) (c := κ + 1) (test := fun t => do
    tick
    let x ← q t
    return decide (z.2 ≤ x + t)) (lo := -X) (len := (X + Y + 1).toNat) (by omega) fun t _ _ => by
      have := hq t; simp only [cost_bind, cost_tick, cost_pure]; omega
  have b := firstS_cost (n := n) (c := κ + 1) (test := fun t => do
    tick
    let x ← q t
    return decide (x < z.1)) (lo := -X) (len := (X + Y + 1).toNat) (by omega) fun t _ _ => by
      have := hq t; simp only [cost_bind, cost_tick, cost_pure]; omega
  rw [show κ + 1 + 1 = κ + 2 from rfl] at a b
  simp only [columnsT, cost_bind, cost_tick, cost_pure]
  omega

theorem eachT_ok {pr : ℕ → Point → ℤ → ℤ → ℤ → Steps (Option ℤ)} {R : Point → Span → Prop} {c : ℕ} (src : List Point)
    (near : ∀ i p, src[i]? = some p → p.1 < z.1 ∧ p.2 < z.2 → R p (searchT X Y t₀ t₁ (pr i p) look).val ∧ (searchT X Y t₀ t₁ (pr i p) look).cost ≤ c)
    (far : ∀ p, ¬ (p.1 < z.1 ∧ p.2 < z.2) → R p none) : ∀ (ps pre : List Point), src = pre ++ ps →
      List.Forall₂ R ps (eachT X Y t₀ t₁ z pr look pre.length ps).val ∧ (eachT X Y t₀ t₁ z pr look pre.length ps).cost ≤ (c + 1) * ps.length + 1 := by
  intro ps
  induction ps with
  | nil => intro pre _; simp [eachT]
  | cons p ps ih =>
    intro pre e
    have get : src[pre.length]? = some p := by simp [e]
    have next := ih (pre ++ [p]) (by simp [e])
    simp only [List.length_append, List.length_singleton] at next
    simp only [eachT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons, Nat.mul_succ]
    by_cases d : p.1 < z.1 ∧ p.2 < z.2
    · have a := near _ p get d
      rw [ite_eq_left d]
      exact ⟨.cons a.1 next.1, by have := a.2; have := next.2; omega⟩
    · rw [ite_eq_right d]
      exact ⟨.cons (far p d) next.1, by have := next.2; rw [cost_pure]; omega⟩

/-- **The search (A) for all sources.** -/
theorem editT_ok (h₁ : StripStmt) (h₂ : UnitStmt) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (ud : Under X Y P Q) (hh : InGrid X Y hi) (hz : z ∈ hi)
    (un : ¬ Past Q z) (hn : X + Y ≤ n) (hq : Reads Q q κ) {mv : List (ℤ × ℤ × ℤ)} (hm : IsMoves X Y P Q (between P Q (hi.erase z)) (between P Q hi) mv)
    {pr : ℕ → Point → ℤ → ℤ → ℤ → Steps (Option ℤ)} {src : List Point} (cost : ∀ i p t a b, src[i]? = some p → IsV X Y t → (pr i p t a b).cost ≤ κ)
    (each : ∀ i p (A B : Runs), src[i]? = some p → p.1 < z.1 ∧ p.2 < z.2 → Covers X Y A (First X Y (Uses P Q hi z)) → Covers X Y B (Last X Y (Uses P Q hi z)) →
      K8.SpanAt X Y Q (hi.erase z) hi p (searchT X Y (columnsT X Y z q).val.1 (columnsT X Y z q).val.2 (pr i p) (lookS Y A B)).val) :
    List.Forall₂ (K8.SpanAt X Y Q (hi.erase z) hi) src (editT X Y z pr src q mv).val ∧
      (editT X Y z pr src q mv).cost ≤ 200 * lg n ^ 2 * (κ + 1) * (mv.length + src.length + 1) := by
  obtain ⟨CA, CB⟩ := both_covers h₁ h₂ hP hQ ud hh hz fun e c c' => moves_mat hm
  have few := moves_few hm hn
  have lt : mv.length < 2 ^ (3 * lg n + 1) := by rw [pow_succ]; have := Nat.two_pow_pos (3 * lg n); omega
  obtain ⟨sA, sB⟩ := bothS_size mv
  have a := bothS_cost few
  have c := columnsT_cost (z := z) hn fun i => (hq i).2
  obtain ⟨c1, c2, _, _⟩ := columnsT_val hQ (fun t => (hq t).1) (hh.box z hz) un
  have b := eachT_ok (X := X) (Y := Y) (z := z) (t₀ := (columnsT X Y z q).val.1) (t₁ := (columnsT X Y z q).val.2) (pr := pr)
    (look := lookS Y (bothS mv).val.1 (bothS mv).val.2) (R := K8.SpanAt X Y Q (hi.erase z) hi)
    (c := 2 * (lg n * (4 * (3 * lg n + 1) + 5 + 2 * κ + 2)) + (4 * (3 * lg n + 1) + 5) + 5) src
    (fun i p hi' d => ⟨each i p _ _ hi' d CA CB, searchT_cost hn c1 c2 (lookS_cost (sA.trans_lt lt) (sB.trans_lt lt)) (fun _ => lookS_ge)
      fun t a b ht => cost i p t a b hi' ht⟩) (fun p d => far_none hh d) src [] rfl
  have L := lg_pos n
  simp only [editT, val_bind, cost_bind, cost_tick]
  refine ⟨b.1, ?_⟩
  have b2 := b.2
  simp only [List.length_nil] at b2
  generalize lg n = l at a b2 c L ⊢
  generalize mv.length = m at a ⊢
  generalize src.length = k at b2 ⊢
  have U1 : l ≤ l ^ 2 := by nlinarith
  have U2 : l * κ ≤ l ^ 2 * κ := Nat.mul_le_mul_right κ U1
  have q1 : 2 * (l * (4 * (3 * l + 1) + 5 + 2 * κ + 2)) + (4 * (3 * l + 1) + 5) + 5 + 1 ≤ 99 * (l ^ 2 * (κ + 1)) := by nlinarith
  have q2 : 2 * (l * (κ + 2)) + 5 + (8 * m * (3 * l) + 8 * m + 13) + 2 ≤ 199 * (l ^ 2 * (κ + 1)) * (m + 1) := by
    have : l * m ≤ l ^ 2 * m := Nat.mul_le_mul_right m U1
    have : m ≤ l * m := Nat.le_mul_of_pos_left m L
    have : 0 ≤ l ^ 2 * κ * m := Nat.zero_le _
    have : 0 ≤ l ^ 2 * κ := Nat.zero_le _
    nlinarith
  have q3 := Nat.mul_le_mul_right k q1
  have e : 200 * l ^ 2 * (κ + 1) * (m + k + 1) = 199 * (l ^ 2 * (κ + 1)) * (m + 1) + 99 * (l ^ 2 * (κ + 1)) * k +
      (l ^ 2 * (κ + 1) * (m + 1) + 101 * (l ^ 2 * (κ + 1)) * k) := by ring
  rw [e]
  omega

end RangeLIS.PaperText.Cube.Layer
