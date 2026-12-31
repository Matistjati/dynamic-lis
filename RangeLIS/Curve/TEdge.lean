import RangeLIS.Curve.TVote

/-!
# T2: the change of the true line from all layers, `edgeGood`

**Paper:** `lem:adoptions`, `lem:edges`.

"at each date and each `j` more than half the layers give exactly `T_t(x_*,j)-T_u(x_*,j)`.  Sort all breakpoints, take a majority on each common run and coalesce."; "each line has at most `2k` internal jumps".
* `top_exists`: the maximum of a layer with a pivot; `Edge.Gets` in the words of R3.
* `lines_spec`: the lists of all layers, each for a function that is the change of its maximum, or zero for a layer without a pivot.
* **`edgeGood`**: a layer that has the value of the line at both dates gives its exact change, and at least 98 of 100 layers do.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Mat Shape Top)
open RangeLIS.BelowHalf.Store (Splits)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

theorem top_exists {r₀ r₁ : ℤ} (hr : r₀ ≤ r₁) (c₀ c₁ : ℤ) (b : ℤ → ℤ) (M : Mat) : ∃ G, Top (full r₀ r₁ c₀ c₁) b M G ∧ ∀ j, IsGreatest {a | ∃ p, (r₀ ≤ p ∧ p ≤ r₁) ∧ a = b p + M p j} (G j) := by
  have ex : ∀ j, ∃ v, IsGreatest {a | ∃ p, (r₀ ≤ p ∧ p ≤ r₁) ∧ a = b p + M p j} v := fun j => by
    obtain ⟨p, p1, p2⟩ := (Finset.Icc r₀ r₁).exists_max_image (fun p => b p + M p j) ⟨r₀, Finset.mem_Icc.2 ⟨le_rfl, hr⟩⟩
    refine ⟨_, ⟨p, Finset.mem_Icc.1 p1, rfl⟩, ?_⟩
    rintro a ⟨q, hq, rfl⟩
    exact p2 q (Finset.mem_Icc.2 hq)
  choose G hG using ex
  refine ⟨G, ⟨fun p j f => (hG j).2 ⟨p, (feas_full.1 f).1, rfl⟩, fun j hj => ?_⟩, hG⟩
  obtain ⟨p, p1, p2⟩ := (hG j).1
  exact ⟨p, feas_full.2 ⟨p1, col_full.1 hj⟩, p2.symm⟩

variable {n κ φ Pa H birth now : ℕ} {c₀ c₁ : ℤ} {ι : Type} {e : ι → Edge} {b : ι → ℕ → ℤ → ℤ} {M : ι → ℕ → Mat} {ev : ℕ → ℕ} {last : ι → ℕ → ℕ}

/-- The lists of all layers.  `fs`: the function of each layer; if the layer gets `L u j` at `u` and `L t j` at `t`, then its function has the value `L t j - L u j` at `j`. -/
theorem lines_spec {P₁ : Price} (h₁ : EdgeLineGood P₁) (hc : c₀ ≤ c₁) (pa : 1 ≤ Pa) (L : ℕ → ℤ → ℤ) {u t : ℕ} (hu : birth ≤ u) (hut : u ≤ t) (ht : t ≤ now) : ∀ Es : List ι,
    (∀ i ∈ Es, ((e i).c₀ = c₀ ∧ (e i).c₁ = c₁) ∧ ((e i).r₀ ≤ (e i).r₁ → (e i).Good (b i) (M i) ev (last i) birth now n κ φ Pa H)) → let r := traverseL (fun E : Edge => E.lineT u t) (Es.map e)
    let X := P₁.unit n κ * (κ + 1) * (φ + 1) * (Pa + evs ev u t) + 1
    ∃ fs : List (ℤ → ℤ), Drawn c₁ c₀ fs r.val ∧
      List.Forall₂ (fun i f => ∀ j, c₀ ≤ j → j ≤ c₁ → (e i).Gets (b i u) (M i u) j (L u j) → (e i).Gets (b i t) (M i t) j (L t j) → f j = L t j - L u j) Es fs ∧
      pieces r.val ≤ Es.length * (8 * (Pa + evs ev u t) + 2) ∧ r.cost ≤ Es.length * (X + 1) + 1
  | [], _ => ⟨[], .nil, .nil, by simp [pieces, traverseL], by simp [traverseL]⟩
  | i :: Es, h => by
    obtain ⟨fs, a1, a2, a3, a4⟩ := lines_spec h₁ hc pa L hu hut ht Es fun F hF => h F (List.mem_cons_of_mem _ hF)
    obtain ⟨⟨e1, e2⟩, hE⟩ := h i List.mem_cons_self
    set k := evs ev u t
    have one : ∃ f : ℤ → ℤ, Splits f c₁ c₀ ((e i).lineT u t).val ∧ (∀ j, c₀ ≤ j → j ≤ c₁ → (e i).Gets (b i u) (M i u) j (L u j) → (e i).Gets (b i t) (M i t) j (L t j) → f j = L t j - L u j) ∧
        ((e i).lineT u t).val.length ≤ 8 * (Pa + k) + 2 ∧ ((e i).lineT u t).cost ≤ P₁.unit n κ * (κ + 1) * (φ + 1) * (Pa + k) + 1 := by
      by_cases hr : (e i).r₀ ≤ (e i).r₁
      · choose G hG hG' using fun s => top_exists hr (e i).c₀ (e i).c₁ (b i s) (M i s)
        obtain ⟨b1, b2, b3⟩ := h₁ n κ φ Pa H birth now (e i) (b i) (M i) ev (last i) G hr (hE hr) (fun s _ _ => hG s) u t hu hut ht
        rw [e1, e2] at b1
        exact ⟨_, b1, fun j _ _ g g' => by rw [g.unique (hG' u j), g'.unique (hG' t j)], b2, b3.trans (Nat.le_succ _)⟩
      · refine ⟨fun _ => 0, ?_, fun j _ _ g _ => ?_, ?_, ?_⟩
        · simp only [Edge.lineT, if_neg hr, val_bind, val_pure, e1, e2]
          exact ⟨⟨rfl, hc, le_rfl⟩, fun _ _ _ => rfl, by simp only [Splits]; omega⟩
        · obtain ⟨p, p1, -⟩ := g.1; omega
        · simp only [Edge.lineT, if_neg hr, val_bind, val_pure, List.length_singleton]; omega
        · simp only [Edge.lineT, if_neg hr, cost_bind, cost_tick, cost_pure]; omega
    obtain ⟨f, f1, f2, f3, f4⟩ := one
    have ev : (traverseL (fun E : Edge => E.lineT u t) ((i :: Es).map e)).val = ((e i).lineT u t).val :: (traverseL (fun E : Edge => E.lineT u t) (Es.map e)).val := by simp only [val_traverseL, List.map_cons]
    have ec : (traverseL (fun E : Edge => E.lineT u t) ((i :: Es).map e)).cost ≤ ((e i).lineT u t).cost + (traverseL (fun E : Edge => E.lineT u t) (Es.map e)).cost + 1 := by
      simp only [List.map_cons, traverseL, cost_bind, cost_tick, cost_pure, val_bind]; omega
    refine ⟨f :: fs, by rw [ev]; exact .cons f1 a1, .cons f2 a2, ?_, ec.trans ?_⟩
    · rw [ev]
      simp only [pieces, List.map_cons, List.sum_cons, List.length_cons] at a3 ⊢
      rw [Nat.succ_mul]; omega
    · rw [List.length_cons, Nat.succ_mul]; omega

theorem totalT_spec : ∀ L : List (List Piece), (totalT L).val = pieces L ∧ (totalT L).cost ≤ pieces L + 2 * L.length + 1
  | [] => ⟨rfl, by simp [totalT]⟩
  | P :: L => by
    obtain ⟨h1, h2⟩ := totalT_spec L
    simp only [totalT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, val_lenL, cost_lenL, h1, pieces, List.map_cons, List.sum_cons, List.length_cons, true_and] at h2 ⊢
    omega

theorem card_get {α : Type} (Q : α → Prop) [DecidablePred Q] : ∀ Es : List α, Nat.card {γ : Fin Es.length // Q (Es.get γ)} = Es.countP fun E => decide (Q E)
  | [] => by simp
  | E :: Es => by
    have ih := card_get Q Es
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at ih ⊢
    rw [List.countP_cons, ← ih]
    have := Fin.card_filter_univ_succ (n := Es.length) fun γ => Q ((E :: Es).get γ)
    simp only [decide_eq_true_eq]
    refine this.trans ?_
    show (if Q E then _ + 1 else _) = _
    split_ifs <;> rfl

/-- If few members of `Es` are bad, then the value `v` has the majority. -/
theorem count_good {α : Type} {Es : List α} {fs : List (ℤ → ℤ)} {j v : ℤ} (A B : α → Prop) (h : List.Forall₂ (fun E f => A E → B E → f j = v) Es fs)
    (hA : 100 * Nat.card {γ : Fin Es.length // ¬ A (Es.get γ)} ≤ Es.length) (hB : 100 * Nat.card {γ : Fin Es.length // ¬ B (Es.get γ)} ≤ Es.length) (h0 : 0 < Es.length) :
    fs.length < 2 * (fs.map fun f => f j).count v := by
  classical
  rw [card_get fun E => ¬ A E] at hA
  rw [card_get fun E => ¬ B E] at hB
  have key : fs.length ≤ (fs.map fun f => f j).count v + (Es.countP fun E => decide (¬ A E)) + (Es.countP fun E => decide (¬ B E)) := by
    clear hA hB h0
    induction h with
    | nil => simp
    | @cons E f Es fs h _ ih =>
      simp only [List.length_cons, List.map_cons, List.count_cons, List.countP_cons, decide_eq_true_eq, beq_iff_eq]
      by_cases a : A E <;> by_cases b : B E
      · rw [if_pos (h a b)]; omega
      all_goals simp only [a, b, not_true_eq_false, not_false_eq_true, if_true, if_false]; omega
  have := h.length_eq
  omega

set_option maxHeartbeats 800000 in
/-- **The change of the true line.** -/
def edgeGood : {P // EdgeGood P} := by
  obtain ⟨P₁, h₁⟩ := edgeLineGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => P₁.unit n κ + 110 := by cheap
  refine ⟨P, fun ι n κ φ Pa H birth now c₀ c₁ Es e b M ev last L hc hE h0 hL u t o hu hut ht hm pa => ?_⟩
  have hP := hP n κ
  beta_reduce at hP
  obtain ⟨fs, a1, a2, a3, a4⟩ := lines_spec h₁ hc pa L hu hut ht Es hE
  set k := evs ev u t
  have len := a1.length_eq
  have len' := a2.length_eq
  have maj : ∀ j, c₀ ≤ j → j ≤ c₁ → fs.length < 2 * (fs.map fun f => f j).count (L t j - L u j) := fun j j1 j2 =>
    count_good (fun i => (e i).Gets (b i u) (M i u) j (L u j)) (fun i => (e i).Gets (b i t) (M i t) j (L t j)) (a2.imp fun _ _ h => h j j1 j2) (hL u j hu (hut.trans ht) j1 j2) (hL t j (hu.trans hut) ht j1 j2) h0
  obtain ⟨t1, t2⟩ := totalT_spec (traverseL (fun E : Edge => E.lineT u t) (Es.map e)).val
  simp only [edgeT, val_bind, cost_bind, t1]
  generalize traverseL (fun E : Edge => E.lineT u t) (Es.map e) = R at a1 a3 a4 len t1 t2 ⊢
  obtain ⟨b1, b2, b3⟩ := voteT_spec (D := fun j => L t j - L u j) (by omega) maj (pieces R.val + 1) a1 le_rfl (by omega) (Nat.lt_succ_self _)
  generalize voteT c₁ (pieces R.val + 1) c₀ R.val = V at b1 b2 b3 ⊢
  obtain ⟨c1, c2, -⟩ := mergeT_spec _ rfl b1
  -- few runs, since the line changes by few masks
  obtain ⟨ws, w1, w2⟩ := row_ws hm
  have var : vary (fun j => L t j - L u j) c₀ c₁ ≤ 2 * k := by rw [vary_congr w2, ← w1]; exact vary_total _ _ ws
  refine ⟨c1, (runs_length hc c1).trans (by omega), ?_⟩
  -- the price
  rw [← len, ← len'] at b3 t2
  set m := Es.length
  set q := (κ + 1) * (φ + 1) * (m + 1) ^ 2 * (Pa + k)
  set y := Pa + k with hy
  have y1 : 1 ≤ y := by omega
  have q1 : m * (P₁.unit n κ * (κ + 1) * (φ + 1) * y) ≤ P₁.unit n κ * q := by
    calc _ = P₁.unit n κ * ((κ + 1) * (φ + 1) * y) * m := by ring
      _ ≤ P₁.unit n κ * ((κ + 1) * (φ + 1) * y) * (m + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = _ := by simp only [q]; ring
  have q2 : (m + 1) ^ 2 * y ≤ q := by
    calc (m + 1) ^ 2 * y = 1 * 1 * ((m + 1) ^ 2 * y) := by ring
      _ ≤ (κ + 1) * (φ + 1) * ((m + 1) ^ 2 * y) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
      _ = q := by simp only [q]; ring
  have q3 : pieces R.val + 1 ≤ 11 * ((m + 1) * y) := by nlinarith
  have q4 : (m + 1) * y ≤ (m + 1) ^ 2 * y := Nat.mul_le_mul_right _ (by nlinarith)
  have q5 : (3 * m + 4) * (pieces R.val + 1) ≤ 44 * ((m + 1) ^ 2 * y) := by
    calc (3 * m + 4) * (pieces R.val + 1) ≤ (4 * (m + 1)) * (11 * ((m + 1) * y)) := Nat.mul_le_mul (by omega) q3
      _ = _ := by ring
  have q6 : m + 1 ≤ (m + 1) * y := Nat.le_mul_of_pos_right _ y1
  have q7 : m * (P₁.unit n κ * (κ + 1) * (φ + 1) * y + 1 + 1) = m * (P₁.unit n κ * (κ + 1) * (φ + 1) * y) + 2 * m := by ring
  rw [q7] at a4
  have t6 := Nat.mul_le_mul_right q hP
  have t7 : (P₁.unit n κ + 110) * q = P₁.unit n κ * q + 110 * q := by ring
  have t8 : P.unit n κ * (κ + 1) * (φ + 1) * (m + 1) ^ 2 * y = P.unit n κ * q := by simp only [q]; ring
  rw [t8]
  omega

end RangeLIS.Curve
