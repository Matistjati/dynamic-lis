module

public import RangeLIS.CubeBlock.StripMat
public import RangeLIS.CubeBlock.StripSide

/-!
# The searches for one side of a node (`climb`, `firstRow`, `beatCols`)

What is stored for a side (`Side` in `Contracts.lean`) is found by binary searches: the steps of the last row one after the other
(`climb_spec`), for each step the first row that has it (`firstRow_spec`), and for each step the first column where it beats the earlier ones
(`beatCols_spec`; the test stays true by `cols_mono`, and the store counts the earlier answers). Each statement has the steps too.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K6

open DynLIS.CubeOuter RangeLIS RangeLIS.Steps
open K3 (first)

variable {δ : Type} {O : DomOps δ} {invD : ℕ → δ → (ℤ → ℤ → ℤ) → Prop} {D : Price} {n κ : ℕ}

/-! ### The steps of a row -/

theorem unit_mono_int {g : ℤ → ℤ} {K top : ℤ} (hg : ∀ k, K ≤ k → k < top → g k ≤ g (k + 1) ∧ g (k + 1) ≤ g k + 1) {k k' : ℤ} (hk : K ≤ k)
    (kk : k ≤ k') (hk' : k' ≤ top) : g k ≤ g k' ∧ g k' ≤ g k + (k' - k) := by
  induction k', kk using Int.leInduction with
  | base => omega
  | succ k' kk ih => have := ih (by omega); have := hg k' (by omega) (by omega); omega

theorem climb_spec {f : ℤ → Run ℤ} {g : ℤ → ℤ} {K top : ℤ} (hg : ∀ k, K ≤ k → k < top → g k ≤ g (k + 1) ∧ g (k + 1) ≤ g k + 1)
    (hf : ∀ k, K ≤ k → k ≤ top → (f k).val = g k ∧ (f k).cost ≤ κ) (hn : top - K ≤ n) : ∀ (m : ℕ) (x lo : ℤ), K + 1 ≤ lo → lo ≤ top + 1 →
    g (lo - 1) = x → g top = x + m →
    (climb f top m x lo).val.length = m ∧ (climb f top m x lo).val.Pairwise (· < ·) ∧
      (∀ k, k ∈ (climb f top m x lo).val ↔ (lo ≤ k ∧ k ≤ top) ∧ g (k - 1) < g k) ∧
      (climb f top m x lo).cost ≤ (lg n * (κ + 1) + 2) * m + 1 := by
  intro m
  induction m with
  | zero =>
    intro x lo h1 h2 h3 h4
    refine ⟨rfl, List.Pairwise.nil, fun k => ?_, by simp [climb]⟩
    simp only [climb, val_bind, val_pure, List.not_mem_nil, false_iff]
    rintro ⟨h5, h6⟩
    have a := (unit_mono_int hg (k := lo - 1) (k' := k - 1) (by omega) (by omega) (by omega)).1
    have b := (unit_mono_int hg (k := k) (k' := top) (by omega) (by omega) le_rfl).1
    push_cast at h4; omega
  | succ m ih =>
    intro x lo h1 h2 h3 h4
    push_cast at h4
    have ht : lo ≤ top := by
      by_contra hn
      obtain rfl : lo = top + 1 := by omega
      rw [add_sub_cancel_right] at h3; omega
    let p := fun k => do let y ← f k; return decide (x < y)
    have pv : ∀ k, K ≤ k → k ≤ top → ((p k).val = true ↔ x < g k) := fun k a b => by simp [p, (hf k a b).1]
    have up : K3.Up lo top p := fun i j a b c h => by
      rw [pv _ (by omega) (by omega)] at h ⊢
      exact h.trans_le (unit_mono_int hg (by omega) b c).1
    have iff := fun i (a : lo ≤ i) (b : i ≤ top) => (K3.first_iff up a b).symm.trans (pv i (by omega) b)
    obtain ⟨r1, r2⟩ := K3.first_range p (show lo ≤ top + 1 by omega)
    have cst := K3.first_cost_le (p := p) (κ := κ) (N := n) (lo := lo) (hi := top) (by omega) fun i a b => by
      simpa [p] using (hf i (by omega) b).2
    have r3 : (first lo top p).val ≤ top := (iff top ht le_rfl).2 (by omega)
    have val : (climb f top (m + 1) x lo).val = (first lo top p).val :: (climb f top m (x + 1) ((first lo top p).val + 1)).val := rfl
    have cost : (climb f top (m + 1) x lo).cost = 1 + ((first lo top p).cost + ((climb f top m (x + 1) ((first lo top p).val + 1)).cost + 0)) := rfl
    rw [val, cost]
    generalize (first lo top p).val = k₀ at *
    have g0 : x < g k₀ := (iff k₀ r1 r3).1 le_rfl
    have low : ∀ k, lo - 1 ≤ k → k < k₀ → g k = x := fun k a b => by
      have := (unit_mono_int hg (k := lo - 1) (k' := k) (by omega) a (by omega)).1
      rcases a.eq_or_lt with a | a
      · rw [← a]; exact h3
      · have := fun h => (iff k (by omega) (by omega)).2 h; omega
    have g1 := low (k₀ - 1) (by omega) (by omega)
    have g2 := (hg (k₀ - 1) (by omega) (by omega)).2
    rw [sub_add_cancel] at g2
    obtain ⟨i1, i2, i3, i4⟩ := ih (x + 1) (k₀ + 1) (by omega) (by omega) (by rw [add_sub_cancel_right]; omega) (by omega)
    refine ⟨by simp [i1], List.pairwise_cons.2 ⟨fun k hk => by have := (i3 k).1 hk; omega, i2⟩, fun k => ?_, ?_⟩
    · rw [List.mem_cons, i3]
      constructor
      · rintro (rfl | h)
        · exact ⟨⟨r1, r3⟩, by omega⟩
        · exact ⟨by omega, h.2⟩
      · rintro ⟨h5, h6⟩
        by_contra hn
        have : k < k₀ := by
          by_contra h7
          exact hn (Or.inr ⟨by omega, h6⟩)
        have := low k (by omega) this
        have := low (k - 1) (by omega) (by omega)
        omega
    · rw [Nat.mul_succ]; omega

/-! ### The first row with a step -/

theorem firstRow_spec {Cr : ℤ → ℤ → Run ℤ} {C : ℤ → ℤ → ℤ} {a b r : ℤ} (hn : b - a ≤ n) (ab : a ≤ b)
    (hf : ∀ s, a ≤ s → s ≤ b → Sees Cr C κ s (r - 1) ∧ Sees Cr C κ s r)
    (rows : ∀ s s', a ≤ s → s ≤ s' → s' ≤ b → C s r - C s (r - 1) ≤ C s' r - C s' (r - 1)) (hr : C b (r - 1) < C b r) :
    a ≤ (firstRow Cr a b r).val ∧ (firstRow Cr a b r).val ≤ b ∧
      ∀ s, a ≤ s → s ≤ b → (C s (r - 1) < C s r ↔ (firstRow Cr a b r).val ≤ s) := by
  let p := fun s => do let x ← Cr s (r - 1); let y ← Cr s r; return decide (x < y)
  have pv : ∀ s, a ≤ s → s ≤ b → ((p s).val = true ↔ C s (r - 1) < C s r) := fun s h1 h2 => by simp [p, (hf s h1 h2).1.1, (hf s h1 h2).2.1]
  have up : K3.Up a (b - 1) p := fun i j h1 h2 h3 h => by
    rw [pv _ (by omega) (by omega)] at h ⊢
    have := rows i j h1 h2 (by omega); omega
  obtain ⟨r1, r2⟩ := K3.first_range p (show a ≤ b - 1 + 1 by omega)
  have e : (firstRow Cr a b r).val = (first a (b - 1) p).val := rfl
  rw [e]
  refine ⟨r1, by omega, fun s h1 h2 => ?_⟩
  rcases h2.lt_or_eq with h | rfl
  · rw [← pv s h1 h2]; exact K3.first_iff up h1 (by omega)
  · exact ⟨fun _ => by omega, fun _ => hr⟩

theorem firstRow_cost {Cr : ℤ → ℤ → Run ℤ} {C : ℤ → ℤ → ℤ} {a b r : ℤ} (hn : b - a ≤ n)
    (hf : ∀ s, a ≤ s → s ≤ b → Sees Cr C κ s (r - 1) ∧ Sees Cr C κ s r) : (firstRow Cr a b r).cost ≤ lg n * (2 * κ + 1) + 1 :=
  K3.first_cost_le (by omega) fun s h1 h2 => by
    have := (hf s h1 (by omega)).1.2; have := (hf s h1 (by omega)).2.2
    simp only [cost_bind, cost_pure]; omega

/-! ### The first column where a step beats the earlier ones -/

/-- `D j` is the threshold of `Beats` in the columns `c … d`. -/
def ColOK (U : ℤ → ℤ → ℤ) (ok : ℤ → ℤ → Prop) (K c d : ℤ) (r D : ℕ → ℤ) (j : ℕ) : Prop :=
  c ≤ D j ∧ D j ≤ d + 1 ∧ ∀ t, c ≤ t → t ≤ d → (D j ≤ t ↔ Beats U ok K r D j t)

theorem cnt_congr {E E' : ℕ → ℤ} {j : ℕ} (h : ∀ i < j, E i = E' i) (t : ℤ) : cnt E t j = cnt E' t j := by
  unfold cnt
  congr 2
  exact Finset.filter_congr fun i hi => by rw [h i (Finset.mem_range.1 hi)]

theorem colOK_congr {U : ℤ → ℤ → ℤ} {ok : ℤ → ℤ → Prop} {K c d : ℤ} {r E E' : ℕ → ℤ} {j : ℕ} (h : ∀ i ≤ j, E i = E' i)
    (hE : ColOK U ok K c d r E j) : ColOK U ok K c d r E' j := by
  unfold ColOK Beats at *
  rw [← h j le_rfl]
  simp only [← cnt_congr (fun i hi => h i (le_of_lt hi))]
  exact hE

theorem beatCols_spec (hO : DomGood O invD D) {C U : ℤ → ℤ → ℤ} {ok : ℤ → ℤ → Prop} {K top a b c d : ℤ} {q : ℕ} {r : ℕ → ℤ}
    (H : SideHyp C U ok K top a b c d) (L : Ladder K top q r) (hK : K ≤ top) (cd : c ≤ d + 1) (n1 : 1 ≤ n) (hc : -n ≤ c) (hd : d + 1 ≤ n)
    (hdc : d - c ≤ n) {Ur : ℤ → ℤ → Run ℤ} {okr : ℤ → ℤ → Run Bool}
    (hU : ∀ k t, K ≤ k → k ≤ top → c ≤ t → t ≤ d → Sees Ur U κ k t ∧ ((okr k t).val = true ↔ ok k t) ∧ (okr k t).cost ≤ κ) :
    ∀ (l : List ℤ) (i : ℕ) (w : δ) (F : ℤ → ℤ → ℤ) (E : ℕ → ℤ), i + l.length = q → (∀ k (hk : k < l.length), l[k] = r (i + k)) →
      (∀ j < i, ColOK U ok K c d r E j) → invD n w F → (∀ t, F (t + 1) 1 = cnt E t i) →
      ∃ E' : ℕ → ℤ, (∀ j < i, E' j = E j) ∧ (∀ j < q, ColOK U ok K c d r E' j) ∧
        (beatCols O Ur okr K c d l i w).val = (List.range l.length).map (fun k => E' (i + k)) ∧
        (beatCols O Ur okr K c d l i w).cost ≤ (lg n * (3 * κ + D.unit n 0 + 1) + D.unit n 0 + 2) * l.length + 1 := by
  intro l
  induction l with
  | nil =>
    intro i w F E hi _ hE _ _
    exact ⟨E, fun _ _ => rfl, fun j hj => hE j (by simp at hi; omega), by simp [beatCols], by simp [beatCols]⟩
  | cons x l ih =>
    intro i w F E hi hl hE hw hF
    rw [List.length_cons] at hi
    have iq : i < q := by omega
    obtain rfl : x = r i := hl 0 (Nat.succ_pos _)
    let p := fun t => do
      let g ← okr (r i) t
      let x ← Ur K t
      let m ← O.sum w (t + 1) 1
      let y ← Ur (r i) t
      return g && decide (x + m < i + 1 + y)
    have f1 : Fit n 1 := ⟨by omega, by omega⟩
    have pv : ∀ t, c ≤ t → t ≤ d → ((p t).val = true ↔ Beats U ok K r E i t) ∧ (p t).cost ≤ 3 * κ + D.unit n 0 := by
      intro t h1 h2
      obtain ⟨a1, a2, a3⟩ := hU (r i) t (L.low i iq).le (L.high i iq) h1 h2
      obtain ⟨b1, -, -⟩ := hU K t le_rfl hK h1 h2
      obtain ⟨c1, c2⟩ := ((hO n).2 w F hw).2 (t + 1) 1 ⟨by omega, by omega⟩ f1
      have := a1.2; have := b1.2
      refine ⟨?_, by simp only [p, cost_bind, cost_pure]; omega⟩
      simp only [p, val_bind, val_pure, a1.1, b1.1, c1, hF, Bool.and_eq_true, a2, decide_eq_true_eq]
      rfl
    have up : K3.Up c d p := fun t t' h1 h2 h3 h => by
      rw [(pv t h1 (by omega)).1] at h
      rw [(pv t' (by omega) h3).1]
      exact cols_mono H L hK iq (fun j hj => (hE j hj).2.2) h1 h2 h3 h
    obtain ⟨r1, r2⟩ := K3.first_range p cd
    have cst := K3.first_cost_le (p := p) (κ := 3 * κ + D.unit n 0) (N := n) hdc fun t h1 h2 => (pv t h1 h2).2
    have iff := fun t (h1 : c ≤ t) (h2 : t ≤ d) => (K3.first_iff up h1 h2).symm.trans (pv t h1 h2).1
    obtain ⟨w1, w2⟩ := ((hO n).2 w F hw).1 (first c d p).val 0 1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    have val : (beatCols O Ur okr K c d (r i :: l) i w).val =
      (first c d p).val :: (beatCols O Ur okr K c d l ((i : ℤ) + 1) (O.add w (first c d p).val 0 1).val).val := rfl
    have cost : (beatCols O Ur okr K c d (r i :: l) i w).cost = 1 + ((first c d p).cost + ((O.add w (first c d p).val 0 1).cost +
      ((beatCols O Ur okr K c d l ((i : ℤ) + 1) (O.add w (first c d p).val 0 1).val).cost + 0))) := rfl
    rw [val, cost]
    generalize (first c d p).val = v at *
    let E1 := Function.update E i v
    have e1 : ∀ j < i, E1 j = E j := fun j hj => Function.update_of_ne (by omega) _ _
    have e2 : E1 i = v := Function.update_self ..
    obtain ⟨E', g1, g2, g3, g4⟩ := ih (i + 1) _ _ E1 (by omega) (fun k hk => by
        have := hl (k + 1) (by simpa using hk)
        rw [List.getElem_cons_succ] at this
        rw [this]; congr 1; omega) (fun j hj => by
        rcases Nat.lt_or_ge j i with h | h
        · exact colOK_congr (fun i' hi' => (e1 i' (by omega)).symm) (hE j h)
        · obtain rfl : j = i := by omega
          refine ⟨by omega, by omega, fun t h1 h2 => ?_⟩
          unfold Beats
          rw [e2, cnt_congr e1]
          exact iff t h1 h2) w1 (fun t => by
        rw [cnt_succ, cnt_congr e1, hF, e2]
        congr 1
        simp only [zero_lt_one, and_true, Int.lt_add_one_iff])
    refine ⟨E', fun j hj => (g1 j (by omega)).trans (e1 j hj), g2, ?_, ?_⟩
    · have hv : v = E' i := by rw [g1 i (by omega), e2]
      push_cast at g3
      rw [g3, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, add_zero, ← hv]
      simp only [List.cons.injEq, true_and]
      exact (List.map_congr_left fun k _ => by simp only [Function.comp]; congr 1; omega)
    · push_cast at g4
      rw [List.length_cons, Nat.mul_succ]; omega

end DynLIS.CubeBlock.K6
