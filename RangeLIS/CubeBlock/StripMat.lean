module

public import RangeLIS.CubeBlock.StripDefs

/-!
# Finding cells by entries (`rowsIn`, `strand`)

A matrix whose density is a permutation matrix is described by a function: `σ e` is the column of the cell of the row edge `e`
(`IsCol`). The mixed difference of the entries at the four corners of a rectangle counts its cells (`box_count`). So the rows with a cell in a
band of columns are found by halving, and the column of a row by binary search. Values: `rowsIn_mem`, `rowsIn_nodup`, `strand_val`; steps:
`rowsIn_cost`, `strand_cost`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K6

open DynLIS.CubeOuter RangeLIS RangeLIS.Steps
open K3 (first)

variable {X Y : ℤ} {m : ℤ → ℤ → ℤ} {σ : ℤ → ℤ} {f : ℤ → ℤ → Run ℤ} {κ : ℕ}

/-- `σ e` is the column of the only cell of the row `e`. -/
structure IsCol (X Y : ℤ) (m : ℤ → ℤ → ℤ) (σ : ℤ → ℤ) : Prop where
  inE : ∀ e, IsE X Y e → IsE X Y (σ e)
  cell : ∀ e c, IsE X Y e → IsE X Y c → raw m e c = if c = σ e then 1 else 0

theorem exists_col (h1 : ∀ e c, IsE X Y e → IsE X Y c → raw m e c = 0 ∨ raw m e c = 1) (h2 : ∀ e, IsE X Y e → ∃! c, IsE X Y c ∧ raw m e c = 1) :
    ∃ σ, IsCol X Y m σ := by
  choose! σ hσ hu using h2
  refine ⟨σ, fun e he => (hσ e he).1, fun e c he hc => ?_⟩
  split_ifs with h
  · rw [h]; exact (hσ e he).2
  · rcases h1 e c he hc with g | g
    · exact g
    · exact absurd (hu e he c ⟨hc, g⟩) h

theorem IsCol.eq_of_raw (h : IsCol X Y m σ) {e c : ℤ} (he : IsE X Y e) (hc : IsE X Y c) (g : raw m e c = 1) : c = σ e := by
  rw [h.cell e c he hc] at g
  by_contra hn
  simp [hn] at g

theorem IsCol.raw_iff (h : IsCol X Y m σ) {e c : ℤ} (he : IsE X Y e) (hc : IsE X Y c) : raw m e c = 1 ↔ c = σ e :=
  ⟨h.eq_of_raw he hc, fun g => by rw [h.cell e c he hc]; simp [g]⟩

theorem row_count (h : IsCol X Y m σ) {e c d : ℤ} (he : IsE X Y e) (hc : -X ≤ c) (cd : c ≤ d) (hd : d ≤ Y) :
    m (e + 1) d + m e c - m e d - m (e + 1) c = if c ≤ σ e ∧ σ e < d then 1 else 0 := by
  induction d, cd using Int.leInduction with
  | base => rw [ite_eq_right (by omega)]; ring
  | succ d cd ih =>
    have := ih (by omega)
    have r := h.cell e d he ⟨by omega, by omega⟩
    unfold raw at r
    split_ifs at this r ⊢ <;> omega

theorem Ico_succ {a b : ℤ} (h : a ≤ b) : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega

theorem box_count (h : IsCol X Y m σ) {a b c d : ℤ} (ha : -X ≤ a) (ab : a ≤ b) (hb : b ≤ Y) (hc : -X ≤ c) (cd : c ≤ d) (hd : d ≤ Y) :
    m b d + m a c - m a d - m b c = ∑ e ∈ Finset.Ico a b, if c ≤ σ e ∧ σ e < d then 1 else 0 := by
  induction b, ab using Int.leInduction with
  | base => simp
  | succ b ab ih =>
    rw [Ico_succ ab, Finset.sum_insert (by simp), ← ih (by omega), ← row_count h ⟨by omega, by omega⟩ hc cd hd]
    ring

/-- `f` reads the entry `s t` of `m`. -/
def Sees (f : ℤ → ℤ → Run ℤ) (m : ℤ → ℤ → ℤ) (κ : ℕ) (s t : ℤ) : Prop := (f s t).val = m s t ∧ (f s t).cost ≤ κ

theorem Sees.mono {κ' : ℕ} {s t : ℤ} (h : Sees f m κ s t) (hk : κ ≤ κ') : Sees f m κ' s t := ⟨h.1, h.2.trans hk⟩

/-! ### `rowsIn` -/

theorem rowsIn_spec (h : IsCol X Y m σ) {c d : ℤ} (hc : -X ≤ c) (cd : c ≤ d) (hd : d ≤ Y) : ∀ (k : ℕ) (a b : ℤ), -X ≤ a → b ≤ Y →
    b - a ≤ 2 ^ k → (∀ s, a ≤ s → s ≤ b → Sees f m κ s c ∧ Sees f m κ s d) →
    (∀ e, e ∈ (rowsIn f c d a b).val ↔ (a ≤ e ∧ e < b) ∧ c ≤ σ e ∧ σ e < d) ∧ (rowsIn f c d a b).val.Nodup ∧
      (rowsIn f c d a b).cost ≤ (4 * κ + 3) * (2 * (rowsIn f c d a b).val.length * k + 1) := by
  intro k
  induction k with
  | zero =>
    intro a b ha hb hk hf
    rw [rowsIn]
    by_cases hab : a < b
    · obtain ⟨a1, a2⟩ := hf a le_rfl hab.le
      obtain ⟨b1, b2⟩ := hf b hab.le le_rfl
      obtain rfl : b = a + 1 := by rw [pow_zero] at hk; omega
      have r := row_count h ⟨ha, by omega⟩ hc cd hd (e := a)
      simp only [hab, ↓reduceDIte, val_bind, a1.1, a2.1, b1.1, b2.1, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure]
      have := a1.2; have := a2.2; have := b1.2; have := b2.2
      rw [r]
      by_cases g : c ≤ σ a ∧ σ a < d
      · simp only [g, and_self, ↓reduceIte, show ¬ (1 : ℤ) ≤ 0 by omega, ↓reduceDIte, List.mem_singleton, List.length_singleton]
        refine ⟨fun e => ⟨?_, by omega⟩, by simp, by omega⟩
        rintro rfl; exact ⟨by omega, g⟩
      · simp only [g, ↓reduceIte, le_refl, List.not_mem_nil, false_iff, List.length_nil]
        refine ⟨fun e => ?_, List.nodup_nil, by omega⟩
        rintro ⟨h1, h2⟩
        obtain rfl : e = a := by omega
        exact g h2
    · simp only [hab, ↓reduceDIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
      refine ⟨fun e => ?_, List.nodup_nil, by simp⟩
      simp only [List.not_mem_nil, false_iff]; omega
  | succ k ih =>
    intro a b ha hb hk hf
    rw [rowsIn]
    by_cases hab : a < b
    · obtain ⟨a1, a2⟩ := hf a le_rfl hab.le
      obtain ⟨b1, b2⟩ := hf b hab.le le_rfl
      have r := box_count h ha hab.le hb hc cd hd
      have c1 := a1.2; have c2 := a2.2; have c3 := b1.2; have c4 := b2.2
      simp only [hab, ↓reduceDIte, val_bind, a1.1, a2.1, b1.1, b2.1, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure]
      rw [r]
      by_cases g : ∑ e ∈ Finset.Ico a b, (if c ≤ σ e ∧ σ e < d then 1 else 0 : ℤ) ≤ 0
      · have z : ∀ e ∈ Finset.Ico a b, (if c ≤ σ e ∧ σ e < d then 1 else 0 : ℤ) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun e _ => by split_ifs <;> simp).1
            (le_antisymm g (Finset.sum_nonneg fun e _ => by split_ifs <;> simp))
        simp only [g, ↓reduceIte]
        refine ⟨fun e => ?_, List.nodup_nil, by simp; omega⟩
        simp only [List.not_mem_nil, false_iff]
        rintro ⟨h1, h2⟩
        have := z e (Finset.mem_Ico.2 h1)
        simp [h2] at this
      · simp only [g, ↓reduceIte]
        by_cases g' : a + 1 = b
        · subst g'
          have mem : c ≤ σ a ∧ σ a < d := by
            by_contra hn
            exact g (by rw [Ico_succ le_rfl]; simp only [Finset.Ico_self, insert_empty_eq, Finset.sum_singleton]; rw [ite_eq_right hn])
          simp only [↓reduceDIte, val_pure, cost_pure]
          refine ⟨fun e => ?_, by simp, ?_⟩
          · simp only [List.mem_singleton]
            constructor
            · rintro rfl; exact ⟨by omega, mem⟩
            · omega
          · have : 1 ≤ 2 * [a].length * (k + 1) + 1 := by omega
            have := Nat.mul_le_mul_left (4 * κ + 3) this
            omega
        · rw [pow_succ] at hk
          obtain ⟨p1, p2, p3⟩ := ih a ((a + b) / 2) ha (by omega) (by omega) fun s h1 h2 => hf s h1 (by omega)
          obtain ⟨q1, q2, q3⟩ := ih ((a + b) / 2) b (by omega) hb (by omega) fun s h1 h2 => hf s (by omega) h2
          simp only [g', ↓reduceDIte, val_bind, val_appendL, cost_bind, cost_appendL]
          refine ⟨fun e => ?_, ?_, ?_⟩
          · rw [List.mem_append, p1, q1]; omega
          · rw [List.nodup_append]
            refine ⟨p2, q2, fun x hx y hy => ?_⟩
            rw [p1] at hx; rw [q1] at hy; omega
          · have pos : 1 ≤ (rowsIn f c d a ((a + b) / 2)).val.length + (rowsIn f c d ((a + b) / 2) b).val.length := by
              by_contra hn
              have e1 : (rowsIn f c d a ((a + b) / 2)).val = [] := List.eq_nil_of_length_eq_zero (by omega)
              have e2 : (rowsIn f c d ((a + b) / 2) b).val = [] := List.eq_nil_of_length_eq_zero (by omega)
              rw [e1] at p1; rw [e2] at q1
              refine g (le_of_eq (Finset.sum_eq_zero fun e he => ?_))
              rw [Finset.mem_Ico] at he
              refine ite_eq_right fun hc => ?_
              rcases lt_or_ge e ((a + b) / 2) with g | g
              · exact absurd ((p1 e).2 ⟨⟨he.1, g⟩, hc⟩) (by simp)
              · exact absurd ((q1 e).2 ⟨⟨g, he.2⟩, hc⟩) (by simp)
            rw [List.length_append]
            generalize (rowsIn f c d a ((a + b) / 2)).val.length = x at *
            generalize (rowsIn f c d ((a + b) / 2) b).val.length = y at *
            generalize (rowsIn f c d a ((a + b) / 2)).cost = u at *
            generalize (rowsIn f c d ((a + b) / 2) b).cost = v at *
            have e : (4 * κ + 3) * (2 * (x + y) * (k + 1) + 1) =
              (4 * κ + 3) * (2 * x * k + 1) + (4 * κ + 3) * (2 * y * k + 1) + (4 * κ + 3) * (2 * (x + y)) - (4 * κ + 3) := by
              refine (Nat.sub_eq_of_eq_add ?_).symm
              ring
            have e' : (4 * κ + 3) * (2 * (x + y)) ≥ 2 * (4 * κ + 3) + (x + y - 1) := by
              obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le pos
              rw [hw, Nat.add_sub_cancel_left]
              nlinarith [Nat.zero_le (κ * w)]
            omega
    · simp only [hab, ↓reduceDIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
      refine ⟨fun e => ?_, List.nodup_nil, by simp⟩
      simp only [List.not_mem_nil, false_iff]; omega

/-! ### `strand` -/

theorem strand_val (h : IsCol X Y m σ) {c d e : ℤ} (hc : -X ≤ c) (hd : d ≤ Y) (he : IsE X Y e) (h1 : c ≤ σ e) (h2 : σ e < d)
    (hf : ∀ t, c ≤ t → t ≤ d → Sees f m κ e t ∧ Sees f m κ (e + 1) t) : (strand f c d e).val = σ e := by
  have key : ∀ j, c ≤ j → j ≤ d - 1 → (m (e + 1) c - m e c < m (e + 1) (j + 1) - m e (j + 1) ↔ σ e ≤ j) := by
    intro j hj hj'
    have r := row_count h he hc (show c ≤ j + 1 by omega) (by omega)
    split_ifs at r <;> omega
  obtain ⟨a1, a2⟩ := hf c le_rfl (by omega)
  simp only [strand, val_bind, a1.1, a2.1]
  refine K3.first_eq h1 (by omega) (fun i hi hi' => ?_) (fun i hi hi' => ?_)
  · obtain ⟨b1, b2⟩ := hf (i + 1) (by omega) (by omega)
    simp only [val_bind, b1.1, b2.1, val_pure, decide_eq_false_iff_not]
    rw [key i hi (by omega)]; omega
  · obtain ⟨b1, b2⟩ := hf (i + 1) (by omega) (by omega)
    simp only [val_bind, b1.1, b2.1, val_pure, decide_eq_true_eq]
    rw [key i (by omega) hi']; omega

theorem strand_cost {c d e : ℤ} {N : ℕ} (hN : d - c ≤ N) (cd : c ≤ d)
    (hf : ∀ t, c ≤ t → t ≤ d → Sees f m κ e t ∧ Sees f m κ (e + 1) t) : (strand f c d e).cost ≤ (lg N + 1) * (2 * κ + 1) := by
  obtain ⟨a1, a2⟩ := hf c le_rfl cd
  have := K3.first_cost_le (p := fun j => do
    let u ← f (e + 1) (j + 1)
    let v ← f e (j + 1)
    return decide ((f (e + 1) c).val - (f e c).val < u - v)) (κ := 2 * κ) (N := N) (lo := c) (hi := d - 1) (by omega) fun i h1 h2 => by
      obtain ⟨b1, b2⟩ := hf (i + 1) (by omega) (by omega)
      have := b1.2; have := b2.2
      simp only [cost_bind, cost_pure]; omega
  have := a1.2; have := a2.2
  simp only [strand, cost_bind]
  rw [Nat.add_mul, Nat.one_mul]
  omega

end DynLIS.CubeBlock.K6
