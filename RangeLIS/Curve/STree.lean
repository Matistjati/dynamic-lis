import RangeLIS.Curve.SPack

/-!
# S5: one depth of the hull tree

**Paper:** `lem:compress`, `lem:patch-list`.

`Depth d b φ L`: what is known of the sublists at one depth: "hulls at one depth are ordered", "only `1 + 2C` hulls ever need processing at a depth".  `depth_step`: one call of the screen on all hulls keeps this, gives right answers, and leaves at most `φ` boxes without one.
`batch_meas`: a measure of the answers adds up over the depths.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat)
open Steps

/-! ### Measures of the answers of a batch -/

section measure

variable {α γ δ : Type} (μ : List δ → ℕ)

/-- The measure of the answers that are given at once. -/
def ownμ (R : List (Turn α (List δ) γ)) : ℕ := (R.map fun t => match t with | .done b => μ b | .split _ _ _ => 0).sum

theorem joinT_meas (hμ : ∀ a b, μ (a ++ b) ≤ μ a + μ b) : ∀ (R : List (Turn α (List δ) γ)) (A : List (List δ)), ((joinT (fun _ => appendL) R A).val.map μ).sum ≤ ownμ μ R + (A.map μ).sum
  | [], A => by simp [joinT, ownμ]
  | .done b :: R, A => by
    have := joinT_meas hμ R A
    simp only [ownμ] at this
    simp only [joinT, val_bind, val_pure, ownμ, List.map_cons, List.sum_cons]
    omega
  | .split x y g :: R, b :: b' :: A => by
    have := joinT_meas hμ R A
    have := hμ b b'
    simp only [ownμ] at *
    simp only [joinT, val_bind, val_pure, val_appendL, List.map_cons, List.sum_cons]
    omega
  | .split x y g :: R, [b] => by simp [joinT]
  | .split x y g :: R, [] => by simp [joinT]

theorem batch_meas (hμ : ∀ a b, μ (a ++ b) ≤ μ a + μ b) {turn : List α → Steps (List (Turn α (List δ) γ))} {Inv : ℕ → List α → Prop} {Z : ℕ} (hs : ∀ d L, L ≠ [] → Inv (d + 1) L → ownμ μ (turn L).val ≤ Z ∧ Inv d (kids (turn L).val)) :
    ∀ d L, Inv d L → ((batchT turn (fun _ => appendL) d L).val.map μ).sum ≤ d * Z
  | 0, L, _ => by simp [batchT]
  | d + 1, [], _ => by simp [batchT]
  | d + 1, a :: L, h => by
    obtain ⟨h1, h2⟩ := hs d _ (List.cons_ne_nil a L) h
    have h3 := batch_meas hμ hs d _ h2
    have h4 := joinT_meas μ hμ (turn (a :: L)).val (batchT turn (fun _ => appendL) d (kids (turn (a :: L)).val)).val
    simp only [batchT, val_bind, (kidsT_spec _).1]
    have : (d + 1) * Z = d * Z + Z := by ring
    omega

end measure

/-! ### Hulls -/

variable {r₀ r₁ c₀ c₁ : ℤ} {D : Mat} {Q : Screen} {κ φ ρ : ℕ}

theorem lastT_spec : ∀ (L : List Pack) (x : Pack), (x :: L).Pairwise (fun x y => Before x.1 y.1) →
    ((lastT x L).val ∈ x :: L ∧ ∀ y ∈ x :: L, y = (lastT x L).val ∨ Before y.1 (lastT x L).val.1) ∧ (lastT x L).cost = L.length + 1
  | [], x, _ => by simp [lastT]
  | y :: L, x, h => by
    rw [List.pairwise_cons] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := lastT_spec L y h.2
    simp only [lastT, val_bind, cost_bind, cost_tick, List.length_cons]
    refine ⟨⟨List.mem_cons_of_mem _ h1, fun z hz => ?_⟩, by omega⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact Or.inr (h.1 _ h1)
    · exact h2 z hz

/-- What is known of a sublist. -/
structure Bunch.Ok (R : Shape) (t : Bunch) : Prop where
  some : t.items ≠ []
  len : t.len = t.items.length
  order : t.items.Pairwise fun x y => Before x.1 y.1
  mem : ∀ x ∈ t.items, x.1.In R

/-- "A hull of feasible diagonal boxes has feasible diagonal corners." -/
theorem hull_ok {t : Bunch} (h : t.Ok (full r₀ r₁ c₀ c₁)) : (((hullT t).val.In (full r₀ r₁ c₀ c₁) ∧ ∀ x ∈ t.items, ∀ p j, x.1.Has p j → (hullT t).val.Has p j) ∧
    (∃ x ∈ t.items, (hullT t).val.r₁ = x.1.r₁ ∧ (hullT t).val.c₁ = x.1.c₁) ∧ ∃ x ∈ t.items, (hullT t).val.r₂ = x.1.r₂ ∧ (hullT t).val.c₂ = x.1.c₂) ∧ (hullT t).cost ≤ t.len := by
  obtain ⟨K, m⟩ := t
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases K with
  | nil => exact absurd rfl h1
  | cons x L =>
    obtain ⟨⟨g1, g2⟩, g3⟩ := lastT_spec L x h3
    simp only [hullT, val_bind, cost_bind, val_pure, cost_pure] at *
    generalize (lastT x L).val = z at *
    have hx := h4 x List.mem_cons_self
    have hz := h4 z g1
    have ax := full_feas.1 (hx.2 x.1.r₁ x.1.c₁ ⟨⟨le_rfl, hx.1.1⟩, le_rfl, hx.1.2⟩)
    have az := full_feas.1 (hz.2 z.1.r₂ z.1.c₂ ⟨⟨hz.1.1, le_rfl⟩, hz.1.2, le_rfl⟩)
    rw [List.pairwise_cons] at h3
    have low : ∀ y ∈ x :: L, x.1.r₁ ≤ y.1.r₁ ∧ x.1.c₁ ≤ y.1.c₁ := fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨le_rfl, le_rfl⟩
      · have := h3.1 y hy; exact ⟨hx.1.1.trans this.1, hx.1.2.trans this.2⟩
    have high : ∀ y ∈ x :: L, y.1.r₂ ≤ z.1.r₂ ∧ y.1.c₂ ≤ z.1.c₂ := fun y hy => by
      rcases g2 y hy with rfl | g
      · exact ⟨le_rfl, le_rfl⟩
      · exact ⟨g.1.trans hz.1.1, g.2.trans hz.1.2⟩
    have a1 := low z g1
    refine ⟨⟨⟨⟨⟨a1.1.trans hz.1.1, a1.2.trans hz.1.2⟩, fun p j hp => ?_⟩, fun y hy p j hp => ?_⟩, ⟨x, List.mem_cons_self, rfl, rfl⟩, z, g1, rfl, rfl⟩, by rw [g3, h2, List.length_cons]⟩
    · obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hp
      dsimp only at b1 b2 b3 b4
      exact full_feas.2 ⟨⟨ax.1.1.trans b1, b2.trans az.1.2⟩, ax.2.1.trans b3, b4.trans az.2.2⟩
    · have l := low y hy; have u := high y hy
      exact ⟨⟨l.1.trans hp.1.1, hp.1.2.trans u.1⟩, l.2.trans hp.2.1, hp.2.2.trans u.2⟩

/-! ### One depth -/

/-- The answers of a sublist are right. -/
def BunchAns (D : Mat) (t : Bunch) (r : List (Pack × Option ℤ)) : Prop := r.map Prod.fst = t.items ∧ ∀ x ∈ r, ∀ c ∈ x.2, ∀ p j, x.1.1.Has p j → D p j = c

/-- All boxes of `s` are before all boxes of `t`. -/
def Bunch.Rel (s t : Bunch) : Prop := ∀ x ∈ s.items, ∀ y ∈ t.items, Before x.1 y.1

structure Depth (R : Shape) (b φ d : ℕ) (L : List Bunch) : Prop where
  ok : ∀ t ∈ L, t.Ok R
  short : ∀ t ∈ L, 2 * t.len ≤ 2 ^ d
  order : L.Pairwise Bunch.Rel
  total : (L.map Bunch.len).sum ≤ b
  many : L.length ≤ 2 * φ + 1

/-- Boxes without an answer. -/
def bare (r : List (Pack × Option ℤ)) : ℕ := r.countP fun x => x.2.isNone

theorem fork_spec {R : Shape} {t : Bunch} (ht : t.Ok R) {o : Option ℤ} (ho : ∀ c ∈ o, ∀ x ∈ t.items, ∀ p j, x.1.Has p j → D p j = c) :
    Fits (BunchAns D) (fun _ => appendL) t (forkT t o).val ∧ (forkT t o).cost ≤ t.len + 2 ∧
      (∀ r, (forkT t o).val = .done r → r.length ≤ t.len ∧ bare r ≤ if o.isNone then 1 else 0) ∧
      ∀ x y g, (forkT t o).val = .split x y g → (o.isNone = true ∧ 2 ≤ t.len) ∧ (x.Ok R ∧ y.Ok R) ∧ (x.len = t.len / 2 ∧ y.len = t.len - t.len / 2) ∧ x.Rel y ∧ (∀ a ∈ x.items, a ∈ t.items) ∧ ∀ a ∈ y.items, a ∈ t.items := by
  have hl := ht.len
  unfold forkT
  by_cases h : o.isSome = true ∨ t.len ≤ 1
  · rw [if_pos h]
    simp only [val_bind, val_mapL, val_pure, cost_bind, cost_mapL, cost_pure]
    refine ⟨⟨by rw [List.map_map]; exact List.map_id _, fun x hx c hc => ?_⟩, by omega, fun r hr => ?_, fun x y g hr => by cases hr⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact ho c hc y hy
    · obtain rfl : _ = r := by injection hr
      refine ⟨by rw [List.length_map, hl], ?_⟩
      cases o with
      | none =>
        have : t.len ≤ 1 := by simpa using h
        exact (List.countP_le_length).trans (by rw [List.length_map, ← hl]; exact this)
      | some c => simp [bare, List.countP_map, Function.comp_def]
  · rw [if_neg h]
    push Not at h
    simp only [val_bind, val_takeL, val_dropL, val_pure, cost_bind, cost_takeL, cost_dropL, cost_pure]
    refine ⟨fun b b' h1 h2 => ⟨by rw [val_appendL, List.map_append, h1.1, h2.1]; exact List.take_append_drop _ _, fun x hx => ?_⟩, by omega, fun r hr => (by cases hr), fun x y g hr => ?_⟩
    · rw [val_appendL] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h1.2 x hx
      · exact h2.2 x hx
    · injection hr with e1 e2 e3
      subst e1; subst e2
      have mt : ∀ a ∈ t.items.take (t.len / 2), a ∈ t.items := fun a ha => List.mem_of_mem_take ha
      have md : ∀ a ∈ t.items.drop (t.len / 2), a ∈ t.items := fun a ha => List.mem_of_mem_drop ha
      have l1 : (t.items.take (t.len / 2)).length = t.len / 2 := by rw [List.length_take]; omega
      have l2 : (t.items.drop (t.len / 2)).length = t.len - t.len / 2 := by rw [List.length_drop, hl]
      refine ⟨⟨by simpa using h.1, by omega⟩, ⟨⟨fun e => ?_, l1.symm, ht.order.sublist (List.take_sublist _ _), fun a ha => ht.mem a (mt a ha)⟩, fun e => ?_, l2.symm, ht.order.sublist (List.drop_sublist _ _), fun a ha => ht.mem a (md a ha)⟩, ⟨rfl, rfl⟩, ?_, mt, md⟩
      · dsimp only at e; rw [e] at l1; simp at l1; omega
      · dsimp only at e; rw [e] at l2; simp at l2; omega
      · have := ht.order
        rw [← List.take_append_drop (t.len / 2) t.items, List.pairwise_append] at this
        exact this.2.2

end RangeLIS.Curve
