import RangeLIS.Curve.STreeStep

/-!
# The text word for word, §9: the tree over a list, for numbers that are right on the feasible pairs only

**Paper:** `sec:formal`.

The proofs of `STree.lean` and `STreeStep.lean` with a relation `W b c` ("`c` is right for the box `b`") in place of "`c` is the value at all pairs of `b`".  All that is used of `W`: "A number that is right for all feasible pairs of the hull is right for each box in it" (`Thins`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open RangeLIS.BelowHalf.Meet (Shape Mat)
open Steps

variable {r₀ r₁ c₀ c₁ : ℤ} {Q : Screen} {κ φ ρ b d n : ℕ} {R : Shape} {W : Box → ℤ → Prop}

/-- A number that is right for a box is right for each box in it. -/
def Thins (W : Box → ℤ → Prop) : Prop := ∀ b b' c, (∀ p j, b'.Has p j → b.Has p j) → W b c → W b' c

/-- A screen with right numbers in the sense of `W`, at most `φ` flags and the price `κ (m + 1) + ρ`, for ordered lists of at most `n` boxes. -/
def FlagsOn (n : ℕ) (test : List Box → Steps (List (Option ℤ))) (S : Shape) (W : Box → ℤ → Prop) (κ φ ρ : ℕ) : Prop :=
  ∀ bs : List Box, (∀ b ∈ bs, b.In S) → Ordered bs → bs.length ≤ n → List.Forall₂ (fun b o => ∀ c ∈ o, W b c) bs (test bs).val ∧ (test bs).val.countP Option.isNone ≤ φ ∧ (test bs).cost ≤ κ * (bs.length + 1) + ρ

/-- The answers of a part of the list are right. -/
def BunchOn (W : Box → ℤ → Prop) (t : Bunch) (r : List (Pack × Option ℤ)) : Prop := r.map Prod.fst = t.items ∧ ∀ x ∈ r, ∀ c ∈ x.2, W x.1.1 c

/-- A depth has at most as many nodes as the list has boxes. -/
theorem _root_.RangeLIS.Curve.Depth.length_le {L : List Bunch} (h : Depth R b φ d L) : L.length ≤ b := by
  refine le_trans ?_ h.total
  have : ∀ L : List Bunch, (∀ t ∈ L, t.Ok R) → L.length ≤ (L.map Bunch.len).sum := fun L => by
    induction L with
    | nil => intro _; exact le_rfl
    | cons t L ih =>
      intro g
      have a := ih fun x hx => g x (List.mem_cons_of_mem _ hx)
      have c := g t List.mem_cons_self
      have := List.length_pos_of_ne_nil c.some
      have := c.len
      simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  exact this L h.ok

theorem fork_on {R : Shape} {t : Bunch} (ht : t.Ok R) {o : Option ℤ} (ho : ∀ c ∈ o, ∀ x ∈ t.items, W x.1 c) :
    Fits (BunchOn W) (fun _ => appendL) t (forkT t o).val ∧ (forkT t o).cost ≤ t.len + 2 ∧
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

theorem forks_on {L : List Bunch} {O : List (Option ℤ)} (h : List.Forall₂ (fun t o => t.Ok R ∧ ∀ c ∈ o, ∀ x ∈ t.items, W x.1 c) L O) :
    List.Forall₂ (fun t u => Fits (BunchOn W) (fun _ => appendL) t u ∧ ∀ x y g, u = Turn.split x y g → Halves R t x y) L (forksT L O).val ∧ (own (forksT L O).val ≤ (L.map Bunch.len).sum ∧ ownμ bare (forksT L O).val ≤ O.countP Option.isNone) ∧
      (((kids (forksT L O).val).map Bunch.len).sum ≤ (L.map Bunch.len).sum ∧ (kids (forksT L O).val).length ≤ 2 * O.countP Option.isNone) ∧ (forksT L O).cost ≤ (L.map Bunch.len).sum + 3 * L.length + 1 := by
  induction h with
  | nil => exact ⟨List.Forall₂.nil, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, le_rfl⟩
  | @cons t o L O h _ ih =>
    obtain ⟨i1, ⟨i2, i3⟩, ⟨i4, i5⟩, i6⟩ := ih
    obtain ⟨g1, g2, g3, g4⟩ := fork_on h.1 h.2
    simp only [forksT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.map_cons, List.sum_cons, List.length_cons, List.countP_cons]
    refine ⟨List.Forall₂.cons ⟨g1, fun x y g e => ⟨(g4 x y g e).1.2, (g4 x y g e).2⟩⟩ i1, ?_, ?_, by omega⟩
    · cases e : (forkT t o).val with
      | done r =>
        have := g3 r e
        simp only [own, ownμ, List.map_cons, List.sum_cons] at *
        constructor <;> omega
      | split x y g =>
        simp only [own, ownμ, List.map_cons, List.sum_cons] at *
        constructor <;> omega
    · cases e : (forkT t o).val with
      | done r => simp only [kids]; constructor <;> omega
      | split x y g =>
        obtain ⟨⟨a1, a2⟩, -, ⟨a3, a4⟩, -⟩ := g4 x y g e
        simp only [kids, List.map_cons, List.sum_cons, List.length_cons, a1, if_true]
        constructor <;> omega

/-- **One depth**: one call of the screen on at most `2 φ + 1` hulls. -/
theorem depth_on (hW : Thins W) (hQ : FlagsOn n Q.test (full r₀ r₁ c₀ c₁) W κ φ ρ) (hn : b ≤ n) {L : List Bunch} (h : Depth (full r₀ r₁ c₀ c₁) b φ (d + 1) L) :
    List.Forall₂ (Fits (BunchOn W) fun _ => appendL) L (depthT Q L).val ∧ Depth (full r₀ r₁ c₀ c₁) b φ d (kids (depthT Q L).val) ∧
      ((depthT Q L).cost ≤ 2 * b + 5 * (2 * φ + 1) + 2 + (κ * (2 * φ + 2) + ρ) ∧ (depthT Q L).val.length ≤ 2 * φ + 1 ∧ own (depthT Q L).val ≤ b) ∧ ownμ bare (depthT Q L).val ≤ φ := by
  have hull := fun t ht => hull_ok (h.ok t ht)
  have ordH : Ordered (L.map fun t => (hullT t).val) := by
    refine List.pairwise_map.2 ?_
    have o := h.order
    rw [List.pairwise_iff_getElem] at o ⊢
    intro i j hi hj hij
    obtain ⟨-, -, y, hy, h3, h4⟩ := (hull _ (List.getElem_mem hi)).1
    obtain ⟨-, ⟨x, hx, h5, h6⟩, -⟩ := (hull _ (List.getElem_mem hj)).1
    rw [h3, h4, h5, h6]
    exact o i j hi hj hij y hy x hx
  obtain ⟨t1, t2, t3⟩ := hQ (L.map fun t => (hullT t).val) (fun x hx => by obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx; exact (hull t ht).1.1.1) ordH (by rw [List.length_map]; exact (h.length_le).trans hn)
  rw [List.length_map] at t3
  have hO : List.Forall₂ (fun t o => t.Ok (full r₀ r₁ c₀ c₁) ∧ ∀ c ∈ o, ∀ x ∈ t.items, W x.1 c) L (Q.test (L.map fun t => (hullT t).val)).val := by
    have t1 := forall₂_maps t1
    rw [List.forall₂_iff_get] at t1 ⊢
    exact ⟨t1.1, fun i hi hi' => ⟨h.ok _ (List.get_mem _ _), fun c hc x hx => hW _ _ c ((hull _ (List.get_mem _ _)).1.1.2 x hx) (t1.2 i hi hi' c hc)⟩⟩
  obtain ⟨s1, ⟨s2, s3⟩, ⟨s4, s5⟩, s6⟩ := forks_on hO
  have hs : (L.map fun t => (hullT t).cost).sum ≤ (L.map Bunch.len).sum := List.sum_le_sum fun t ht => (hull t ht).2
  have many := h.many; have total := h.total
  have e : (depthT Q L).val = (forksT L (Q.test (L.map fun t => (hullT t).val)).val).val := by simp only [depthT, val_bind, val_traverseL]
  have m1 : κ * (L.length + 1) ≤ κ * (2 * φ + 2) := Nat.mul_le_mul le_rfl (by omega)
  have len := s1.length_eq
  rw [e]
  refine ⟨s1.imp fun _ _ h => h.1, ⟨fun t ht => ?_, fun t ht => ?_, ?_, by omega, by omega⟩, ⟨?_, by omega, by omega⟩, by omega⟩
  · obtain ⟨x, y, g, h1, h2⟩ := mem_kids ht
    obtain ⟨t', -, h3⟩ := forall₂_right s1 _ h1
    obtain ⟨-, ⟨h4, h5⟩, -⟩ := h3.2 x y g rfl
    rcases h2 with rfl | rfl
    · exact h4
    · exact h5
  · obtain ⟨x, y, g, h1, h2⟩ := mem_kids ht
    obtain ⟨t', ht', h3⟩ := forall₂_right s1 _ h1
    obtain ⟨h4, -, ⟨h5, h6⟩, -⟩ := h3.2 x y g rfl
    have h7 := h.short t' ht'
    have p1 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    cases d with
    | zero => norm_num at h7; omega
    | succ d =>
      have p2 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      rcases h2 with rfl | rfl <;> omega
  · refine kids_pairwise h.order (s1.imp fun t u h3 x y g hu => ?_)
    obtain ⟨-, -, -, h4, h5, h6⟩ := h3.2 x y g hu
    exact ⟨h4, fun z hz => ⟨fun a ha b hb => hz a ha b (h5 b hb), fun a ha b hb => hz a ha b (h6 b hb)⟩, fun z hz => ⟨fun a ha => hz a (h5 a ha), fun a ha => hz a (h6 a ha)⟩⟩
  · simp only [depthT, cost_bind, val_traverseL, cost_traverseL]
    omega

end RangeLIS.Curve.Text
