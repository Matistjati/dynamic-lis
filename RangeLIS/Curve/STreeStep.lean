import RangeLIS.Curve.STree

/-!
# S5: one depth of the tree, and the final batch

**Paper:** `lem:compress`, `lem:patch-list`.

`depth_step`: "Test surviving hulls in batches by depth."  `finish_spec`: "retesting them together at the end", "only the single final batch contributes flags to the answer".
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat)
open Steps

variable {r₀ r₁ c₀ c₁ : ℤ} {D : Mat} {Q : Screen} {κ φ ρ b d : ℕ} {R : Shape}

/-- A split sublist and its two halves. -/
def Halves (R : Shape) (t x y : Bunch) : Prop := 2 ≤ t.len ∧ (x.Ok R ∧ y.Ok R) ∧ (x.len = t.len / 2 ∧ y.len = t.len - t.len / 2) ∧ x.Rel y ∧ (∀ a ∈ x.items, a ∈ t.items) ∧ ∀ a ∈ y.items, a ∈ t.items

theorem forks_spec {L : List Bunch} {O : List (Option ℤ)} (h : List.Forall₂ (fun t o => t.Ok R ∧ ∀ c ∈ o, ∀ x ∈ t.items, ∀ p j, x.1.Has p j → D p j = c) L O) :
    List.Forall₂ (fun t u => Fits (BunchAns D) (fun _ => appendL) t u ∧ ∀ x y g, u = Turn.split x y g → Halves R t x y) L (forksT L O).val ∧ (own (forksT L O).val ≤ (L.map Bunch.len).sum ∧ ownμ bare (forksT L O).val ≤ O.countP Option.isNone) ∧
      (((kids (forksT L O).val).map Bunch.len).sum ≤ (L.map Bunch.len).sum ∧ (kids (forksT L O).val).length ≤ 2 * O.countP Option.isNone) ∧ (forksT L O).cost ≤ (L.map Bunch.len).sum + 3 * L.length + 1 := by
  induction h with
  | nil => exact ⟨List.Forall₂.nil, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, le_rfl⟩
  | @cons t o L O h _ ih =>
    obtain ⟨i1, ⟨i2, i3⟩, ⟨i4, i5⟩, i6⟩ := ih
    obtain ⟨g1, g2, g3, g4⟩ := fork_spec h.1 h.2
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

theorem forall₂_right {α β : Type} {A : α → β → Prop} {L : List α} {R : List β} (h : List.Forall₂ A L R) : ∀ y ∈ R, ∃ x ∈ L, A x y := by
  induction h with
  | nil => intro y hy; cases hy
  | @cons a b L R h _ ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨x, hx, g⟩ := ih y hy; exact ⟨x, List.mem_cons_of_mem _ hx, g⟩

/-- **One depth**: one call of the screen on at most `2 φ + 1` hulls. -/
theorem depth_step (hQ : Q.Good (full r₀ r₁ c₀ c₁) D κ φ ρ) {L : List Bunch} (h : Depth (full r₀ r₁ c₀ c₁) b φ (d + 1) L) :
    List.Forall₂ (Fits (BunchAns D) fun _ => appendL) L (depthT Q L).val ∧ Depth (full r₀ r₁ c₀ c₁) b φ d (kids (depthT Q L).val) ∧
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
  obtain ⟨t1, t2, t3⟩ := hQ.test (L.map fun t => (hullT t).val) (fun x hx => by obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx; exact (hull t ht).1.1.1) ordH
  rw [List.length_map] at t3
  have hO : List.Forall₂ (fun t o => t.Ok (full r₀ r₁ c₀ c₁) ∧ ∀ c ∈ o, ∀ x ∈ t.items, ∀ p j, x.1.Has p j → D p j = c) L (Q.test (L.map fun t => (hullT t).val)).val := by
    have t1 := forall₂_maps t1
    rw [List.forall₂_iff_get] at t1 ⊢
    exact ⟨t1.1, fun i hi hi' => ⟨h.ok _ (List.get_mem _ _), fun c hc x hx p j hp => t1.2 i hi hi' c hc p j ((hull _ (List.get_mem _ _)).1.1.2 x hx p j hp)⟩⟩
  obtain ⟨s1, ⟨s2, s3⟩, ⟨s4, s5⟩, s6⟩ := forks_spec hO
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

/-! ### The final batch -/

/-- A final answer: a constant is right, and only a box that is not a point can be without one. -/
def Final (D : Mat) (x : Box) (o : Option ℤ) : Prop := (∀ c ∈ o, ∀ p j, x.Has p j → D p j = c) ∧ (o = none → x.isPoint = false)

theorem fill_spec {G : Box → Option ℤ → Prop} : ∀ (A : List (Pack × Option ℤ)) (R : List (Option ℤ)), List.Forall₂ G ((A.filter fun x => x.2.isNone).map fun x => x.1.1) R →
    ((fillT A R).val.map Prod.fst = A.map Prod.fst ∧ ∀ x ∈ (fillT A R).val, (x ∈ A ∧ x.2.isSome = true) ∨ G x.1.1 x.2) ∧ (fillT A R).val.countP (fun x => x.2.isNone) ≤ R.countP Option.isNone ∧ (fillT A R).cost ≤ A.length + 1
  | [], R, h => by simp [fillT]
  | (x, some c) :: A, R, h => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := fill_spec A R (by simpa using h)
    simp only [fillT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.map_cons, List.length_cons, h1]
    refine ⟨⟨trivial, fun y hy => ?_⟩, by simpa using h3, by omega⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact Or.inl ⟨List.mem_cons_self, rfl⟩
    · exact (h2 y hy).imp (fun h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩) id
  | (x, none) :: A, [], h => by simp at h
  | (x, none) :: A, o :: R, h => by
    simp only [List.filter_cons, Option.isNone_none, if_true, List.map_cons, List.forall₂_cons] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := fill_spec A R h.2
    simp only [fillT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.map_cons, List.length_cons, h1, List.countP_cons]
    refine ⟨⟨trivial, fun y hy => ?_⟩, by omega, by omega⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact Or.inr h.1
    · exact (h2 y hy).imp (fun h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩) id

theorem finish_spec (hQ : Q.Good R D κ φ ρ) {A : List (Pack × Option ℤ)} (mem : ∀ x ∈ A, x.1.1.In R) (ord : A.Pairwise fun x y => Before x.1.1 y.1.1) (right : ∀ x ∈ A, ∀ c ∈ x.2, ∀ p j, x.1.1.Has p j → D p j = c) :
    ((finishT Q A).val.map Prod.fst = A.map Prod.fst ∧ ∀ x ∈ (finishT Q A).val, Final D x.1.1 x.2) ∧ (finishT Q A).val.countP (fun x => x.2.isNone) ≤ φ ∧ (finishT Q A).cost ≤ 7 * (A.length + 1) + 2 * (κ * (bare A + 1) + ρ) := by
  obtain ⟨B, hB⟩ : ∃ B, B = (A.filter fun x => x.2.isNone).map fun x => x.1.1 := ⟨_, rfl⟩
  have bm : ∀ x ∈ B, x.In R := fun x hx => by
    rw [hB] at hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact mem y (List.mem_of_mem_filter hy)
  have bo : Ordered B := by rw [hB]; exact List.pairwise_map.2 (ord.sublist List.filter_sublist)
  have bl : B.length = bare A := by rw [hB, List.length_map, bare, List.countP_eq_length_filter]
  have ba : bare A ≤ A.length := List.countP_le_length
  have fl : (A.filter fun x => x.2.isNone).length = B.length := by rw [hB, List.length_map]
  obtain ⟨t1, t2, t3⟩ := hQ.test B bm bo
  obtain ⟨v1, v2⟩ := hQ.points (B.map fun b => (b.r₁, b.c₁)) (fun x hx => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx; exact (bm b hb).2 _ _ ⟨⟨le_rfl, (bm b hb).1.1⟩, le_rfl, (bm b hb).1.2⟩) (by
    refine List.pairwise_map.2 ?_
    rw [Ordered, List.pairwise_iff_getElem] at bo
    rw [List.pairwise_iff_getElem]
    exact fun i j hi hj hij => ⟨(bm _ (List.getElem_mem hi)).1.1.trans (bo i j hi hj hij).1, (bm _ (List.getElem_mem hi)).1.2.trans (bo i j hi hj hij).2⟩)
  rw [List.map_map] at v1
  rw [List.length_map] at v2
  -- the new answers
  have r1 : (zipT (fun (b : Box) (v : ℤ) => if b.isPoint then some v else none) B (Q.points (B.map fun b => (b.r₁, b.c₁))).val).val = B.map fun b => if b.isPoint then some (D b.r₁ b.c₁) else none := by
    rw [(zipT_spec _ _ _).1, v1]
    have := zip_maps (fun (b : Box) (v : ℤ) => if b.isPoint then some v else none) (fun b => b) (fun b : Box => D b.r₁ b.c₁) B
    rwa [List.map_id'] at this
  have r2 := (zipT_spec (fun (b : Box) (v : ℤ) => if b.isPoint then some v else none) B (Q.points (B.map fun b => (b.r₁, b.c₁))).val).2
  have r3 := zipT_spec (fun (u t : Option ℤ) => if u.isSome then u else t) (B.map fun b => if b.isPoint then some (D b.r₁ b.c₁) else none) (Q.test B).val
  rw [zip_left, List.length_map] at r3
  have r4 : List.Forall₂ (Final D) B (List.zipWith (fun b t => if (if b.isPoint = true then some (D b.r₁ b.c₁) else none).isSome = true then (if b.isPoint = true then some (D b.r₁ b.c₁) else none) else t) B (Q.test B).val) := zip_all t1 fun b _ t ht => by
    by_cases hp : b.isPoint = true
    · simp only [hp, if_true, Option.isSome_some]
      refine ⟨fun c hc p j hx => ?_, fun h => by cases h⟩
      obtain rfl : _ = c := by simpa using hc
      simp only [Box.isPoint, decide_eq_true_eq] at hp
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
      rw [show p = b.r₁ by omega, show j = b.c₁ by omega]
    · simp only [hp, Bool.false_eq_true, if_false, Option.isSome_none]
      exact ⟨ht, fun _ => by simpa using hp⟩
  have r5 := count_zip (g := fun (b : Box) (t : Option ℤ) => if (if b.isPoint = true then some (D b.r₁ b.c₁) else none).isSome = true then (if b.isPoint = true then some (D b.r₁ b.c₁) else none) else t) (p := Option.isNone) (q := fun _ => false) (r := Option.isNone) t1
    fun b _ t _ hn => Or.inr (by by_cases hp : b.isPoint = true <;> simp [hp] at hn ⊢; exact hn)
  rw [List.countP_false, Function.const_apply, Nat.zero_add] at r5
  have fs := fill_spec (G := Final D) A
  rw [← hB] at fs
  obtain ⟨⟨f1, f2⟩, f3, f4⟩ := fs _ r4
  simp only [finishT, val_bind, cost_bind, val_filterL, val_mapL, ← hB, r1, r3.1, cost_filterL, cost_mapL, fl]
  refine ⟨⟨f1, fun x hx => ?_⟩, by omega, ?_⟩
  · rcases f2 x hx with ⟨h1, h2⟩ | h1
    · exact ⟨right x h1, fun h => by rw [h] at h2; cases h2⟩
    · exact h1
  · rw [bl] at t3 v2 r2 r3
    have := r3.2
    omega

end RangeLIS.Curve
