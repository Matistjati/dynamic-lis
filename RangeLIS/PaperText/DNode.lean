import RangeLIS.PaperText.DLayerStep

/-!
# Appendix "The matrix of a strip under one change": the tree over the positions and its leaves

`P` are the points of a node `κ`, `d` is the last position of its first child, so the children have the points
`left P d` and `right P d`.  `eq_node_a`, `eq_node_b`, `eq_node_c` are the three cases of the displayed equation (node).
-/

namespace RangeLIS.PaperText

open Legs

variable {M Y : ℕ} {P : Finset Pair} {u v : Pair} {d : ℤ}

/-- The points of the first child. -/
def Legs.left (P : Finset Pair) (d : ℤ) : Finset Pair := P.filter (·.1 ≤ d)
/-- The points of the second child. -/
def Legs.right (P : Finset Pair) (d : ℤ) : Finset Pair := P.filter (d < ·.1)

/-- A map that is injective on `A` and respects `≺` there in both directions does not change lengths. -/
theorem Legs.len_image_on {f : Pair → Pair} {S A : Finset Pair} (hS : S ⊆ A)
    (hf : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) (h : ∀ x ∈ A, ∀ y ∈ A, (f x ≺ f y ↔ x ≺ y)) :
    len (S.image f) = len S := by
  classical
  apply le_antisymm
  · rw [len_le_iff]
    intro C hC hc
    have e : C = (S.filter fun a => f a ∈ C).image f := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hC hx)
        exact ⟨a, ⟨ha, hx⟩, rfl⟩
      · rintro ⟨a, ⟨_, ha⟩, rfl⟩; exact ha
    rw [e]
    refine Finset.card_image_le.trans (card_le_len (Finset.filter_subset _ _) ?_)
    intro a ha b hb hab
    rw [Finset.mem_filter] at ha hb
    have := hc (f a) ha.2 (f b) hb.2 (fun e => hab (hf a (hS ha.1) b (hS hb.1) e))
    rwa [h a (hS ha.1) b (hS hb.1), h b (hS hb.1) a (hS ha.1)] at this
  · rw [len_le_iff]
    intro C hC hc
    rw [← Finset.card_image_of_injOn (f := f) fun x hx y hy e => hf x (hS (hC hx)) y (hS (hC hy)) e]
    refine card_le_len (Finset.image_subset_image hC) ?_
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have := hc a ha b hb (fun e => hxy (by rw [e]))
    rwa [h a (hS (hC ha)) b (hS (hC hb)), h b (hS (hC hb)) a (hS (hC ha))]

/-- Equation (node), first case: `ch_κ(u,v) = ch_a(u,v)` if `v₁ ≤ d`. -/
theorem eq_node_a (h : v.1 ≤ d) : ch P u v = ch (left P d) u v :=
  ch_congr fun c _ hc => by
    unfold left; rw [Finset.mem_filter]; exact ⟨fun hP => ⟨hP, hc.1.trans h⟩, fun hP => hP.1⟩

/-- Equation (node), second case: `ch_κ(u,v) = ch_b(u,v)` if `u₁ ≥ d`. -/
theorem eq_node_b (h : d ≤ u.1) : ch P u v = ch (right P d) u v :=
  ch_congr fun c hc _ => by
    unfold right; rw [Finset.mem_filter]; exact ⟨fun hP => ⟨hP, h.trans_lt hc.1⟩, fun hP => hP.1⟩

/-- "In the third case, `u₁ ≤ d` gives `ch_a(u,(M,k)) = ch_a(u,(d,k))`". -/
theorem node_term_left (h : u.1 ≤ d) (hd : d ≤ M) (k : ℤ) :
    ch (left P d) u ((M : ℤ), k) = ch P u (d, k) := by
  rw [eq_node_a (P := P) (u := u) (v := (d, k)) (d := d) le_rfl]
  by_cases hk : u.2 ≤ k
  · refine ch_congr' ⟨h.trans hd, hk⟩ ⟨h, hk⟩ fun c => ?_
    unfold left
    rw [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h1.2, h3.2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h1.2.trans hd, h3.2⟩⟩
  · rw [ch_of_not_le (fun h' => hk h'.2), ch_of_not_le (fun h' => hk h'.2)]
    simp only; omega

/-- "and likewise `ch_b((0,k),v) = ch_b((d,k),v)`". -/
theorem node_term_right (h : d ≤ v.1) (hd : 0 ≤ d) (k : ℤ) : ch (right P d) ((0 : ℤ), k) v = ch P (d, k) v := by
  rw [eq_node_b (P := P) (u := (d, k)) (v := v) (d := d) le_rfl]
  by_cases hk : k ≤ v.2
  · refine ch_congr' ⟨hd.trans h, hk⟩ ⟨h, hk⟩ fun c => ?_
    unfold right
    rw [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, ⟨h1.2, h2.2⟩, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, ⟨hd.trans_lt h1.2, h2.2⟩, h3⟩⟩
  · rw [ch_of_not_le (fun h' => hk h'.2), ch_of_not_le (fun h' => hk h'.2)]
    simp only; omega

/-- "If `u₂ ≤ v₂`, the terms with `u₂ ≤ k ≤ v₂` give `ch_κ(u,v)`": one of them has this value. -/
theorem node_inside (h1 : u.1 ≤ d) (h2 : d ≤ v.1) (h : u.2 ≤ v.2) :
    ∃ k, u.2 ≤ k ∧ k ≤ v.2 ∧ ch P u v ≤ ch P u (d, k) + ch P (d, k) v := by
  obtain ⟨C, hC, hc, e⟩ := exists_chain (P.filter fun c => u ≺ c ∧ c ≤ v)
  have hin : ∀ c ∈ C, c ∈ P ∧ u ≺ c ∧ c ≤ v := fun c h => Finset.mem_filter.mp (hC h)
  -- `k` is the last key of the part before `d`
  obtain ⟨k, k1, k2, k3, k4⟩ : ∃ k, u.2 ≤ k ∧ k ≤ v.2 ∧ (∀ c ∈ C, c.1 ≤ d → c.2 ≤ k) ∧
      ∀ c ∈ C, d < c.1 → k < c.2 := by
    by_cases hne : (C.filter (·.1 ≤ d)).Nonempty
    · obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image _ (fun c : Pair => c.2) hne
      rw [Finset.mem_filter] at ha
      have hin' := hin a ha.1
      refine ⟨a.2, hin'.2.1.2.le, hin'.2.2.2, fun c h h' => hmax c (Finset.mem_filter.mpr ⟨h, h'⟩), fun c h h' => ?_⟩
      rcases hc a ha.1 c h (fun e => by rw [e] at ha; exact absurd ha.2 (not_le.mpr h')) with h3 | h3
      · exact h3.2
      · have := h3.1; have := ha.2; omega
    · refine ⟨u.2, le_rfl, h, fun c h h' => absurd ⟨c, Finset.mem_filter.mpr ⟨h, h'⟩⟩ hne, fun c h _ => (hin c h).2.1.2⟩
  refine ⟨k, k1, k2, ?_⟩
  have hsplit : C.card = (C.filter (·.1 ≤ d)).card + (C.filter fun c => ¬ c.1 ≤ d).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have a1 : (C.filter (·.1 ≤ d)).card ≤ len (P.filter fun c => u ≺ c ∧ c ≤ (d, k)) := by
    refine card_le_len (fun c h => ?_) fun x hx y hy => hc x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    rw [Finset.mem_filter] at h ⊢
    exact ⟨(hin c h.1).1, (hin c h.1).2.1, h.2, k3 c h.1 h.2⟩
  have a2 : (C.filter fun c => ¬ c.1 ≤ d).card ≤ len (P.filter fun c => (d, k) ≺ c ∧ c ≤ v) := by
    refine card_le_len (fun c h => ?_) fun x hx y hy => hc x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    rw [Finset.mem_filter] at h ⊢
    exact ⟨(hin c h.1).1, ⟨not_le.mp h.2, k4 c h.1 (not_le.mp h.2)⟩, (hin c h.1).2.2⟩
  unfold ch
  rw [ite_eq_left ⟨h1.trans h2, h⟩, ite_eq_left ⟨h1, k1⟩, ite_eq_left ⟨h2, k2⟩, ← e, hsplit]
  exact_mod_cast Nat.add_le_add a1 a2

/-- "If `u₂ > v₂`, then the terms with `v₂ ≤ k ≤ u₂` have the value `-(u₂-v₂) = ch_κ(u,v)`". -/
theorem node_outside (h1 : u.1 ≤ d) (h2 : d ≤ v.1) (h : v.2 < u.2) :
    ch P u v = -(u.2 - v.2) ∧ ∀ k, v.2 ≤ k → k ≤ u.2 → ch P u (d, k) + ch P (d, k) v = -(u.2 - v.2) := by
  have key : ∀ a b : Pair, a.1 ≤ b.1 → b.2 ≤ a.2 → ch P a b = -(a.2 - b.2) := by
    intro a b hab hba
    rcases hba.eq_or_lt with e | e
    · rw [ch_empty_rect (fun c _ hc => by have := hc.1.2; have := hc.2.2; omega) ⟨hab, e.ge⟩]; omega
    · rw [ch_of_not_le (fun h' => by have := h'.2; omega)]; omega
  refine ⟨key u v (h1.trans h2) h.le, fun k hk hk' => ?_⟩
  rw [key u (d, k) h1 hk', key (d, k) v h2 hk]; ring

/-- Equation (node), third case: for `u₁ ≤ d ≤ v₁`,
`ch_κ(u,v) = max_{0 ≤ k ≤ Y} (ch_a(u,(M,k)) + ch_b((0,k),v))`.  Difference: none.  It holds for all vertices `u`, `v`,
so for all four pairs of staircases. -/
theorem eq_node_c (hP : InjPos P) (hu : IsVertex M Y u) (hv : IsVertex M Y v) (h1 : u.1 ≤ d) (h2 : d ≤ v.1) :
    IsMax (Finset.range (Y + 1)) (fun k => ch (left P d) u ((M : ℤ), (k : ℤ)) + ch (right P d) ((0 : ℤ), (k : ℤ)) v)
      (ch P u v) := by
  obtain ⟨u1, u2, u3, u4⟩ := hu
  obtain ⟨v1, v2, v3, v4⟩ := hv
  have e : ∀ k : ℤ, ch (left P d) u ((M : ℤ), k) + ch (right P d) ((0 : ℤ), k) v = ch P u (d, k) + ch P (d, k) v :=
    fun k => by rw [node_term_left h1 (h2.trans v2), node_term_right h2 (u1.trans h1)]
  simp only [e]
  refine ⟨fun k _ => ch_join hP _ _ _, ?_⟩
  by_cases h : u.2 ≤ v.2
  · obtain ⟨k, k1, k2, k3⟩ := node_inside (P := P) h1 h2 h
    refine ⟨k.toNat, Finset.mem_range.mpr (by omega), ?_⟩
    beta_reduce
    rw [Int.toNat_of_nonneg (by omega)]
    exact le_antisymm (ch_join hP _ _ _) k3
  · obtain ⟨k1, k2⟩ := node_outside (P := P) h1 h2 (not_le.mp h)
    refine ⟨v.2.toNat, Finset.mem_range.mpr (by omega), ?_⟩
    beta_reduce
    rw [Int.toNat_of_nonneg v3, k1]
    exact k2 v.2 le_rfl (by omega)

/-- *Build*, the leaves: "A leaf has one point `c`.  Then `π(s₀) = t₀` and `π(s₁+1) = t₁+1`, while without the point these
two values are exchanged." -/
theorem strip_leaf {Γ Γ' : Staircase M Y} {c : Pair} (hc1 : 1 ≤ c.1 ∧ c.1 ≤ M) (hc2 : 1 ≤ c.2 ∧ c.2 ≤ Y)
    (hpast : ¬ Under Γ c) (hund : Under Γ' c) {s₀ s₁ t₀ t₁ : ℕ} (hs : ∀ s ≤ M + Y, Γ s ≺ c ↔ s₀ ≤ s ∧ s ≤ s₁)
    (hsN : s₀ ≤ s₁ ∧ s₁ ≤ M + Y) (ht : ∀ t ≤ M + Y, c ≤ Γ' t ↔ t₀ ≤ t ∧ t ≤ t₁) (htN : t₀ ≤ t₁ ∧ t₁ ≤ M + Y)
    {π π₀ : ℕ → ℕ} (hπ : IsKernel {c} Γ Γ' π) (h₀ : IsKernel ∅ Γ Γ' π₀) :
    (π s₀ = t₀ ∧ π (s₁ + 1) = t₁ + 1) ∧ π₀ s₀ = t₁ + 1 ∧ π₀ (s₁ + 1) = t₀ := by
  obtain ⟨a₀, a₁, w1, n1, l1, e1⟩ := rows_box Γ hc1 hc2 hpast
  obtain ⟨b₀, b₁, n2, w2, l2, e2⟩ := cols_box Γ' hc1 hc2 hund
  have n1N := n1.2.1; have w2N := w2.2.1; have w1N := w1.1; have n2N := n2.1
  have same : ∀ {x y x' y' : ℕ} {Q : ℕ → Prop}, x ≤ y → y ≤ M + Y → x' ≤ y' → y' ≤ M + Y →
      (∀ s ≤ M + Y, Q s ↔ x ≤ s ∧ s ≤ y) → (∀ s ≤ M + Y, Q s ↔ x' ≤ s ∧ s ≤ y') → x = x' ∧ y = y' := by
    intro x y x' y' Q h1 h2 h3 h4 f f'
    have g1 := (f' x (by omega)).mp ((f x (by omega)).mpr ⟨le_rfl, h1⟩)
    have g2 := (f' y (by omega)).mp ((f y (by omega)).mpr ⟨h1, le_rfl⟩)
    have g3 := (f x' (by omega)).mp ((f' x' (by omega)).mpr ⟨le_rfl, h3⟩)
    have g4 := (f y' (by omega)).mp ((f' y' (by omega)).mpr ⟨h3, le_rfl⟩)
    omega
  obtain ⟨rfl, rfl⟩ := same hsN.1 hsN.2 l1 (by omega) hs e1
  obtain ⟨rfl, rfl⟩ := same htN.1 htN.2 l2 (by omega) ht e2
  have p1 : π₀ s₀ = t₁ + 1 := (kernel_west h₀ w1 (by simp)).unique w2
  have p2 : π₀ (s₁ + 1) = t₀ := (kernel_north h₀ n1 (by simp)).unique n2
  have hg : ∀ s ≤ M + Y, ∀ t ≤ M + Y, KM {c} Γ Γ' s t - KM ∅ Γ Γ' s t =
      if (s₀ ≤ s ∧ s ≤ s₁) ∧ t₀ ≤ t ∧ t ≤ t₁ then 1 else 0 := by
    intro s hs' t ht'
    unfold KM
    by_cases hb : Γ s ≺ c ∧ c ≤ Γ' t
    · have hle : Γ s ≤ Γ' t := ⟨hb.1.1.le.trans hb.2.1, hb.1.2.le.trans hb.2.2⟩
      rw [ite_eq_left ⟨(hs s hs').mp hb.1, (ht t ht').mp hb.2⟩, ch_empty_rect (P := ∅) (by simp) hle]
      have h1 : ch {c} (Γ s) (Γ' t) ≤ 1 := by
        refine ch_le_len.trans ?_
        have : len {c} ≤ 1 := by
          rw [len_le_iff]; intro C hC _; simpa using Finset.card_le_card hC
        exact_mod_cast this
      have h2 : 1 ≤ ch {c} (Γ s) (Γ' t) := by
        unfold ch
        rw [ite_eq_left hle]
        have : ({c} : Finset Pair).card ≤ len (({c} : Finset Pair).filter fun x => Γ s ≺ x ∧ x ≤ Γ' t) :=
          card_le_len (by intro x hx; rw [Finset.mem_singleton.mp hx]; simpa using hb)
            (by intro x hx y hy hxy; rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hxy
                exact absurd rfl hxy)
        rw [Finset.card_singleton] at this
        exact_mod_cast this
      omega
    · rw [ite_eq_right (fun h => hb ⟨(hs s hs').mpr h.1, (ht t ht').mpr h.2⟩), sub_eq_zero]
      exact ch_congr fun x h1 h2 => by
        simp only [Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro rfl; exact hb ⟨h1, h2⟩
  have hπ' : IsKernel (insert c ∅) Γ Γ' π := hπ
  have st := fun ξ t (h1 : 1 ≤ ξ) (h2 : ξ ≤ M + Y) (h3 : t ≤ M + Y) => by
    have := strip_diff hπ' h₀ h1 h2 h3
    rwa [show insert c (∅ : Finset Pair) = {c} from rfl, hg ξ h2 t h3, hg (ξ - 1) (by omega) t h3] at this
  have a1 := st s₀ t₀ w1N (by omega) (by omega)
  have a2 := st s₀ (t₀ - 1) w1N (by omega) (by omega)
  have a3 := st (s₁ + 1) t₁ (by omega) n1N (by omega)
  have a4 := st (s₁ + 1) (t₁ + 1) (by omega) n1N w2N
  rw [p1] at a1 a2
  rw [p2] at a3 a4
  refine ⟨⟨?_, ?_⟩, p1, p2⟩
  · split_ifs at a1 a2 <;> omega
  · split_ifs at a3 a4 <;> omega

end RangeLIS.PaperText
