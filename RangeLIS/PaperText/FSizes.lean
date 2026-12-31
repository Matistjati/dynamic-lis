import RangeLIS.PaperText.FPiece

/-!
# The numbers behind the times of Lemma "Small piece" (a)-(d): how many terms, and how many of them an event, a reading
or an input change concerns (from Lemma "Terms"(c), with explicit bounds)
-/

namespace RangeLIS.PaperText.Below
open Finset

variable {P₀ : Finset Pt} {a b : ℤ} {Pm V : ℕ}

/-- The number of classes of the values `≤ M`: `256(log₂M + 2)`. -/
def width (M : ℕ) : ℕ := 256 * (Nat.log 2 M + 2)

/-- A node is responsible for at most this many rectangles: "a node has `O(log²n)` rectangles". -/
def rects (M : ℕ) : ℕ := 1 + width M ^ 2

theorem width_mono {M M' : ℕ} (h : M ≤ M') : width M ≤ width M' := by
  unfold width; have := Nat.log_mono_right (b := 2) h; omega

theorem mem_highs' {η : Term} {α β : ℤ} (h : η ∈ highs P₀ a b V α β) : ∃ x z, α ≤ x ∧ x < mid α β ∧ mid α β ≤ z ∧
    z ≤ β ∧ η = .high α β (cls V (tr P₀ a b x (mid α β))) (cls V (tr P₀ a b (mid α β) z)) := by
  obtain ⟨x, z, h1, h2, h3, h4, -, h6⟩ := mem_highs.1 h
  exact ⟨x, z, h1, h2, h3, h4, h6⟩

theorem cls_width {v M : ℕ} (hV : 1 ≤ V) (h : v ≤ M) : cls V v < width M := by
  have key : cls V v < width v := by
    rcases lt_or_ge v (256 * V) with c | c
    · have k := (cls_small c).2
      have : 256 ≤ width v := by unfold width; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      exact k.trans_le this
    · obtain ⟨e, he, -, -, -, -, h2⟩ := cls_large hV c
      have : e ≤ Nat.log 2 v := by rw [he]; exact Nat.log_mono_right (Nat.div_le_self _ _)
      exact h2.trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add_right this _))
  exact key.trans_le (width_mono h)

theorem highs_card' {α β : ℤ} {M W : ℕ} (hW : ∀ v ≤ M, cls V v < W)
    (hM : (btw P₀ (a, α) (b, β)).card ≤ M) : (highs P₀ a b V α β).card ≤ W ^ 2 := by
  have key : ∀ η ∈ highs P₀ a b V α β, ∃ i < W, ∃ j < W, η = .high α β i j := by
    intro η hη
    obtain ⟨x, z, h1, h2, h3, h4, e⟩ := mem_highs' hη
    have all : ch P₀ (a, α) (b, β) ≤ M := (ch_le_card _ _).trans hM
    have b1 : tr P₀ a b x (mid α β) ≤ M := le_trans (ch_mono_box (u := (a, α)) (v := (b, β)) ⟨le_rfl, h1⟩ ⟨le_rfl, h3.trans h4⟩) all
    have b2 : tr P₀ a b (mid α β) z ≤ M := le_trans (ch_mono_box (u := (a, α)) (v := (b, β)) ⟨le_rfl, h1.trans h2.le⟩ ⟨le_rfl, h4⟩) all
    exact ⟨_, hW _ b1, _, hW _ b2, e⟩
  have sub : highs P₀ a b V α β ⊆ ((range W) ×ˢ (range W)).image fun p => .high α β p.1 p.2 := by
    intro η hη
    obtain ⟨i, hi, j, hj, e⟩ := key η hη
    exact mem_image.2 ⟨(i, j), mem_product.2 ⟨mem_range.2 hi, mem_range.2 hj⟩, e.symm⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [card_product, card_range]; exact (sq _).ge

theorem highs_card (hV : 1 ≤ V) {α β : ℤ} {M : ℕ} (hM : (btw P₀ (a, α) (b, β)).card ≤ M) :
    (highs P₀ a b V α β).card ≤ width M ^ 2 := highs_card' (fun _ h => cls_width hV h) hM

/-- The points of the children of a node are disjoint sets. -/
theorem child_cards {α β μ : ℤ} (h1 : α ≤ μ) (h2 : μ ≤ β + 1) :
    (btw P₀ (a, α) (b, μ - 1)).card + (btw P₀ (a, μ) (b, β)).card ≤ (btw P₀ (a, α) (b, β)).card := by
  rw [← card_union_of_disjoint]
  · refine card_le_card fun c hc => ?_
    rcases mem_union.1 hc with h | h <;> rw [mem_btw] at h ⊢ <;> obtain ⟨k1, k2, k3⟩ := h
    · exact ⟨k1, k2, k3.1, k3.2.trans (by change μ - 1 ≤ β; omega)⟩
    · exact ⟨k1, ⟨k2.1, lt_of_le_of_lt h1 k2.2⟩, k3⟩
  · rw [disjoint_left]
    intro c h h'
    have k1 : c.2 ≤ μ - 1 := (mem_btw.1 h).2.2.2
    have k2 : μ < c.2 := (mem_btw.1 h').2.1.2
    omega

/-- The two children are at most half as wide. -/
theorem child_width {α β : ℤ} {d : ℕ} (h : α < β) (hd : β - α < 2 ^ d) : ∃ e, d = e + 1 ∧
    mid α β - 1 - α < 2 ^ e ∧ β - mid α β < 2 ^ e := by
  cases d with
  | zero => rw [pow_zero] at hd; omega
  | succ e =>
    refine ⟨e, rfl, ?_⟩
    rw [pow_succ] at hd
    unfold mid
    generalize (2 : ℤ) ^ e = N at *
    omega

/-- "There are `Õ(1 + m/P)` terms", for a node with `m` points and at most `2^d` heights. -/
theorem termsAux_card (hV : 1 ≤ V) {M : ℕ} : ∀ (k d : ℕ) (α β : ℤ), β - α < 2 ^ d →
    (btw P₀ (a, α) (b, β)).card ≤ M →
    Pm * (termsAux P₀ a b Pm V k α β).card ≤ Pm + (rects M + 1) * d * (btw P₀ (a, α) (b, β)).card
  | 0, d, α, β, _, _ => by simp [termsAux]
  | k + 1, d, α, β, hd, hM => by
    unfold termsAux
    split_ifs with hc
    · simp
    have hlt := split_lt hc
    obtain ⟨m1, m2⟩ := mid_bounds hlt
    obtain ⟨e, rfl, w1, w2⟩ := child_width hlt hd
    have cc := child_cards (P₀ := P₀) (a := a) (b := b) m1.le (show mid α β ≤ β + 1 by omega)
    have i1 := termsAux_card (M := M) hV k e α (mid α β - 1) w1 (by omega)
    have i2 := termsAux_card (M := M) hV k e (mid α β) β w2 (by omega)
    have h1 := highs_card (P₀ := P₀) (a := a) (b := b) hV hM
    have h2 : (insert (.low α β) (highs P₀ a b V α β)).card ≤ rects M :=
      (card_insert_le _ _).trans (by unfold rects; omega)
    set cL := (btw P₀ (a, α) (b, mid α β - 1)).card
    set cR := (btw P₀ (a, mid α β) (b, β)).card
    set c := (btw P₀ (a, α) (b, β)).card
    set W := rects M
    have h3 := (card_union_le (insert (.low α β) (highs P₀ a b V α β))
      (termsAux P₀ a b Pm V k α (mid α β - 1) ∪ termsAux P₀ a b Pm V k (mid α β) β)).trans
      (Nat.add_le_add h2 (card_union_le _ _))
    have h4 := Nat.mul_le_mul_left Pm h3
    have h5 : (W + 1) * e * (cL + cR) ≤ (W + 1) * e * c := Nat.mul_le_mul_left _ cc
    have h6 : Pm * (W + 1) ≤ c * (W + 1) := Nat.mul_le_mul_right _ (by omega)
    set A := (termsAux P₀ a b Pm V k α (mid α β - 1)).card
    set B := (termsAux P₀ a b Pm V k (mid α β) β).card
    have e1 : Pm * (W + (A + B)) = Pm * W + (Pm * A + Pm * B) := by ring
    have e2 : (W + 1) * (e + 1) * c = (W + 1) * e * c + c * (W + 1) := by ring
    have e3 : (W + 1) * e * (cL + cR) = (W + 1) * e * cL + (W + 1) * e * cR := by ring
    have e4 : Pm * (W + 1) = Pm * W + Pm := by ring
    rw [e2]
    linarith

/-- Starts and ends of every term exist. -/
theorem termsAux_nonempty (hV : 1 ≤ V) : ∀ (k : ℕ) (α β : ℤ), α ≤ β → ∀ η ∈ termsAux P₀ a b Pm V k α β,
    (η.rows P₀ a b V).Nonempty ∧ (η.ends P₀ a b V).Nonempty
  | 0, α, β, h, η, hη => by
    simp only [termsAux, mem_singleton] at hη; subst hη
    simp [Term.rows, Term.ends, h]
  | k + 1, α, β, h, η, hη => by
    unfold termsAux at hη
    split_ifs at hη with hc
    · simp only [mem_singleton] at hη; subst hη
      simp [Term.rows, Term.ends, h]
    have hlt := split_lt hc
    obtain ⟨m1, m2⟩ := mid_bounds hlt
    rcases mem_union.1 hη with h1 | h1
    · rcases mem_insert.1 h1 with rfl | h1
      · refine ⟨⟨mid α β - 1, ?_⟩, ⟨mid α β, ?_⟩⟩
        · simp only [Term.rows, mem_filter, mem_Ico]
          have := tr_unit_start (P := P₀) (a := a) (b := b) (x := mid α β - 1) (z := mid α β)
          rw [sub_add_cancel, tr_self] at this
          omega
        · simp only [Term.ends, mem_filter, mem_Icc]
          rw [tr_self]; omega
      · obtain ⟨x, z, k1, k2, k3, k4, rfl⟩ := mem_highs' h1
        exact ⟨⟨x, by simp [Term.rows, k1, k2]⟩, ⟨z, by simp [Term.ends, k3, k4]⟩⟩
    · rcases mem_union.1 h1 with h1 | h1
      · exact termsAux_nonempty hV k _ _ (by omega) η h1
      · exact termsAux_nonempty hV k _ _ m2 η h1

/-- "Every height is a start, an end or the height of a point for `Õ(1)` of them": the terms with `x₁ ≤ y ≤ z₂`. -/
theorem termsAux_height (hV : 1 ≤ V) {M : ℕ} (y : ℤ) : ∀ (k d : ℕ) (α β : ℤ), α ≤ β → β - α < 2 ^ d →
    (btw P₀ (a, α) (b, β)).card ≤ M →
    ((termsAux P₀ a b Pm V k α β).filter fun η => η.x₁ P₀ a b V ≤ y ∧ y ≤ η.z₂ P₀ a b V).card ≤
      if α ≤ y ∧ y ≤ β then rects M * d + 1 else 0 := by
  intro k d α β h hd hM
  by_cases hy : α ≤ y ∧ y ≤ β
  swap
  · rw [ite_eq_right hy, filter_false_of_mem, card_empty]
    intro η hη hn
    obtain ⟨n1, n2⟩ := termsAux_nonempty hV k α β h η hη
    obtain ⟨r1, r2⟩ := termsAux_range k α β η hη
    exact hy ⟨(r1 _ (lo_mem n1)).1.trans hn.1, hn.2.trans (r2 _ (hi_mem n2)).2⟩
  rw [ite_eq_left hy]
  induction k generalizing d α β with
  | zero => exact (card_filter_le _ _).trans (by simp [termsAux])
  | succ k ih =>
    unfold termsAux
    split_ifs with hc
    · exact (card_filter_le _ _).trans (by simp)
    have hlt := split_lt hc
    obtain ⟨m1, m2⟩ := mid_bounds hlt
    obtain ⟨e, rfl, w1, w2⟩ := child_width hlt hd
    have cc := child_cards (P₀ := P₀) (a := a) (b := b) m1.le (show mid α β ≤ β + 1 by omega)
    have h1 := highs_card (P₀ := P₀) (a := a) (b := b) hV hM
    have h2 : (insert (.low α β) (highs P₀ a b V α β)).card ≤ rects M :=
      (card_insert_le _ _).trans (by unfold rects; omega)
    -- a height outside of a child is in no term of it
    have out : ∀ α' β', α' ≤ β' → ¬ (α' ≤ y ∧ y ≤ β') →
        ((termsAux P₀ a b Pm V k α' β').filter fun η => η.x₁ P₀ a b V ≤ y ∧ y ≤ η.z₂ P₀ a b V) = ∅ := by
      intro α' β' h' hn
      refine filter_false_of_mem fun η hη hk => hn ?_
      obtain ⟨n1, n2⟩ := termsAux_nonempty hV k α' β' h' η hη
      obtain ⟨r1, r2⟩ := termsAux_range k α' β' η hη
      exact ⟨(r1 _ (lo_mem n1)).1.trans hk.1, hk.2.trans (r2 _ (hi_mem n2)).2⟩
    rw [filter_union, filter_union]
    refine (card_union_le _ _).trans ((Nat.add_le_add ((card_filter_le _ _).trans h2) (card_union_le _ _)).trans ?_)
    have e1 : rects M * (e + 1) = rects M * e + rects M := by ring
    rcases lt_or_ge y (mid α β) with c | c
    · rw [out (mid α β) β m2 (by omega), card_empty]
      have := ih e α (mid α β - 1) (by omega) w1 (by omega) ⟨hy.1, by omega⟩
      omega
    · rw [out α (mid α β - 1) (by omega) (by omega), card_empty]
      have := ih e (mid α β) β m2 w2 (by omega) ⟨c, hy.2⟩
      omega

namespace Piece
variable (pc : Piece)

/-- The number `m` of points at the birth, the depth of the tree, and the bound for the terms at one height. -/
def m : ℕ := (btw pc.P₀ (pc.a, pc.xm) (pc.b, pc.xp)).card
@[inherit_doc m] def depth : ℕ := Nat.log 2 (pc.xp - pc.xm).toNat + 1
@[inherit_doc m] def per : ℕ := rects pc.m * pc.depth + 1

variable {pc}

theorem depth_ok (h : pc.Valid) : pc.xp - pc.xm < 2 ^ pc.depth := by
  have h1 := Nat.lt_pow_succ_log_self (b := 2) (by omega) (pc.xp - pc.xm).toNat
  have h2 := h.range
  unfold depth
  have h3 : (((pc.xp - pc.xm).toNat : ℕ) : ℤ) < ((2 ^ (Nat.log 2 (pc.xp - pc.xm).toNat + 1) : ℕ) : ℤ) := by exact_mod_cast h1
  push_cast at h3
  omega

/-- The terms at the height `y` are `Õ(1)` many: `per = O(log²m · log(x₊-x₋))`. -/
theorem at_height (h : pc.Valid) (y : ℤ) : (pc.terms.filter fun η =>
    η.x₁ pc.P₀ pc.a pc.b pc.S ≤ y ∧ y ≤ η.z₂ pc.P₀ pc.a pc.b pc.S).card ≤ pc.per := by
  refine (termsAux_height h.size (M := pc.m) y _ pc.depth pc.xm pc.xp h.range (depth_ok h) le_rfl).trans ?_
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

end Piece

open Piece in
/-- **The numbers behind Lemma "Small piece" (a)-(d)**, from Lemma "Terms"(c).
(a) "there are `Õ(1+m/S)` terms", the spans have `Õ(m)` points together, and "there are `Õ(K(1+m/S)) = Õ(S+m)` pairs of an
input and a term"; (b), (c) an event concerns `Õ(1)` terms; (d) "there are only `Õ(1)`" terms with `y₁` or `y₂+1` among
their starts; (e) "a height `z` is an end of `Õ(1)` terms".  `Õ(1)` is `pc.per`. -/
theorem lem_piece_numbers {pc : Piece} (h : pc.Valid) {K : ℕ} (hK : K ≤ pc.S) :
    pc.S * pc.terms.card ≤ pc.S + (rects pc.m + 1) * pc.depth * pc.m ∧
    K * pc.terms.card ≤ pc.S + (rects pc.m + 1) * pc.depth * pc.m ∧
    ∑ η ∈ pc.terms, (span pc.P₀ pc.a pc.b (η.x₁ pc.P₀ pc.a pc.b pc.S) (η.z₂ pc.P₀ pc.a pc.b pc.S)).card ≤ pc.per * pc.m ∧
    (∀ c, (pc.changed c).card ≤ pc.per) ∧ (∀ z, (pc.at_ z).card ≤ pc.per) ∧
    ∀ y, (pc.terms.filter fun η => y ∈ η.rows pc.P₀ pc.a pc.b pc.S).card ≤ pc.per := by
  have h1 : pc.S * pc.terms.card ≤ pc.S + (rects pc.m + 1) * pc.depth * pc.m :=
    termsAux_card h.size _ pc.depth pc.xm pc.xp (depth_ok h) le_rfl
  have ne := termsAux_nonempty (P₀ := pc.P₀) (a := pc.a) (b := pc.b) (Pm := pc.S) h.size (pc.xp - pc.xm).toNat pc.xm pc.xp h.range
  -- a start is not above an end
  have ord : ∀ η ∈ pc.terms, ∀ x ∈ η.rows pc.P₀ pc.a pc.b pc.S, x ≤ η.z₂ pc.P₀ pc.a pc.b pc.S := by
    intro η hη x hx
    cases η with
    | leaf α β => simp only [Term.rows, mem_Icc] at hx; exact le_hi (by simp only [Term.ends, mem_Icc]; omega) |>.trans' hx.2
    | low α β =>
      have := hi_mem (ne _ hη).2
      simp only [Term.rows, mem_filter, mem_Ico] at hx
      have k : hi (Term.ends pc.P₀ pc.a pc.b pc.S (.low α β)) ∈ Finset.Icc (mid α β) β := (mem_filter.1 this).1
      exact hx.1.2.le.trans (mem_Icc.1 k).1
    | high α β i j =>
      have := hi_mem (ne _ hη).2
      simp only [Term.rows, mem_filter, mem_Ico] at hx
      have k : hi (Term.ends pc.P₀ pc.a pc.b pc.S (.high α β i j)) ∈ Finset.Icc (mid α β) β := (mem_filter.1 this).1
      exact hx.1.2.le.trans (mem_Icc.1 k).1
  have ord' : ∀ η ∈ pc.terms, ∀ z ∈ η.ends pc.P₀ pc.a pc.b pc.S, η.x₁ pc.P₀ pc.a pc.b pc.S ≤ z := by
    intro η hη z hz
    cases η with
    | leaf α β => simp only [Term.ends, mem_Icc] at hz; exact (lo_le (by simp only [Term.rows, mem_Icc]; omega)).trans hz.1
    | low α β =>
      have := lo_mem (ne _ hη).1
      simp only [Term.ends, mem_filter, mem_Icc] at hz
      have k : lo (Term.rows pc.P₀ pc.a pc.b pc.S (.low α β)) ∈ Finset.Ico α (mid α β) := (mem_filter.1 this).1
      exact (mem_Ico.1 k).2.le.trans hz.1.1
    | high α β i j =>
      have := lo_mem (ne _ hη).1
      simp only [Term.ends, mem_filter, mem_Icc] at hz
      have k : lo (Term.rows pc.P₀ pc.a pc.b pc.S (.high α β i j)) ∈ Finset.Ico α (mid α β) := (mem_filter.1 this).1
      exact (mem_Ico.1 k).2.le.trans hz.1.1
  have ch : ∀ c, (pc.changed c).card ≤ pc.per := fun c =>
    (card_le_card fun η hη => by
      obtain ⟨k1, k2, k3⟩ := mem_filter.1 hη
      exact mem_filter.2 ⟨k1, k2.le, k3⟩).trans (at_height h c.2)
  refine ⟨h1, (Nat.mul_le_mul_right _ hK).trans h1, ?_, ch, fun z => ?_, fun y => ?_⟩
  · -- count the pairs of a point and a term in both ways
    have e : ∀ η ∈ pc.terms, (span pc.P₀ pc.a pc.b (η.x₁ pc.P₀ pc.a pc.b pc.S) (η.z₂ pc.P₀ pc.a pc.b pc.S)).card ≤
        ∑ p ∈ btw pc.P₀ (pc.a, pc.xm) (pc.b, pc.xp), if η ∈ pc.changed p then 1 else 0 := by
      intro η hη
      rw [← card_filter]
      refine card_le_card fun p hp => ?_
      obtain ⟨p1, p2, p3⟩ := mem_btw.1 hp
      obtain ⟨r1, r2⟩ := termsAux_range _ _ _ η hη
      obtain ⟨n1, n2⟩ := ne η hη
      exact mem_filter.2 ⟨mem_btw.2 ⟨p1, ⟨p2.1, (r1 _ (lo_mem n1)).1.trans_lt p2.2⟩, p3.1, p3.2.trans (r2 _ (hi_mem n2)).2⟩,
        mem_filter.2 ⟨hη, p2.2, p3.2⟩⟩
    refine (sum_le_sum e).trans ?_
    rw [sum_comm]
    have f : ∀ p ∈ btw pc.P₀ (pc.a, pc.xm) (pc.b, pc.xp), (∑ η ∈ pc.terms, if η ∈ pc.changed p then 1 else 0) ≤ pc.per := by
      intro p _
      rw [← card_filter]
      refine (card_le_card fun η hη => (mem_filter.1 hη).2).trans (ch p)
    refine (sum_le_sum f).trans (le_of_eq ?_)
    rw [sum_const, smul_eq_mul, mul_comm]; rfl
  · refine (card_le_card fun η hη => ?_).trans (at_height h z)
    obtain ⟨k1, k2⟩ := mem_at.1 hη
    exact mem_filter.2 ⟨k1, ord' η k1 z k2, le_hi k2⟩
  · refine (card_le_card fun η hη => ?_).trans (at_height h y)
    obtain ⟨k1, k2⟩ := mem_filter.1 hη
    exact mem_filter.2 ⟨k1, lo_le k2, ord η k1 y k2⟩

end RangeLIS.PaperText.Below
