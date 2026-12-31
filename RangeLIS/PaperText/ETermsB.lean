import RangeLIS.PaperText.ETerms

/-!
# `E*.lean`, part 22: `lem:terms` (b) (a section of an earlier version of the text), `eq:loss`
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

variable {P : Finset Pt} {a b α β : ℤ} {p V : ℕ}

/-- "A chain for the pair `(x₁,z₂)` is cut at the height `μ`." -/
theorem ch_cut (P : Finset Pt) (a b : ℤ) (x m z : ℤ) : tr P a b x z ≤ tr P a b x m + tr P a b m z := by
  classical
  obtain ⟨C, h1, h2, h3, e⟩ := exists_chain P (a, x) (b, z)
  have sub : ∀ (q : Pt → Prop) [DecidablePred q], IsCh (C.filter q) := fun q _ c hc d hd => h2 c (Finset.mem_filter.1 hc).1 d (Finset.mem_filter.1 hd).1
  have c1 : (C.filter fun c => c.2 ≤ m).card ≤ tr P a b x m := card_le_ch ((Finset.filter_subset _ _).trans h1) (sub _) fun c hc => by
    obtain ⟨m1, m2⟩ := Finset.mem_filter.1 hc
    exact ⟨(h3 c m1).1, (h3 c m1).2.1, m2⟩
  have c2 : (C.filter fun c => ¬ c.2 ≤ m).card ≤ tr P a b m z := card_le_ch ((Finset.filter_subset _ _).trans h1) (sub _) fun c hc => by
    obtain ⟨m1, m2⟩ := Finset.mem_filter.1 hc
    exact ⟨⟨(h3 c m1).1.1, not_le.1 m2⟩, (h3 c m1).2⟩
  have := Finset.card_filter_add_card_filter_not (s := C) (fun c => c.2 ≤ m)
  unfold tr at *; omega

/-- `T₀` does not increase with the start and does not decrease with the end. -/
theorem tr_mono (P : Finset Pt) (a b : ℤ) {x x' z z' : ℤ} (hx : x' ≤ x) (hz : z ≤ z') : tr P a b x z ≤ tr P a b x' z' :=
  ch_mono fun _ hc h1 h2 => ⟨hc, ⟨h1.1, lt_of_le_of_lt hx h1.2⟩, h2.1, h2.2.trans hz⟩

/-- `eq:swap` for the slab -/
theorem tr_monge (hP : OnePer P) (hab : a ≤ b) {x x' z z' : ℤ} (hx : x ≤ x') (hxz : x' ≤ z) (hz : z ≤ z') : tr P a b x z' + tr P a b x' z ≤ tr P a b x z + tr P a b x' z' :=
  (ch_monge hP (u := (a, x)) (u' := (a, x')) (v := (b, z)) (v' := (b, z')) le_rfl hx le_rfl hz ⟨hab, hxz⟩ ⟨hab, by dsimp only; omega⟩).2

/-- the intervals of values are intervals -/
theorem Cls.convex {f k u v w : ℕ} (h : Cls V f k u) (h' : Cls V f k w) (h1 : u ≤ v) (h2 : v ≤ w) : Cls V f k v := by
  have key : f ≤ u ∧ w < f + k := by
    constructor
    · cases h with
      | low => assumption
      | high => assumption
    · cases h' with
      | low j _ a1 a2 a3 => rw [Nat.add_mul, Nat.one_mul] at a3; exact a3
      | high e j _ a1 a2 a3 => rw [Nat.add_mul (256 + j), Nat.one_mul] at a3; exact a3
  cases h with
  | low j _ a1 a2 a3 => exact .low j v a1 (key.1.trans h1) (by rw [Nat.add_mul, Nat.one_mul]; omega)
  | high e j _ a1 a2 a3 => exact .high e j v a1 (key.1.trans h1) (by rw [Nat.add_mul (256 + j), Nat.one_mul]; omega)

/-- two values of one interval differ by less than the number of its values, and this number is `V` or at most a 256th of each value -/
theorem Cls.close {f k v w : ℕ} (h : Cls V f k v) (h' : Cls V f k w) : v < w + k ∧ (k = V ∨ 256 * k ≤ v) := by
  have key : f ≤ w ∧ v < f + k := by
    constructor
    · cases h' with
      | low => assumption
      | high => assumption
    · cases h with
      | low j _ a1 a2 a3 => rw [Nat.add_mul, Nat.one_mul] at a3; exact a3
      | high e j _ a1 a2 a3 => rw [Nat.add_mul (256 + j), Nat.one_mul] at a3; exact a3
  refine ⟨by omega, ?_⟩
  cases h with
  | low => exact Or.inl rfl
  | high e j _ a1 a2 a3 => exact Or.inr ((Nat.mul_le_mul_right _ (by omega)).trans a2)

/-- a non-empty set of starts and ends given by two conditions that are convex is a rectangle `[x₁,x₂] × [z₁,z₂]` -/
theorem box {X Z : ℤ → Prop} {l m n : ℤ} (hX : ∀ x, X x → l ≤ x ∧ x < m) (hZ : ∀ z, Z z → m ≤ z ∧ z ≤ n) (cX : ∀ u v w, X u → X w → u ≤ v → v ≤ w → X v)
    (cZ : ∀ u v w, Z u → Z w → u ≤ v → v ≤ w → Z v) {q : ℤ × ℤ} (h1 : X q.1) (h2 : Z q.2) :
    ∃ x₁ x₂ z₁ z₂, x₁ ≤ x₂ ∧ x₂ < m ∧ m ≤ z₁ ∧ z₁ ≤ z₂ ∧ (∀ x, X x ↔ x₁ ≤ x ∧ x ≤ x₂) ∧ ∀ z, Z z ↔ z₁ ≤ z ∧ z ≤ z₂ := by
  have side : ∀ (Y : ℤ → Prop) (l n y : ℤ), (∀ x, Y x → l ≤ x ∧ x ≤ n) → (∀ u v w, Y u → Y w → u ≤ v → v ≤ w → Y v) → Y y → ∃ x₁ x₂, x₁ ≤ x₂ ∧ Y x₁ ∧ Y x₂ ∧ ∀ x, Y x ↔ x₁ ≤ x ∧ x ≤ x₂ := by
    intro Y l n y bd cv hy
    have b1 : BddBelow {x | Y x} := ⟨l, fun x h => (bd x h).1⟩
    have b2 : BddAbove {x | Y x} := ⟨n, fun x h => (bd x h).2⟩
    have m1 : Y (sInf {x | Y x}) := Int.csInf_mem ⟨y, hy⟩ b1
    have m2 : Y (sSup {x | Y x}) := Int.csSup_mem ⟨y, hy⟩ b2
    exact ⟨_, _, csInf_le b1 m2, m1, m2, fun x => ⟨fun h => ⟨csInf_le b1 h, le_csSup b2 h⟩, fun h => cv _ x _ m1 m2 h.1 h.2⟩⟩
  obtain ⟨x₁, x₂, l1, p1, p2, e1⟩ := side X l (m - 1) q.1 (fun x h => by have := hX x h; omega) cX h1
  obtain ⟨z₁, z₂, l2, p3, p4, e2⟩ := side Z m n q.2 hZ cZ h2
  exact ⟨x₁, x₂, z₁, z₂, l1, (hX _ p2).2, (hZ _ p3).1, l2, e1, e2⟩

/-- **`lem:terms` (b)**: "For a low rectangle `Λ < 512V`. For a high one `Λ ≥ 256V` and" `eq:loss` "`T₀(x,z) ≥ Λ - (2/256) Λ` for all its pairs `(x,z)`", where "a rectangle has the starts `[x₁,x₂]` and the ends `[z₁,z₂]`"
and "`Λ = T₀(x₁,z₂)`". So first: low and high terms are such products, with `x₂ < z₁`. `T₀` counts chains of `P`, the points at birth. Difference: none (`eq:loss` is multiplied by `256`). -/
theorem _root_.RangeLIS.PaperText.lem_terms_b (hP : OnePer P) (hab : a ≤ b) (hV : 1 ≤ V) {k : TKind} {t : Set (ℤ × ℤ)} (h : Term P a b p V α β k t) (hk : k ≠ .leaf) :
    ∃ x₁ x₂ z₁ z₂, x₁ ≤ x₂ ∧ x₂ < z₁ ∧ z₁ ≤ z₂ ∧ t = {q | (x₁ ≤ q.1 ∧ q.1 ≤ x₂) ∧ z₁ ≤ q.2 ∧ q.2 ≤ z₂} ∧ (k = .low → tr P a b x₁ z₂ < 512 * V) ∧
      (k = .high → 256 * V ≤ tr P a b x₁ z₂ ∧ ∀ q ∈ t, 256 * tr P a b x₁ z₂ ≤ 256 * tr P a b q.1 q.2 + 2 * tr P a b x₁ z₂) := by
  have _ := hV
  induction h with
  | leaf => exact absurd rfl hk
  | left α β k t _ _ ih => exact ih hk
  | right α β k t _ _ ih => exact ih hk
  | low α β _ hne =>
    obtain ⟨q, ⟨q1, q2⟩, q3, q4⟩ := hne
    set μ := mid α β
    obtain ⟨x₁, x₂, z₁, z₂, l1, l2, l3, l4, e1, e2⟩ := box (X := fun x => (α ≤ x ∧ x < μ) ∧ tr P a b x μ < 256 * V) (Z := fun z => (μ ≤ z ∧ z ≤ β) ∧ tr P a b μ z < 256 * V)
      (fun x h => h.1) (fun z h => h.1) (fun u v w h1 h2 h3 h4 => ⟨⟨h1.1.1.trans h3, h4.trans_lt h2.1.2⟩, (tr_mono P a b h3 le_rfl).trans_lt h1.2⟩)
      (fun u v w h1 h2 h3 h4 => ⟨⟨h1.1.1.trans h3, h4.trans h2.1.2⟩, (tr_mono P a b le_rfl h4).trans_lt h2.2⟩) ⟨q1, q3⟩ ⟨q2, q4⟩
    refine ⟨x₁, x₂, z₁, z₂, l1, by omega, l4, ?_, fun _ => ?_, fun h => (by cases h)⟩
    · ext r
      exact ⟨fun h => ⟨(e1 r.1).1 ⟨h.1.1, h.2.1⟩, (e2 r.2).1 ⟨h.1.2, h.2.2⟩⟩, fun h => ⟨⟨((e1 r.1).2 h.1).1, ((e2 r.2).2 h.2).1⟩, ((e1 r.1).2 h.1).2, ((e2 r.2).2 h.2).2⟩⟩
    · have := ch_cut P a b x₁ μ z₂
      have := ((e1 x₁).2 ⟨le_rfl, l1⟩).2
      have := ((e2 z₂).2 ⟨l4, le_rfl⟩).2
      omega
  | high α β c q _ hq hn =>
    obtain ⟨⟨f₁, k₁⟩, f₂, k₂⟩ := c
    obtain ⟨⟨q1, q2⟩, q3, q4⟩ := hq
    set μ := mid α β
    dsimp only at q3 q4
    obtain ⟨x₁, x₂, z₁, z₂, l1, l2, l3, l4, e1, e2⟩ := box (X := fun x => (α ≤ x ∧ x < μ) ∧ Cls V f₁ k₁ (tr P a b x μ)) (Z := fun z => (μ ≤ z ∧ z ≤ β) ∧ Cls V f₂ k₂ (tr P a b μ z))
      (fun x h => h.1) (fun z h => h.1) (fun u v w h1 h2 h3 h4 => ⟨⟨h1.1.1.trans h3, h4.trans_lt h2.1.2⟩, h2.2.convex h1.2 (tr_mono P a b h4 le_rfl) (tr_mono P a b h3 le_rfl)⟩)
      (fun u v w h1 h2 h3 h4 => ⟨⟨h1.1.1.trans h3, h4.trans h2.1.2⟩, h1.2.convex h2.2 (tr_mono P a b le_rfl h3) (tr_mono P a b le_rfl h4)⟩) ⟨q1, q3⟩ ⟨q2, q4⟩
    have c1 := ((e1 x₁).2 ⟨le_rfl, l1⟩).2
    have c2 := ((e1 x₂).2 ⟨l1, le_rfl⟩).2
    have c3 := ((e2 z₁).2 ⟨le_rfl, l4⟩).2
    have c4 := ((e2 z₂).2 ⟨l4, le_rfl⟩).2
    -- "one of these two numbers is at least `256V`, and `Λ` is at least as large as each of them"
    have g1 : tr P a b x₁ μ ≤ tr P a b x₁ z₂ := tr_mono P a b le_rfl (l3.trans l4)
    have g2 : tr P a b μ z₂ ≤ tr P a b x₁ z₂ := tr_mono P a b (by omega) le_rfl
    have big : 256 * V ≤ tr P a b x₁ z₂ := by
      by_contra hc
      refine hn ⟨⟨q1, q2⟩, ?_, ?_⟩
      · have := c1.small.1 (by omega)
        exact q3.small.2 this
      · have := c4.small.1 (by omega)
        exact q4.small.2 this
    refine ⟨x₁, x₂, z₁, z₂, l1, by omega, l4, ?_, fun h => (by cases h), fun _ => ⟨big, fun r hr => ?_⟩⟩
    · ext r
      exact ⟨fun h => ⟨(e1 r.1).1 ⟨h.1.1, h.2.1⟩, (e2 r.2).1 ⟨h.1.2, h.2.2⟩⟩, fun h => ⟨⟨((e1 r.1).2 h.1).1, ((e2 r.2).2 h.2).1⟩, ((e1 r.1).2 h.1).2, ((e2 r.2).2 h.2).2⟩⟩
    · -- "By `eq:swap`" the two displayed inequalities
      have s1 := tr_monge hP hab (x := x₁) (x' := x₂) (z := μ) (z' := z₂) l1 l2.le (l3.trans l4)
      have s2 := tr_monge hP hab (x := x₂) (x' := μ) (z := z₁) (z' := z₂) l2.le l3 l4
      have r1 := (e1 r.1).1 ⟨hr.1.1, hr.2.1⟩
      have r2 := (e2 r.2).1 ⟨hr.1.2, hr.2.2⟩
      have m := tr_mono P a b r1.2 r2.1
      obtain ⟨w1, w2⟩ := c1.close c2
      obtain ⟨w3, w4⟩ := c4.close c3
      omega

end E
end RangeLIS.PaperText
