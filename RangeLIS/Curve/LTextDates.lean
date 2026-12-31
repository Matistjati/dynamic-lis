import RangeLIS.Curve.LTextPaths

/-!
# The text word for word, §12: **`lem_exchange`** (lem:exchange) and **`thm_two_dates`** (thm:two-dates)

**Paper:** `lem:exchange`.

"Two dates, 1 and 2, are given, with the same cuts and the same feasible pairs."  Date 1 is `false`, date 2 is `true`; `σ τ f` are the scores.

| the text | here |
|---|---|
| "For a box we know the least paths from its first corner and from its last corner at both dates" | `lo τ`, `hi τ`; `Known` |
| "At date `τ` the two paths span an interval at each cut `f`; it is the *corridor*" | `[lo τ f, hi τ f]` |
| "the *corridor box* of the factor `f`" | `shade lo hi f τ` |
| "A function is constant on a box if it has one value at all feasible pairs of the box" | `FlatOn` |
| "two boxes *meet* if they have a feasible pair in common" | `Meets` |
| Certified,,, | `Certified` |
| "a high rectangle with the same pivots", (eq:offer), dense | `HighRect`, `HighRect.Good`, `HighRect.Dense` |
| `I < I'`, `I ∩ I' ≠ ∅` | `Relation` |

**More general than the text:** the factor of, need not be the transfer of a slab.  Used are only: all pairs of the rectangle are feasible, both legs are ordered scores, and (eq:offer).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open RangeLIS.BelowHalf.Meet (Mat Shape)

/-! ### Certified -/

/-- One layer of a high rectangle: the legs `A` and `C` at both dates, the pivots are numbered by increasing heights. -/
structure Legs where
  first : Shape
  second : Shape
  A : Bool → Mat
  C : Bool → Mat

/-- `p` has an offer for `(x, z)`. -/
def Legs.Offers (l : Legs) (x p z : ℤ) : Prop := l.first.Feas x p ∧ l.second.Feas p z

/-- `p` is a *contact* of `(x, z)` at the date `τ`: its offer is the score. -/
def Legs.Contact (l : Legs) (σ : Bool → Mat) (τ : Bool) (x z p : ℤ) : Prop := l.Offers x p z ∧ l.A τ x p + l.C τ p z = σ τ x z

/-- "The *first contact* of a pair in a layer is its least contact." -/
def Legs.First (l : Legs) (σ : Bool → Mat) (τ : Bool) (x z p : ℤ) : Prop := IsLeast {p | l.Contact σ τ x z p} p

/-- A high rectangle and its `Q` layers. -/
structure HighRect where
  box : Box
  Q : ℕ
  layer : Fin Q → Legs

/-- What is used of a high rectangle in the factor with the pairs `S` and the scores `σ`. -/
structure HighRect.Good (R : HighRect) (S : Shape) (σ : Bool → Mat) : Prop where
  full : ∀ x z, R.box.Has x z → S.Feas x z
  first : ∀ γ τ, Scored (R.layer γ).first ((R.layer γ).A τ)
  second : ∀ γ τ, Scored (R.layer γ).second ((R.layer γ).C τ)
  /-- (eq:offer) -/
  offer : ∀ γ τ x p z, R.box.Has x z → (R.layer γ).Offers x p z → (R.layer γ).A τ x p + (R.layer γ).C τ p z ≤ σ τ x z

/-- **Dense** at the date `τ`: "each of its pairs is hit by at least `(1-η)Q` of its `Q` layers". -/
def HighRect.Dense (R : HighRect) (σ : Bool → Mat) (η : ℝ) (τ : Bool) : Prop := ∀ x z, R.box.Has x z → (1 - η) * R.Q ≤ Nat.card {γ // ∃ p, (R.layer γ).Contact σ τ x z p}

/-- The three relations of two intervals. -/
inductive Relation
  | below
  | above
  | meet

/-- `I < I'`, `I' < I`, `I ∩ I' ≠ ∅`. -/
def Relation.Holds : Relation → ℤ × ℤ → ℤ × ℤ → Prop
  | .below, I, J => I.2 < J.1
  | .above, I, J => J.2 < I.1
  | .meet, I, J => ∃ p, (I.1 ≤ p ∧ p ≤ I.2) ∧ J.1 ≤ p ∧ p ≤ J.2

/-- "Two boxes *meet* if they have a feasible pair in common." -/
def Meets (S : Shape) (b b' : Box) : Prop := ∃ x z, S.Feas x z ∧ b.Has x z ∧ b'.Has x z

/-- `σ² - σ¹`. -/
def change (σ : Bool → Mat) : Mat := fun x z => σ true x z - σ false x z

/-- **A layer passes with the relation `r`**, for the corridor boxes `X`: it "has contacts for the four pairs at the ends of the corridors", `I τ` is "the interval between the two first contacts of date `τ`", "the changes of the first legs are constant on (entrance corridor of `τ`) × `I τ`, and those of the second legs on `I τ` × (exit corridor of `τ`)". -/
def PassesWith (l : Legs) (σ : Bool → Mat) (X : Bool → Box) (r : Relation) : Prop :=
  ∃ I : Bool → ℤ × ℤ, (∀ τ, l.First σ τ (X τ).r₁ (X τ).c₁ (I τ).1 ∧ l.First σ τ (X τ).r₂ (X τ).c₂ (I τ).2) ∧
    (∀ τ, FlatOn l.first.Feas (change l.A) ⟨(X τ).r₁, (X τ).r₂, (I τ).1, (I τ).2⟩ ∧ FlatOn l.second.Feas (change l.C) ⟨(I τ).1, (I τ).2, (X τ).c₁, (X τ).c₂⟩) ∧ r.Holds (I false) (I true)

/-- **The test of** for the corridor box `b`; `b'` is the other one.  It "lies in a high rectangle `[x₁,x₂] × [z₁,z₂]` which the other corridor box does not meet.  The functions (eq:border) are constant on the entrance and on the exit corridor." -/
def Border (S : Shape) (D : Mat) (b b' : Box) : Prop :=
  ∃ R : Box, (∀ x z, R.Has x z → S.Feas x z) ∧ (∀ x z, b.Has x z → R.Has x z) ∧ ¬ Meets S b' R ∧
    ((∃ c, ∀ x, b.r₁ ≤ x → x ≤ b.r₂ → D x R.c₁ = c) ∧ ∃ c, ∀ x, b.r₁ ≤ x → x ≤ b.r₂ → D x R.c₂ = c) ∧
    (∃ c, ∀ z, b.c₁ ≤ z → z ≤ b.c₂ → D R.r₁ z = c) ∧ ∃ c, ∀ z, b.c₁ ≤ z → z ≤ b.c₂ → D R.r₂ z = c

/-- **Certified** (def:certified), for one factor with its corridor boxes `X`. -/
inductive Certified (S : Shape) (σ : Bool → Mat) (η : ℝ) (X : Bool → Box) : Prop
  /-- "`σ² - σ¹` is constant on the corridor box of date 1, and constant on that of date 2." -/
  | plain : (∀ τ, FlatOn S.Feas (change σ) (X τ)) → Certified S σ η X
  /-- "Both corridor boxes lie in the same high rectangle with the same pivots, which is dense at both dates … At least `4ηQ + 1` layers pass this and have the same one of the three relations." -/
  | same (R : HighRect) (r : Relation) : R.Good S σ → (∀ τ x z, (X τ).Has x z → R.box.Has x z) → (∀ τ, R.Dense σ η τ) →
      4 * η * R.Q + 1 ≤ Nat.card {γ // PassesWith (R.layer γ) σ X r} → Certified S σ η X
  /-- "The corridor box of date `τ` lies in a high rectangle which the other corridor box does not meet …  For the other date `σ² - σ¹` is constant on the corridor box, or the same test holds with a high rectangle of its own." -/
  | border (τ : Bool) : Border S (change σ) (X τ) (X !τ) → FlatOn S.Feas (change σ) (X !τ) ∨ Border S (change σ) (X !τ) (X τ) → Certified S σ η X

/-! ### A certified factor gives the exchanges -/

variable {S : Shape} {σ : Bool → Mat} {η : ℝ} {X : Bool → Box}

theorem Border.side {D : Mat} {b b' : Box} (h : Border S D b b') : Side S.Feas D b b' := by
  obtain ⟨R, h1, h2, h3, ⟨h4, h5⟩, h6, h7⟩ := h
  exact Or.inr ⟨R, h1, fun x z h _ => h2 x z h, fun x z h h' h'' => h3 ⟨x, z, h', h, h''⟩, fun j hj => by rcases hj with rfl | rfl <;> assumption, fun j hj => by rcases hj with rfl | rfl <;> assumption⟩

/-- "Each of the two pairs is missed by at most `ηQ` layers at its date.  So one of the `4ηQ + 1` layers hits both." -/
theorem layer_for_both {Q : ℕ} {P H H' : Fin Q → Prop} (h : (1 - η) * Q ≤ Nat.card {γ // H γ}) (h' : (1 - η) * Q ≤ Nat.card {γ // H' γ}) (hP : 4 * η * Q + 1 ≤ Nat.card {γ // P γ}) : ∃ γ, P γ ∧ H γ ∧ H' γ := by
  classical
  by_contra hc
  push Not at hc
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at h h' hP
  have s : ({γ | P γ} : Finset (Fin Q)) ⊆ ({γ | ¬ H γ} : Finset (Fin Q)) ∪ ({γ | ¬ H' γ} : Finset (Fin Q)) := fun γ hγ => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hγ ⊢
    by_cases h1 : H γ
    · exact Or.inr (hc γ hγ h1)
    · exact Or.inl h1
  have c := (Finset.card_le_card s).trans (Finset.card_union_le _ _)
  have a := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin Q))) H
  have a' := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin Q))) H'
  rw [Finset.card_univ, Fintype.card_fin] at a a'
  have hq := Finset.card_filter_le (Finset.univ : Finset (Fin Q)) H
  rw [Finset.card_univ, Fintype.card_fin] at hq
  have c : (({γ | P γ} : Finset (Fin Q)).card : ℝ) ≤ ({γ | ¬ H γ} : Finset (Fin Q)).card + ({γ | ¬ H' γ} : Finset (Fin Q)).card := by exact_mod_cast c
  have a : (({γ | H γ} : Finset (Fin Q)).card : ℝ) + ({γ | ¬ H γ} : Finset (Fin Q)).card = Q := by exact_mod_cast a
  have a' : (({γ | H' γ} : Finset (Fin Q)).card : ℝ) + ({γ | ¬ H' γ} : Finset (Fin Q)).card = Q := by exact_mod_cast a'
  have hq : (({γ | H γ} : Finset (Fin Q)).card : ℝ) ≤ Q := by exact_mod_cast hq
  linarith

/-- Gives a layer for any two pairs at the two dates, with first contacts in the intervals `I τ`. -/
theorem layered_of_dense (ends : ∀ τ, Ends S.Feas (X τ)) {R : HighRect} {r : Relation} (g : R.Good S σ) (inR : ∀ τ x z, (X τ).Has x z → R.box.Has x z) (dense : ∀ τ, R.Dense σ η τ)
    (many : 4 * η * R.Q + 1 ≤ Nat.card {γ // PassesWith (R.layer γ) σ X r}) : ∃ m, Layered ⟨S.Feas, σ⟩ X m := by
  refine ⟨match r with | .below => .gt | .above => .lt | .meet => .eq, R.box, g.full, inR, fun a c b d hE => ?_⟩
  obtain ⟨γ, ⟨I, first, legs, rel⟩, h1, h2⟩ := layer_for_both (dense false a c (inR _ _ _ hE.old.1)) (dense true b d (inR _ _ _ hE.new.1)) many
  have gA := Scored.good (g.first γ); have gC := Scored.good (g.second γ)
  obtain ⟨l, hl⟩ : ∃ l : Layer, l = ⟨(R.layer γ).first.Feas, (R.layer γ).second.Feas, (R.layer γ).A, (R.layer γ).C⟩ := ⟨_, rfl⟩
  have fA : l.first.Fair := by rw [hl]; exact gA.fair
  have fC : l.last.Fair := by rw [hl]; exact gC.fair
  have offer : ∀ τ x p z, R.box.Has x z → l.FA x p → l.FC p z → l.A τ x p + l.C τ p z ≤ σ τ x z := by rw [hl]; exact fun τ x p z h1 h2 h3 => g.offer γ τ x p z h1 ⟨h2, h3⟩
  have e1 : ∀ τ, (X τ).Has (X τ).r₁ (X τ).c₁ := fun τ => ⟨⟨le_rfl, (ends τ).1.1⟩, le_rfl, (ends τ).1.2⟩
  have e2 : ∀ τ, (X τ).Has (X τ).r₂ (X τ).c₂ := fun τ => ⟨⟨(ends τ).1.1, le_rfl⟩, (ends τ).1.2, le_rfl⟩
  have low : ∀ τ, IsLeast {p | l.Hits ⟨S.Feas, σ⟩ τ (X τ).r₁ (X τ).c₁ p} (I τ).1 := by rw [hl]; exact fun τ => (first τ).1
  have high : ∀ τ, IsLeast {p | l.Hits ⟨S.Feas, σ⟩ τ (X τ).r₂ (X τ).c₂ p} (I τ).2 := by rw [hl]; exact fun τ => (first τ).2
  have mid : ∀ τ x z, (X τ).Has x z → (∃ p, (R.layer γ).Contact σ τ x z p) → ∃ p, ((I τ).1 ≤ p ∧ p ≤ (I τ).2) ∧ l.Hits ⟨S.Feas, σ⟩ τ x z p := fun τ x z hx ⟨p₀, hp₀⟩ => by
    obtain ⟨C, hC⟩ := gA.bounded
    obtain ⟨p, hp, least⟩ := Int.exists_least_of_bdd (P := fun p => (R.layer γ).Contact σ τ x z p) ⟨-C, fun p hp => (abs_le.1 (hC x p hp.1.1).2).1⟩ ⟨p₀, hp₀⟩
    have hp : l.Hits ⟨S.Feas, σ⟩ τ x z p := by rw [hl]; exact hp
    have least : IsLeast {p | l.Hits ⟨S.Feas, σ⟩ τ x z p} p := ⟨hp, by rw [hl]; exact fun q hq => least q hq⟩
    exact ⟨p, ⟨first_contacts fA fC (offer τ) (inR _ _ _ (e1 τ)) (inR _ _ _ hx) hx.1.1 hx.2.1 (low τ) hp, first_contacts fA fC (offer τ) (inR _ _ _ hx) (inR _ _ _ (e2 τ)) hx.1.2 hx.2.2 least (high τ).1⟩, hp⟩
  obtain ⟨p, hp⟩ := mid false a c hE.old.1 h1
  obtain ⟨p', hp'⟩ := mid true b d hE.new.1 h2
  have sle : ∀ τ, (I τ).1 ≤ (I τ).2 := fun τ => first_contacts fA fC (offer τ) (inR _ _ _ (e1 τ)) (inR _ _ _ (e2 τ)) (ends τ).1.1 (ends τ).1.2 (low τ) (high τ).1
  have legs' : ∀ τ, FlatOn l.first.F l.first.gain ⟨(X τ).r₁, (X τ).r₂, (I τ).1, (I τ).2⟩ ∧ FlatOn l.last.F l.last.gain ⟨(I τ).1, (I τ).2, (X τ).c₁, (X τ).c₂⟩ := by rw [hl]; exact legs
  refine ⟨l, fun τ e => if e then (I τ).2 else (I τ).1, p, p', ⟨fA, fC, ⟨fun τ => ⟨⟨(ends τ).1.1, sle τ⟩, (low τ).1.1.1, (high τ).1.1.1⟩, fun τ => Or.inl (legs' τ).1⟩,
    ⟨fun τ => ⟨⟨sle τ, (ends τ).1.2⟩, (low τ).1.1.2, (high τ).1.1.2⟩, fun τ => Or.inl (legs' τ).2⟩, ?_, offer⟩, hp, hp'⟩
  cases r with
  | below => exact rel
  | above => exact rel
  | meet => obtain ⟨u, hu, hu'⟩ := rel; exact ⟨hu'.1.trans hu.2, hu.1.trans hu'.2⟩

/-- **Every certified factor gives the exchanges.** -/
theorem link_of_certified (ends : ∀ τ, Ends S.Feas (X τ)) (h : Certified S σ η X) : ∃ m, Link ⟨S.Feas, σ⟩ X m := by
  cases h with
  | plain h => exact ⟨.eq, Or.inl ⟨rfl, ends, fun τ => Or.inl (h τ)⟩⟩
  | same R r h1 h2 h3 h4 => exact (layered_of_dense ends h1 h2 h3 h4).imp fun _ => Or.inr
  | border τ h1 h2 =>
    refine ⟨.eq, Or.inl ⟨rfl, ends, fun e => ?_⟩⟩
    rcases Bool.eq_or_eq_not e τ with rfl | rfl
    · exact h1.side
    · rw [Bool.not_not]; exact h2.elim Or.inl Border.side

end RangeLIS.Curve.Text
