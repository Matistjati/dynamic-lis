import RangeLIS.PaperText.ATransfer

set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Section 2 of paper 1: `lem:winners`, `lem:interval`, and the remarks before them

All proofs are new and are those of the text. The definitions are in `ADefsRows.lean`.
-/

namespace RangeLIS.PaperText

variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] {F : ι → κ → Prop} {σ : ι → κ → ℤ} {ω : ι → ℤ}

/-- The first observation in the proof of `lem:winners`: "Let `j < j'`, let `i'` be best at `j` and `i` best at `j'`, and
`i < i'`. By (eq:crossing) and optimality, `i` is also best at `j` and `i'` at `j'`." -/
theorem winners_swap (hc : Crossing F σ) {i i' : ι} {j j' : κ} (hj : j < j') (hi : i < i') (h1 : IsBest F σ ω j i')
    (h2 : IsBest F σ ω j' i) : IsBest F σ ω j i ∧ IsBest F σ ω j' i' := by
  obtain ⟨f1, f2⟩ := hc.feas i i' j j' hi hj h2.1 h1.1
  have e := hc.ineq i i' j j' hi hj h2.1 h1.1
  have e1 := h1.2 i f1
  have e2 := h2.2 i' f2
  exact ⟨⟨f1, fun r hr => (h1.2 r hr).trans (by omega)⟩, f2, fun r hr => (h2.2 r hr).trans (by omega)⟩

/-- **`lem:winners`** (Section "Common preliminaries"). "The least best row and the greatest best row do not decrease with `j`. If
a row is best at two columns, then it is best at every column between them where it is feasible." The rows are a finite ordered
set, the columns an ordered set. Difference: none; the least and the greatest best row exist where a row is feasible
(`exists_least_best`, `exists_greatest_best`). -/
theorem lem_winners [Finite ι] (hc : Crossing F σ) (ω : ι → ℤ) :
    (∀ j j' i i', j ≤ j' → IsLeast {i | IsBest F σ ω j i} i → IsLeast {i | IsBest F σ ω j' i} i' → i ≤ i') ∧
    (∀ j j' i i', j ≤ j' → IsGreatest {i | IsBest F σ ω j i} i → IsGreatest {i | IsBest F σ ω j' i} i' → i ≤ i') ∧
    (∀ i j₁ j j₂, j₁ ≤ j → j ≤ j₂ → IsBest F σ ω j₁ i → IsBest F σ ω j₂ i → F i j → IsBest F σ ω j i) := by
  refine ⟨fun j j' i i' hj h h' => ?_, fun j j' i i' hj h h' => ?_, fun p j₁ j j₂ h1 h2 hp hp' hf => ?_⟩
  · rcases hj.eq_or_lt with rfl | hj
    · exact h.2 h'.1
    · by_contra hn
      exact hn (h.2 (winners_swap hc hj (not_le.1 hn) h.1 h'.1).1)
  · rcases hj.eq_or_lt with rfl | hj
    · exact h'.2 h.1
    · by_contra hn
      exact hn (h'.2 (winners_swap hc hj (not_le.1 hn) h.1 h'.1).2)
  · obtain ⟨i, hi⟩ := exists_isBest (σ := σ) (ω := ω) ⟨p, hf⟩
    rcases h1.eq_or_lt with rfl | h1
    · exact hp
    rcases h2.eq_or_lt with rfl | h2
    · exact hp'
    rcases lt_trichotomy i p with h | rfl | h
    · exact (winners_swap hc h1 h hp hi).2
    · exact hi
    · exact (winners_swap hc h2 h hi hp').1

/-- "By the Monge property, (eq:crossing) holds for the score `T(x,z)` of a transfer, with the pairs `x ≤ z` as the feasible
ones, if the rows are starts and the columns are ends". -/
theorem crossing_transfer (w : List ℕ) (hw : IsWord w) :
    Crossing (fun x z : ℕ => x ≤ z) fun x z => (transfer w x z : ℤ) :=
  ⟨fun _ _ _ _ h1 h2 h3 h4 => ⟨h1.le.trans h4, h4.trans h2.le⟩, fun _ _ _ _ h1 h2 h3 h4 => by
    exact_mod_cast lem_transfer_c w hw _ _ _ _ h1.le h4 h2.le⟩

/-- "and also if the rows are ends and the columns are starts". -/
theorem crossing_transfer' (w : List ℕ) (hw : IsWord w) :
    Crossing (fun z x : ℕ => x ≤ z) fun z x => (transfer w x z : ℤ) :=
  ⟨fun _ _ _ _ h1 h2 h3 h4 => ⟨h2.le.trans h3, h3.trans h1.le⟩, fun _ _ _ _ h1 h2 h3 h4 => by
    have := lem_transfer_c w hw _ _ _ _ h2.le h3 h1.le
    omega⟩

/-- "Weights do not matter in (eq:crossing)." -/
theorem crossing_weight (hc : Crossing F σ) (ω : ι → ℤ) : Crossing F fun i j => ω i + σ i j :=
  ⟨hc.feas, fun i i' j j' h1 h2 h3 h4 => by have := hc.ineq i i' j j' h1 h2 h3 h4; omega⟩

/-- "If the rows are divided into groups of consecutive rows, and a group gets the largest value of its rows, then (eq:crossing)
holds for the groups as well." `gr` gives the group of a row; that the groups are consecutive means that `gr` is monotone. A
group is feasible at `j` if one of its rows is. -/
theorem crossing_groups [Finite ι] {γ : Type*} [LinearOrder γ] (hc : Crossing F σ) (ω : ι → ℤ) (gr : ι → γ)
    (hg : Monotone gr) :
    Crossing (fun G j => ∃ i, gr i = G ∧ F i j) fun G j => maxAt (fun i j => gr i = G ∧ F i j) σ ω j := by
  have key : ∀ G G' j j', G < G' → j < j' → (∃ i, gr i = G ∧ F i j') → (∃ i, gr i = G' ∧ F i j) →
      ∃ i i', i < i' ∧ IsBest (fun i j => gr i = G ∧ F i j) σ ω j' i ∧
        IsBest (fun i j => gr i = G' ∧ F i j) σ ω j i' := by
    intro G G' j j' h1 _ h3 h4
    obtain ⟨i, hi⟩ := exists_isBest (F := fun i j => gr i = G ∧ F i j) (σ := σ) (ω := ω) h3
    obtain ⟨i', hi'⟩ := exists_isBest (F := fun i j => gr i = G' ∧ F i j) (σ := σ) (ω := ω) h4
    refine ⟨i, i', ?_, hi, hi'⟩
    by_contra hn
    have := hg (not_lt.1 hn)
    rw [hi.1.1, hi'.1.1] at this
    exact absurd h1 (not_lt.2 this)
  constructor
  · intro G G' j j' h1 h2 h3 h4
    obtain ⟨i, i', h, hi, hi'⟩ := key G G' j j' h1 h2 h3 h4
    obtain ⟨f1, f2⟩ := hc.feas i i' j j' h h2 hi.1.2 hi'.1.2
    exact ⟨⟨i, hi.1.1, f1⟩, i', hi'.1.1, f2⟩
  · intro G G' j j' h1 h2 h3 h4
    obtain ⟨i, i', h, hi, hi'⟩ := key G G' j j' h1 h2 h3 h4
    obtain ⟨f1, f2⟩ := hc.feas i i' j j' h h2 hi.1.2 hi'.1.2
    have e := hc.ineq i i' j j' h h2 hi.1.2 hi'.1.2
    have e1 := (maxAt_isGreatest (F := fun i j => gr i = G ∧ F i j) (σ := σ) (ω := ω) (j := j) ⟨i, hi.1.1, f1⟩).2
      ⟨i, ⟨hi.1.1, f1⟩, rfl⟩
    have e2 := (maxAt_isGreatest (F := fun i j => gr i = G' ∧ F i j) (σ := σ) (ω := ω) (j := j') ⟨i', hi'.1.1, f2⟩).2
      ⟨i', ⟨hi'.1.1, f2⟩, rfl⟩
    rw [hi.maxAt_eq, hi'.maxAt_eq]
    omega

/-- "Clearly `g ≤ g⁺ ≤ g + 1`", and `g⁺ = g` if a new best row lies outside of the interval. -/
theorem interval_step [Finite ι] {a b : ι} {j : κ} (hf : ∃ i, F i j) :
    maxAt F σ ω j ≤ maxAt F σ (bump a b ω) j ∧ maxAt F σ (bump a b ω) j ≤ maxAt F σ ω j + 1 := by
  have hb : ∀ i, ω i ≤ bump a b ω i ∧ bump a b ω i ≤ ω i + 1 := fun i => by unfold bump; split_ifs <;> omega
  obtain ⟨i, hi⟩ := exists_isBest (σ := σ) (ω := ω) hf
  obtain ⟨i', hi'⟩ := exists_isBest (σ := σ) (ω := bump a b ω) hf
  rw [hi.maxAt_eq, hi'.maxAt_eq]
  have h1 := hi'.2 i hi.1
  have h2 := hi.2 i' hi'.1
  have h3 := hb i
  have h4 := hb i'
  omega

/-- **`lem:interval`** (Section "Common preliminaries"). "Let the weights of the rows in an interval `I` increase by `1`, and let
`g⁺` be the new maxima. Then `g⁺(j) - g(j) ∈ {0,1}`, and it is `1` if and only if all best rows at `j` for the *new* weights
lie in `I`. The columns where `g` increases form an interval: "the least best row is `≥ min I`" holds from some column on, and
"the greatest best row is `≤ max I`" up to some column." Here `I = [a, b]`, so `a = min I` and `b = max I`.
Difference: `g(j)` exists only where some row is feasible. So the "interval" is one among these columns; the text does not say
this. -/
theorem lem_interval [Finite ι] (hc : Crossing F σ) (ω : ι → ℤ) (a b : ι) (hab : a ≤ b) :
    (∀ j, (∃ i, F i j) →
      (maxAt F σ (bump a b ω) j - maxAt F σ ω j = 0 ∨ maxAt F σ (bump a b ω) j - maxAt F σ ω j = 1) ∧
      (maxAt F σ (bump a b ω) j - maxAt F σ ω j = 1 ↔ ∀ i, IsBest F σ (bump a b ω) j i → a ≤ i ∧ i ≤ b)) ∧
    (∀ j₁ j j₂, j₁ ≤ j → j ≤ j₂ → (∃ i, F i j₁) → (∃ i, F i j) → (∃ i, F i j₂) →
      maxAt F σ (bump a b ω) j₁ - maxAt F σ ω j₁ = 1 → maxAt F σ (bump a b ω) j₂ - maxAt F σ ω j₂ = 1 →
      maxAt F σ (bump a b ω) j - maxAt F σ ω j = 1) ∧
    (∀ j j' i i', j ≤ j' → IsLeast {i | IsBest F σ (bump a b ω) j i} i →
      IsLeast {i | IsBest F σ (bump a b ω) j' i} i' → a ≤ i → a ≤ i') ∧
    (∀ j j' i i', j ≤ j' → IsGreatest {i | IsBest F σ (bump a b ω) j i} i →
      IsGreatest {i | IsBest F σ (bump a b ω) j' i} i' → i' ≤ b → i ≤ b) := by
  have hiff : ∀ j, (∃ i, F i j) → (maxAt F σ (bump a b ω) j - maxAt F σ ω j = 1 ↔
      ∀ i, IsBest F σ (bump a b ω) j i → a ≤ i ∧ i ≤ b) := by
    intro j hf
    constructor
    · intro h i hi
      by_contra hn
      have h1 := hi.maxAt_eq
      have h2 : bump a b ω i = ω i := by unfold bump; rw [ite_eq_right hn, add_zero]
      have h3 := (maxAt_isGreatest (σ := σ) (ω := ω) hf).2 ⟨i, hi.1, rfl⟩
      omega
    · intro h
      obtain ⟨i, hi⟩ := exists_isBest (σ := σ) (ω := ω) hf
      have h0 := interval_step (σ := σ) (ω := ω) (a := a) (b := b) hf
      by_contra hn
      have h1 : maxAt F σ (bump a b ω) j = maxAt F σ ω j := by omega
      rw [hi.maxAt_eq] at h1
      have h2 : ω i ≤ bump a b ω i := by unfold bump; split_ifs <;> omega
      have h3 := (maxAt_isGreatest (σ := σ) (ω := bump a b ω) hf).2
      have h4 : IsBest F σ (bump a b ω) j i :=
        ⟨hi.1, fun r hr => by have := h3 ⟨r, hr, rfl⟩; omega⟩
      have h5 := h4.maxAt_eq
      have h6 : bump a b ω i = ω i + 1 := by unfold bump; rw [ite_eq_left (h i h4)]
      omega
  have w := lem_winners hc (bump a b ω)
  refine ⟨fun j hf => ⟨?_, hiff j hf⟩, fun j₁ j j₂ h1 h2 f1 f f2 e1 e2 => ?_,
    fun j j' i i' hj h h' ha => ha.trans (w.1 j j' i i' hj h h'), fun j j' i i' hj h h' hb => (w.2.1 j j' i i' hj h h').trans hb⟩
  · have := interval_step (σ := σ) (ω := ω) (a := a) (b := b) hf
    omega
  · rw [hiff _ f1] at e1
    rw [hiff _ f2] at e2
    rw [hiff _ f]
    obtain ⟨l₁, hl₁⟩ := exists_least_best (σ := σ) (ω := bump a b ω) f1
    obtain ⟨l, hl⟩ := exists_least_best (σ := σ) (ω := bump a b ω) f
    obtain ⟨g₂, hg₂⟩ := exists_greatest_best (σ := σ) (ω := bump a b ω) f2
    obtain ⟨g, hg⟩ := exists_greatest_best (σ := σ) (ω := bump a b ω) f
    intro i hi
    exact ⟨((e1 l₁ hl₁.1).1.trans (w.1 _ _ _ _ h1 hl₁ hl)).trans (hl.2 hi),
      (hg.2 hi).trans ((w.2.1 _ _ _ _ h2 hg hg₂).trans (e2 g₂ hg₂.1).2)⟩

/-- The columns where `g` is defined and increases. -/
def IncCols (F : ι → κ → Prop) (σ : ι → κ → ℤ) (ω : ι → ℤ) (a b : ι) : Set κ :=
  {j | (∃ i, F i j) ∧ maxAt F σ (bump a b ω) j - maxAt F σ ω j = 1}

/-- The sentence "The columns where `g` increases form an interval" as it is printed, for finitely many rows and columns, is false: two rows, three columns, and the middle column has no feasible row. -/
theorem printed_false : ¬ ∀ (F : Fin 2 → Fin 3 → Prop) (σ : Fin 2 → Fin 3 → ℤ) (ω : Fin 2 → ℤ) (a b : Fin 2),
    Crossing F σ → a ≤ b → (IncCols F σ ω a b).OrdConnected := by
  intro h
  let F : Fin 2 → Fin 3 → Prop := fun i j => (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2)
  have hc : Crossing F fun _ _ => (0 : ℤ) := ⟨by decide, fun _ _ _ _ _ _ _ _ => le_rfl⟩
  have key : ∀ j, (∃ i, F i j) → maxAt F (fun _ _ => 0) (bump 0 1 fun _ => 0) j - maxAt F (fun _ _ => 0) (fun _ => 0) j = 1 :=
    fun j hj => ((lem_interval hc (fun _ => 0) 0 1 (by decide)).1 j hj).2.2 fun i _ => ⟨Fin.zero_le _, Fin.le_last i⟩
  have h1 := (h F (fun _ _ => 0) (fun _ => 0) 0 1 hc (by decide)).out (x := 0) ⟨⟨0, by decide⟩, key _ ⟨0, by decide⟩⟩ (y := 2)
    ⟨⟨1, by decide⟩, key _ ⟨1, by decide⟩⟩ (show (1 : Fin 3) ∈ Set.Icc 0 2 by decide)
  exact absurd h1.1 (by decide)

/-- The printed sentence is true if the columns with a feasible row form an interval; so it is in all uses in the text. -/
theorem printed_true [Finite ι] {F : ι → κ → Prop} {σ : ι → κ → ℤ} (ω : ι → ℤ) (a b : ι) (hc : Crossing F σ) (hab : a ≤ b)
    (hF : {j | ∃ i, F i j}.OrdConnected) : (IncCols F σ ω a b).OrdConnected :=
  ⟨fun x hx y hy j hj => ⟨hF.out hx.1 hy.1 hj,
    (lem_interval hc ω a b hab).2.1 x j y hj.1 hj.2 hx.1 (hF.out hx.1 hy.1 hj) hy.1 hx.2 hy.2⟩⟩

/-- Condition (eq:crossing) allows a column without a feasible row between two columns with one: rows `0`, `1`, columns
`0, 1, 2`, and only `(0, 0)` and `(1, 2)` feasible. There `g` increases at the columns `0` and `2` if both weights increase, and
`g(1)` does not exist. -/
theorem crossing_gap : Crossing (fun i j : ℕ => (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2)) fun _ _ => (0 : ℤ) :=
  ⟨fun _ _ _ _ h1 h2 h3 h4 => by omega, fun _ _ _ _ _ _ _ _ => le_rfl⟩

end RangeLIS.PaperText
