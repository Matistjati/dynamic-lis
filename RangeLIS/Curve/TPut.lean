import RangeLIS.Curve.TAdd

/-!
# T5: one term of a partial life

**Paper:** `lem:dates`.

`collectT` lists the boxes inside the domain, a screen answers them, `putT` adds the answers with a sign and flags the boxes that are cut.  Both walk through the nodes that meet the domain: on each level at most four that are cut and at most as many others as there are boxes inside.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Mat)

variable {D : Box} {N : Mat}

theorem Box.Within.meets {b : Box} (hb : b.Proper) (h : b.Within D) : b.Meets D := by unfold Box.Within at h; unfold Box.Proper at hb; unfold Box.Meets; omega

/-- The boxes of the list inside `D`. -/
def insides (D : Box) (L : List Box) : List Box := L.filter fun b => decide (b.Within D)

theorem insides_far {T : Tree} (hT : T.Good) (h : ¬ T.box.Meets D) : insides D T.leaves = [] := by
  refine List.filter_eq_nil_iff.2 fun b hb => ?_
  have := hT.leaves_mem b hb
  simp only [decide_eq_true_eq]
  exact fun hw => h ((hw.meets this.1).up this.2)

theorem collectT_spec : ∀ (T : Tree), T.Good → ∀ R, (collectT D T R).val = insides D T.leaves ++ R ∧ (collectT D T R).cost = T.visits fun b => decide (b.Meets D)
  | .leaf b v, hT, R => by
    unfold collectT
    by_cases hw : b.Within D
    · have hm := hw.meets hT
      simp [insides, Tree.leaves, hw, hm, Tree.visits]
    · simp [insides, Tree.leaves, hw, Tree.visits]
  | .node h d l r, hT, R => by
    have hT' := hT
    obtain ⟨_, _, hl, hr⟩ := hT'
    obtain ⟨r1, r2⟩ := collectT_spec r hr R
    obtain ⟨l1, l2⟩ := collectT_spec l hl (collectT D r R).val
    unfold collectT
    by_cases hm : h.Meets D
    · rw [r1] at l1 l2
      simp only [hm, if_true, val_bind, cost_bind, cost_tick, r1, l1, l2, r2, Tree.visits, decide_true]
      refine ⟨by simp [insides, Tree.leaves], by omega⟩
    · simp only [hm, if_false, val_bind, cost_bind, cost_tick, Tree.visits, decide_false, val_pure, cost_pure]
      rw [insides_far hT hm]
      exact ⟨rfl, rfl⟩

theorem forall₂_split {α β : Type} {r : α → β → Prop} : ∀ (A B : List α) (S : List β), List.Forall₂ r (A ++ B) S → ∃ S₁ S₂, S = S₁ ++ S₂ ∧ List.Forall₂ r A S₁ ∧ List.Forall₂ r B S₂
  | [], B, S, h => ⟨[], S, rfl, .nil, h⟩
  | a :: A, B, S, h => by
    cases h with
    | cons h1 h2 =>
      obtain ⟨S₁, S₂, rfl, h3, h4⟩ := forall₂_split A B _ h2
      exact ⟨_ :: S₁, S₂, rfl, .cons h1 h3, h4⟩

theorem flags_append (E E' : List (Box × Option ℤ)) : flags (E ++ E') = flags E + flags E' := List.countP_append

theorem putT_spec (e : ℤ) : ∀ (T : Tree), T.Good → ∀ (a : ℤ) (R₁ R₂ : List (Option ℤ)), List.Forall₂ (Sure N) (insides D T.leaves) R₁ →
    (putT D e T (R₁ ++ R₂)).val.2 = R₂ ∧ (putT D e T (R₁ ++ R₂)).val.1.frame = T.frame ∧
    List.Forall₂ (Adds D (fun x j => e * N x j) fun _ => True) (T.ent a) ((putT D e T (R₁ ++ R₂)).val.1.ent a) ∧
    flags ((putT D e T (R₁ ++ R₂)).val.1.ent a) ≤ flags (T.ent a) + T.leaves.countP (fun b => decide (b.Straddles D)) + R₁.countP Option.isNone ∧
    (putT D e T (R₁ ++ R₂)).cost = T.visits fun b => decide (b.Meets D)
  | .leaf b v, hT, a, R₁, R₂, hR => by
    unfold putT
    by_cases hm : b.Meets D
    · by_cases hw : b.Within D
      · have hi : insides D (Tree.leaf b v).leaves = [b] := by simp [insides, Tree.leaves, hw]
        rw [hi] at hR
        obtain ⟨o, h1, rfl⟩ : ∃ o, Sure N b o ∧ R₁ = [o] := by
          cases hR with
          | cons h1 h2 => cases h2; exact ⟨_, h1, rfl⟩
        cases o with
        | none =>
          simp only [List.cons_append, List.nil_append, val_bind, cost_bind, cost_tick, hm, hw, not_true_eq_false, if_false, if_true, val_pure, cost_pure]
          refine ⟨trivial, by first | rfl | trivial, .cons ⟨rfl, Or.inr (Or.inl ⟨rfl, Or.inr trivial⟩)⟩ .nil, ?_, rfl⟩
          simp [Tree.ent, flags]
        | some c =>
          simp only [List.cons_append, List.nil_append, val_bind, cost_bind, cost_tick, hm, hw, not_true_eq_false, if_false, if_true, val_pure, cost_pure]
          refine ⟨trivial, by first | rfl | trivial, .cons ⟨rfl, Or.inr (Or.inr ⟨hw, e * c, ?_, ?_⟩)⟩ .nil, ?_, rfl⟩
          · intro c' hc x j hb hxj
            rw [Option.mem_def, Option.some.injEq] at hc; subst hc
            exact congrArg (e * ·) (h1 c rfl x j hb hxj)
          · simp only [Option.map_map]; congr 1; funext x; simp only [Function.comp]; ring
          · simp only [Tree.ent, flags, List.countP_singleton, Option.isNone_map]; omega
      · have hi : insides D (Tree.leaf b v).leaves = [] := by simp [insides, Tree.leaves, hw]
        rw [hi] at hR; cases hR
        simp only [List.nil_append, val_bind, cost_bind, cost_tick, hm, hw, not_true_eq_false, if_false, val_pure, cost_pure]
        refine ⟨trivial, by first | rfl | trivial, .cons ⟨rfl, Or.inr (Or.inl ⟨rfl, Or.inr trivial⟩)⟩ .nil, ?_, rfl⟩
        have hs : b.Straddles D := ⟨hm, hw⟩
        simp [Tree.ent, flags, Tree.leaves, hs]
    · have hw : ¬ b.Within D := fun hw => hm (hw.meets hT)
      have hi : insides D (Tree.leaf b v).leaves = [] := by simp [insides, Tree.leaves, hw]
      rw [hi] at hR; cases hR
      simp only [List.nil_append, val_bind, cost_bind, cost_tick, hm, not_false_eq_true, if_true, val_pure, cost_pure]
      exact ⟨trivial, by first | rfl | trivial, .cons ⟨rfl, Or.inl ⟨hm, rfl⟩⟩ .nil, by omega, rfl⟩
  | .node h d l r, hT, a, R₁, R₂, hR => by
    have hT' := hT
    obtain ⟨_, _, hl, hr⟩ := hT'
    by_cases hm : h.Meets D
    · have hi : insides D (Tree.node h d l r).leaves = insides D l.leaves ++ insides D r.leaves := by simp [insides, Tree.leaves]
      rw [hi] at hR
      obtain ⟨S₁, S₂, rfl, h1, h2⟩ := forall₂_split _ _ _ hR
      obtain ⟨l1, l2, l3, l4, l5⟩ := putT_spec e l hl (a + d) S₁ (S₂ ++ R₂) h1
      obtain ⟨r1, r2, r3, r4, r5⟩ := putT_spec e r hr (a + d) S₂ R₂ h2
      rw [List.append_assoc]
      unfold putT
      simp only [hm, if_true, val_bind, cost_bind, cost_tick, val_pure, cost_pure, l1, r1, l5, r5, Tree.visits, decide_true]
      refine ⟨trivial, by simp [Tree.frame, l2, r2], List.rel_append l3 r3, ?_, by omega⟩
      simp only [Tree.ent, flags_append, Tree.leaves, List.countP_append]
      omega
    · rw [insides_far hT hm] at hR; cases hR
      unfold putT
      simp only [List.nil_append, hm, if_false, val_bind, cost_bind, cost_tick, val_pure, cost_pure, Tree.visits, decide_false]
      exact ⟨trivial, by first | rfl | trivial, Adds.none _ fun p hp hc => hm (hc.up (hT.leaves_mem _ (Tree.ent_mem hp)).2), by omega, rfl⟩

/-! ### Counts on the tree -/

theorem countP_two {p q r : Box → Bool} (h : ∀ b, p b = true → q b = true ∨ r b = true) (L : List Box) : L.countP p ≤ L.countP q + L.countP r := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.countP_cons]
    have : (if p b = true then 1 else 0) ≤ (if q b = true then 1 else 0) + if r b = true then 1 else 0 := by
      by_cases hp : p b = true
      · rcases h b hp with h | h <;> simp [hp, h]
      · simp [hp]
    omega

/-- The walk of `collectT` and `putT`. -/
theorem walk_le {T : Tree} (hT : T.Good) {H : ℕ} (hH : T.height ≤ H) : (T.visits fun b => decide (b.Meets D)) ≤ 1 + 2 * (H * (4 + (insides D T.leaves).length)) := by
  refine T.visits_bound _ hH fun i => ?_
  refine (countP_two (q := fun b => decide (b.Straddles D)) (r := fun b => decide (b.Within D)) (fun b hb => ?_) _).trans (Nat.add_le_add (straddles_le D (hT.level_ordered i)) ?_)
  · simp only [decide_eq_true_eq] at hb ⊢
    by_cases hw : b.Within D
    · exact Or.inr hw
    · exact Or.inl ⟨hb, hw⟩
  · rw [insides, ← List.countP_eq_length_filter]
    exact hT.level_within D i

/-- The search of a full life with `c` events: "There are at most twice the preceding depth's failures to visit, plus the initial root." -/
theorem search_le {T : Tree} (hT : T.Good) {H c κ : ℕ} (hH : T.height ≤ H) {test : Box → Steps (Option ℤ)} (ht : ExactOn test D N κ)
    (hN : ∀ L : List Box, Ordered L → (∀ b ∈ L, b.Proper ∧ b.Within D) → ∀ p : Box → Bool, (∀ b ∈ L, p b = true → ¬ Flat N b) → L.countP p ≤ 2 * c) :
    T.visits (goes D test) ≤ 1 + 2 * (H * (4 + 2 * c)) := by
  refine T.visits_bound _ hH fun i => ?_
  refine (countP_two (q := fun b => decide (b.Straddles D)) (r := fun b => decide (b.Within D) && (test b).val.isNone) (fun b hb => ?_) _).trans (Nat.add_le_add (straddles_le D (hT.level_ordered i)) ?_)
  · simp only [goes, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hb ⊢
    by_cases hw : b.Within D
    · refine Or.inr ⟨hw, ?_⟩
      rcases hb.2 with h | h
      · exact absurd hw h
      · simpa using h
    · exact Or.inl ⟨hb.1, hw⟩
  · have e : (T.level i).countP (fun b => decide (b.Within D) && (test b).val.isNone) = (insides D (T.level i)).countP fun b => (test b).val.isNone := by
      rw [insides, List.countP_filter]; congr 1; funext b; rw [Bool.and_comm]
    rw [e]
    have hmem : ∀ b ∈ insides D (T.level i), b.Proper ∧ b.Within D := fun b hb => by
      rw [insides, List.mem_filter, decide_eq_true_eq] at hb; exact ⟨(hT.level_mem i b hb.1).1, hb.2⟩
    exact hN _ (List.Pairwise.filter _ (hT.level_ordered i)) hmem _ fun b hb hp => (ht b (hmem b hb).1 (hmem b hb).2).2.1 (by simpa using hp)

end RangeLIS.Curve
