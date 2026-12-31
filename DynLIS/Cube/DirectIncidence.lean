module

public import DynLIS.Cube.DirectLayout

/-!
# Window incidences and probe witnesses

The closed threshold ranges touch at most three windows per scale at
any key, including either sentinel. Old points belong to at most two
scored ranges per scale. The resulting bounds hold for every draw.
-/

@[expose] public section

set_option autoImplicit false

namespace DirectLIS.Fixed

open WaveLIS Shared

abbrev closed (j : ℤ) (u : ℤ × ℤ) := u.1 ≤ j ∧ j ≤ u.2
abbrev scored (j : ℤ) (u : ℤ × ℤ) := u.1 < j ∧ j ≤ u.2

private theorem count_insert {α : Type} [DecidableEq α] (p : α → Prop) [DecidablePred p]
    (x : α) (test : Prop) [Decidable test] (U : Finset α) :
    ((insert x (if test then ∅ else U)).filter p).card ≤
      (if p x then 1 else 0) + (U.filter p).card := by
  have sub : (insert x (if test then ∅ else U)).filter p ⊆
      (if p x then {x} else ∅) ∪ U.filter p := by
    intro u m
    obtain ⟨fromSet,yes⟩ := Finset.mem_filter.mp m
    apply Finset.mem_union.mpr
    rcases Finset.mem_insert.mp fromSet with rfl | m
    · exact Or.inl (by simp [yes])
    · right
      split_ifs at m
      · contradiction
      exact Finset.mem_filter.mpr ⟨m,yes⟩
  apply ((Finset.card_le_card sub).trans (Finset.card_union_le _ _)).trans
  split_ifs <;> simp

variable {a b d l r j : ℤ} {cap T M : ℕ} {Y : Grid} {es : List ℤ} {H : ℤ → ℤ → ℕ}

theorem inside (h : Chunks H cap a b d es) :
    ∀ u ∈ adjacent a d es, a ≤ u.1 ∧ u.1 ≤ u.2 ∧ u.2 ≤ b := by
  induction h with
  | last le _ =>
    intro u m
    obtain rfl := Finset.mem_singleton.mp m
    exact ⟨le_rfl,le,le_rfl⟩
  | @next a b d e es ad _ _ tail ih =>
    intro u m
    rw [adjacent,Finset.mem_insert] at m
    rcases m with rfl | m
    · exact ⟨le_rfl,ad.le.trans tail.head.1,tail.head.2.1⟩
    split_ifs at m
    · contradiction
    obtain ⟨du,more⟩ := ih u m
    exact ⟨ad.le.trans du,more⟩

theorem closed_bound (h : Chunks H cap a b d es) (j : ℤ) :
    let n := ((adjacent a d es).filter (closed j)).card
    n ≤ 3 ∧ (j ≤ d → n ≤ 2) ∧ (j ≤ a → n ≤ 1) ∧ (j < a → n = 0) := by
  induction h with
  | @last a b _ _ =>
    have bound := Finset.card_filter_le ({(a,b)} : Finset (ℤ × ℤ)) (closed j)
    simp [adjacent,closed] at *
    omega
  | @next a b d e es ad _ _ _ ih =>
    have step := count_insert (closed j) (a,e) (es = []) (adjacent d e es)
    rw [adjacent]
    dsimp only [closed] at *
    split_ifs at step ⊢ <;> omega

theorem scored_bound (h : Chunks H cap a b d es) (j : ℤ) :
    let n := ((adjacent a d es).filter (scored j)).card
    n ≤ 2 ∧ (j ≤ d → n ≤ 1) ∧ (j ≤ a → n = 0) := by
  induction h with
  | @last a b _ _ =>
    have bound := Finset.card_filter_le ({(a,b)} : Finset (ℤ × ℤ)) (scored j)
    simp [adjacent,scored] at *
    omega
  | @next a b d e es ad _ _ _ ih =>
    have step := count_insert (scored j) (a,e) (es = []) (adjacent d e es)
    rw [adjacent]
    dsimp only [scored] at *
    split_ifs at step ⊢ <;> omega

end DirectLIS.Fixed
