module

public import RangeLIS.BelowHalf.PieceVote
public import RangeLIS.BelowHalf.SizeSel

/-!
# The size of the numbers in a small piece: the terms of a name

What the installation must bound (`BirthSmall`, `Small`), and one event in one term (`weightTerm_size`, `repair_size`). For the names see `SizeName.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Store.Arr

open DynLIS.CubeBlock.K3 (mid)

/-- What can be read after a change was there before or is new. No invariant. -/
theorem look_put {α : Type} (j i : ℤ) (x y : α) : ∀ (d : ℕ) (a b : ℤ) (t : Arr α), (look j (put i x d a b t).val a b).val = some y → y = x ∨ (look j t a b).val = some y
  | 0, a, b, t, h => by
    left; simpa [put, look, eq_comm] using h
  | d + 1, a, b, t, h => by
    have hl : ∀ j, (look j t.left a (mid a b)).val = some y → j < mid a b → (look j t a b).val = some y := fun j h hj => by
      cases t <;> simp_all [look, left]
    have hr : ∀ j, (look j t.right (mid a b) b).val = some y → ¬ j < mid a b → (look j t a b).val = some y := fun j h hj => by
      cases t <;> simp_all [look, right]
    simp only [put, Steps.val_bind, Steps.val_ite, Steps.val_pure] at h
    split_ifs at h with h1
    all_goals
      simp only [look, Steps.val_bind, Steps.val_ite] at h
      split_ifs at h with h2
    · exact (look_put j i x y d _ _ _ h).imp id fun h => hl j h h2
    · exact .inr (hr j h h2)
    · exact .inr (hl j h h2)
    · exact (look_put j i x y d _ _ _ h).imp id fun h => hr j h h2

end RangeLIS.BelowHalf.Store.Arr

namespace RangeLIS.BelowHalf.Piece

open Steps Store Sel
open Dual (first_near)

variable {σs σl : Type} {K : Inner σs σl} {q : Spot} {I : Ink} {s : Inst σs σl} {W M₀ X : ℤ} {k : ℕ}

/-! ### What is bounded at the installation -/

/-- First and last column of a term. -/
def _root_.RangeLIS.BelowHalf.Term.Near (X : ℤ) (t : Term) : Prop := 1 ≤ X ∧ -X ≤ t.v ∧ |t.w| ≤ X

/-- The data that a term has from the installation. -/
structure BirthSmall (K : Inner σs σl) (q : Spot) (B : Birth σs σl) (M₀ X : ℤ) : Prop where
  short : ∀ z x, |(B.2.eyeS K q z x).val| ≤ M₀
  one : ∀ k z x, |(B.2.eyeA K q k z x).val| ≤ M₀
  two : ∀ k z x, |(B.2.eyeB K q k z x).val| ≤ M₀
  marks : ∀ Ls, B.1 = .high Ls → ∀ (k : ℕ) L, Ls.getD k none = some L → (L.ps.size : ℤ) ≤ X

/-- Inputs, terms and partition. -/
structure Small (K : Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) (W M₀ X : ℤ) : Prop where
  wt : ∀ i z, |(I.wt i z).val| ≤ W
  birth : ∀ (id : ℕ) B, (s.birth.get id).val = some B → BirthSmall K q B M₀ X
  term : ∀ e ∈ s.p.entries, e.term.Near X

/-- The bound for all initial functions. -/
def cap (W M₀ X : ℤ) : ℤ := Seed.bound (W + M₀) M₀ X W

variable {t : Term} {B : Birth σs σl}

theorem ctxS_small (hI : ∀ i z, |(I.wt i z).val| ≤ W) (hB : BirthSmall K q B M₀ X) (ht : t.Near X) (T : Tree) : (ctxS K q I t B.2 T).S.Small (W + M₀) M₀ X := by
  have m0 := (abs_nonneg _).trans (hB.short 0 0)
  exact ⟨fun i z => (hI i z).trans (by omega), hB.short, fun z => ht.2.1.trans (le_max_left _ _)⟩

variable {L : LayerSt} {j : ℕ}

theorem ctxA_small (hI : ∀ i z, |(I.wt i z).val| ≤ W) (hB : BirthSmall K q B M₀ X) (ht : t.Near X) : (ctxA K q I t B.2 j L).S.Small W M₀ X := by
  refine ⟨hI, hB.one j, fun z => ?_⟩
  have x0 := ht.1
  have key : ∀ p : ℤ → Steps Bool, -X ≤ (DynLIS.CubeBlock.K3.first 0 ((L.ps.size : ℤ) - 1) p).val := fun p => by
    have := first_near p 0 ((L.ps.size : ℤ) - 1); omega
  exact key _

theorem ctxB_small (hI : ∀ i z, |(I.wt i z).val| ≤ W) (hB : BirthSmall K q B M₀ X) (ht : t.Near X) : (ctxB K q I t B.2 j L).S.Small (W + M₀) M₀ X :=
  src2_small (ctxA_small (L := L) hI hB ht) (hB.two j) fun z => by
    simp only [srcL, legSrc, val_bind, val_pure]; exact ht.2.1.trans (le_max_left _ _)

theorem _root_.RangeLIS.BelowHalf.Sel.Src.Small.up {S : Src} {W W' M₀ X : ℤ} (h : S.Small W M₀ X) (hW : W ≤ W') : S.Small W' M₀ X := ⟨fun i z => (h.F i z).trans hW, h.M, h.adm⟩

/-! ### Terms -/

/-- All cells of the term have had at most `k` events. -/
def TermName.After (C₀ c₀ : ℤ) (k : ℕ) : TermName → Prop
  | .short C => C.After C₀ c₀ k
  | .high Cs => ∀ (j : ℕ) C, Cs.getD j none = some C → C.1.After C₀ c₀ k ∧ C.2.After C₀ c₀ k

theorem TermName.After.mono {C₀ c₀ : ℤ} {k' : ℕ} (hk : k ≤ k') : ∀ {N : TermName}, N.After C₀ c₀ k → N.After C₀ c₀ k'
  | .short _, h => Cell.After.mono h hk
  | .high _, h => fun j C e => ⟨(h j C e).1.mono hk, (h j C e).2.mono hk⟩

theorem range_some {α : Type} {f : ℕ → Option α} {d j : ℕ} {x : α} (h : ((List.range d).map f).toArray.getD j none = some x) : f j = some x := by
  by_cases hj : j < d
  · simpa [Array.getD, hj] using h
  · simp [Array.getD, hj] at h

theorem each_some {α : Type} {f : ℕ → Steps (Option α)} {d j : ℕ} {x : α} (h : (each d f).val.getD j none = some x) : (f j).val = some x := by
  simp only [each, val_bind, val_toArrayL, val_eachFrom, Nat.zero_add] at h
  exact range_some (f := fun i => (f i).val) h

section
variable (hI : ∀ i z, |(I.wt i z).val| ≤ W) (hB : BirthSmall K q B M₀ X) (ht : t.Near X)
include hI hB ht

theorem makeTerm_size {i c : ℤ} (hc : |c| ≤ W) : ∀ N, (makeTerm K q I t B i c).val = some N → N.After (cap W M₀ X) W 0 := by
  intro N hN
  unfold makeTerm at hN
  split at hN
  · simp only [val_bind, val_pure, Option.map_eq_some_iff] at hN
    obtain ⟨C, h1, rfl⟩ := hN
    exact Cell.make_size hc C h1
  · simp only [val_bind, val_pure, Option.some.injEq] at hN
    subst hN
    intro j C e
    have e := each_some e
    unfold makeLayer at e
    split at e
    · simp at e
    · simp only [val_bind] at e
      split at e
      · rename_i h1 h2
        simp only [val_pure, Option.some.injEq] at e
        subst e
        exact ⟨Cell.make_size hc _ h1, Cell.make_size hc _ h2⟩
      · simp at e

theorem layers {Ls : Array (Option LayerSt)} (h : B.1 = .high Ls) (hL : Ls.getD j none = some L) : ((ctxA K q I t B.2 j L).S.Small (W + M₀) M₀ X ∧ |(ctxA K q I t B.2 j L).B.x1| ≤ X) ∧
    (ctxB K q I t B.2 j L).S.Small (W + M₀) M₀ X ∧ |(ctxB K q I t B.2 j L).B.x1| ≤ X := by
  have m0 := (abs_nonneg _).trans (hB.short 0 0)
  have x0 := ht.1
  have m := hB.marks Ls h j L hL
  refine ⟨⟨(ctxA_small hI hB ht).up (by omega), ?_⟩, ctxB_small hI hB ht, ht.2.2⟩
  change |(L.ps.size : ℤ) - 1| ≤ X
  rw [abs_le]; omega

theorem weightTerm_size (G : TermGeo σs σl) {N : TermName} (hN : N.After (cap W M₀ X) W k) (up : Bool) (c d : ℤ) :
    (weightTerm K q I t B G N up c d).val.After (cap W M₀ X) W (k + 1) := by
  unfold weightTerm
  split
  · exact Cell.weight_size (ctxS_small hI hB ht _) ht.2.2 hN _ _ _ _
  · rename_i Ls Cs hL
    intro j C e
    have e := each_some e
    unfold weightLayer at e
    split at e
    · rename_i L D h1 h2
      simp only [val_bind, val_pure, Option.some.injEq] at e
      subst e
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := layers hI hB ht hL h1
      exact ⟨Cell.weight_size a1 a2 (hN j _ h2).1 _ _ _ _, Cell.weight_size b1 b2 (hN j _ h2).2 _ _ _ _⟩
    · simp at e
  · exact hN.mono (Nat.le_succ k)

theorem repair_size (G G' : TermGeo σs σl) {N : TermName} (hN : N.After (cap W M₀ X) W k) (up : Bool) (D : TermEdit) :
    (repair K q I t B G G' N up D).val.1.After (cap W M₀ X) W (k + 1) := by
  unfold repair
  split
  · exact Cell.matrix_size (ctxS_small hI hB ht _) ht.2.2 hN _ _ _ _
  · rename_i Ls Cs Ds hL
    intro j C e
    simp only [val_bind, val_pure, val_mapL, val_toArrayL, val_eachFrom, List.map_map, Nat.zero_add] at e
    have e := range_some e
    simp only [Function.comp_apply] at e
    unfold editLayer at e
    split at e
    · rename_i L C₀ D h1 h2 h3
      simp only [val_bind, val_pure, Option.some.injEq] at e
      subst e
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := layers hI hB ht hL h1
      exact ⟨Cell.matrix_size a1 a2 (hN j _ h2).1 _ _ _ _, Cell.weight_size b1 b2 (hN j _ h2).2 _ _ _ _⟩
    · rename_i L C₀ D h1 h2 h3
      simp only [val_bind, val_pure, Option.some.injEq] at e
      subst e
      obtain ⟨-, b1, b2⟩ := layers hI hB ht hL h1
      exact ⟨(hN j _ h2).1.mono (Nat.le_succ k), Cell.matrix_size b1 b2 (hN j _ h2).2 _ _ _ _⟩
    · simp only [val_bind, val_pure] at e
      exact ⟨(hN j _ e).1.mono (Nat.le_succ k), (hN j _ e).2.mono (Nat.le_succ k)⟩
  · exact hN.mono (Nat.le_succ k)

end

end RangeLIS.BelowHalf.Piece
