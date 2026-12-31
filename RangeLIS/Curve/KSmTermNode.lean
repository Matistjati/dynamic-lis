import RangeLIS.Curve.DoorState
import RangeLIS.Curve.ANum

/-!
# The small tool: few high terms at one node of the tree of H

**Paper:** `lem:small`, `lem:small-lists`.

A high term crosses the middle of the deepest dyadic node that contains its span (`node_mid`); and at most `Site.fan` terms of a triangle cross one height (`cross_few`, from `TreeFacts.mass` with a single point).  The interval of the triangle need not be a node of the tree.

**`node_few`**: the clause of `SmallOk` about `nodeOf`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price)
open RangeLIS.BelowHalf (band)
open RangeLIS.BelowHalf.Piece (Keep)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Few (quadAt)
open Ind.Comp (nodeOf)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS : Price} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ v : ℕ}

/-- **A cell with two labels crosses the middle of its node.** -/
theorem node_mid {b : Box} (hb : b.r₁ < b.c₂) : ∀ (f k : ℕ) (l h : ℤ), l ≤ b.r₁ → b.c₂ ≤ h → h - l < 2 ^ f → b.r₁ ≤ half (nodeOf b f k l h).2.1 (nodeOf b f k l h).2.2 ∧ half (nodeOf b f k l h).2.1 (nodeOf b f k l h).2.2 < b.c₂
  | 0, k, l, h, h1, h2, h3 => by rw [pow_zero] at h3; omega
  | f + 1, k, l, h, h1, h2, h3 => by
    have m : half l h = (l + h) / 2 := rfl
    rw [pow_succ] at h3
    rw [nodeOf, if_pos (by omega)]
    by_cases a : b.c₂ ≤ half l h
    · rw [if_pos a]; exact node_mid hb f _ _ _ h1 a (by omega)
    · rw [if_neg a]
      by_cases c : half l h < b.r₁
      · rw [if_pos c]; exact node_mid hb f _ _ _ (by omega) h2 (by omega)
      · rw [if_neg c]; dsimp only; omega

/-- **The terms that cross a height.** -/
theorem cross_few (hG : Given q Z act s₀ v) (m : ℤ) : ((terms q (Z s₀)).filter fun e => decide (e.term.l ≤ m ∧ m < e.term.w)).length ≤ q.fan := by
  have h := (tree_facts hG).mass [((0 : ℤ), m + 1)]
  rw [List.length_singleton, Nat.mul_one] at h
  refine le_trans (le_of_eq ?_) h
  change _ = ((terms q (Z s₀)).map _).sum
  generalize terms q (Z s₀) = L
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [List.map_cons, List.sum_cons, ← ih, List.filter_cons]
    have : (band [((0 : ℤ), m + 1)] e.term.l e.term.w).length = if e.term.l ≤ m ∧ m < e.term.w then 1 else 0 := by
      unfold band
      rw [List.filter_cons]
      by_cases c : e.term.l ≤ m ∧ m < e.term.w
      · rw [if_pos (by simp only [decide_eq_true_eq]; omega), if_pos c]; rfl
      · rw [if_neg (by simp only [decide_eq_true_eq]; omega), if_neg c]; rfl
    rw [this]
    by_cases c : e.term.l ≤ m ∧ m < e.term.w
    · rw [if_pos (decide_eq_true c), if_pos c, List.length_cons]; omega
    · rw [if_neg (by simpa using c), if_neg c]; omega

theorem filter_rel {α β : Type} {R : α → β → Prop} {p : α → Bool} {p' : β → Bool} (h : ∀ a b, R a b → p' b = true → p a = true) : ∀ {A : List α} {B : List β}, List.Forall₂ R A B → (B.filter p').length ≤ (A.filter p).length
  | _, _, .nil => le_rfl
  | a :: A, b :: B, .cons r l => by
    have ih := filter_rel h l
    rw [List.filter_cons, List.filter_cons]
    by_cases c : p' b = true
    · rw [if_pos c, if_pos (h a b r c), List.length_cons, List.length_cons]; omega
    · rw [if_neg c]; split_ifs <;> (try rw [List.length_cons]) <;> omega

/-- **The list of `build`**, term by term. -/
theorem build_rel (hK : Quick K V PL PS) (hG : Given q Z act s₀ v) {p : Ind.Plot} (hq : siteAt p = q) (hZ : Z s₀ = p.pts) (hD : p.D = s₀) :
    List.Forall₂ (fun (e : Item) (b : Box × Small σs σl) => e ∈ terms q (Z s₀) ∧ b.1 = boxOf e.term ∧ (b.2.isLeft = true ↔ e.term.kind = .high)) (terms q (Z s₀)) (smallBuildT K p).val.2 := by
  obtain ⟨⟨-, -, len, F, -, st⟩, dom, -⟩ := st_start hK hG hq hZ hD
  rw [List.length_map] at len
  refine List.forall₂_iff_get.2 ⟨len.symm, fun n h1 h2 => ?_⟩
  set e := (terms q (Z s₀)).get ⟨n, h1⟩ with he
  have m : e ∈ terms q (Z s₀) := List.get_mem _ _
  have id : e.id = n := by
    have a := congrArg (fun L => L[n]?) (tree_facts hG).ids
    beta_reduce at a
    rw [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_range' h1, Option.map_some, Option.some_inj] at a
    change e.id = _ at a
    omega
  obtain ⟨x, -, x1, x2⟩ := st e m
  rw [id, List.getElem?_map, List.getElem?_eq_getElem h2, Option.map_some, Option.some_inj] at x1
  have d := congrArg (fun L => L[n]?) dom
  beta_reduce at d
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.map_some, Option.map_some, Option.some_inj] at d
  refine ⟨m, d, ?_⟩
  rw [List.get_eq_getElem, x1]
  cases x with
  | inl y => exact ⟨fun _ => x2.2.1, fun _ => rfl⟩
  | inr y => exact ⟨fun c => by simp at c, fun c => absurd c x2.2.1⟩

/-- **The clause `nodeOf` of `SmallOk`**, for a tree over the labels `d … e` with at least the labels of the triangle. -/
theorem node_few (hK : Quick K V PL PS) (hG : Given q Z act s₀ v) {p : Ind.Plot} (hq : siteAt p = q) (hZ : Z s₀ = p.pts) (hD : p.D = s₀) {d e : ℤ} {f : ℕ} (h1 : d ≤ q.d) (h2 : q.e ≤ e) (h3 : e - d < 2 ^ f) :
    let L := ((smallTool K).build p).val.2
    ∀ b₁ ∈ L, (L.filter fun b₂ => b₂.2.isLeft && decide (nodeOf b₂.1 f 0 d e = nodeOf b₁.1 f 0 d e)).length ≤ q.fan := by
  intro L b₁ _
  refine (filter_rel (p := fun x : Item => decide (x.term.l ≤ half (nodeOf b₁.1 f 0 d e).2.1 (nodeOf b₁.1 f 0 d e).2.2 ∧ half (nodeOf b₁.1 f 0 d e).2.1 (nodeOf b₁.1 f 0 d e).2.2 < x.term.w))
    (fun x b r c => ?_) (build_rel hK hG hq hZ hD)).trans (cross_few hG _)
  obtain ⟨m, b1, b2⟩ := r
  rw [Bool.and_eq_true, decide_eq_true_eq] at c
  have T := term_in hG m
  have cr := T.cross (by rw [b2.1 c.1]; decide)
  have k := node_mid (b := boxOf x.term) (show x.term.l < x.term.w by have := T.site; omega) f 0 d e (h1.trans T.labels.1) (T.labels.2.trans h2) h3
  rw [← b1, c.2] at k
  rw [b1] at k
  exact decide_eq_true k

end RangeLIS.Curve.Little
