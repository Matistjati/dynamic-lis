module

public import RangeLIS.BelowHalf.SizeSel

/-!
# The size of the numbers in a shared selector

**`Tree.In Y T`**: all sites, arguments and names in the tree `T` are between `-Y` and `Y`. `build_in`: `Tree.build` gives `Y + 2`, if the frame and the places of the runs are at most `Y`, for any
readers of the matrices. `short_in`, `legs_in`: the selectors of the terms of a piece.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Sel

open Steps WaveLIS Store
open RangeLIS.BelowHalf.Dual (first_near last_near)

variable {S : Src} {B : Frame} {Y : ℤ}

/-- Sites, switches (argument and name) and both halves. -/
def Tree.In (Y : ℤ) : Tree → Prop
  | .one l r => |l| ≤ Y ∧ |r| ≤ Y
  | .two l r sw p q => |l| ≤ Y ∧ |r| ≤ Y ∧ (∀ x ∈ sw, |x.1| ≤ Y ∧ |x.2| ≤ Y) ∧ p.In Y ∧ q.In Y

theorem Tree.In.ends : ∀ {T : Tree}, T.In Y → |T.lo| ≤ Y ∧ |T.hi| ≤ Y
  | .one _ _, h => h
  | .two _ _ _ _ _, h => ⟨h.1, h.2.1⟩

theorem runs_begin (g : ℤ → Steps ℤ) (hi : ℤ) (k : ℕ) : ∀ lo : ℤ, (hi + 1 - lo).toNat ≤ k → ∀ r ∈ (Store.runs g hi lo).val, lo ≤ r.1 ∧ r.1 ≤ hi := by
  induction k with
  | zero => intro lo hk r h; rw [Store.runs] at h; simp [show ¬ lo ≤ hi by omega] at h
  | succ k ih =>
    intro lo hk r h
    rw [Store.runs] at h
    by_cases hl : lo ≤ hi
    · simp only [hl, dite_true, val_bind, val_pure, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨le_rfl, hl⟩
      · have := ih _ (by omega) r h; omega
    · simp [hl] at h

/-- What is asked of the frame, and of the first arguments. -/
structure Frame.In (Y : ℤ) (S : Src) (B : Frame) : Prop where
  n0 : |B.n0| ≤ Y
  n1 : |B.n1| ≤ Y
  s0 : |B.s0| ≤ Y
  s1 : |B.s1| ≤ Y
  x1 : |B.x1| ≤ Y
  adm : ∀ z, |z| ≤ Y + 2 → |(S.adm z).val| ≤ Y + 2

theorem join_in (h : B.In Y S) {p q : Tree} (hp : p.In (Y + 2)) (hq : q.In (Y + 2)) : (Tree.join S B p q).val.In (Y + 2) := by
  obtain ⟨h0, h1, -, -, hx, ha⟩ := h
  have a := ha _ hq.ends.2
  simp only [Tree.join, val_bind, val_pure, val_traverseL, val_toArrayL]
  refine ⟨hp.ends.1, hq.ends.2, fun x hx' => ?_, hp, hq⟩
  simp only [List.mem_toArray, List.mem_map] at hx'
  obtain ⟨r, hr, rfl⟩ := hx'
  have b := runs_begin _ _ _ _ le_rfl r hr
  refine ⟨by dsimp only; rw [abs_le] at *; omega, ?_⟩
  have key : ∀ p p' : ℤ → Steps Bool, |(DynLIS.CubeBlock.K3.first B.n0 (DynLIS.CubeBlock.K3.last B.n0 B.n1 p).val p').val| ≤ Y + 2 := fun p p' => by
    have a := last_near p B.n0 B.n1; have b := first_near p' B.n0 (DynLIS.CubeBlock.K3.last B.n0 B.n1 p).val
    rw [abs_le] at *; omega
  exact key _ _

theorem make_in (h : B.In Y S) {R : Array ℤ} (hR : ∀ i, |R.getD i 0| ≤ Y + 1) (k : ℕ) : ∀ a b : ℕ, b - a ≤ k → (Tree.make S B R a b).val.In (Y + 2) := by
  induction k with
  | zero =>
    intro a b hk
    rw [Tree.make]
    simp only [show ¬ a < b by omega, ite_false, val_bind, val_pure]
    have := hR a; have := hR (b + 1)
    simp only [Tree.In, abs_le] at *; omega
  | succ k ih =>
    intro a b hk
    rw [Tree.make]
    by_cases hab : a < b
    · simp only [hab, ite_true, val_bind]
      exact join_in h (ih _ _ (by omega)) (ih _ _ (by omega))
    · simp only [hab, ite_false, val_bind, val_pure]
      have := hR a; have := hR (b + 1)
      simp only [Tree.In, abs_le] at *; omega

/-- **The tree over any runs.** -/
theorem build_in (h : B.In Y S) {es : List ℤ} (he : ∀ y ∈ es, |y| ≤ Y) : (Tree.build S B es).val.In (Y + 2) := by
  simp only [Tree.build, val_bind, val_appendL, val_toArrayL]
  refine make_in h (fun i => ?_) _ _ _ le_rfl
  have s0 := h.s0; have s1 := h.s1
  have y0 := (abs_nonneg _).trans s0
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  cases e : (B.s0 :: (es ++ [B.s1 + 1]))[i]? with
  | none => simp; omega
  | some x =>
    have m := List.mem_of_getElem? e
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at m
    simp only [Option.getD_some]
    rcases m with rfl | m | rfl
    · omega
    · exact (he x m).trans (by omega)
    · rw [abs_le] at *; omega

/-! ### The selectors of the terms -/

theorem edges_in (s0 s1 : ℤ) {Z : List Point} (hZ : ∀ z ∈ Z, |z.2| ≤ Y) : ∀ y ∈ (edges s0 s1 Z).val, |y| ≤ Y := by
  intro y hy
  simp only [edges, val_bind, val_filterL, val_lenL, val_ofPair, val_mapL, List.mem_map] at hy
  obtain ⟨z, h, rfl⟩ := hy
  exact hZ z (List.mem_of_mem_filter ((msort_perm _ _ _).mem_iff.1 h))

theorem upto_in (b : ℤ) (k : ℕ) : ∀ a : ℤ, (b + 1 - a).toNat ≤ k → ∀ y ∈ (upto b a).val, a ≤ y ∧ y ≤ b := by
  induction k with
  | zero => intro a hk y hy; rw [upto] at hy; simp [show ¬ a ≤ b by omega] at hy
  | succ k ih =>
    intro a hk y hy
    rw [upto] at hy
    simp only [val_bind, val_ite, val_pure] at hy
    split_ifs at hy with h
    · rcases List.mem_cons.1 hy with e | hy
      · omega
      · have := ih _ (by omega) y hy; omega
    · simp at hy

end RangeLIS.BelowHalf.Sel

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open RangeLIS.BelowHalf.Dual (first_near)

variable {σs σl : Type} {K : Inner σs σl} {q : Spot} {I : Ink} {t : Term} {Y : ℤ}

/-- A term with its names: at most `Y`. -/
structure Placeable (Y : ℤ) (q : Spot) (t : Term) : Prop where
  n0 : |q.n0| ≤ Y
  n1 : |q.n1| ≤ Y
  l : |t.l| ≤ Y
  h : |t.h| ≤ Y
  v : |t.v| ≤ Y
  w : |t.w| ≤ Y

/-- **The selector of a short term.** -/
theorem short_in (h : Placeable Y q t) (G : TermGeo σs σl) {Z : List Point} (hZ : ∀ z ∈ Z, |z.2| ≤ Y) : (buildShort (srcS K q I t G) (q.frame t) Z).val.In (Y + 2) := by
  simp only [buildShort, val_bind]
  refine build_in ⟨h.n0, h.n1, h.l, h.h, h.w, fun z hz => ?_⟩ (edges_in _ _ hZ)
  change |max t.v z| ≤ Y + 2
  exact abs_max_le_max_abs_abs.trans (max_le (h.v.trans (by omega)) hz)

/-- **Both selectors of a layer** with the marks `ps`. -/
theorem legs_in (h : Placeable Y q t) (G : TermGeo σs σl) (k : ℕ) {Z : List Point} (hZ : ∀ z ∈ Z, |z.2| ≤ Y) {ps : Array Point} (h1 : 1 ≤ Y) (hs : (ps.size : ℤ) ≤ Y) (hp : ∀ p ∈ ps, |p.2| ≤ Y) :
    let T := (buildLegs (srcL K q I t G k ps) (q.frame2 t ps.size) Z).val; T.one.In (Y + 2) ∧ T.two.In (Y + 2) := by
  have s : |(ps.size : ℤ) - 1| ≤ Y := by rw [abs_le]; omega
  simp only [buildLegs, Two.build, val_bind, val_pure]
  refine ⟨build_in ⟨h.n0, h.n1, h.l, h.h, s, fun z hz => ?_⟩ (edges_in _ _ hZ), build_in ⟨h.n0, h.n1, by change |(0 : ℤ)| ≤ Y; simp; omega, s, h.w, fun p _ => ?_⟩ fun y hy => ?_⟩
  · have key : ∀ p : ℤ → Steps Bool, |(DynLIS.CubeBlock.K3.first 0 ((ps.size : ℤ) - 1) p).val| ≤ Y + 2 := fun p => by
      have := first_near p 0 ((ps.size : ℤ) - 1); rw [abs_le]; omega
    exact key _
  · change |max t.v (ps.getD p.toNat (0, 0)).2| ≤ Y + 2
    have : |(ps.getD p.toNat (0, 0)).2| ≤ Y := by
      rw [Array.getD_eq_getD_getElem?]
      cases h : ps[p.toNat]? with
      | none => simp; omega
      | some x => exact hp x (Array.mem_of_getElem? h)
    exact abs_max_le_max_abs_abs.trans (max_le (h.v.trans (by omega)) (this.trans (by omega)))
  · have := upto_in _ _ _ le_rfl y hy
    change (0 : ℤ) + 1 ≤ y ∧ y ≤ (ps.size : ℤ) - 1 at this
    rw [abs_le]; omega

end RangeLIS.BelowHalf.Piece
