module

public import RangeLIS.BelowHalf.SizeHighBirth

/-!
# The number of breakpoints at a node of a selector

A node of a selector (`Sel.Tree.two`) keeps an array of breakpoints. A search in it counts up to its length, so this length has to fit into a word. `SizeHighTree.lean` bounds the numbers in the array (`Tree.In`), not its length.

* `Tree.Thin N T`: at most `N` breakpoints at every node of `T`. `build_thin`: a new tree over coordinates up to `Y` has it with `N = 2 Y + 3`, since the breakpoints are different arguments (`runs_length`).
* `BirthThin N B`: all selectors of a term at its installation. `make_thin`, `installed_thin`: a new installation has it.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Sel

open Steps WaveLIS Store

variable {S : Src} {B : Frame} {Y : ℤ}

/-- At most `N` breakpoints at every node. -/
def Tree.Thin (N : ℤ) : Tree → Prop
  | .one _ _ => True
  | .two _ _ sw p q => (sw.size : ℤ) ≤ N ∧ p.Thin N ∧ q.Thin N

theorem runs_length (g : ℤ → Steps ℤ) (hi : ℤ) (k : ℕ) : ∀ lo : ℤ, (hi + 1 - lo).toNat ≤ k → (Store.runs g hi lo).val.length ≤ (hi + 1 - lo).toNat := by
  induction k with
  | zero => intro lo hk; rw [Store.runs]; simp [show ¬ lo ≤ hi by omega]
  | succ k ih =>
    intro lo hk
    rw [Store.runs]
    by_cases hl : lo ≤ hi
    · simp only [hl, dite_true, val_bind, val_pure, List.length_cons]
      refine (Nat.succ_le_succ (ih _ (by omega))).trans ?_
      omega
    · simp [hl]

theorem join_thin (h : B.In Y S) {p q : Tree} (hq : q.In (Y + 2)) (tp : p.Thin (2 * Y + 3)) (tq : q.Thin (2 * Y + 3)) : (Tree.join S B p q).val.Thin (2 * Y + 3) := by
  have a := abs_le.1 (h.adm _ hq.ends.2)
  have x := abs_le.1 h.x1
  simp only [Tree.join, val_bind, val_pure, val_traverseL, val_toArrayL]
  refine ⟨?_, tp, tq⟩
  have := runs_length (Tree.drop S p.lo q.hi) B.x1 _ (S.adm q.hi).val le_rfl
  rw [List.size_toArray, List.length_map]
  omega

theorem trees_thin (h : B.In Y S) {R : Array ℤ} (hR : ∀ i, |R.getD i 0| ≤ Y + 1) (k : ℕ) : ∀ a b : ℕ, b - a ≤ k → (Tree.make S B R a b).val.Thin (2 * Y + 3) := by
  induction k with
  | zero =>
    intro a b hk
    rw [Tree.make]
    simp only [show ¬ a < b by omega, ite_false, val_bind, val_pure]; trivial
  | succ k ih =>
    intro a b hk
    rw [Tree.make]
    by_cases hab : a < b
    · simp only [hab, ite_true, val_bind]
      exact join_thin h (make_in h hR _ _ _ le_rfl) (ih _ _ (by omega)) (ih _ _ (by omega))
    · simp only [hab, ite_false, val_bind, val_pure]; trivial

/-- **The tree over any runs.** -/
theorem build_thin (h : B.In Y S) {es : List ℤ} (he : ∀ y ∈ es, |y| ≤ Y) : (Tree.build S B es).val.Thin (2 * Y + 3) := by
  simp only [Tree.build, val_bind, val_appendL, val_toArrayL]
  refine trees_thin h (fun i => ?_) _ _ _ le_rfl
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

end RangeLIS.BelowHalf.Sel

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open RangeLIS.BelowHalf.Dual (first_near)

variable {σs σl : Type} {K : Inner σs σl} {q : Spot} {I : Ink} {t : Term} {Y : ℤ}

/-- **The selector of a short term.** -/
theorem short_thin (h : Placeable Y q t) (G : TermGeo σs σl) {Z : List Point} (hZ : ∀ z ∈ Z, |z.2| ≤ Y) : (buildShort (srcS K q I t G) (q.frame t) Z).val.Thin (2 * Y + 3) := by
  simp only [buildShort, val_bind]
  refine build_thin ⟨h.n0, h.n1, h.l, h.h, h.w, fun z hz => ?_⟩ (edges_in _ _ hZ)
  change |max t.v z| ≤ Y + 2
  exact abs_max_le_max_abs_abs.trans (max_le (h.v.trans (by omega)) hz)

/-- **Both selectors of a layer** with the marks `ps`. -/
theorem legs_thin (h : Placeable Y q t) (G : TermGeo σs σl) (k : ℕ) {Z : List Point} (hZ : ∀ z ∈ Z, |z.2| ≤ Y) {ps : Array Point} (h1 : 1 ≤ Y) (hs : (ps.size : ℤ) ≤ Y) (hp : ∀ p ∈ ps, |p.2| ≤ Y) :
    let T := (buildLegs (srcL K q I t G k ps) (q.frame2 t ps.size) Z).val; T.one.Thin (2 * Y + 3) ∧ T.two.Thin (2 * Y + 3) := by
  have s : |(ps.size : ℤ) - 1| ≤ Y := by rw [abs_le]; omega
  simp only [buildLegs, Two.build, val_bind, val_pure]
  refine ⟨build_thin ⟨h.n0, h.n1, h.l, h.h, s, fun z hz => ?_⟩ (edges_in _ _ hZ), build_thin ⟨h.n0, h.n1, by change |(0 : ℤ)| ≤ Y; simp; omega, s, h.w, fun p _ => ?_⟩ fun y hy => ?_⟩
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

/-- **The selectors of a term.** -/
structure BirthThin (N : ℤ) (B : Birth σs σl) : Prop where
  short : ∀ T, B.1 = .short T → T.Thin N
  high : ∀ Ls, B.1 = .high Ls → ∀ (k : ℕ) L, Ls.getD k none = some L → L.two.one.Thin N ∧ L.two.two.Thin N

/-- All terms of an installation. -/
def ShapeThin (N : ℤ) (s : Inst σs σl) : Prop := ∀ (i : ℤ) B, (s.birth.get i).val = some B → BirthThin N B

/-- **What is entered for one term.** -/
theorem make_thin (I : Ink) (d : ℕ) {e : Entry} (hY : 1 ≤ Y) (hq : Placeable Y q e.term) (hl : (e.pts.length : ℤ) ≤ Y) (hy : ∀ p ∈ e.pts, |p.1| ≤ Y ∧ |p.2| ≤ Y) :
    BirthThin (2 * Y + 3) (make K q I d e).val := by
  simp only [make, val_bind, val_ite]
  split_ifs
  · simp only [val_bind, val_pure]
    refine ⟨fun T h => by simp at h, fun Ls hL k L h => ?_⟩
    obtain rfl : _ = Ls := by injection hL
    have h := each_some h
    simp only [buildSel] at h
    split at h
    · simp at h
    · rename_i p l hp
      simp only [val_bind, val_pure, val_toArrayL, Option.some.injEq] at h
      subst h
      have mem : p :: l ∈ (layersS q.B q.ws e.pts).val.2 := by
        rw [Array.getD_eq_getD_getElem?] at hp
        simp only [val_toArrayL, List.getElem?_toArray] at hp
        cases h' : (layersS q.B q.ws e.pts).val.2[k]? with
        | none => rw [h'] at hp; simp at hp
        | some ps => rw [h'] at hp; obtain rfl : ps = p :: l := hp; exact List.mem_of_getElem? h'
      have len := layer_length q.B q.ws e.pts _ mem
      have size : ((p :: l).toArray.size : ℤ) ≤ Y := by rw [List.size_toArray]; omega
      have marks : ∀ x ∈ (p :: l).toArray, |x.1| ≤ Y ∧ |x.2| ≤ Y := fun x hx => hy x (layers_subset mem x (by simpa using hx))
      obtain ⟨a, b⟩ := legs_thin (K := K) (I := I) hq _ k (Z := e.pts) (fun z hz => (hy z hz).2) hY size fun x hx => (marks x hx).2
      exact ⟨a, b⟩
  · simp only [val_bind, val_pure]
    refine ⟨fun T h => ?_, fun Ls h => by simp at h⟩
    obtain rfl : _ = T := by injection h
    exact short_thin hq _ fun z hz => (hy z hz).2

/-- **A new installation**, at any spot with coordinates between `-H` and `H`. -/
theorem installed_thin {H : ℕ} (K : Inner σs σl) (q : Spot) (I : Ink) {Z : List Point} (ha : |q.a| ≤ H) (hb : |q.b| ≤ H) (hz : ∀ z ∈ Z, |z.1| ≤ 2 * H + 2 ∧ |z.2| ≤ H) (hl : Z.length ≤ 2 * H + 1)
    (h0 : |q.n0| ≤ 2 * H + 2) (h1 : |q.n1| ≤ 2 * H + 2) : ShapeThin (4 * H + 7) (Piece.build K q I Z).val.1 := by
  have a := abs_le.1 ha; have b := abs_le.1 hb
  obtain ⟨-, -, p⟩ := part_size (H := H) q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z (by omega) (by omega) fun z h => (hz z h).2
  have t : ∀ e ∈ (partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.1.entries, e.term.In (2 * H + 2) := fun e he => by
    obtain ⟨a, b, c, d⟩ := (p e he).1
    exact ⟨a.trans (by omega), b.trans (by omega), c.trans (by omega), d.trans (by omega)⟩
  have pt : ∀ e ∈ (partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.1.entries, ∀ x ∈ e.pts, |x.1| ≤ 2 * (H : ℤ) + 2 ∧ |x.2| ≤ 2 * (H : ℤ) + 2 := fun e he x hx => by
    obtain ⟨a, b⟩ := hz x ((p e he).2.1.subset hx); exact ⟨a, b.trans (by omega)⟩
  intro id B hB
  have hB : ((fillAll (make K q I q.ws.length) (partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.1
      (Table.start 0 ((partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.2 : ℤ)).val).val.get id).val = some B := hB
  rcases fillAll_from _ _ _ _ _ hB with ⟨e, he, rfl⟩ | h
  · obtain ⟨a, b, c, d⟩ := t e he
    have r := make_thin (K := K) I q.ws.length (by omega) ⟨h0, h1, a, b, c, d⟩ (by have := (p e he).2.1.length_le; omega) (pt e he)
    rwa [show 2 * (2 * (H : ℤ) + 2) + 3 = 4 * H + 7 by ring] at r
  · simp [Table.start, Table.get, Arr.look] at h

end RangeLIS.BelowHalf.Piece
