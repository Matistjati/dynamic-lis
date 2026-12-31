module

public import RangeLIS.BelowHalf.RouteDefs

/-!
# The installations that occur in a family of routes

`SizeRoute.lean` counts changes. For that it has to know which installations a family orders: a bound for *all* frames and lists of points would be false. `Fits H F Z`: the frame `F` and the
points `Z` have coordinates between `-H` and `H`, and the columns increase; so there are at most `2 H + 1` points (`Fits.length`), and finitely many such pairs.

* `Fair H a b S`: the shelf `S` of the piece `[a, b]` has only heights between `-H` and `H`. **`Fair.list`**: then its list of points is as above. `Fair.put`, `fill_fair`: this stays so, for any
  columns.
* `cutsOf_bounds`: the cuts of a family increase and are at most `X`, for any arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS Store
open DynLIS.CubeBlock.K3 (mid mid_le)

/-- Columns increase and lie in `a … b`, heights in `-H … H`. -/
def InBox (H a b : ℤ) (Z : List Point) : Prop := Z.Pairwise (fun p q => p.1 < q.1) ∧ ∀ z ∈ Z, a ≤ z.1 ∧ z.1 ≤ b ∧ |z.2| ≤ H

/-- An installation on the frame `F` and the points `Z`. -/
def Fits (H : ℤ) (F : Frame) (Z : List Point) : Prop := -H ≤ F.x₀ ∧ F.x₁ ≤ H ∧ |F.a| ≤ H ∧ |F.b| ≤ H ∧ InBox H F.x₀ F.x₁ Z ∧ F.x₀ ≤ F.x₁

theorem InBox.length {H : ℤ} : ∀ {Z : List Point} {a b : ℤ}, InBox H a b Z → (Z.length : ℤ) ≤ max 0 (b - a + 1)
  | [], a, b, _ => by simp
  | z :: Z, a, b, ⟨h1, h2⟩ => by
    have hz := h2 z List.mem_cons_self
    have := InBox.length (H := H) (Z := Z) (a := z.1 + 1) (b := b) ⟨h1.of_cons, fun p hp => ⟨List.rel_of_pairwise_cons h1 hp, (h2 p (List.mem_cons_of_mem _ hp)).2⟩⟩
    simp only [List.length_cons]; push_cast; omega

theorem InBox.sub {H a b : ℤ} {Z Z' : List Point} (h : InBox H a b Z) (s : List.Sublist Z' Z) : InBox H a b Z' := ⟨h.1.sublist s, fun z hz => h.2 z (s.subset hz)⟩

/-! ### Shelves -/

def Flat (H : ℤ) : Store.Arr (Option ℤ) → Prop
  | .nil => True
  | .leaf o => ∀ h, o = some h → |h| ≤ H
  | .node l r => Flat H l ∧ Flat H r

theorem low_put {H : ℤ} (i : ℤ) {o : Option ℤ} (ho : ∀ h, o = some h → |h| ≤ H) : ∀ (d : ℕ) (a b : ℤ) (t : Store.Arr (Option ℤ)), Flat H t → Flat H (Store.Arr.put i o d a b t).val
  | 0, a, b, t, h => by simpa [Store.Arr.put, Flat] using ho
  | d + 1, a, b, t, h => by
    have l : Flat H t.left := by cases t <;> first | trivial | exact h.1
    have r : Flat H t.right := by cases t <;> first | trivial | exact h.2
    simp only [Store.Arr.put, val_bind, val_ite, val_pure]
    split_ifs
    · exact ⟨low_put i ho d _ _ _ l, r⟩
    · exact ⟨l, low_put i ho d _ _ _ r⟩

theorem low_list {H : ℤ} : ∀ (t : Store.Arr (Option ℤ)) (a b c : ℤ) (Z : List Point), a ≤ b → b ≤ c + 1 → Flat H t → InBox H b c Z → InBox H a c (listTree t a b Z).val
  | .nil, a, b, c, Z, hab, _, _, h => ⟨h.1, fun z hz => ⟨hab.trans (h.2 z hz).1, (h.2 z hz).2⟩⟩
  | .leaf none, a, b, c, Z, hab, _, _, h => ⟨h.1, fun z hz => ⟨hab.trans (h.2 z hz).1, (h.2 z hz).2⟩⟩
  | .leaf (some y), a, b, c, Z, hab, hc, hy, h => by
    simp only [listTree, val_bind, val_pure]
    have w : InBox H a c Z := ⟨h.1, fun z hz => ⟨hab.trans (h.2 z hz).1, (h.2 z hz).2⟩⟩
    split_ifs with hl
    · refine ⟨List.pairwise_cons.2 ⟨fun z hz => lt_of_lt_of_le hl (h.2 z hz).1, h.1⟩, fun z hz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨le_rfl, by dsimp only; omega, hy y rfl⟩
      · exact w.2 z hz
    · exact w
  | .node l r, a, b, c, Z, hab, hc, hy, h => by
    have m := mid_le a b
    simp only [listTree, val_bind]
    exact low_list l a (mid a b) c _ (by omega) (by omega) hy.1 (low_list r (mid a b) b c Z (by omega) hc hy.2 h)

/-- The shelf of the piece `[a, b]`; its depth is the one of the first day. -/
def Fair (H a b : ℤ) (S : Shelf) : Prop := S.lo = a ∧ S.hi = b ∧ Flat H S.t ∧ S.d = (DynLIS.CubeBlock.K3.wide (b - a).toNat).val.1

theorem Fair.put {H a b : ℤ} {S : Shelf} (h : Fair H a b S) (z : Point) (up : Bool) (hz : |z.2| ≤ H) : Fair H a b (S.put z up).val := by
  refine ⟨h.1, h.2.1, ?_, h.2.2.2⟩
  simp only [Shelf.put, Table.put, val_bind, val_pure]
  exact low_put _ (fun y hy => by split_ifs at hy; exact Option.some.inj hy ▸ hz) _ _ _ _ h.2.2.1

theorem fill_fair {H a b : ℤ} : ∀ Z : List Point, (∀ z ∈ Z, |z.2| ≤ H) → Fair H a b (Shelf.fill a b Z).val
  | [], _ => ⟨rfl, rfl, trivial, rfl⟩
  | z :: Z, h => by
    simp only [Shelf.fill, val_bind]
    exact (fill_fair Z fun z hz => h z (List.mem_cons_of_mem _ hz)).put z true (h z List.mem_cons_self)

/-- **The points of a shelf.** -/
theorem Fair.list {H a b : ℤ} {S : Shelf} (h : Fair H a b S) (hab : a ≤ b) : InBox H a b S.list.val := by
  obtain ⟨rfl, rfl, h, -⟩ := h
  exact low_list _ _ _ _ _ (by omega) le_rfl h ⟨.nil, by simp⟩

/-- The depth of a shelf. -/
theorem Fair.depth {H a b : ℤ} {S : Shelf} (h : Fair H a b S) (ha : -H ≤ a) (hb : b ≤ H) : S.d ≤ DynLIS.CubeOuter.lg (2 * H).toNat + 1 := by
  rw [h.2.2.2]
  exact (DynLIS.CubeBlock.K3.wide_spec _).2.2.1.trans (Nat.add_le_add_right (DynLIS.CubeBlock.K3.lg_mono (by omega)) 1)

/-! ### Cuts -/

/-- Cuts after `x`, at most `X`. -/
def CutsIn (X : ℤ) (x : ℤ) (cuts : List ℤ) : Prop := (x :: cuts).Pairwise (· < ·) ∧ ∀ b ∈ cuts, b ≤ X

theorem cutsOf_bounds (d X : ℤ) (x : ℤ) (cs : List ℤ) : CutsIn X x (cutsOf d X x cs).val := by
  have front : ∀ {x y : ℤ} {l : List ℤ}, x < y → y ≤ X → CutsIn X y l → CutsIn X x (y :: l) := fun {x y l} h1 h2 h => by
    refine ⟨List.pairwise_cons.2 ⟨fun b hb => ?_, h.1⟩, fun b hb => ?_⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact h1
      · exact h1.trans (List.rel_of_pairwise_cons h.1 hb)
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact h2
      · exact h.2 b hb
  have nil : CutsIn X x [] := ⟨by simp, by simp⟩
  induction x, cs using cutsOf.induct d X with
  | case1 x ih =>
    rw [cutsOf]
    simp only [val_bind]
    split_ifs with h
    · have := Int.lt_ediv_add_one_mul_self x h.2
      exact front (by omega) (by omega) (ih h ⟨by simp, by simp⟩)
    · exact ⟨by simp, by simp⟩
  | case2 x c cs ih1 ih2 =>
    rw [cutsOf]
    simp only [val_bind]
    split_ifs with h h'
    · exact ih1 ⟨by simp, by simp⟩
    · have := Int.lt_ediv_add_one_mul_self x h'.2
      exact front (by omega) (by omega) (ih2 h h' ⟨by simp, by simp⟩)
    · exact ⟨by simp, by simp⟩

end RangeLIS.BelowHalf.Route
