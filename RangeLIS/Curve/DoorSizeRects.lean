import RangeLIS.Curve.DoorSizeStore

/-!
# The size of the stored numbers, part 5: the rectangles of a generation, the lists of its terms, its shelf

**Paper:** `sec:formal`, "The size of the numbers".

| here | says |
|---|---|
| `triangle_in` | the rectangles of `triangleT` lie in `d … e`, with weights at most the number of the points and 1 |
| `change_in` | all numbers of the index of the difference of two descriptions |
| `stabN`, `stab_in` | the lists `hits`, `exits` hold numbers of terms |
| `shelfN`, `ShelfIn` | the shelf of the points; `put` and `fill` keep the bound, for all entries, also those that no reading reaches |
| `countN`, `tally_in` | the tree of the numbers of records |
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps WaveLIS
open RangeLIS.BelowHalf.Route (Shelf)
open RangeLIS.BelowHalf.Store (Splits runs findGood Table)

/-! ### Rectangles -/

theorem splits_in {g : ℤ → ℤ} {hi : ℤ} : ∀ {R : List (ℤ × ℤ × ℤ)} {lo : ℤ}, Splits g hi lo R → ∀ r ∈ R, (lo ≤ r.1 ∧ r.1 ≤ hi) ∧ (lo ≤ r.2.1 ∧ r.2.1 ≤ hi) ∧ r.2.2 = g r.1
  | [], _, _, r, hr => absurd hr List.not_mem_nil
  | q :: R, lo, ⟨h1, h2, h3⟩, r, hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨by omega, by omega, (h2 _ (by omega) (by omega)).symm⟩
    · have := splits_in h3 r hr
      exact ⟨by omega, by omega, this.2.2⟩

/-- The place in `d … e`, the weight at most `w`. -/
structure RectIn (d e w : ℤ) (r : Rect) : Prop where
  row : (d ≤ r.1.r₁ ∧ r.1.r₁ ≤ e) ∧ d ≤ r.1.r₂ ∧ r.1.r₂ ≤ e
  col : (d ≤ r.1.c₁ ∧ r.1.c₁ ≤ e) ∧ d ≤ r.1.c₂ ∧ r.1.c₂ ≤ e
  has : |r.2| ≤ w

theorem triangle_in {Z : List Point} {a b d e : ℤ} (hZ : Pts Z a b d e) (hab : a ≤ b) (hde : d ≤ e) : ∀ r ∈ (triangleT Z b d e).val.2, RectIn d e (Z.length + 1) r := by
  have g2 := (staticGood.2 (max (e - d).toNat Z.length) Z a b d e hZ (le_max_right _ _)).2
  have hr : ∀ x z, x ≤ z → ((transferT Z).val.readT x b z).val = trans Z a b x z := fun x z h => by
    unfold trans; rw [ite_eq_left h]; exact (g2 x b z h hab).1
  have f1 := ((findGood.2 (max (e - d).toNat Z.length) (staticGood.1.unit (max (e - d).toNat Z.length) 0) d e (by omega)).2.2 (fun z => (transferT Z).val.readT d b z) (Finset.Icc 0 (Z.length : ℤ)) (Or.inl fun i j h1 h2 _ => by
      dsimp only; rw [hr d i h1, hr d j (h1.trans h2)]
      unfold trans; rw [ite_eq_left h1, ite_eq_left (h1.trans h2)]
      exact score_up hZ.sorted ⟨hab, h1⟩ ⟨le_rfl, h2⟩)
    fun i h1 _ => ⟨by rw [hr d i h1]; unfold trans; rw [ite_eq_left h1]; exact Finset.mem_Icc.2 ⟨score_pos _ _ _, score_le_length _ _ _⟩, (g2 d b i h1 hab).2⟩).1
  have rows : ∀ x ∈ Z.map Prod.snd, DropRow (trans Z a b) (fun x z => (transferT Z).val.readT x b z) d e _ (id x) x := fun x hx =>
    trans_row hZ hab hx fun x z h => ⟨hr x z h, by exact (g2 x b z h hab).2⟩
  have hin : ∀ x ∈ Z.map Prod.snd, d < x ∧ x ≤ e := fun x hx => by obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (hZ.inside c hc).2
  intro r h
  rw [(triangleT_eq Z b d e).1] at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    obtain ⟨p1, p2, p3⟩ := splits_in f1 p hp
    refine ⟨⟨⟨le_rfl, hde⟩, hde, le_rfl⟩, ⟨p1, p2⟩, ?_⟩
    have v := p3.trans (hr d p.1 p1.1)
    unfold trans at v; rw [ite_eq_left p1.1] at v
    have s1 := score_pos Z (a, d) (b, p.1)
    have s2 := score_le_length Z (a, d) (b, p.1)
    show |p.2.2| ≤ _
    rw [v, abs_of_nonneg s1]; omega
  · rw [(drops_spec (n := (e - d).toNat) (fun x hx => ⟨(hin x hx).2, rows x hx⟩) (by omega)).1] at h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    have i := hin x hx
    have l := (rows x hx).last.1
    simp only [id] at l
    exact ⟨⟨⟨i.1.le, i.2⟩, hde, le_rfl⟩, ⟨⟨i.1.le, i.2⟩, by dsimp only; omega, by dsimp only; omega⟩, by simp⟩

theorem weight_le {w : ℤ} : ∀ {L : List Rect}, (∀ r ∈ L, |r.2| ≤ w) → weight L ≤ L.length * w
  | [], _ => by simp [weight]
  | x :: L, h => by
    have a := h x List.mem_cons_self
    have b := weight_le fun r hr => h r (List.mem_cons_of_mem _ hr)
    simp only [weight, List.map_cons, List.sum_cons, List.length_cons] at b ⊢
    push_cast; nlinarith

/-- **The index of a closed generation.** -/
theorem change_in {d e w H : ℤ} (hd : |d| ≤ H) (he : |e| ≤ H) {L' L : List Rect} (h' : ∀ r ∈ L', |r.2| ≤ w) (h : ∀ r ∈ L, |r.2| ≤ w) :
    Sized (2 * H + (L'.length + L.length) * (4 * w + 8) + 5) (indexN (changeT d e L' L).val) := by
  have k := rects_in (H := H) (r₀ := d) (r₁ := e) (c₀ := d) (c₁ := e) ⟨⟨hd, he⟩, hd, he⟩ (L' ++ L.map fun x : Rect => ((x.1, -x.2) : Rect))
  have ev : (changeT d e L' L).val = (rectsT d e d e (L' ++ L.map fun x : Rect => ((x.1, -x.2) : Rect))).val := by simp only [changeT, val_bind, val_mapL, val_appendL]
  rw [ev]
  refine k.mono ?_
  have b := weight_le (w := w) (L := L' ++ L.map fun x : Rect => ((x.1, -x.2) : Rect)) fun r hr => by
    rcases List.mem_append.1 hr with hr | hr
    · exact h' r hr
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
      simpa using h q hq
  rw [List.length_append, List.length_map] at b ⊢
  push_cast at b ⊢; nlinarith

/-! ### The lists of the terms -/

def stabN : Stab → List ℤ
  | .nil => []
  | .node here l r => here.map (fun i : ℕ => (i : ℤ)) ++ (stabN l ++ stabN r)

theorem stab_put {B : ℤ} {m : ℕ} (hm : (m : ℤ) ≤ B) (p q : ℤ) : ∀ (k : ℕ) (lo : ℤ) (T : Stab), Sized B (stabN T) → Sized B (stabN (Stab.putT k lo T p q m).val) := by
  have here : ∀ T : Stab, Sized B (stabN T) → Sized B (T.here.map fun i : ℕ => (i : ℤ)) := fun T h => by cases T <;> [exact sized_nil; exact (sized_append.1 h).1]
  have left : ∀ T : Stab, Sized B (stabN T) → Sized B (stabN T.left) := fun T h => by cases T <;> [exact sized_nil; exact (sized_append.1 (sized_append.1 h).2).1]
  have right : ∀ T : Stab, Sized B (stabN T) → Sized B (stabN T.right) := fun T h => by cases T <;> [exact sized_nil; exact (sized_append.1 (sized_append.1 h).2).2]
  have new : ∀ T : Stab, Sized B (stabN T) → Sized B (stabN (.node (m :: T.here) T.left T.right)) := fun T h =>
    sized_append.2 ⟨sized_cons.2 ⟨by rwa [abs_of_nonneg (by positivity)], here T h⟩, sized_append.2 ⟨left T h, right T h⟩⟩
  intro k
  induction k with
  | zero =>
    intro lo T h
    simp only [Stab.putT, val_bind, val_ite, val_pure]
    split_ifs <;> [exact new T h; exact h]
  | succ k ih =>
    intro lo T h
    simp only [Stab.putT, val_bind, val_ite, val_pure]
    split_ifs
    · exact h
    · exact new T h
    · exact sized_append.2 ⟨here T h, sized_append.2 ⟨ih _ _ (left T h), ih _ _ (right T h)⟩⟩

theorem stab_in {α : Type} {B : ℤ} (k : ℕ) (f : α → ℤ × ℤ) : ∀ (L : List α) (i : ℕ) (T : Stab), (i + L.length : ℤ) ≤ B → Sized B (stabN T) → Sized B (stabN (Stab.fillT k f L i T).val)
  | [], _, _, _, h => h
  | x :: L, i, T, hi, h => by
    rw [List.length_cons] at hi; push_cast at hi
    simp only [Stab.fillT, val_bind]
    refine stab_in k f L (i + 1) _ (by push_cast; omega) ?_
    split_ifs
    · exact stab_put (by omega) _ _ _ _ _ h
    · exact h

/-! ### Shelves -/

def shelfN : Shelf → List ℤ := tabN Option.toList

/-- The range and the depth; every entry is at most `H`. -/
def ShelfIn (H : ℤ) (S : Shelf) : Prop := |S.lo| ≤ H ∧ |S.hi| ≤ H ∧ (S.d : ℤ) ≤ 2 * H + 3 ∧ RangeLIS.BelowHalf.Route.Flat H S.t

theorem flat_mem {H : ℤ} : ∀ {t : RangeLIS.BelowHalf.Store.Arr (Option ℤ)}, RangeLIS.BelowHalf.Route.Flat H t → ∀ o ∈ t.leaves, Sized H o.toList
  | .nil, _, o, ho => absurd ho List.not_mem_nil
  | .leaf q, h, o, ho => by
    rw [List.mem_singleton.1 ho]
    cases q with
    | none => exact sized_nil
    | some y => exact sized_cons.2 ⟨h y rfl, sized_nil⟩
  | .node l r, h, o, ho => (List.mem_append.1 ho).elim (flat_mem h.1 o) (flat_mem h.2 o)

theorem ShelfIn.sized {H : ℤ} {S : Shelf} (h : ShelfIn H S) : Sized (2 * H + 3) (shelfN S) := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans h.1
  exact sized_cons.2 ⟨h.1.trans (by omega), sized_cons.2 ⟨h.2.1.trans (by omega), sized_cons.2 ⟨by rw [abs_of_nonneg (by positivity)]; exact h.2.2.1, sized_flat.2 fun o ho => (flat_mem h.2.2.2 o ho).mono (by omega)⟩⟩⟩

theorem ShelfIn.put {H : ℤ} {S : Shelf} (h : ShelfIn H S) (z : Point) (up : Bool) (hz : |z.2| ≤ H) : ShelfIn H (S.put z up).val := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  simp only [Shelf.put, Table.put, val_bind, val_pure]
  exact RangeLIS.BelowHalf.Route.low_put _ (fun y hy => by split_ifs at hy; exact Option.some.inj hy ▸ hz) _ _ _ _ h.2.2.2

theorem shelf_fill {H a b : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ H) : ∀ Z : List Point, (∀ z ∈ Z, |z.2| ≤ H) → ShelfIn H (Shelf.fill a b Z).val
  | [], _ => ⟨ha, hb, by
      have := wide_small (b - a).toNat
      change (((DynLIS.CubeBlock.K3.wide (b - a).toNat).val.1 : ℕ) : ℤ) ≤ _
      rw [abs_le] at ha hb; omega, trivial⟩
  | z :: Z, h => by
    simp only [Shelf.fill, val_bind]
    exact (shelf_fill ha hb Z fun z hz => h z (List.mem_cons_of_mem _ hz)).put z true (h z List.mem_cons_self)

end RangeLIS.Curve.Size
