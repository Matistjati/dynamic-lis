import RangeLIS.Curve.DoorEvent
import RangeLIS.Curve.BSame

/-!
# The small tool: boxes, two dates, and the weight

**Paper:** `lem:query`, `lem:assignments`.

* **`small_cut`**: T1, the terms of a small triangle partition its feasible pairs, and `≲ 1` of them see one height: `Gen.Cut`, from `IsPart.locate` and `seen_spec`.
* **`same_two`**: what the kit of a term says at one date stays true later (`SameHigh`, and `last` of an ordinary term), from `same_high`, `cell_same`, `Track.same`.
* **`small_weight`**: (24), from `tri_weight`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (band)
open RangeLIS.BelowHalf.Piece (Keep)
open RangeLIS.Curve.Few (quadAt)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS : Price} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ v i j : ℕ}

/-! ### The boxes -/

theorem owns_iff {t : BelowHalf.Term} {x j : ℤ} : (boxOf t).Owns x j ↔ t.Has x j :=
  ⟨fun h => ⟨h.1.1.1, h.1.1.2, h.1.2.1, h.1.2.2, h.2⟩, fun h => ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩⟩

theorem count_terms {g : Gen} {l : List Item} (ht : g.terms.map Term.dom = l.map fun e => boxOf e.term) (f : Box → Bool) :
    g.terms.countP (fun C => f C.dom) = (l.filter fun e => f (boxOf e.term)).length := by
  have a : g.terms.countP (fun C => f C.dom) = (g.terms.map Term.dom).countP f := by rw [List.countP_map]; rfl
  have b : (l.map fun e => boxOf e.term).countP f = l.countP fun e => f (boxOf e.term) := by rw [List.countP_map]; rfl
  rw [a, ht, b, List.countP_eq_length_filter]

/-- **T1**: the terms are a partition of the triangle, and few of them see one height. -/
theorem small_cut (hG : Given q Z act s₀ v) {g : Gen} (hd : g.dom = tri q.d q.e) (ht : g.terms.map Term.dom = (terms q (Z s₀)).map fun e => boxOf e.term) {w : ℕ} (hw : q.fan ≤ w) : g.Cut w := by
  have mem : ∀ C ∈ g.terms, ∃ e ∈ terms q (Z s₀), boxOf e.term = C.dom := fun C hC => by
    have : C.dom ∈ (terms q (Z s₀)).map fun e => boxOf e.term := ht ▸ List.mem_map_of_mem hC
    exact List.mem_map.1 this
  refine ⟨fun C hC => ?_, fun C hC x j h => ?_, fun x j h => ?_, fun y => ?_⟩
  · obtain ⟨e, he, h⟩ := mem C hC
    have T := (term_in hG he).site
    rw [← h]; exact ⟨⟨T.1, T.2.1⟩, T.2.2.1, T.2.2.2⟩
  · obtain ⟨e, he, a⟩ := mem C hC
    have T := (term_in hG he).labels
    rw [← a, owns_iff] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    rw [hd]
    exact ⟨⟨⟨T.1.trans h1, h5.trans (h4.trans T.2)⟩, (T.1.trans h1).trans h5, h4.trans T.2⟩, h5⟩
  · rw [hd] at h
    obtain ⟨e, -, he⟩ := (partOf_spec hG).locate x j h.1.1.1 h.2 h.1.2.2
    rw [count_terms ht (fun b => decide (b.Owns x j))]
    simp only [owns_iff]
    rw [he]; rfl
  · rw [count_terms ht (fun b => decide (b.Sees y))]
    obtain ⟨a, b, -⟩ := seen_spec hG y
    rw [a] at b
    exact b.trans hw

/-! ### Two dates -/

theorem flat_last {x : SmallFlat σs} {ev : ℕ → ℕ} {n now : ℕ} {date : ℕ → ℕ} {ver : ℕ → OrdVer σs} (h : Track n x.o.log ev s₀ now date ver) {t : ℕ} (h1 : s₀ ≤ t) (h2 : t ≤ now) :
    ((flatKit K).last x t).val = date (evs ev s₀ t) := by
  have L := (Log.price₂.2 (OrdVer σs) n).2 x.o.log date ver h.is
  have f : (x.o.log.find t).val = evs ev s₀ t := (L.2.2.2.1 t (h.zero.trans_le h1)).1.2.trans (h.find h1 h2)
  have le : evs ev s₀ t ≤ x.o.log.size := h.size ▸ evs_mono ev h1 h2
  simp only [flatKit, val_bind, val_pure, f, (L.2.1 _ le).1, Option.map_some, Option.getD_some]

/-- **What a state says of a term stays true.** -/
theorem same_two (hK : Quick K V PL PS) (hG : Given q Z act s₀ v) (hij : i ≤ j) (hj : s₀ + j ≤ v) {e : Item} (he : e ∈ terms q (Z s₀)) {x y : Small σs σl}
    (hx : WrapIs q Z act s₀ (s₀ + i) (quadAt K q s₀ (Z s₀) act i) e x) (hy : WrapIs q Z act s₀ (s₀ + j) (quadAt K q s₀ (Z s₀) act j) e y) {E : ℕ} (hE : s₀ + j ≤ E) (n b : ℕ) (C : Curve.Term) :
    let k := (smallTool K).one y n b; let k' := (smallTool K).one x n b
    k'.high C = k.high C ∧ Ind.Comp.SameHigh k' k C E (s₀ + i) ∧ (k.high C = false → ∀ t, s₀ ≤ t → t ≤ s₀ + i → (k.last C t).val = (k'.last C t).val) := by
  intro k k'
  have hi : s₀ + i ≤ v := by omega
  obtain ⟨t1, -⟩ := quad_tab hK hG hi
  obtain ⟨t2, -⟩ := quad_tab hK hG hj
  obtain ⟨c1, a1, a2⟩ := (tri_state (parts_good hK) hG i hi).cell (tree_facts hG) he
  obtain ⟨c2, b1, b2⟩ := (tri_state (parts_good hK) hG j hj).cell (tree_facts hG) he
  cases x with
  | inl x =>
    cases y with
    | inr y => exact absurd hx.2.1 hy.2.1
    | inl y =>
      obtain ⟨x1, -, x2, -⟩ := hx
      obtain ⟨y1, -, y2, -⟩ := hy
      rw [t1] at x2; rw [t2] at y2
      rw [x2, Option.some_inj] at a1; rw [y2, Option.some_inj] at b1
      subst a1 b1
      obtain ⟨-, xt, _, _, _, xh⟩ := a2
      obtain ⟨-, yt, _, _, _, yh⟩ := b2
      obtain ⟨c', d1, -, d3⟩ := cell_same (parts_good hK) hG he x2 hij hj
      rw [y2, Option.some_inj, Cell.high.injEq] at d1
      subst d1
      have xh := xh.track; have yh := yh.track
      rw [xt, ← x1] at xh; rw [yt, ← x1] at yh
      exact ⟨rfl, same_high xh yh (y1.trans x1.symm) d3 (by omega) hE n b C, fun h => by cases h⟩
  | inr x =>
    cases y with
    | inl y => exact absurd hy.2.1 hx.2.1
    | inr y =>
      obtain ⟨-, -, x2, -⟩ := hx
      obtain ⟨-, -, y2, -⟩ := hy
      rw [t1] at x2; rw [t2] at y2
      rw [x2, Option.some_inj] at a1; rw [y2, Option.some_inj] at b1
      subst a1 b1
      obtain ⟨-, xt, _, _, xh⟩ := a2
      obtain ⟨-, yt, _, _, yh⟩ := b2
      have xh := xh.track; have yh := yh.track
      rw [xt] at xh; rw [yt] at yh
      refine ⟨rfl, ⟨rfl, fun γ l l' a => ?_⟩, fun _ t h1 h2 => ?_⟩
      · have : ([] : List StandLayer)[γ]? = some l := a
        simp at this
      · obtain ⟨-, s2, -⟩ := xh.same yh (by omega)
        change ((flatKit K).last y t).val = ((flatKit K).last x t).val
        rw [flat_last xh h1 h2, flat_last yh h1 (by omega)]
        exact s2 _ (xh.size ▸ evs_mono _ h1 h2)

/-- The terms are numbered by their places in the list. -/
theorem id_at (hG : Given q Z act s₀ v) {k : ℕ} {e : Item} (h : (terms q (Z s₀))[k]? = some e) : e.id = k := by
  have nd := (tree_facts hG).ids
  have a : ((terms q (Z s₀)).map BelowHalf.Entry.id)[k]? = some e.id := by rw [List.getElem?_map, h]; rfl
  obtain ⟨h2, -⟩ := List.getElem?_eq_some_iff.1 h
  rw [nd, List.getElem?_range' h2] at a
  simpa using (Option.some.inj a).symm

/-! ### The weight -/

/-- The weight of one term, as the contract counts it. -/
def heft (K : Kit σs σl) (n b : ℕ) (C : Curve.Term) (x : Small σs σl) : ℕ := 1 + ((((smallTool K).one x n b).stand C).map fun l => (l.p₁ + 1 - l.p₀).toNat).sum

theorem heft_le {e : Item} {now : ℕ} {D : Few.Quad σs σl} {x : Small σs σl} (h : WrapIs q Z act s₀ now D e x) (n b : ℕ) (C : Curve.Term) : heft K n b C x ≤ ((D.tri.cell e).map Cell.weight).getD 1 := by
  cases x with
  | inr x =>
    rw [h.2.2.1]
    exact le_of_eq (show 1 + (([] : List StandLayer).map _).sum = 1 by rfl)
  | inl x =>
    rw [h.2.2.1]
    change 1 + ((x.c.stands K x.q).map fun l => (l.p₁ + 1 - l.p₀).toNat).sum ≤ 1 + (x.c.lays.map fun l => 1 + l.ps.size).sum
    refine Nat.add_le_add_left ?_ 1
    have e : (x.c.stands K x.q).map (fun l => (l.p₁ + 1 - l.p₀).toNat) = x.c.lays.map fun l => (l.last + 1 - 0).toNat := by
      unfold High.stands
      refine List.ext_getElem? fun γ => ?_
      rw [List.getElem?_map, List.getElem?_mapIdx, List.getElem?_map, Option.map_map]; rfl
    rw [e]
    refine List.sum_le_sum fun l _ => ?_
    unfold Lay.last; omega

/-- **(24).** -/
theorem small_weight (hK : Quick K V PL PS) (hG : Given q Z act s₀ v) (hi : s₀ + i ≤ v) {l : List (Small σs σl)} (len : l.length = (terms q (Z s₀)).length)
    (each : ∀ e ∈ terms q (Z s₀), ∃ x, l[e.id]? = some x ∧ WrapIs q Z act s₀ (s₀ + i) (quadAt K q s₀ (Z s₀) act i) e x) (n b : ℕ) (C : Curve.Term) :
    (l.map (heft K n b C)).sum * q.S ≤ q.mass * (q.S + (Z s₀).length) := by
  obtain ⟨t1, t2, -⟩ := quad_tab hK hG hi
  refine le_trans (Nat.mul_le_mul_right _ ?_) (tri_weight (parts_good hK) hG hi)
  rw [← t1]
  unfold Tri.weight
  rw [t2]
  refine List.Forall₂.sum_le_sum ?_
  rw [List.forall₂_iff_get]
  refine ⟨by rw [List.length_map, List.length_map, len], fun k h1 h2 => ?_⟩
  rw [List.length_map] at h1 h2
  have m : (terms q (Z s₀))[k] ∈ terms q (Z s₀) := List.getElem_mem h2
  obtain ⟨x, a, w⟩ := each _ m
  have id : (terms q (Z s₀))[k].id = k := id_at hG (List.getElem?_eq_getElem h2)
  rw [id, List.getElem?_eq_getElem h1, Option.some_inj] at a
  simp only [List.get_eq_getElem, List.getElem_map, a]
  exact heft_le w n b C

end RangeLIS.Curve.Little
