import RangeLIS.Curve.DoorLoops
import RangeLIS.Curve.ERightGood

/-!
# The small tool: its state is that of B4 and E2

**Paper:** `lem:small`, `lem:small-lists`, `lem:pick`.

`WrapIs … D e x`: the term `x` alone is the term `e` of the triangle `D`: its cell and its selectors are those in the tables, its trees have the points of the span, and `turned` has the changes of the last version.
`StIs … D Y l`: a state of the tool with the list of its terms.

| program | theorem |
|---|---|
| `quadAt` | `quad_tab`: its two tables at every date |
| `smallBuildT` | `st_start` |
| `smallEventT`, `storeL` | `st_event` |
| a date without an event | `StIs.rest` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (band incidentS incidentS_spec)
open RangeLIS.BelowHalf.Piece (Keep)
open RangeLIS.BelowHalf.Store (Table tableGood)
open RangeLIS.Curve.Few (quadAt moveCost)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS : Price} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ cur last i : ℕ}

/-- The terms of the triangle, from its birth points. -/
abbrev terms (q : Site) (Z₀ : List Point) : List Item := (partOf q Z₀).entries

/-- **The two tables of the triangle.** -/
def Tabs (q : Site) (Z₀ : List Point) (D : Few.Quad σs σl) : Prop := ∃ FC FE, Table.Is 0 (terms q Z₀).length D.tri.cells FC ∧ Table.Is 0 (terms q Z₀).length D.fast FE ∧
  ∀ e ∈ terms q Z₀, (e.term.kind = .high ∧ ∃ c E, FC e.id = some (.high c) ∧ FE e.id = some E) ∨ (e.term.kind ≠ .high ∧ ∃ o, FC e.id = some (.ord o))

theorem quad_tab (hK : Quick K V PL PS) (hG : Given q Z act s₀ last) {i : ℕ} (hi : s₀ + i ≤ last) : let D := quadAt K q s₀ (Z s₀) act i
    D.tri = triAt K q s₀ (Z s₀) act i ∧ D.tri.part = partOf q (Z s₀) ∧ Tabs q (Z s₀) D := by
  obtain ⟨P, hP⟩ := Rates.Proved.selectorGood
  obtain ⟨a, W, b, -⟩ := Few.quad_is hP hK edgeTreeGood.2 fixedGood.2 rectGood.2 hG i hi
  obtain ⟨FC, FE, c1, c2, c3⟩ := b.tabs
  refine ⟨a, b.part, FC, FE, c1, c2, fun e he => ?_⟩
  by_cases hk : e.term.kind = .high
  · obtain ⟨c, E, x, y, -⟩ := (c3 e he).1 hk; exact .inl ⟨hk, c, E, x, y⟩
  · exact .inr ⟨hk, ((c3 e he).2 hk).1⟩

/-- **The term `x` alone is the term `e` of the triangle `D`** at the date `now`. -/
def WrapIs (q : Site) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ now : ℕ) (D : Few.Quad σs σl) (e : Item) : Small σs σl → Prop
  | .inl h => h.q = q ∧ e.term.kind = .high ∧ D.tri.cell e = some (.high h.c) ∧ (D.fast.get e.id).val = some h.E ∧ (h.turned = if h.c.log.size = 0 then none else (turnedT h.c).val) ∧
      ∃ date ver, PtsLog q e.term h.P Z act s₀ now date ver
  | .inr f => f.q = q ∧ e.term.kind ≠ .high ∧ D.tri.cell e = some (.ord f.o) ∧ ∃ date ver, PtsLog q e.term f.P Z act s₀ now date ver

theorem WrapIs.pts {now : ℕ} {D : Few.Quad σs σl} {e : Item} {x : Small σs σl} (h : WrapIs q Z act s₀ now D e x) : ∃ date ver, PtsLog q e.term (Sum.elim SmallHigh.P SmallFlat.P x) Z act s₀ now date ver := by
  cases x with
  | inl h' => exact h.2.2.2.2.2
  | inr f => exact h.2.2.2

/-- Nothing happens on the span, and the tables keep the entries of the term. -/
theorem WrapIs.keep {now : ℕ} {D D' : Few.Quad σs σl} {e : Item} {x : Small σs σl} (h : WrapIs q Z act s₀ now D e x) (h0 : evT e.term act now = 0) (h1 : D'.tri.cell e = D.tri.cell e) (h2 : (D'.fast.get e.id).val = (D.fast.get e.id).val) :
    WrapIs q Z act s₀ (now + 1) D' e x := by
  cases x with
  | inl h' => obtain ⟨a, b, c, d, f, date, ver, g⟩ := h; exact ⟨a, b, h1.trans c, h2.trans d, f, date, ver, g.rest h0⟩
  | inr f => obtain ⟨a, b, c, date, ver, g⟩ := h; exact ⟨a, b, h1.trans c, date, ver, g.rest h0⟩

/-- **The state of the tool with the list of its terms.** -/
structure StIs (q : Site) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ now : ℕ) (D : Few.Quad σs σl) (Y : SmallSt σs σl) (l : List (Small σs σl)) : Prop where
  site : Y.q = q
  quad : Y.D = D
  len : l.length = (terms q (Z s₀)).length
  tab : ∃ F, Table.Is 0 (terms q (Z s₀)).length Y.W F ∧ ∀ e ∈ terms q (Z s₀), ∃ x, F e.id = some x ∧ l[e.id]? = some x ∧ WrapIs q Z act s₀ now D e x

theorem StIs.rest {now : ℕ} {D : Few.Quad σs σl} {Y : SmallSt σs σl} {l : List (Small σs σl)} (h : StIs q Z act s₀ now D Y l) (h0 : act now = none) : StIs q Z act s₀ (now + 1) D Y l := by
  obtain ⟨a, b, c, F, d, e⟩ := h
  refine ⟨a, b, c, F, d, fun e' he => ?_⟩
  obtain ⟨x, x1, x2, x3⟩ := e e' he
  exact ⟨x, x1, x2, x3.keep (by simp only [evT, h0]) rfl rfl⟩

/-- The numbers of the terms are their places. -/
theorem place_of (hG : Given q Z act s₀ last) {e : Item} (he : e ∈ terms q (Z s₀)) : e.id < (terms q (Z s₀)).length ∧ (terms q (Z s₀))[e.id]? = some e := by
  have ids := (tree_facts hG).ids
  obtain ⟨n, hn, e1⟩ := List.getElem_of_mem he
  have : ((terms q (Z s₀)).map BelowHalf.Entry.id)[n]? = some e.id := by rw [List.getElem?_map, List.getElem?_eq_getElem hn, e1]; rfl
  rw [show (terms q (Z s₀)).map BelowHalf.Entry.id = _ from ids, List.getElem?_range' hn, Option.some_inj] at this
  have : e.id = n := by omega
  rw [this]
  exact ⟨hn, by rw [List.getElem?_eq_getElem hn, e1]⟩

/-! ### The birth -/

/-- The price of one term alone: its trees of points, and the tables. -/
def Site.wrap (q : Site) : ℕ := q.pen + 3 * q.look + Log.price₂.1.unit q.n 0 + q.ws.length + 4

theorem Slight.wrap : Slight Site.wrap := ((((Slight.pen.add ((Slight.const 3).mul .look)).add (.price _)).add .draws).add (.const 4))

theorem wrap_one (hK : Quick K V PL PS) (hG : Given q Z act s₀ last) {e : Item} (he : e ∈ terms q (Z s₀)) : let D := quadAt K q s₀ (Z s₀) act 0
    ∃ x, (wrapT q s₀ D e).val = some x ∧ WrapIs q Z act s₀ s₀ D e x ∧ (wrapT q s₀ D e).cost ≤ q.pen * (e.pts.length + 1) + 2 * q.look := by
  intro D
  have hl : s₀ + 0 ≤ last := hG.story.span
  have tab := quad_tab hK hG hl
  change D.tri = _ ∧ D.tri.part = _ ∧ Tabs _ _ D at tab
  obtain ⟨t1, t2, FC, FE, c1, c2, c3⟩ := tab
  have tf := tree_facts hG
  have hi : e.id ≤ (terms q (Z s₀)).length := (place_of hG he).1.le
  obtain ⟨g1, g2⟩ := (table_at c1 hi).1
  obtain ⟨k1, k2⟩ := (table_at c2 hi).1
  have look : tableGood.1.unit (terms q (Z s₀)).length 0 ≤ q.look := (far tableGood.1).2 q.n _ tf.poly
  have T := term_in hG he
  obtain ⟨p1, p2⟩ := pts_start hG e.term
  rw [← T.pts] at p1 p2
  obtain ⟨x, x1, x2⟩ := (tri_state (parts_good hK) hG 0 hl).cell tf he
  rw [← t1] at x1
  have x1' : FC e.id = some x := g1.symm.trans x1
  have cst : ∀ m : ℕ, (Trie.fill q.deep q.a q.b e.pts).cost + ((Log.start q.n s₀ (Trie.fill q.deep q.a q.b e.pts).val).cost + ((D.tri.cells.get e.id).cost + ((D.fast.get e.id).cost + 0))) ≤ q.pen * (e.pts.length + 1) + 2 * q.look := fun _ => by omega
  rcases c3 e he with ⟨hk, c, E, y1, y2⟩ | ⟨hk, o, y1⟩
  · rw [y1, Option.some_inj] at x1'
    subst x1'
    obtain ⟨-, -, k, date, ver, hh⟩ := x2
    have z : c.log.size = 0 := by rw [hh.track.size, Nat.add_zero, evs_self]
    refine ⟨.inl ⟨q, c, E, _, none, #[]⟩, ?_, ⟨rfl, hk, g1.trans y1, k1.trans y2, by rw [if_pos z], p1⟩, ?_⟩
    · simp only [wrapT, val_bind, g1, k1, y1, y2, val_pure]
    · simp only [wrapT, cost_bind, g1, k1, y1, y2, cost_pure]; exact cst 0
  · refine ⟨.inr ⟨q, o, _⟩, ?_, ⟨rfl, hk, g1.trans y1, p1⟩, ?_⟩
    · simp only [wrapT, val_bind, g1, y1, val_pure]
    · simp only [wrapT, cost_bind, g1, y1, cost_pure]; exact cst 0

/-- **The birth of the tool.** -/
theorem st_start (hK : Quick K V PL PS) (hG : Given q Z act s₀ last) {p : Ind.Plot} (hq : siteAt p = q) (hZ : Z s₀ = p.pts) (hD : p.D = s₀) : let r := smallBuildT K p
    StIs q Z act s₀ s₀ (quadAt K q s₀ (Z s₀) act 0) r.val.1 (r.val.2.map Prod.snd) ∧ r.val.2.map Prod.fst = (terms q (Z s₀)).map (fun e => boxOf e.term) ∧
      r.cost ≤ (Few.quadBuildT K q s₀ (Z s₀)).cost + (4 * q.fan + 4 * q.fan * q.wrap + q.pen * q.fan + 2 * q.wrap) * ((Z s₀).length + 1) := by
  subst hD
  have hl : p.D + 0 ≤ last := hG.story.span
  have tf := tree_facts hG
  obtain ⟨t1, t2, FC, FE, c1, c2, c3⟩ := quad_tab hK hG hl
  set D := quadAt K q p.D (Z p.D) act 0 with hDd
  have look : tableGood.1.unit (terms q (Z p.D)).length 0 ≤ q.look := (far tableGood.1).2 q.n _ tf.poly
  obtain ⟨u1, u2⟩ := (tableGood.2 (Small σs σl) (terms q (Z p.D)).length 0 (terms q (Z p.D)).length (Int.natCast_nonneg _) (by omega)).1
  obtain ⟨F', f1, f2, f3, f4⟩ := wraps_spec (q := q) (s₀ := p.D) (D := D) (terms q (Z p.D)) _ _ u1 tf.listed
  have it := items_spec D.tri.part []
  have ev : smallBuildT K p = (do
      let ws ← mapL id p.fx.sd.χ.toList
      let q := siteOf p.fx p.dom ws
      let D ← Few.quadBuildT K q p.D p.pts
      let es ← itemsT D.tri.part []
      let T ← Table.start D.tri.cells.lo D.tri.cells.hi
      let r ← wrapsT q p.D D es T
      return (⟨q, D, r.1⟩, r.2)) := rfl
  have hq' : siteOf p.fx p.dom p.fx.sd.χ.toList = q := hq
  have hD0 : (Few.quadBuildT K q p.D (Z p.D)).val = D := rfl
  have es : (itemsT D.tri.part []).val = terms q (Z p.D) := by rw [it.1, List.append_nil, t2]
  have v : (smallBuildT K p).val = (⟨q, D, (wrapsT q p.D D (terms q (Z p.D)) (Table.start 0 (terms q (Z p.D)).length).val).val.1⟩, (wrapsT q p.D D (terms q (Z p.D)) (Table.start 0 (terms q (Z p.D)).length).val).val.2) := by
    rw [ev]
    simp only [val_bind, val_mapL, List.map_id, hq', ← hZ, hD0, val_pure, es, c1.lo_eq, c1.hi_eq]
  have w : (smallBuildT K p).cost = p.fx.sd.χ.toList.length + 1 + ((Few.quadBuildT K q p.D (Z p.D)).cost + ((itemsT D.tri.part []).cost + ((Table.start (α := Small σs σl) 0 (terms q (Z p.D)).length).cost + ((wrapsT q p.D D (terms q (Z p.D)) (Table.start 0 (terms q (Z p.D)).length).val).cost + 0)))) := by
    rw [ev]
    simp only [cost_bind, cost_mapL, List.map_id, val_mapL, hq', ← hZ, hD0, cost_pure, es, c1.lo_eq, c1.hi_eq]
  have one : ∀ e ∈ terms q (Z p.D), ∃ x, (wrapT q p.D D e).val = some x ∧ WrapIs q Z act p.D p.D D e x ∧ (wrapT q p.D D e).cost ≤ q.pen * (e.pts.length + 1) + 2 * q.look := fun e he => wrap_one hK hG he
  have pack : (terms q (Z p.D)).filterMap (fun e => (wrapT q p.D D e).val.map fun x => (boxOf e.term, x)) = (terms q (Z p.D)).map fun e => (boxOf e.term, ((wrapT q p.D D e).val).getD (.inr ⟨q, ⟨e.term, Log.mk 0 (Table.start 0 0).val⟩, Log.mk 0 (Table.start 0 0).val⟩)) := by
    rw [← List.filterMap_eq_map]
    refine List.filterMap_congr fun e he => ?_
    obtain ⟨x, x1, -⟩ := one e he
    simp only [Function.comp, x1, Option.getD_some, Option.map_some]
  dsimp only
  rw [v, w]
  refine ⟨⟨rfl, rfl, ?_, F', f1, fun e he => ?_⟩, ?_, ?_⟩
  · simp only; rw [f3, pack, List.length_map, List.length_map]
  · obtain ⟨x, x1, x2, -⟩ := one e he
    refine ⟨x, f2.new e he x x1, ?_, x2⟩
    simp only
    rw [f3, pack, List.map_map, List.getElem?_map, (place_of hG he).2, Option.map_some]
    simp only [Function.comp]
    rw [x1]; rfl
  · simp only; rw [f3, pack, List.map_map]; rfl
  · have s1 : ((terms q (Z p.D)).map fun e => (wrapT q p.D D e).cost).sum ≤ q.pen * (q.fan * (Z p.D).length) + (terms q (Z p.D)).length * (q.pen + 2 * q.look) := by
      have a : ((terms q (Z p.D)).map fun e => (wrapT q p.D D e).cost).sum ≤ ((terms q (Z p.D)).map fun e => q.pen * (band (Z p.D) e.term.l e.term.w).length + (q.pen + 2 * q.look)).sum :=
        List.sum_le_sum fun e he => by
          obtain ⟨x, -, -, x3⟩ := one e he
          rw [(term_in hG he).pts, Nat.mul_add, Nat.mul_one] at x3; omega
      rw [List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate, smul_eq_mul] at a
      exact a.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (tf.mass (Z p.D))) _)
    have few := tf.few
    have ws : q.ws.length = p.fx.sd.χ.toList.length := by rw [← hq]; rfl
    have i2 := it.2
    rw [t2] at i2 ⊢
    change _ ≤ (terms q (Z p.D)).length + _ + 1 at i2
    change (terms q (Z p.D)).length + _ ≤ _ at few
    have k1 : (terms q (Z p.D)).length * (q.pen + 2 * q.look) + (terms q (Z p.D)).length * (tableGood.1.unit (terms q (Z p.D)).length 0 + 1) ≤ 4 * q.fan * ((Z p.D).length + 1) * q.wrap := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul (by omega) (by unfold Site.wrap; omega)
    have k2 : (4 * q.fan + 4 * q.fan * q.wrap + q.pen * q.fan + 2 * q.wrap) * ((Z p.D).length + 1) = 4 * q.fan * ((Z p.D).length + 1) + 4 * q.fan * ((Z p.D).length + 1) * q.wrap + (q.pen * (q.fan * (Z p.D).length) + q.pen * q.fan) + 2 * q.wrap * ((Z p.D).length + 1) := by ring
    have k3 : 2 * q.wrap ≤ 2 * q.wrap * ((Z p.D).length + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have k4 : q.ws.length + q.look + 4 ≤ q.wrap := by unfold Site.wrap; omega
    omega

end RangeLIS.Curve.Little
