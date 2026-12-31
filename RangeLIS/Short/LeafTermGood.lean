import RangeLIS.Short.LeafTerm

/-!
# Leaf units, part 18: one term of the view

**Paper (short proof):** `lem:small`, `lem:prices`, `eq:pivots`.

`termOf`: the term of the entry `e` with the cell `x` and the accumulators `g`, as a value.  **`term_val`**: this is what `St.term` returns, for `≤ ω`; **`term_good`**: it is right (`TermView.Good`).
-/

set_option autoImplicit false

namespace RangeLIS.Short.Leaf

open RangeLIS.Steps WaveLIS
open RangeLIS.Curve hiding Place Term
open RangeLIS.Curve.Little hiding Dense
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.BelowHalf.Meet (Mat Shape)
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (Term band strip)
open RangeLIS.BelowHalf.Piece (Keep)
open RangeLIS.BelowHalf.Store (Table tableGood)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {P : Little.Parts} {b : ℕ} {W : Truth} {I : Place} {q : Site} {s₀ now : ℕ}

theorem layers_spec (K : Kit σs σl) (q : Site) (c : High σl) (u D : ℕ) : ∀ (B : List Lay) (γ : ℕ) (G : List (Acc × Acc)), (layersT K q c u D γ B G).cost = B.length + 1 ∧ (layersT K q c u D γ B G).val.map LayerView.ps = B.map Lay.ps ∧
    ∀ v ∈ (layersT K q c u D γ B G).val, ∃ i l, B[i]? = some l ∧ v = layerOf K q c u D (γ + i) l (G[i]?.getD (Acc.none, Acc.none))
  | [], _, _ => ⟨rfl, rfl, fun v h => absurd h List.not_mem_nil⟩
  | l :: B, γ, G => by
    obtain ⟨a, b, c'⟩ := layers_spec K q c u D B (γ + 1) G.tail
    simp only [layersT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, a, List.map_cons, b, List.length_cons]
    refine ⟨by omega, rfl, fun v hv => ?_⟩
    rcases List.mem_cons.1 hv with h | h
    · refine ⟨0, l, rfl, h.trans ?_⟩
      rw [Nat.add_zero]; cases G <;> rfl
    · obtain ⟨i, l', i1, i2⟩ := c' v h
      refine ⟨i + 1, l', by simpa using i1, i2.trans ?_⟩
      rw [show γ + 1 + i = γ + (i + 1) by omega]; cases G <;> simp

/-- The body of a term. -/
def bodyOf (K : Kit σs σl) (q : Site) (u D : ℕ) (x : Cell σs σl) (g : Option Gap) : Body := match x with
  | .ord o => .ord (sideOf (ordRead K q o u) (ordRead K q o D) (ordGap g))
  | .high c => .high (layersT K q c u D 0 c.lays (highGap g)).val

/-- **The term**, as a value. -/
def termOf (K : Kit σs σl) (q : Site) (u D : ℕ) (e : Little.Item) (x : Cell σs σl) (g : Option Gap) : TermView :=
  let i := infoOf e (cellPs x)
  ⟨i.box, i.leaf, bodyOf K q u D x g, i.rows, i.size, i.points⟩

/-- **What `St.term` returns.** -/
theorem term_val (S : Sit b W I q s₀ now) (hP : P.Good K V) {u D κ N ω : ℕ} (h0 : s₀ ≤ u) (h1 : u ≤ D) (h : D ≤ now) {fin : Prop} {s : St σs σl} (hs : Full K q W I s₀ u D κ N fin s) (hω : Wide P q κ ω) {e : Little.Item} (he : e ∈ ents q W I s₀) :
    ∃ x g, CellIs P K V q (listOf W I) (actOn W I) s₀ D e x ∧ GapOk W I e.term u D κ N fin x g ∧ (s.term K e.id).val = some (termOf K q u D e x g) ∧ (s.term K e.id).cost ≤ ω ∧ (e.id ∈ s.marks ↔ g ≠ none) := by
  obtain ⟨F, f1, f2, -, f4⟩ := hs.st.gaps
  obtain ⟨x, x1, x2⟩ := f4 e he
  obtain ⟨x', x1', y1, y2, y3⟩ := cell_get S hP (h0.trans h1) h he
  rw [x1] at x1'; cases x1'
  obtain ⟨w, -, w2, w3, -⟩ := info_spec S hP he
  have g := ((tableGood.2 Gap (ents q W I s₀).length 0 (ents q W I s₀).length (Int.natCast_nonneg _) (by omega)).2 _ F f1 e.id (Int.natCast_nonneg _) (by exact_mod_cast (tree_facts S.given).listed.small e he)).1
  have i1 : s.info[e.id]? = some (infoOf e (cellPs x)) := by
    rw [hs.info]; unfold infos
    rw [List.getElem?_toArray, List.getElem?_map, ent_at S he, Option.map_some, w3, cellPs_same w2 y3]
  have lk := look_le S
  have lw := hω.look
  have g2 := g.2.trans lk
  refine ⟨x, F e.id, y3, x2, ?_⟩
  have m := f2.2 e.id
  obtain ⟨q1, q2, q3⟩ := hs.st.same
  have ts : (s.tri.cells.get e.id).val = some x ∧ (s.tri.cells.get e.id).cost ≤ q.look := by rw [hs.st.tri]; exact ⟨y1, y2⟩
  refine ⟨?_, ?_, m⟩
  · unfold St.term
    simp only [val_bind, i1, ts.1, g.1, q1, q2, q3]
    cases x <;> rfl
  · unfold St.term
    simp only [cost_bind, val_bind, cost_tick, i1, ts.1, g.1, q1, q2, q3]
    cases x with
    | ord o => simp only [cost_pure]; have := ts.2; omega
    | high c =>
      simp only [cost_bind, cost_pure, (layers_spec K q c u D c.lays 0 _).1]
      obtain ⟨-, -, k, _, _, U⟩ := y3
      have := ts.2; rw [U.count]; omega

/-- There are no other terms. -/
theorem term_only (S : Sit b W I q s₀ now) {u D κ N : ℕ} {fin : Prop} {s : St σs σl} (hs : Full K q W I s₀ u D κ N fin s) {j : ℕ} (h : ∀ e ∈ ents q W I s₀, e.id ≠ j) : (s.term K j).val = none ∧ (s.term K j).cost = 1 := by
  have : s.info[j]? = none := by
    rw [hs.info]; unfold infos
    rw [List.getElem?_toArray, List.getElem?_map, Option.map_eq_none_iff, List.getElem?_eq_none_iff]
    by_contra c
    have c : j < (ents q W I s₀).length := by omega
    have e := congrArg (·[j]?) (tree_facts S.given).ids
    change ((ents q W I s₀).map BelowHalf.Entry.id)[j]? = (List.range' 0 (ents q W I s₀).length)[j]? at e
    rw [List.getElem?_map, List.getElem?_eq_getElem c, List.getElem?_range' c] at e
    exact h _ (List.getElem_mem c) (by simpa using e)
  unfold St.term
  simp only [val_bind, cost_bind, cost_tick, this, val_pure, cost_pure, and_self]

theorem entry_points (S : Sit b W I q s₀ now) (hI : I.Ok W) {e : Little.Item} (he : e ∈ ents q W I s₀) : e.pts.length ≤ W.n := by
  rw [(term_in S.given he).pts]
  refine (List.length_filter_le _ _).trans ?_
  have la := hI.labels
  have hc : (listOf W I s₀).length = (I.pop W s₀).card := by unfold listOf PaperText.Below.pl; rw [List.length_map, Finset.length_sort, Finset.card_map]
  rw [hc, ← Finset.card_image_of_injOn (f := Prod.snd) fun c hc c' hc' q => pop_each S.hW I s₀ c hc c' hc' (.inr q)]
  have : (I.pop W s₀).image Prod.snd ⊆ Finset.Ioc I.d I.e := fun y hy => by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
    have := (Finset.mem_filter.1 hc).2.2
    exact Finset.mem_Ioc.2 ⟨this.1, this.2⟩
  have := Finset.card_le_card this
  rw [Int.card_Ioc] at this; omega

/-- eq:pivots for the layers of the view. -/
theorem layers_thin (S : Sit b W I q s₀ now) {u D κ ω : ℕ} (h0 : s₀ ≤ u) (h1 : u ≤ D) (h : D ≤ now) (hω : Wide P q κ ω) {e : Little.Item} (he : e ∈ ents q W I s₀) {c : High σl} (hx : CellIs P K V q (listOf W I) (actOn W I) s₀ D e (.high c)) (G : List (Acc × Acc)) :
    ∃ Λ : ℕ, (transAt W I u e.term.l e.term.w ≤ Λ ∧ transAt W I D e.term.l e.term.w ≤ Λ) ∧ ∀ l ∈ (layersT K q c u D 0 c.lays G).val, l.ps.size * Λ ≤ ω * e.pts.length := by
  have t1 := thin_good S h0 (h1.trans h) he hx.1 hx
  have t2 := thin_good S (h0.trans h1) h he hx.1 hx
  refine ⟨2 * DynLIS.lis (e.pts.map Prod.snd), ⟨t1.1, t2.1⟩, fun v hv => ?_⟩
  have hm : v.ps ∈ c.lays.map Lay.ps := by rw [← (layers_spec K q c u D c.lays 0 G).2.1]; exact List.mem_map_of_mem hv
  obtain ⟨l, l1, l2⟩ := List.mem_map.1 hm
  rw [← l2]
  exact (t1.2 l l1).trans (Nat.mul_le_mul_right _ hω.bins)

/-- The box and the kind of a term. -/
theorem box_good (S : Sit b W I q s₀ now) {e : Little.Item} (he : e ∈ ents q W I s₀) : ((boxT e.term).In I.d I.e ∧ e.term.v ≤ e.term.w) ∧
    if decide (e.term.kind = .leaf) = true then e.term.l = e.term.v ∧ e.term.h = e.term.w else e.term.h < e.term.v := by
  have T := term_in S.given he
  have pl : I.d ≤ e.term.l ∧ e.term.w ≤ I.e := by rw [← S.site.labels.1, ← S.site.labels.2]; exact T.labels
  obtain ⟨s1, s2, s3, s4⟩ := T.site
  refine ⟨⟨⟨pl.1, s1, s4.trans pl.2, pl.1.trans s3, pl.2⟩, s2⟩, ?_⟩
  by_cases c : e.term.kind = .leaf
  · rw [if_pos (decide_eq_true c)]; exact ⟨(T.leaf c).2.1.symm, (T.leaf c).2.2⟩
  · rw [if_neg (by simpa using c)]; exact T.cross c

/-- The layers of a high term. -/
theorem layers_good (S : Sit b W I q s₀ now) (hP : P.Good K V) {u D κ N ω : ℕ} (h0 : s₀ ≤ u) (h1 : u ≤ D) (h : D ≤ now) {fin : Prop} (hω : Wide P q κ ω) (hN : 8 * (q.M + 1) * q.S ≤ N) {e : Little.Item} (he : e ∈ ents q W I s₀)
    {c : High σl} {g : Option Gap} (hx : CellIs P K V q (listOf W I) (actOn W I) s₀ D e (.high c)) (hg : GapOk W I e.term u D κ N fin (.high c : Little.Cell σs σl) g) :
    ∀ v ∈ (layersT K q c u D 0 c.lays (highGap g)).val, v.Good W I u D ω ω ω ω fin (boxT e.term) (seen W I u D e.term.l e.term.w) := by
  have T := term_in S.given he
  have cx := cell_ok S he hx hN
  have pl := cx.place S
  have cr := T.cross (by rw [hx.1]; decide)
  obtain ⟨-, x2, x3⟩ := cx.lays c rfl
  intro v hv
  obtain ⟨i, l, i1, rfl⟩ := (layers_spec K q c u D c.lays 0 (highGap g)).2.2 v hv
  rw [Nat.zero_add]
  match g, hg with
  | none, hg =>
    have z : seen W I u D e.term.l e.term.w = 0 := hg
    have L := legs_same S pl (x3 l (List.mem_of_getElem? i1)).piv h1 z
    refine lay_good S hP h0 h1 h hx hω cx cr i1 (a := (Acc.none, Acc.none)) ?_ (fun _ p => by omega) fun _ => ⟨rfl, rfl⟩
    rw [z]; exact ⟨none_is L.1, none_is L.2⟩
  | some (.high G), hg =>
    have len := hg.2.1.length_eq
    obtain ⟨i2, i3⟩ := List.getElem?_eq_some_iff.1 i1
    have i4 : i < G.length := by omega
    have e1 : (highGap (some (Gap.high G)))[i]?.getD (Acc.none, Acc.none) = G[i] := by change G[i]?.getD _ = _; rw [List.getElem?_eq_getElem i4]; rfl
    rw [e1]
    have a1 := (List.forall₂_iff_get.1 hg.2.1).2 i i2 i4
    rw [List.get_eq_getElem, List.get_eq_getElem, i3] at a1
    refine lay_good S hP h0 h1 h hx hω cx cr i1 a1 (fun f _ => ?_) fun z => absurd z (by have := hg.1; omega)
    have a2 := (List.forall₂_iff_get.1 (hg.2.2 f)).2 i i2 i4
    rw [List.get_eq_getElem, List.get_eq_getElem, i3] at a2
    exact a2

/-- A term with an ordinary body. -/
theorem good_ord {τ : TermView} {sd : Side} {u D ω : ℕ} {fin : Prop} (hb : τ.body = .ord sd) (h1 : τ.box.In I.d I.e ∧ τ.box.C₀ ≤ τ.box.C₁) (h2 : if τ.leaf then τ.box.X₀ = τ.box.C₀ ∧ τ.box.X₁ = τ.box.C₁ else τ.box.X₁ < τ.box.C₀)
    (h3 : sd.Good (full τ.box.X₀ τ.box.X₁ τ.box.C₀ τ.box.C₁) (transAt W I u) (transAt W I D) (seen W I u D τ.box.X₀ τ.box.C₁) ω ω (ω * seen W I u D τ.box.X₀ τ.box.C₁) (ω * seen W I u D τ.box.X₀ τ.box.C₁) fin)
    (h4 : 1 ≤ τ.size ∧ τ.points ≤ 2 * W.n) : τ.Good W I u D ω ω ω ω fin where
  box := h1
  kind := h2
  ord s h := by rw [hb] at h; injection h with h; subst h; exact h3
  high ls h := by rw [hb] at h; injection h
  thin ls h := by rw [hb] at h; injection h
  size := ⟨by unfold TermView.count; rw [hb]; exact h4.1, h4.2⟩

/-- A term with a high body. -/
theorem good_high {τ : TermView} {ls : List LayerView} {u D ω : ℕ} {fin : Prop} (hb : τ.body = .high ls) (h1 : τ.box.In I.d I.e ∧ τ.box.C₀ ≤ τ.box.C₁) (h2 : if τ.leaf then τ.box.X₀ = τ.box.C₀ ∧ τ.box.X₁ = τ.box.C₁ else τ.box.X₁ < τ.box.C₀)
    (h3 : τ.leaf = false ∧ 1 ≤ ls.length ∧ ls.length ≤ ω ∧ (∀ l ∈ ls, l.Good W I u D ω ω ω ω fin τ.box (seen W I u D τ.box.X₀ τ.box.C₁)) ∧ Dense W I ls τ.box u ∧ Dense W I ls τ.box D)
    (h4 : ∃ Λ : ℕ, (transAt W I u τ.box.X₀ τ.box.C₁ ≤ Λ ∧ transAt W I D τ.box.X₀ τ.box.C₁ ≤ Λ) ∧ ∀ l ∈ ls, l.ps.size * Λ ≤ ω * τ.points)
    (h5 : 1 + (ls.map fun l => l.ps.size).sum ≤ τ.size ∧ τ.points ≤ 2 * W.n) : τ.Good W I u D ω ω ω ω fin where
  box := h1
  kind := h2
  ord s h := by rw [hb] at h; injection h
  high ls' h := by rw [hb] at h; injection h with h; subst h; exact h3
  thin ls' h := by rw [hb] at h; injection h with h; subst h; exact h4
  size := ⟨by unfold TermView.count; rw [hb]; exact h5.1, h5.2⟩

/-- **Every term is right**, `lem:small`. -/
theorem term_good (S : Sit b W I q s₀ now) (hP : P.Good K V) (hI : I.Ok W) {u D κ N ω : ℕ} (h0 : s₀ ≤ u) (h1 : u ≤ D) (h : D ≤ now) {fin : Prop} (hω : Wide P q κ ω) (hN : 8 * (q.M + 1) * q.S ≤ N) (hη : q.η = PaperText.Below.bits W.n ^ 3) {e : Little.Item} (he : e ∈ ents q W I s₀)
    {x : Cell σs σl} {g : Option Gap} (hx : CellIs P K V q (listOf W I) (actOn W I) s₀ D e x) (hg : GapOk W I e.term u D κ N fin x g) : (termOf K q u D e x g).Good W I u D ω ω ω ω fin := by
  obtain ⟨b1, b2⟩ := box_good S he
  have pn : e.pts.length ≤ 2 * W.n := by have := entry_points S hI he; omega
  match x, hx, hg with
  | .ord o, hx, hg =>
    exact good_ord (sd := sideOf (ordRead K q o u) (ordRead K q o D) (ordGap g)) rfl b1 b2 ((ord_side S hP h0 h1 h hx hω (cell_ok S he hx hN) hg).mono le_rfl le_rfl (Nat.mul_le_mul_right _ hω.two) le_rfl) ⟨Nat.le_add_right 1 _, pn⟩
  | .high c, hx, hg =>
    have hk := hx.1
    obtain ⟨-, l2, -⟩ := layers_spec K q c u D c.lays 0 (highGap g)
    obtain ⟨-, x2, -⟩ := (cell_ok S he hx hN).lays c rfl
    have ln : (layersT K q c u D 0 c.lays (highGap g)).val.length = q.ws.length := by have := congrArg List.length l2; simp only [List.length_map] at this; omega
    have sz : 1 + ((layersT K q c u D 0 c.lays (highGap g)).val.map fun l => l.ps.size).sum ≤ 1 + cellPs (.high c : Cell σs σl) := by rw [cellPs_high, ← l2, List.map_map]; rfl
    exact good_high (ls := (layersT K q c u D 0 c.lays (highGap g)).val) rfl b1 b2
      ⟨by change decide (e.term.kind = .leaf) = false; rw [hk]; rfl, by rw [ln]; exact S.given.site.words.1, by rw [ln]; have := hω.look; omega, layers_good S hP h0 h1 h hω hN he hx hg,
        dense_good S hP h he hk hx hη l2 h0 h1, dense_good S hP h he hk hx hη l2 (h0.trans h1) le_rfl⟩ (layers_thin S h0 h1 h hω he hx _) ⟨sz, pn⟩

end RangeLIS.Short.Leaf
