import RangeLIS.Curve.BTri

/-!
# B4, a small triangle: one event, and the state at every date

**Paper:** `lem:small`, `lem:small-lists`.

**`tri_event`**: `≲ S`: only the terms that see the height change, and there are `≲ 1` of them.
**`tri_state`**: `TriIs` at every date of the life, for the program `triAt`.
**`tri_moves`**: what happens to one cell at one date.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (Term band incidentS incidentS_spec)
open RangeLIS.BelowHalf.Piece (Turns Keep)
open RangeLIS.BelowHalf.Store (Table tableGood)
open RangeLIS.BelowHalf.Route (Shelf)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {P : Parts} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ now : ℕ}

/-- The price of an event, for one unit of `S`. -/
def Parts.step (P : Parts) (q : Site) : ℕ := q.fan * (P.cell q + 2 * q.look + 5) + 2 * lg q.n + 5

theorem Parts.step_slight (P : Parts) : Slight P.step := ((Slight.fan.mul ((P.slight.add ((Slight.const 2).mul .look)).add (.const 5))).add ((Slight.const 2).mul .log)).add (.const 5)

/-- **One event of a triangle.** -/
theorem tri_event (hP : P.Good K V) (hG : Given q Z act s₀ now) {cur : ℕ} (h0 : s₀ ≤ cur) (hc : cur < now) {a : Bool × Point} (ha : act cur = some a) {D : Tri σs σl} (h : TriIs P K V q Z act s₀ cur D) : let r := triEventT K q (cur + 1) a.1 a.2 D
    TriIs P K V q Z act s₀ (cur + 1) r.val ∧
      (∀ e ∈ (partOf q (Z s₀)).entries, r.val.cell e = if e.term.Sees a.2.2 then (D.cell e).map fun x => (cellEventT K q (cur + 1) a.1 a.2 x).val else D.cell e) ∧ r.cost ≤ P.step q * q.S := by
  have tf := tree_facts hG
  have hq := hG.site
  have tr := hG.story.at_ h0 hc ha
  have Y := hG.story.holds h0 hc.le
  have Y' := hG.story.holds (h0.trans (Nat.le_succ _)) hc
  obtain ⟨n1, n2, n3⟩ := incidentS_spec (partOf_spec hG) a.2.2 tf.deep
  have sub : ((partOf q (Z s₀)).entries.filter fun e => decide (e.term.Sees a.2.2)).Sublist (partOf q (Z s₀)).entries := List.filter_sublist
  obtain ⟨F, f1, f2⟩ := h.cells
  set es := (partOf q (Z s₀)).entries.filter fun e => decide (e.term.Sees a.2.2) with hes
  have sees : ∀ e ∈ es, e ∈ (partOf q (Z s₀)).entries ∧ e.term.Sees a.2.2 := fun e he => by
    obtain ⟨x, y⟩ := List.mem_filter.1 he; exact ⟨x, of_decide_eq_true y⟩
  obtain ⟨F', g1, g2, g3, g4⟩ := cells_event (K := K) (q := q) (s := cur + 1) (up := a.1) (z := a.2) (C := P.cell q * q.S) es D.cells F f1 (tf.listed.sub sub) fun e he => by
    obtain ⟨x, x1, x2⟩ := f2 e (sees e he).1
    exact ⟨x, x1, (cell_event hP hG (sees e he).1 hc ha (sees e he).2 x2).2⟩
  set N := (partOf q (Z s₀)).entries.length with hN
  have tl : tableGood.1.unit N 0 ≤ q.look := (far tableGood.1).2 q.n N tf.poly
  obtain ⟨k, k1, k2⟩ := h.pts
  have hz : q.a ≤ a.2.1 ∧ a.2.1 ≤ q.b := by
    cases up : a.1 with
    | true => rw [up] at tr; have := (Y'.inside a.2 tr.1).1; exact ⟨this.1.le, this.2⟩
    | false => rw [up] at tr; have := (Y.inside a.2 tr.1).1; exact ⟨this.1.le, this.2⟩
  obtain ⟨p1, p2⟩ := Shelf.put_spec hq.slab.2 k2 tr Y.sorted Y'.sorted hz
  have v : (triEventT K q (cur + 1) a.1 a.2 D).val = ⟨D.s₀, D.part, (cellsEventT K q (cur + 1) a.1 a.2 es D.cells).val, (D.pts.put a.2 a.1).val, D.birth⟩ := by
    simp only [triEventT, val_bind, val_pure, h.part, n1]
  have w : (triEventT K q (cur + 1) a.1 a.2 D).cost = (incidentS a.2.2 (partOf q (Z s₀))).cost + ((cellsEventT K q (cur + 1) a.1 a.2 es D.cells).cost + ((D.pts.put a.2 a.1).cost + 0)) := by
    simp only [triEventT, cost_bind, cost_pure, h.part, n1]
  dsimp only
  rw [v, w]
  have idn : ∀ e ∈ (partOf q (Z s₀)).entries, e ∉ es → ∀ e' ∈ es, (e'.id : ℤ) ≠ e.id := fun e he hn e' he' c => by
    have c' : e'.id = e.id := by exact_mod_cast c
    have := List.pairwise_map.2 tf.listed.apart
    have inj := List.inj_on_of_nodup_map (f := BelowHalf.Entry.id) (l := (partOf q (Z s₀)).entries) this (sees e' he').1 he c'
    exact hn (inj ▸ he')
  have now_ : ∀ e ∈ (partOf q (Z s₀)).entries, ∀ x, F e.id = some x → F' e.id = some (if e.term.Sees a.2.2 then (cellEventT K q (cur + 1) a.1 a.2 x).val else x) := fun e he x hx => by
    by_cases hs : e.term.Sees a.2.2
    · rw [if_pos hs]; exact g2 e (List.mem_filter.2 ⟨he, decide_eq_true hs⟩) x hx
    · rw [if_neg hs, g3 _ (idn e he fun g => hs (sees e g).2)]; exact hx
  have get : ∀ (T : Table (Cell σs σl)) (G : ℤ → Option (Cell σs σl)), Table.Is 0 N T G → ∀ e ∈ (partOf q (Z s₀)).entries, (T.get e.id).val = G e.id := fun T G hT e he =>
    ((tableGood.2 (Cell σs σl) N 0 N (Int.natCast_nonneg _) (by omega)).2 T G hT e.id (Int.natCast_nonneg _) (by exact_mod_cast tf.listed.small e he)).1.1
  refine ⟨⟨h.start, h.part, h.birth, ⟨F', g1, fun e he => ?_⟩, k + 1, ?_, p1⟩, fun e he => ?_, ?_⟩
  · obtain ⟨x, x1, x2⟩ := f2 e he
    refine ⟨_, now_ e he x x1, ?_⟩
    by_cases hs : e.term.Sees a.2.2
    · rw [if_pos hs]; exact (cell_event hP hG he hc ha hs x2).1
    · rw [if_neg hs]; exact x2.rest (evT_eq_zero.2 fun b hb => by rw [ha, Option.some_inj] at hb; subst hb; exact hs)
  · rw [evs_succ _ h0]
    have : evAll act cur = 1 := by unfold evAll; rw [ha]; rfl
    omega
  · obtain ⟨x, x1, x2⟩ := f2 e he
    unfold Tri.cell
    rw [get _ _ g1 e he, get _ _ f1 e he, now_ e he x x1, x1]
    split_ifs <;> rfl
  · have S1 : 1 ≤ q.S := hq.spot.scale.1
    have fan : q.fan = q.many * lg q.n + q.many + lg q.n + 1 + 1 := by unfold Site.fan; ring
    have n2' : es.length ≤ q.fan := by rw [n1] at n2; exact n2.trans (by omega)
    have n3' : (incidentS a.2.2 (partOf q (Z s₀))).cost ≤ 2 * q.fan + 3 := n3.trans (by rw [fan]; nlinarith)
    have y1 : es.length * (P.cell q * q.S + 2 * tableGood.1.unit N 0 + 1) ≤ q.fan * (P.cell q * q.S + 2 * q.look + 1) := Nat.mul_le_mul n2' (by omega)
    have y2 : q.fan * (2 * q.look + 1) + 2 * q.fan + lg q.n + 6 ≤ (q.fan * (2 * q.look + 5) + 2 * lg q.n + 5) * q.S := by
      refine le_trans ?_ (Nat.le_mul_of_pos_right _ S1)
      nlinarith [Nat.zero_le (q.fan * q.look)]
    have y3 : P.step q * q.S = q.fan * (P.cell q * q.S) + (q.fan * (2 * q.look + 5) + 2 * lg q.n + 5) * q.S := by unfold Parts.step; ring
    have y4 : q.fan * (P.cell q * q.S + 2 * q.look + 1) = q.fan * (P.cell q * q.S) + q.fan * (2 * q.look + 1) := by ring
    rw [y3]
    have p2' : (D.pts.put a.2 a.1).cost ≤ lg q.n + 2 := p2
    omega

/-- A date without an event of the triangle. -/
theorem TriIs.rest {D : Tri σs σl} (h : TriIs P K V q Z act s₀ now D) (h0 : s₀ ≤ now) (ha : act now = none) (hz : Z (now + 1) = Z now) : TriIs P K V q Z act s₀ (now + 1) D := by
  obtain ⟨F, f1, f2⟩ := h.cells
  obtain ⟨k, k1, k2⟩ := h.pts
  refine ⟨h.start, h.part, h.birth, ⟨F, f1, fun e he => ?_⟩, k, ?_, hz ▸ k2⟩
  · obtain ⟨x, x1, x2⟩ := f2 e he
    exact ⟨x, x1, x2.rest (evT_eq_zero.2 fun b hb => by rw [ha] at hb; cases hb)⟩
  · rw [evs_succ _ h0]; exact k1.trans (by omega)

/-- **The state of a triangle at every date of its life.** -/
theorem tri_state (hP : P.Good K V) (hG : Given q Z act s₀ now) : ∀ i, s₀ + i ≤ now → TriIs P K V q Z act s₀ (s₀ + i) (triAt K q s₀ (Z s₀) act i)
  | 0, _ => (tri_build hP triangleGood.2 hG).1
  | i + 1, hi => by
    have ih := tri_state hP hG i (by omega)
    cases ha : act (s₀ + i) with
    | none =>
      have e : triAt K q s₀ (Z s₀) act (i + 1) = triAt K q s₀ (Z s₀) act i := by simp only [triAt, ha]
      rw [e]
      have := hG.story.turn (s₀ + i) (by omega) (by omega)
      rw [ha] at this
      exact ih.rest (by omega) ha this
    | some a =>
      have e : triAt K q s₀ (Z s₀) act (i + 1) = (triEventT K q (s₀ + i + 1) a.1 a.2 (triAt K q s₀ (Z s₀) act i)).val := by simp only [triAt, ha]
      rw [e]
      exact (tri_event hP hG (by omega) (by omega) ha ih).1

/-- **What happens to one cell at one date**: only an event on its span changes it, and only by its own program. -/
theorem tri_moves (hP : P.Good K V) (hG : Given q Z act s₀ now) {i : ℕ} (hi : s₀ + i < now) {e : Item} (he : e ∈ (partOf q (Z s₀)).entries) :
    (triAt K q s₀ (Z s₀) act (i + 1)).cell e = match act (s₀ + i) with
      | none => (triAt K q s₀ (Z s₀) act i).cell e
      | some a => if e.term.Sees a.2.2 then ((triAt K q s₀ (Z s₀) act i).cell e).map fun x => (cellEventT K q (s₀ + i + 1) a.1 a.2 x).val else (triAt K q s₀ (Z s₀) act i).cell e := by
  cases ha : act (s₀ + i) with
  | none => simp only [triAt, ha]
  | some a =>
    have := (tri_event hP hG (by omega) hi ha (tri_state hP hG i hi.le)).2.1 e he
    simp only [triAt, ha]; exact this

/-- The cells at the birth. -/
theorem tri_first (hP : P.Good K V) (hG : Given q Z act s₀ now) {e : Item} (he : e ∈ (partOf q (Z s₀)).entries) : (triAt K q s₀ (Z s₀) act 0).cell e = some (cellBuildT K q s₀ e).val := by
  obtain ⟨F, f1, f2⟩ := tri_table (K := K) (q := q) (Z := Z) (act := act) (s₀ := s₀) hP hG
  have g := ((tableGood.2 (Cell σs σl) (partOf q (Z s₀)).entries.length 0 (partOf q (Z s₀)).entries.length (Int.natCast_nonneg _) (by omega)).2 _ F f1 e.id (Int.natCast_nonneg _) (by exact_mod_cast (tree_facts hG).listed.small e he)).1.1
  exact g.trans (f2 e he)

end RangeLIS.Curve.Little
