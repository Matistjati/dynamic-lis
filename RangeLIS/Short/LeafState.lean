import RangeLIS.Short.LeafLoop
import RangeLIS.Short.BottomFacts

/-!
# Leaf units, part 11: the state

**Paper (short proof):** `lem:small`, `lem:prices`, `sec:periods`.

**`StIs`**: the state between the last save `u` and the present `D`: the small triangle of paper 2 at the date `D`, and for each term its change since `u`.  `act_event`, `act_finish`, `act_renew`, `st_still`: each command keeps it, with its price.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Leaf

open RangeLIS.Steps WaveLIS
open RangeLIS.Curve hiding Place Term
open RangeLIS.Curve.Little
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.PaperText.Below (Ev)
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (Term band incidentS incidentS_spec)
open RangeLIS.BelowHalf.Piece (Keep)
open RangeLIS.BelowHalf.Store (Table tableGood)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {P : Little.Parts} {b : ℕ} {W : Truth} {I : Place} {q : Site} {s₀ now : ℕ}

/-- The terms. -/
noncomputable def ents (q : Site) (W : Truth) (I : Place) (s₀ : ℕ) : List Little.Item := (partOf q (listOf W I s₀)).entries

noncomputable def triOf (K : Kit σs σl) (q : Site) (W : Truth) (I : Place) (s₀ D : ℕ) : Tri σs σl := triAt K q s₀ (listOf W I s₀) (actOn W I) (D - s₀)

structure StIs (K : Kit σs σl) (q : Site) (W : Truth) (I : Place) (s₀ u D κ N : ℕ) (fin : Prop) (s : St σs σl) : Prop where
  same : s.q = q ∧ s.u = u ∧ s.now = D
  tri : s.tri = triOf K q W I s₀ D
  empty : Table.Is 0 (ents q W I s₀).length s.gaps₀ fun _ => none
  gaps : ∃ F, Table.Is 0 (ents q W I s₀).length s.gaps F ∧ Marked F s.marks ∧ (∀ i, F i ≠ none → ∃ e ∈ ents q W I s₀, (e.id : ℤ) = i) ∧
    ∀ e ∈ ents q W I s₀, ∃ x, (triOf K q W I s₀ D).cell e = some x ∧ GapOk W I e.term u D κ N fin x (F e.id)

/-- Numbers that are large enough for the whole life. -/
structure Nice4 (P : Little.Parts) (q : Site) (κ N : ℕ) : Prop where
  rects : cutUnit P.PS P.PM q.n * q.S + 8 * (q.M + 1) * q.S ≤ N
  price : P.PR.unit (q.n + (q.S + 1) * N) 0 ≤ κ

theorem unit_le (P : Price) {n m : ℕ} (h : n ≤ m) : P.unit n 0 ≤ P.unit m 0 := by unfold Price.unit; have := DynLIS.CubeBlock.K3.lg_mono h; gcongr

theorem Nice4.at_ {κ N k : ℕ} (h : Nice4 P q κ N) (hk : k ≤ q.S + 1) : P.PR.unit (q.n + k * N) 0 ≤ κ := (unit_le _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)).trans h.price

theorem Nice4.one {κ N : ℕ} (h : Nice4 P q κ N) : P.PR.unit (q.n + N) 0 ≤ κ := by have := h.at_ (k := 1) (by omega); rwa [Nat.one_mul] at this

/-- The events of a life are at most the quota. -/
theorem seen_quota (S : Sit b W I q s₀ now) {u D : ℕ} (h0 : s₀ ≤ u) (h : u ≤ D) (h' : D ≤ now) (l w : ℤ) : seen W I u D l w ≤ q.quota := by
  have a : seen W I u D l w ≤ (I.own W u D).length := List.length_filter_le _ _
  have f := S.given.lasts.few
  rw [evs_own S.hW (h0.trans (h.trans h')), Place.own_split h0 (h.trans h'), Place.own_split h h', List.length_append, List.length_append] at f
  omega

theorem tri_same (S : Sit b W I q s₀ now) {D : ℕ} (h0 : s₀ ≤ D) : ∀ {D' : ℕ}, D ≤ D' → I.own W D D' = [] → triOf K q W I s₀ D' = triOf K q W I s₀ D := by
  intro D' h
  induction D', h using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ t ht ih =>
    intro h1
    rw [Place.own_split ht (Nat.le_succ t), List.append_eq_nil_iff] at h1
    rw [← ih h1.1]
    unfold triOf
    rw [show t + 1 - s₀ = t - s₀ + 1 by omega]
    simp only [triAt, show s₀ + (t - s₀) = t by omega, (act_none S.hW).2 h1.2]

/-- The cells at a date. -/
theorem cells_at (S : Sit b W I q s₀ now) (hP : P.Good K V) {D : ℕ} (h0 : s₀ ≤ D) (h : D ≤ now) : TriIs P K V q (listOf W I) (actOn W I) s₀ D (triOf K q W I s₀ D) := by
  have := tri_state hP S.given (D - s₀) (by omega)
  rwa [show s₀ + (D - s₀) = D by omega] at this

/-- One look into a table with one place for each term. -/
theorem look_le (S : Sit b W I q s₀ now) : tableGood.1.unit (ents q W I s₀).length 0 ≤ q.look := (far tableGood.1).2 q.n _ (tree_facts S.given).poly

theorem cell_get (S : Sit b W I q s₀ now) (hP : P.Good K V) {D : ℕ} (h0 : s₀ ≤ D) (h : D ≤ now) {e : Little.Item} (he : e ∈ ents q W I s₀) :
    ∃ x, (triOf K q W I s₀ D).cell e = some x ∧ ((triOf K q W I s₀ D).cells.get e.id).val = some x ∧ ((triOf K q W I s₀ D).cells.get e.id).cost ≤ q.look ∧ CellIs P K V q (listOf W I) (actOn W I) s₀ D e x := by
  have T := cells_at S hP h0 h
  obtain ⟨x, x1, x2⟩ := T.cell (tree_facts S.given) he
  obtain ⟨F, f1, -⟩ := T.cells
  have g := ((tableGood.2 (Cell σs σl) (ents q W I s₀).length 0 (ents q W I s₀).length (Int.natCast_nonneg _) (by omega)).2 _ F f1 e.id (Int.natCast_nonneg _) (by exact_mod_cast (tree_facts S.given).listed.small e he)).1.2
  exact ⟨x, x1, x1, g.trans (look_le S), x2⟩

/-! ### No event -/

theorem st_still (S : Sit b W I q s₀ now) (hP : P.Good K V) {u D D' κ N : ℕ} {fin : Prop} (hN : Nice4 P q κ N) (h0 : s₀ ≤ u) (h1 : u ≤ D) (h2 : D ≤ D') (h3 : D' ≤ now) (ho : I.own W D D' = []) {s : St σs σl} (h : StIs K q W I s₀ u D κ N fin s) :
    StIs K q W I s₀ u D' κ N False { s with now := D' } := by
  obtain ⟨F, f1, f2, f3, f4⟩ := h.gaps
  have e := tri_same (K := K) S (h0.trans h1) h2 ho
  refine ⟨⟨h.same.1, h.same.2.1, rfl⟩, h.tri.trans e.symm, h.empty, F, f1, f2, f3, fun y hy => ?_⟩
  obtain ⟨x, x1, x2⟩ := f4 y hy
  obtain ⟨x', x1', -, -, x3⟩ := cell_get S hP (h0.trans h1) (h2.trans h3) hy
  rw [x1] at x1'; cases x1'
  exact ⟨x, e ▸ x1, gap_rest S (cell_ok S hy x3 ((Nat.le_add_left _ _).trans hN.rects)) h1 h2 (seen_nil ho _ _) x2⟩

/-! ### One event -/

/-- The price of an event, for one unit of `S`. -/
def eventUnit (P : Little.Parts) (q : Site) (κ N : ℕ) : ℕ := P.step q * q.S + q.fan * (2 * q.look + gapUnit q κ N + 2 * q.look + 1) + 2 * q.fan + 4

theorem act_event (S : Sit b W I q s₀ now) (hP : P.Good K V) {u t κ N : ℕ} {fin : Prop} (hN : Nice4 P q κ N) (h0 : s₀ ≤ u) (h1 : u ≤ t) (h2 : t < now) {v : Ev} (ho : I.own W t (t + 1) = [v]) {s : St σs σl} (h : StIs K q W I s₀ u t κ N fin s) :
    let r := s.act K (t + 1) (.event v)
    StIs K q W I s₀ u (t + 1) κ N False r.val ∧ r.cost ≤ eventUnit P q κ N ∧ r.val.ids = s.ids ∧ r.val.info = s.info := by
  have hG := S.given
  have tf := tree_facts hG
  have ht := h0.trans h1
  obtain ⟨F, f1, f2, f3, f4⟩ := h.gaps
  obtain ⟨n1, n2, n3⟩ := incidentS_spec (partOf_spec hG) v.c.2 tf.deep
  have pt : s.tri.part = partOf q (listOf W I s₀) := by rw [h.tri]; exact (cells_at S hP ht h2.le).part
  have tr : (triEventT K q (t + 1) v.ins v.c s.tri).val = triOf K q W I s₀ (t + 1) := by
    rw [h.tri]
    unfold triOf
    rw [show t + 1 - s₀ = t - s₀ + 1 by omega]
    simp only [triAt, show s₀ + (t - s₀) = t by omega, act_one ho]
  have tc : (triEventT K q (t + 1) v.ins v.c s.tri).cost ≤ P.step q * q.S := by rw [h.tri]; exact (tri_event hP hG ht h2 (act_one ho) (cells_at S hP ht h2.le)).2.2
  set es := (partOf q (listOf W I s₀)).entries.filter fun e => decide (e.term.Sees v.c.2) with hes
  have sub : es.Sublist (ents q W I s₀) := List.filter_sublist
  have sees : ∀ e ∈ es, e ∈ ents q W I s₀ ∧ e.term.Sees v.c.2 := fun e he => by
    obtain ⟨x, y⟩ := List.mem_filter.1 he; exact ⟨x, of_decide_eq_true y⟩
  -- the cells after the event
  have mv : ∀ e ∈ ents q W I s₀, ∀ x, (triOf K q W I s₀ t).cell e = some x → (triOf K q W I s₀ (t + 1)).cell e = some (if e.term.Sees v.c.2 then (cellEventT K q (t + 1) v.ins v.c x).val else x) := fun e he x hx => by
    have m := tri_moves hP hG (i := t - s₀) (by omega) he
    rw [show s₀ + (t - s₀) = t by omega, act_one ho] at m
    unfold triOf at hx ⊢
    rw [show t + 1 - s₀ = t - s₀ + 1 by omega, m]
    dsimp only
    rw [hx]
    split_ifs <;> rfl
  obtain ⟨F', g1, g2, g3, g4, g5⟩ := gaps_loop (K := K) (q := q) (up := v.ins) (z := v.c) (old := s.tri.cells) (new := (triEventT K q (t + 1) v.ins v.c s.tri).val.cells) (C := 2 * q.look + gapUnit q κ N)
    (Q := fun e g => ∃ x, (triOf K q W I s₀ (t + 1)).cell e = some x ∧ GapOk W I e.term u (t + 1) κ N False x (some g)) es s.gaps F s.marks f1 (tf.listed.sub sub) f2 fun e he => by
    obtain ⟨e1, e2⟩ := sees e he
    obtain ⟨x, x1, x2⟩ := f4 e e1
    obtain ⟨x', x1', y1, y2, y3⟩ := cell_get S hP ht h2.le e1
    rw [x1] at x1'; cases x1'
    have w1 := mv e e1 x x1
    rw [if_pos e2] at w1
    obtain ⟨z, z0, z1, z2, -⟩ := cell_get S hP (ht.trans (Nat.le_succ t)) h2 e1
    rw [w1] at z0; cases z0
    obtain ⟨p1, p2⟩ := gap_push S hP e1 ht h2 ho e2 y3 h1 x2 hN.rects hN.one (old := s.tri.cells) (new := (triEventT K q (t + 1) v.ins v.c s.tri).val.cells) (j := e.id) (lk := q.look) (by rw [h.tri]; exact ⟨y1, y2⟩) (by rw [tr]; exact ⟨z1, z2⟩)
    exact ⟨⟨_, w1, p1⟩, p2⟩
  have ev : (s.act K (t + 1) (.event v)).val = { s with now := t + 1, tri := (triEventT K q (t + 1) v.ins v.c s.tri).val, gaps := (gapsT K q v.ins v.c s.tri.cells (triEventT K q (t + 1) v.ins v.c s.tri).val.cells es (s.gaps, s.marks)).val.1, marks := (gapsT K q v.ins v.c s.tri.cells (triEventT K q (t + 1) v.ins v.c s.tri).val.cells es (s.gaps, s.marks)).val.2 } := by
    simp only [St.act, val_bind, val_pure, h.same.1, pt, n1]
  have ec : (s.act K (t + 1) (.event v)).cost = (triEventT K q (t + 1) v.ins v.c s.tri).cost + ((incidentS v.c.2 (partOf q (listOf W I s₀))).cost + (gapsT K q v.ins v.c s.tri.cells (triEventT K q (t + 1) v.ins v.c s.tri).val.cells es (s.gaps, s.marks)).cost) := by
    simp only [St.act, val_bind, cost_bind, cost_pure, h.same.1, pt, n1]; rfl
  refine ⟨?_, ?_, by rw [ev], by rw [ev]⟩
  · rw [ev]
    refine ⟨⟨h.same.1, h.same.2.1, rfl⟩, tr, h.empty, F', g1, g2, fun i hi => ?_, fun e he => ?_⟩
    · by_cases c : ∀ e ∈ es, (e.id : ℤ) ≠ i
      · rw [g4 i c] at hi; exact f3 i hi
      · push_neg at c; obtain ⟨e, he, h⟩ := c; exact ⟨e, (sees e he).1, h⟩
    · by_cases c : e.term.Sees v.c.2
      · obtain ⟨g, w1, x, w2, w3⟩ := g3 e (List.mem_filter.2 ⟨he, decide_eq_true c⟩)
        exact ⟨x, w2, w1 ▸ w3⟩
      · obtain ⟨x, x1, x2⟩ := f4 e he
        obtain ⟨x', x1', -, -, y3⟩ := cell_get S hP ht h2.le he
        rw [x1] at x1'; cases x1'
        have w1 := mv e he x x1
        rw [if_neg c] at w1
        refine ⟨x, w1, ?_⟩
        rw [g4 e.id fun e' he' i => ?_]
        · exact gap_rest S (cell_ok S he y3 ((Nat.le_add_left _ _).trans hN.rects)) h1 (Nat.le_succ t) (by rw [seen_one ho]; exact if_neg c) x2
        · have : e' = e := by
            by_contra n
            have i' : e'.id = e.id := by exact_mod_cast i
            obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem (sees e' he').1
            obtain ⟨b', hb, rfl⟩ := List.getElem_of_mem he
            have pw := List.pairwise_iff_getElem.1 tf.listed.apart
            rcases lt_trichotomy a b' with l | l | l
            · exact pw a b' ha hb l i'
            · subst l; exact n rfl
            · exact pw b' a hb ha l i'.symm
          subst this; exact c (sees _ he').2
  · rw [ec]
    have lk := look_le S
    have n2' : es.length ≤ q.many * lg q.n + 1 := by rw [← n1]; exact n2
    have fan : q.many * lg q.n + 1 ≤ q.fan ∧ 2 * (q.many + 1) * lg q.n ≤ 2 * q.fan := by
      have : q.fan = (q.many + 1) * lg q.n + (q.many + 1) + 1 := by unfold Site.fan; ring
      constructor <;> nlinarith [Nat.zero_le (lg q.n)]
    unfold eventUnit
    have n3' : (incidentS v.c.2 (partOf q (listOf W I s₀))).cost ≤ 2 * (q.many + 1) * lg q.n + 3 := n3
    have g5' : es.length * (2 * q.look + gapUnit q κ N + 2 * tableGood.1.unit (ents q W I s₀).length 0 + 1) ≤ q.fan * (2 * q.look + gapUnit q κ N + 2 * q.look + 1) := Nat.mul_le_mul (n2'.trans fan.1) (by omega)
    have := fan.2
    omega

end RangeLIS.Short.Leaf
