import RangeLIS.Short.LeafHigh
import RangeLIS.Short.LeafDefs
import RangeLIS.Curve.BTriEvent

/-!
# Leaf units, part 9: the change of one term

**Paper (short proof):** `lem:small`, `lem:prices`.

**`GapOk`**: the stored change of the term with the cell `x` between the dates `u` and `D`; `none`: no event has concerned it.  **`gap_push`**: the event of the term; `gap_rest`: an event that does not concern it; **`gap_close`**: `finish`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Leaf

open RangeLIS.Steps WaveLIS
open RangeLIS.Curve hiding Place Term
open RangeLIS.Curve.Little
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.PaperText.Below (Ev)
open DynLIS.CubeOuter (Price)
open RangeLIS.BelowHalf (Term band)
open RangeLIS.BelowHalf.Piece (Keep)
open RangeLIS.BelowHalf.Store (Table)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {P : Little.Parts} {b : ℕ} {W : Truth} {I : Place} {q : Site} {s₀ now : ℕ}

/-- **The stored change of a term is right.** -/
def GapOk (W : Truth) (I : Place) (t : Term) (u D κ N : ℕ) (fin : Prop) : Cell σs σl → Option Gap → Prop
  | _, none => seen W I u D t.l t.w = 0
  | .ord _, some (.ord a) => 0 < seen W I u D t.l t.w ∧ a.Is t.l t.h t.v t.w (transAt W I u) (transAt W I D) (seen W I u D t.l t.w) κ N ∧
      (fin → ∃ T, a.flat = some T ∧ Exact T (full t.l t.h t.v t.w) (fun i z => transAt W I D i z - transAt W I u i z) κ)
  | .high c, some (.high G) => 0 < seen W I u D t.l t.w ∧ LaysAre W I t u D (seen W I u D t.l t.w) κ N c.lays G ∧ (fin → Closed c.lays t W I u D κ G)
  | _, _ => False

/-- What is fixed for a term and its cell. -/
structure CellOk (I : Place) (q : Site) (t : Term) (N : ℕ) (x : Cell σs σl) : Prop where
  takes : q.spot.Takes t
  labels : q.d ≤ t.l ∧ t.w ≤ q.e
  lays : ∀ c, x = .high c → c.t = t ∧ c.lays.length = q.ws.length ∧ ∀ l ∈ c.lays, LayOk I q t N l

theorem CellOk.place (S : Sit b W I q s₀ now) {t : Term} {N : ℕ} {x : Cell σs σl} (h : CellOk I q t N x) : I.d ≤ t.l ∧ t.w ≤ I.e := by rw [← S.site.labels.1, ← S.site.labels.2]; exact h.labels

theorem lay_ok (S : Sit b W I q s₀ now) {t : Term} {k κ N : ℕ} {l : Lay} (h : LayIs q t (listOf W I s₀) k l κ) (hN : 8 * (q.M + 1) * q.S ≤ N) : LayOk I q t N l := by
  refine ⟨pivots_of S.site h, h.some, ?_, h.few⟩
  refine le_trans ?_ hN
  have hq := S.given.site
  have S1 : 1 ≤ q.S := hq.spot.scale.1
  have m : (band (listOf W I s₀) t.l t.w).length ≤ 2 * (q.S * q.S) := by
    refine (List.length_filter_le _ _).trans (S.given.lasts.small.trans ?_)
    have := hq.quota_le.1
    nlinarith
  have w : l.ps.size * q.S ≤ 4 * (q.M + 1) * (2 * (q.S * q.S)) := by
    refine le_trans ?_ (h.wide.trans (Nat.mul_le_mul_left _ m))
    refine Nat.mul_le_mul_right _ ?_
    have : 1 ≤ 1 + 2 ^ k := Nat.le_add_right _ _
    nlinarith
  exact Nat.le_of_mul_le_mul_right (w.trans (le_of_eq (by ring))) S1

theorem cell_ok (S : Sit b W I q s₀ now) {e : Little.Item} (he : e ∈ (partOf q (listOf W I s₀)).entries) {D : ℕ} {x : Cell σs σl} (h : CellIs P K V q (listOf W I) (actOn W I) s₀ D e x) {N : ℕ} (hN : 8 * (q.M + 1) * q.S ≤ N) :
    CellOk I q e.term N x := by
  have T := term_in S.given he
  refine ⟨T.takes S.given.site, T.labels, fun c hc => ?_⟩
  subst hc
  obtain ⟨-, h2, k, date, ver, h3⟩ := h
  exact ⟨h2, h3.count, fun l hl => lay_ok S (h2 ▸ h3.lays l hl) hN⟩

/-! ### No event -/

theorem near_nil {S : BelowHalf.Meet.Shape} {A B : BelowHalf.Meet.Mat} (h : Low.Near S 0 A B) : ∀ i z, S.Feas i z → B i z = A i z := by
  obtain ⟨N, p, e⟩ := h
  cases p
  exact fun i z f => (e i z f).symm

theorem trans_same (S : Sit b W I q s₀ now) {t : Term} (hl : I.d ≤ t.l ∧ t.w ≤ I.e) {u D : ℕ} (h : u ≤ D) (h0 : seen W I u D t.l t.w = 0) : ∀ i z, (full t.l t.h t.v t.w).Feas i z → transAt W I D i z = transAt W I u i z :=
  near_nil (h0 ▸ trans_near S.hW S.slab h hl.1 hl.2 le_rfl le_rfl)

theorem legs_same (S : Sit b W I q s₀ now) {t : Term} (hl : I.d ≤ t.l ∧ t.w ≤ I.e) {ps : Array PaperText.Below.Pt} (hp : Pivots I t ps) {u D : ℕ} (h : u ≤ D) (h0 : seen W I u D t.l t.w = 0) :
    (∀ i z, (full t.l t.h 1 ps.size).Feas i z → flAt W I ps D i z = flAt W I ps u i z) ∧ ∀ i z, (full 1 ps.size t.v t.w).Feas i z → slAt W I ps D i z = slAt W I ps u i z :=
  ⟨near_nil (h0 ▸ first_near S.hW S.slab h hl.1 hl.2 hp.marks le_rfl fun p h1 h2 => (hp.inside p h1 h2).2),
    near_nil (h0 ▸ second_near S.hW S.slab h hl.1 hl.2 hp.marks le_rfl fun p h1 h2 => (hp.inside p h1 h2).1.le)⟩

theorem lays_none (S : Sit b W I q s₀ now) {t : Term} (hl : I.d ≤ t.l ∧ t.w ≤ I.e) {u D κ N : ℕ} (h : u ≤ D) (h0 : seen W I u D t.l t.w = 0) : ∀ B : List Lay, (∀ l ∈ B, LayOk I q t N l) → LaysAre W I t u D 0 κ N B (B.map fun _ => (Acc.none, Acc.none))
  | [], _ => .nil
  | l :: B, hB => .cons (let L := legs_same S hl (hB l List.mem_cons_self).piv h h0; ⟨none_is L.1, none_is L.2⟩) (lays_none S hl h h0 B fun l hl => hB l (List.mem_cons_of_mem _ hl))

/-- The accumulator of an ordinary term. -/
theorem gap_ord (S : Sit b W I q s₀ now) {t : Term} {N : ℕ} {o : Ordi σs} (hx : CellOk I q t N (.ord o : Cell σs σl)) {u D κ : ℕ} {fin : Prop} (h : u ≤ D) {g : Option Gap} (hg : GapOk W I t u D κ N fin (.ord o : Cell σs σl) g) :
    (ordGap g).Is t.l t.h t.v t.w (transAt W I u) (transAt W I D) (seen W I u D t.l t.w) κ N := by
  match g, hg with
  | none, hg => have h0 : seen W I u D t.l t.w = 0 := hg; rw [h0]; exact none_is (trans_same S (hx.place S) h h0)
  | some (.ord a), hg => exact hg.2.1

/-- The accumulators of a high term. -/
theorem gap_high (S : Sit b W I q s₀ now) {t : Term} {N : ℕ} {c : High σl} (hx : CellOk I q t N (.high c : Cell σs σl)) {u D κ : ℕ} {fin : Prop} (h : u ≤ D) {g : Option Gap} (hg : GapOk W I t u D κ N fin (.high c : Cell σs σl) g) :
    LaysAre W I t u D (seen W I u D t.l t.w) κ N c.lays (highGapT c g).val ∧ (highGapT c g).cost ≤ q.ws.length + 1 := by
  match g, hg with
  | none, hg =>
    have h0 : seen W I u D t.l t.w = 0 := hg
    obtain ⟨-, x2, x3⟩ := hx.lays c rfl
    simp only [highGapT, val_mapL, cost_mapL, x2]
    rw [h0]; exact ⟨lays_none S (hx.place S) h h0 _ x3, le_rfl⟩
  | some (.high G), hg => exact ⟨hg.2.1, Nat.zero_le _⟩

/-! ### Events -/

/-- An event elsewhere, or no event. -/
theorem gap_rest (S : Sit b W I q s₀ now) {t : Term} {N : ℕ} {x : Cell σs σl} (hx : CellOk I q t N x) {u D D' κ : ℕ} {fin : Prop} (h : u ≤ D) (h' : D ≤ D') (h0 : seen W I D D' t.l t.w = 0) {g : Option Gap} (hg : GapOk W I t u D κ N fin x g) :
    GapOk W I t u D' κ N False x g := by
  have hs : seen W I u D' t.l t.w = seen W I u D t.l t.w := by rw [seen_two h h', h0, Nat.add_zero]
  match x, g, hg with
  | _, none, hg => exact hs.trans hg
  | .ord o, some (.ord a), hg => exact ⟨hs ▸ hg.1, hs ▸ hg.2.1.congr (fun _ _ _ => rfl) (trans_same S (hx.place S) h' h0), False.elim⟩
  | .high c, some (.high G), hg =>
    obtain ⟨-, -, x3⟩ := hx.lays c rfl
    refine ⟨hs ▸ hg.1, ?_, False.elim⟩
    rw [hs]
    refine List.Forall₂.imp (fun _ _ q => q) ?_
    have key : ∀ (B : List Lay) (G : List (Acc × Acc)), (∀ l ∈ B, LayOk I q t N l) → LaysAre W I t u D (seen W I u D t.l t.w) κ N B G → LaysAre W I t u D' (seen W I u D t.l t.w) κ N B G := by
      intro B G hB hG
      induction hG with
      | nil => exact .nil
      | @cons l a B G h1 _ ih =>
        obtain ⟨e1, e2⟩ := legs_same S (hx.place S) (hB l List.mem_cons_self).piv h' h0
        exact .cons ⟨h1.1.congr (fun _ _ _ => rfl) e1, h1.2.congr (fun _ _ _ => rfl) e2⟩ (ih fun l hl => hB l (List.mem_cons_of_mem _ hl))
    exact key _ _ x3 hg.2.1

/-- The price of an event for one term, besides two looks into the tables. -/
def gapUnit (q : Site) (κ N : ℕ) : ℕ := (Log.price₂.1).unit q.n 0 + (q.ws.length + 1) + (q.ws.length * (2 * (N + 1) + 2 * ((κ + 1) * (N + 1)) + 1) + 1) + (N + (κ + 1) * (N + 1))

/-- **The event of a term.** -/
theorem gap_push (S : Sit b W I q s₀ now) (hP : P.Good K V) {e : Little.Item} (he : e ∈ (partOf q (listOf W I s₀)).entries) {cur : ℕ} (h0 : s₀ ≤ cur) (hc : cur < now) {v : Ev} (ho : I.own W cur (cur + 1) = [v]) (hs : e.term.Sees v.c.2)
    {x : Cell σs σl} (hx : CellIs P K V q (listOf W I) (actOn W I) s₀ cur e x) {u κ N : ℕ} (hu : u ≤ cur) {fin : Prop} {g : Option Gap} (hg : GapOk W I e.term u cur κ N fin x g) (hN : cutUnit P.PS P.PM q.n * q.S + 8 * (q.M + 1) * q.S ≤ N)
    (hκ : P.PR.unit (q.n + N) 0 ≤ κ) {old new : Table (Cell σs σl)} {j lk : ℕ} (h1 : (old.get j).val = some x ∧ (old.get j).cost ≤ lk) (h2 : (new.get j).val = some (cellEventT K q (cur + 1) v.ins v.c x).val ∧ (new.get j).cost ≤ lk) :
    let r := gapT K q v.ins v.c old new j g
    GapOk W I e.term u (cur + 1) κ N False (cellEventT K q (cur + 1) v.ins v.c x).val (some r.val) ∧ r.cost ≤ 2 * lk + gapUnit q κ N := by
  have cx := cell_ok S he hx ((Nat.le_add_left _ _).trans hN)
  have hx' := (cell_event hP S.given he hc (act_one ho) hs hx).1
  have k1 : seen W I u (cur + 1) e.term.l e.term.w = seen W I u cur e.term.l e.term.w + 1 := by
    rw [seen_two hu (Nat.le_succ cur), seen_one ho, if_pos (show e.term.l < v.c.2 ∧ v.c.2 ≤ e.term.w from hs)]
  cases x with
  | ord o =>
    obtain ⟨-, b2, date, ver, c⟩ := hx
    have hg' := gap_ord S cx hu hg
    have p := ord_push S hP.quick hP.mask hP.rect (o := o) (b2 ▸ cx.takes) (b2 ▸ cx.labels) hc c ho (b2 ▸ hs) (g := ordGap g) (b2 ▸ hg') ((Nat.le_add_right _ _).trans hN) hκ
    simp only [val_bind, cost_bind] at p
    simp only [cellEventT, val_bind, val_pure] at h2 ⊢
    simp only [gapT, val_bind, cost_bind, h2.1, h1.1, val_pure, cost_pure]
    refine ⟨⟨by omega, ?_, False.elim⟩, ?_⟩
    · rw [k1, ← b2]; exact b2 ▸ p.1
    · have := p.2; have := h1.2; have := h2.2; unfold gapUnit; omega
  | high c =>
    obtain ⟨g1, g2⟩ := gap_high S cx hu hg
    obtain ⟨x1, x2, x3⟩ := cx.lays c rfl
    obtain ⟨-, b2, k, date, ver, c'⟩ := hx
    obtain ⟨⟨t1, t2⟩, -, -⟩ := high_event hP.quick hP.edge P.PF hP.rect S.given (x1 ▸ cx.takes) hc c' (act_one ho) (x1 ▸ hs)
    simp only [cellEventT, val_bind, val_pure] at h2 hx' ⊢
    obtain ⟨-, -, k', date', ver', c2⟩ := hx'
    obtain ⟨U, u1, u2, u3⟩ := step_top c2 h0 (act_one ho) (by rw [t1, x1]; exact hs)
    dsimp only at t1 t2
    rw [t1, x1, t2] at u3
    obtain ⟨p1, p2⟩ := lays_push S hP.rect cx.takes cx.labels ho hs hκ c.lays U _ x3 u3 g1
    simp only [gapT, val_bind, cost_bind, h2.1, u1, Option.getD_some, val_pure, cost_pure, t1, t2, x1]
    have e1 : ∀ y : High σl, y.lays = c.lays → highGapT y g = highGapT c g := fun y hy => by unfold highGapT; rw [hy]
    rw [e1 _ t2]
    refine ⟨⟨by omega, ?_, False.elim⟩, ?_⟩
    · rw [k1, t2]; exact p1
    · rw [x2] at p2; have := h2.2; unfold gapUnit; omega

/-- **`finish` for one term.** -/
theorem gap_close (S : Sit b W I q s₀ now) (hP : P.Good K V) {t : Term} {N : ℕ} {x : Cell σs σl} (hx : CellOk I q t N x) {u D κ : ℕ} {fin : Prop} {g : Gap} (hg : GapOk W I t u D κ N fin x (some g)) (hκ : P.PR.unit (q.n + seen W I u D t.l t.w * N) 0 ≤ κ)
    (ho : ∀ o, x = .ord o → o.t = t) {cells : Table (Cell σs σl)} {j lk : ℕ} (h1 : (cells.get j).val = some x ∧ (cells.get j).cost ≤ lk) :
    let r := closeT cells j g
    GapOk W I t u D κ N True x (some r.val) ∧ r.cost ≤ lk + (q.ws.length + 1) * (2 * (κ * (seen W I u D t.l t.w * N + 1)) + 1) + 1 := by
  match x, g, hg with
  | .ord o, .ord a, hg =>
    obtain ⟨g1, g2, -⟩ := hg
    obtain ⟨c1, c2, c3⟩ := close_is hP.rect (box_of hx.takes) g2 hκ
    have e := ho o rfl
    subst e
    simp only [closeT, val_bind, cost_bind, h1.1, val_pure, cost_pure]
    refine ⟨⟨g1, c1, fun _ => c2⟩, ?_⟩
    have := h1.2
    have : κ * (seen W I u D o.t.l o.t.w * N + 1) ≤ (q.ws.length + 1) * (2 * (κ * (seen W I u D o.t.l o.t.w * N + 1)) + 1) := by nlinarith [Nat.zero_le (q.ws.length * (2 * (κ * (seen W I u D o.t.l o.t.w * N + 1)) + 1))]
    omega
  | .high c, .high G, hg =>
    obtain ⟨g1, g2, -⟩ := hg
    obtain ⟨x1, x2, x3⟩ := hx.lays c rfl
    obtain ⟨c1, c2, c3⟩ := lays_close hP.rect hx.takes hκ c.lays G x3 g2
    simp only [closeT, val_bind, cost_bind, h1.1, val_pure, cost_pure, x1]
    refine ⟨⟨g1, c1, fun _ => c2⟩, ?_⟩
    have := h1.2
    rw [x2] at c3
    rw [Nat.add_mul (q.ws.length)]
    omega

end RangeLIS.Short.Leaf
