import RangeLIS.Curve.DoorSizeSmall

/-!
# The size of the stored numbers, part 12: the small tool, the events and the closing

**Paper:** `sec:formal`, "The size of the numbers".

`small_event_in`, `small_close_in`: every event keeps `smallStIn`, whatever the state and the point mean.  The changed terms that go back to the cells of the group are covered as well.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps WaveLIS
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.BelowHalf (Part)
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.Curve.Little

variable {σs σl : Type} {B : ℤ} {t m s : ℕ}

theorem high_event (hs : s ≤ t) (K : Kit σs σl) (q : Site) (up : Bool) (z : Point) {c : High σl} (h : highIn B t m c) : highIn B t (m + 1) (highEventT K q s up z c).val := by
  unfold highEventT
  simp only [val_bind]
  rcases c.log.top.val with _ | v
  · exact h.mono le_rfl (Nat.le_succ m)
  · obtain ⟨term, arr, log⟩ := c
    exact ⟨h.1, h.2.1, h.2.2.push hs trivial⟩

theorem ord_event (hs : s ≤ t) (K : Kit σs σl) (q : Site) (up : Bool) (z : Point) {o : Ordi σs} (h : ordIn B t m o) : ordIn B t (m + 1) (ordEventT K q s up z o).val := by
  unfold ordEventT
  simp only [val_bind]
  rcases o.log.top.val with _ | v
  · exact h.mono le_rfl (Nat.le_succ m)
  · obtain ⟨term, log⟩ := o
    exact ⟨h.1, h.2.push hs trivial⟩

theorem fast_event (hs : s ≤ t) (K : Kit σs σl) (q : Site) (c : High σl) {E : Few.Fast} (h : fastIn B t m E) : fastIn B t (m + 1) (Few.fastEventT K q s c E).val := by
  unfold Few.fastEventT
  simp only [val_bind]
  rcases E.log.top.val with _ | v
  · exact h.mono le_rfl (Nat.le_succ m)
  · obtain ⟨D, log⟩ := E
    exact ⟨h.1, h.2.push hs trivial⟩

theorem cell_event (hs : s ≤ t) (K : Kit σs σl) (q : Site) (up : Bool) (z : Point) : ∀ {c : Little.Cell σs σl}, cellIn B t m c → cellIn B t (m + 1) (cellEventT K q s up z c).val
  | .ord _, h => ord_event hs K q up z h
  | .high _, h => high_event hs K q up z h

/-- Each step gives at most one version to one term; so `m` grows by at most the length of the list. -/
theorem cells_event (hs : s ≤ t) (K : Kit σs σl) (q : Site) (up : Bool) (z : Point) : ∀ (es : List Item) (m : ℕ) (T : Table (Little.Cell σs σl)), TabIn B (cellIn B t m) T → TabIn B (cellIn B t (m + es.length)) (cellsEventT K q s up z es T).val
  | [], _, _, h => h
  | e :: es, m, T, h => by
    have up' : ∀ {T' : Table (Little.Cell σs σl)}, TabIn B (cellIn B t (m + 1)) T' → TabIn B (cellIn B t (m + (e :: es).length)) (cellsEventT K q s up z es T').val := fun h => by
      have := cells_event hs K q up z es (m + 1) _ h
      rwa [List.length_cons, show m + (es.length + 1) = m + 1 + es.length by omega]
    simp only [cellsEventT, val_bind]
    rcases hc : (T.get e.id).val with _ | c
    · exact up' (h.imp fun _ k => k.mono le_rfl (Nat.le_succ m))
    · simp only [val_bind]
      exact up' ((h.imp fun _ k => k.mono le_rfl (Nat.le_succ m)).put _ (cell_event hs K q up z (h.get hc)))

theorem fasts_event (hs : s ≤ t) (K : Kit σs σl) (q : Site) (C : Table (Little.Cell σs σl)) : ∀ (es : List Item) (m : ℕ) (T : Table Few.Fast), TabIn B (fastIn B t m) T → TabIn B (fastIn B t (m + es.length)) (Few.fastsEventT K q s C es T).val
  | [], _, _, h => h
  | e :: es, m, T, h => by
    have up' : ∀ {T' : Table Few.Fast}, TabIn B (fastIn B t (m + 1)) T' → TabIn B (fastIn B t (m + (e :: es).length)) (Few.fastsEventT K q s C es T').val := fun h => by
      have := fasts_event hs K q C es (m + 1) _ h
      rwa [List.length_cons, show m + (es.length + 1) = m + 1 + es.length by omega]
    have old := h.imp fun _ (k : fastIn B t m _) => k.mono le_rfl (Nat.le_succ m)
    simp only [Few.fastsEventT, val_bind]
    rcases hE : (T.get e.id).val with _ | E <;> rcases hc : (C.get e.id).val with _ | (o | c)
    · exact up' old
    · exact up' old
    · exact up' old
    · exact up' old
    · exact up' old
    · simp only [val_bind]
      exact up' (old.put _ (fast_event hs K q c (h.get hE)))

/-! ### The terms alone -/

theorem tree_in {q : Site} (up : Bool) {z : Point} (hz : PtIn B z) {T : Trie} (h : trieIn B T) : trieIn B (treeT q up z T).val := by
  unfold treeT
  split_ifs <;> [exact trie_put hz _ _ _ _ h; exact trie_del _ _ _ _ _ h]

theorem log_tree (hs : s ≤ t) {q : Site} (up : Bool) {z : Point} (hz : PtIn B z) {P : Log Trie} (h : LogIn' B t m (trieIn B) P) : LogIn' B t (m + 1) (trieIn B) (P.push s (treeT q up z (P.top.val.getD .nil)).val).val := by
  refine h.push hs (tree_in up hz ?_)
  rcases hp : P.top.val with _ | T
  · trivial
  · exact h.top hp

/-- As `smallIn`, with `k` for the versions of the points and `M` for those of the term. -/
def halfIn (B : ℤ) (t k M : ℕ) : Small σs σl → Prop
  | .inl ⟨q, c, E, P, _turned, fin⟩ => siteIn B q ∧ highIn B t M c ∧ fastIn B t M E ∧ LogIn' B t k (trieIn B) P ∧ ∀ F ∈ fin.toList, fixIn B F
  | .inr ⟨q, o, P⟩ => siteIn B q ∧ ordIn B t M o ∧ LogIn' B t k (trieIn B) P

theorem halfIn.mono {k k' M : ℕ} {x : Small σs σl} (h : halfIn B t k M x) (hk : k ≤ k') : halfIn B t k' M x := by
  rcases x with x | x
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.mono le_rfl hk, h.2.2.2.2⟩
  · exact ⟨h.1, h.2.1, h.2.2.mono le_rfl hk⟩

theorem half_of {k M : ℕ} {x : Small σs σl} (h : smallIn B t k x) (hk : k ≤ M) : halfIn B t k M x := by
  rcases x with x | x
  · exact ⟨h.1, h.2.1.mono le_rfl hk, h.2.2.1.mono le_rfl hk, h.2.2.2⟩
  · exact ⟨h.1, h.2.1.mono le_rfl hk, h.2.2⟩

theorem of_half {M : ℕ} {x : Small σs σl} (h : halfIn B t M M x) : smallIn B t M x := by rcases x with x | x <;> exact h

theorem rewrap_in (hs : s ≤ t) {q : Site} (hq : siteIn B q) (up : Bool) {z : Point} (hz : PtIn B z) {D : Few.Quad σs σl} {M : ℕ} (hc : TabIn B (cellIn B t M) D.tri.cells) (hE : TabIn B (fastIn B t M) D.fast) (i : ℕ) {k : ℕ}
    {x : Small σs σl} (h : halfIn B t k M x) : halfIn B t (k + 1) M (rewrapT q s up z D i x).val := by
  have hP : LogIn' B t k (trieIn B) (Sum.elim SmallHigh.P SmallFlat.P x) := by rcases x with x | x <;> [exact h.2.2.2.1; exact h.2.2]
  have hP' := log_tree hs (q := q) up hz hP
  unfold rewrapT
  simp only [val_bind]
  rcases a : (D.tri.cells.get i).val with _ | (o | c)
  · exact h.mono (Nat.le_succ k)
  · exact ⟨hq, hc.get a, hP'⟩
  · rcases b : (D.fast.get i).val with _ | E
    · exact h.mono (Nat.le_succ k)
    · simp only [val_bind, val_pure]
      exact ⟨hq, hc.get a, hE.get b, hP', by simp⟩

theorem rewraps_in (hs : s ≤ t) {q : Site} (hq : siteIn B q) (up : Bool) {z : Point} (hz : PtIn B z) {D : Few.Quad σs σl} {M : ℕ} (hc : TabIn B (cellIn B t M) D.tri.cells) (hE : TabIn B (fastIn B t M) D.fast) :
    ∀ (es : List Item) (k : ℕ) (T : Table (Small σs σl)), k + es.length ≤ M → TabIn B (halfIn B t k M) T → TabIn B (smallIn B t M) (rewrapsT q s up z D es T).val.1 ∧ ∀ x ∈ (rewrapsT q s up z D es T).val.2, smallIn B t M x.2
  | [], k, _, hk, h => ⟨h.imp fun _ g => of_half (g.mono (by simpa using hk)), fun x hx => absurd hx List.not_mem_nil⟩
  | e :: es, k, T, hk, h => by
    rw [List.length_cons] at hk
    have old := h.imp fun _ (g : halfIn B t k M _) => g.mono (Nat.le_succ k)
    simp only [rewrapsT, val_bind]
    rcases hx : (T.get e.id).val with _ | x
    · exact rewraps_in hs hq up hz hc hE es (k + 1) T (by omega) old
    · have hx' := rewrap_in hs hq up hz hc hE e.id (h.get hx)
      obtain ⟨a, b⟩ := rewraps_in hs hq up hz hc hE es (k + 1) _ (by omega) (old.put e.id hx')
      simp only [val_bind, val_pure]
      refine ⟨a, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact of_half (hx'.mono (by omega))
      · exact b y hy

/-! ### One event of a triangle -/

theorem near_len (y : ℤ) : ∀ p : BelowHalf.Part, (BelowHalf.nearS y p).val.length ≤ p.entries.length
  | .leaf e => le_rfl
  | .node c es L R => by
    have a := near_len y L
    have b := near_len y R
    simp only [BelowHalf.nearS, val_bind, val_ite, val_appendL, BelowHalf.Part.entries, List.length_append]
    split_ifs <;> simp only [List.length_append] <;> omega

theorem incident_len (y : ℤ) (p : BelowHalf.Part) : (BelowHalf.incidentS y p).val.length ≤ p.entries.length := by
  simp only [BelowHalf.incidentS, val_bind, val_filterL]
  exact (List.length_filter_le _ _).trans (near_len y p)

/-- **One event**: the state, and the terms that go back to the group.  `L`: the number of the terms of the triangle. -/
theorem small_event_in (hs : s ≤ t) (K : Kit σs σl) (v : Ev) (hv : PtIn B v.c) {Y : SmallSt σs σl} (h : smallStIn B t m Y) : let r := (smallEventT K s v Y).val
    smallStIn B t (m + Y.D.tri.part.entries.length) r.1 ∧ (∀ x ∈ r.2, smallIn B t (m + Y.D.tri.part.entries.length) x.2) ∧ r.1.D.tri.part = Y.D.tri.part := by
  obtain ⟨q, ⟨⟨s₀, part, cells, pts, ⟨tr, rects⟩⟩, fast⟩, W⟩ := Y
  obtain ⟨hq, ⟨h1, h2, h3, h4, h5⟩, h6, h7⟩ := h
  have len := incident_len v.c.2 part
  intro r
  have hC : TabIn B (cellIn B t (m + part.entries.length)) (cellsEventT K q s v.ins v.c (BelowHalf.incidentS v.c.2 part).val cells).val :=
    (cells_event hs K q v.ins v.c _ m cells h3).imp fun _ k => k.mono le_rfl (by omega)
  have hF : TabIn B (fastIn B t (m + part.entries.length)) (Few.fastsEventT K q s (cellsEventT K q s v.ins v.c (BelowHalf.incidentS v.c.2 part).val cells).val (BelowHalf.incidentS v.c.2 part).val fast).val :=
    (fasts_event hs K q _ _ m fast h6).imp fun _ k => k.mono le_rfl (by omega)
  have hP : TabIn B (fun o : Option ℤ => ∀ h ∈ o, |h| ≤ B) (pts.put v.c v.ins).val := by
    simp only [RangeLIS.BelowHalf.Route.Shelf.put]
    exact h4.put _ fun y hy => by split_ifs at hy <;> [exact Option.some.inj hy ▸ hv.2; cases hy]
  obtain ⟨a, b⟩ := rewraps_in hs (D := ⟨⟨s₀, part, _, (pts.put v.c v.ins).val, (tr, rects)⟩, _⟩) hq v.ins hv hC hF (BelowHalf.incidentS v.c.2 part).val m W (by omega) (h7.imp fun _ k => half_of k (by omega))
  exact ⟨⟨hq, ⟨h1, h2, hC, hP, h5⟩, hF, a⟩, b, rfl⟩

/-! ### The closing -/

theorem shut_in : ∀ (es : List Item) (T : Table (Small σs σl)), TabIn B (smallIn B t m) T → ∀ x ∈ (shutT es T).val, smallIn B t m x.2
  | [], _, _, x, hx => absurd hx List.not_mem_nil
  | e :: es, T, h, x, hx => by
    simp only [shutT, val_bind] at hx
    rcases he : (T.get e.id).val with _ | (⟨q, c, E, P, tu, fi⟩ | y) <;> rw [he] at hx
    · exact shut_in es T h x hx
    · simp only [val_bind, val_pure] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · have g := h.get he
        refine ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1, fun F hF => ?_⟩
        simp only [val_toArrayL, highRetireT, val_traverseL, List.mem_map] at hF
        obtain ⟨l, hl, rfl⟩ := hF
        exact fix_in _ _ _ _ _ _ _ _ _ _ (g.2.1.2.1 l hl).2.2
      · exact shut_in es T h x hx
    · exact shut_in es T h x hx

/-- **The closing.** -/
theorem small_close_in {Y : SmallSt σs σl} (h : smallStIn B t m Y) : smallStIn B t m (smallCloseT Y).val.1 ∧ ∀ x ∈ (smallCloseT Y).val.2, smallIn B t m x.2 :=
  ⟨h, shut_in _ _ h.2.2.2⟩

end RangeLIS.Curve.Size
