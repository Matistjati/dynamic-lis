import RangeLIS.Curve.KSizeFindSelCell

/-!
# The size of the stored numbers, the versions of the small terms (4): a small triangle through its life

**Paper:** `sec:formal`, "The size of the numbers".

`smallV`, `stV`: every version in every log of a small term, and of a small triangle, also of the changes `turned` of the last event.  **`vers_life`**: they hold through the birth, the events and the closing; no fact about the tape is used for the events.
Not covered, because they are functions and store their numbers inside of a closure: the solvers of T3 (`Lay.fix`, `SmallHigh.fin`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps WaveLIS
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.BelowHalf (incidentS)
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.Curve.Little
open RangeLIS.Curve.Ind (Plot)
open RangeLIS.Curve.Ind.Comp (runT storeL smallLife)

variable {σs σl : Type} {V Y C : ℤ} {K : Kit σs σl} {q : Site} {n m k k' : ℕ} {S : ℕ → σs → Prop} {G : ℕ → σl → Prop}

/-- The changes of the last event. -/
def turnedV (V : ℤ) (o : Option (List (List Shift × List Shift))) : Prop := ∀ l, o = some l → ∀ p ∈ l, shiftsIn V p.1 ∧ shiftsIn V p.2

/-- **A small term**: every version in its logs. -/
def smallV (n : ℕ) (Y V : ℤ) (S : σs → Prop) (G : σl → Prop) : Small σs σl → Prop
  | .inl x => highV Y V G x.c ∧ fastV V x.E ∧ turnedV V x.turned
  | .inr x => ordV n Y V S x.o

/-- **A small triangle**: every version in the logs of its terms, and of the terms alone. -/
def stV (n : ℕ) (Y V : ℤ) (S : σs → Prop) (G : σl → Prop) (X : SmallSt σs σl) : Prop :=
  tabV (cellV n Y V S G) X.D.tri.cells ∧ tabV (fastV V) X.D.fast ∧ tabV (smallV n Y V S G) X.W

theorem smallV.up (hK : KitIn K q C m S G) (h : k ≤ k') {x : Small σs σl} (a : smallV n Y V (S k) (G k) x) : smallV n Y V (S k') (G k') x := by
  rcases x with x | x
  · exact ⟨a.1.imp fun _ => hK.leg_mono h, a.2⟩
  · exact ordV.imp (fun _ => hK.short_mono h) a

/-! ### Events -/

theorem cellsV_event (hK : KitIn K q C m S G) (hmY : (m : ℤ) + 1 ≤ Y) (hn : (q.n : ℤ) + 1 ≤ V) (hV : 14 * Y + 5 ≤ V) (s : ℕ) (up : Bool) (z : Point) : ∀ (es : List Item) (k : ℕ) (T : Table (Little.Cell σs σl)), tabV (cellV q.n Y V (S k) (G k)) T →
    tabV (cellV q.n Y V (S (k + es.length)) (G (k + es.length))) (cellsEventT K q s up z es T).val
  | [], _, _, h => h
  | e :: es, k, T, h => by
    have go : ∀ {T' : Table (Little.Cell σs σl)}, tabV (cellV q.n Y V (S (k + 1)) (G (k + 1))) T' → tabV (cellV q.n Y V (S (k + (e :: es).length)) (G (k + (e :: es).length))) (cellsEventT K q s up z es T').val := fun h => by
      have := cellsV_event hK hmY hn hV s up z es (k + 1) _ h
      rwa [List.length_cons, show k + (es.length + 1) = k + 1 + es.length by omega]
    have old := h.imp fun _ a => cellV.up hK (Nat.le_succ k) a
    simp only [cellsEventT, val_bind]
    rcases hc : (T.get e.id).val with _ | c
    · exact go old
    · simp only [val_bind]
      exact go (old.put _ (cellV_event hK hmY hn hV s up z (h.get hc)))

theorem fastsV_event (hY : 1 ≤ Y) (hV : 2 * Y + 3 ≤ V) {S : σs → Prop} {G : σl → Prop} (s : ℕ) {C : Table (Little.Cell σs σl)} (hC : tabV (cellV n Y V S G) C) : ∀ (es : List Item) (T : Table Few.Fast), tabV (fastV V) T → tabV (fastV V) (Few.fastsEventT K q s C es T).val
  | [], _, h => h
  | e :: es, T, h => by
    have go : ∀ {T' : Table Few.Fast}, tabV (fastV V) T' → tabV (fastV V) (Few.fastsEventT K q s C es T').val := fun h => fastsV_event hY hV s hC es _ h
    simp only [Few.fastsEventT, val_bind]
    rcases hE : (T.get e.id).val with _ | E <;> rcases hc : (C.get e.id).val with _ | (o | c)
    · exact go h
    · exact go h
    · exact go h
    · exact go h
    · exact go h
    · simp only [val_bind]
      exact go (h.put _ (fastV_event hY hV s (hC.get hc) (h.get hE)))

theorem turnedV_top {G : σl → Prop} {c : High σl} (h : highV Y V G c) : turnedV V (turnedT c).val := by
  intro l hl p hp
  simp only [turnedT, val_bind] at hl
  rcases hv : c.log.top.val with _ | v <;> rw [hv] at hl
  · cases hl
  · simp only [val_bind, val_pure, val_mapL, Option.some.injEq] at hl
    subst hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact (h.2.2.top hv x hx).2.1

theorem rewrapV {S : σs → Prop} {G : σl → Prop} (s : ℕ) (up : Bool) (z : Point) {D : Few.Quad σs σl} (hc : tabV (cellV n Y V S G) D.tri.cells) (hE : tabV (fastV V) D.fast) (i : ℕ) {x : Small σs σl} (h : smallV n Y V S G x) :
    smallV n Y V S G (rewrapT q s up z D i x).val := by
  unfold rewrapT
  simp only [val_bind]
  rcases a : (D.tri.cells.get i).val with _ | (o | c)
  · exact h
  · exact hc.get a
  · rcases b : (D.fast.get i).val with _ | E
    · exact h
    · simp only [val_bind, val_pure]
      exact ⟨hc.get a, hE.get b, turnedV_top (hc.get a)⟩

theorem rewrapsV {S : σs → Prop} {G : σl → Prop} (s : ℕ) (up : Bool) (z : Point) {D : Few.Quad σs σl} (hc : tabV (cellV n Y V S G) D.tri.cells) (hE : tabV (fastV V) D.fast) : ∀ (es : List Item) (T : Table (Small σs σl)), tabV (smallV n Y V S G) T →
    tabV (smallV n Y V S G) (rewrapsT q s up z D es T).val.1 ∧ ∀ x ∈ (rewrapsT q s up z D es T).val.2, smallV n Y V S G x.2
  | [], _, h => ⟨h, fun x hx => absurd hx List.not_mem_nil⟩
  | e :: es, T, h => by
    simp only [rewrapsT, val_bind]
    rcases hx : (T.get e.id).val with _ | x
    · exact rewrapsV s up z hc hE es T h
    · have hx' := rewrapV (q := q) s up z hc hE e.id (h.get hx)
      obtain ⟨a, b⟩ := rewrapsV s up z hc hE es _ (h.put e.id hx')
      simp only [val_bind, val_pure]
      exact ⟨a, fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hx') (b y)⟩

/-- **One event.** -/
theorem stV_event {X : SmallSt σs σl} (hK : KitIn K X.q C m S G) (hY : 1 ≤ Y) (hmY : (m : ℤ) + 1 ≤ Y) (hn : (X.q.n : ℤ) + 1 ≤ V) (hV : 14 * Y + 5 ≤ V) (s : ℕ) (v : Ev) (h : stV X.q.n Y V (S k) (G k) X) :
    let r := (smallEventT K s v X).val; let k' := k + X.D.tri.part.entries.length
    stV X.q.n Y V (S k') (G k') r.1 ∧ (∀ x ∈ r.2, smallV X.q.n Y V (S k') (G k') x.2) ∧ r.1.D.tri.part = X.D.tri.part ∧ r.1.q = X.q := by
  obtain ⟨q, ⟨⟨s₀, part, cells, pts, birth⟩, fast⟩, W⟩ := X
  obtain ⟨h1, h2, h3⟩ := h
  have len := incident_len v.c.2 part
  intro r k'
  have hC : tabV (cellV q.n Y V (S k') (G k')) (cellsEventT K q s v.ins v.c (incidentS v.c.2 part).val cells).val := (cellsV_event hK hmY hn hV s v.ins v.c _ k cells h1).imp fun _ a => cellV.up hK (Nat.add_le_add_left len k) a
  have hF := fastsV_event (K := K) (q := q) hY (by omega) s hC (incidentS v.c.2 part).val fast h2
  obtain ⟨a, b⟩ := rewrapsV (q := q) (D := ⟨⟨s₀, part, _, (pts.put v.c v.ins).val, birth⟩, _⟩) s v.ins v.c hC hF (incidentS v.c.2 part).val W (h3.imp fun _ a => smallV.up hK (Nat.le_add_right k _) a)
  exact ⟨⟨hC, hF, a⟩, b, rfl, rfl⟩

/-! ### The closing -/

theorem shutV {S : σs → Prop} {G : σl → Prop} : ∀ (es : List Item) (T : Table (Small σs σl)), tabV (smallV n Y V S G) T → ∀ x ∈ (shutT es T).val, smallV n Y V S G x.2
  | [], _, _, x, hx => absurd hx List.not_mem_nil
  | e :: es, T, h, x, hx => by
    simp only [shutT, val_bind] at hx
    rcases he : (T.get e.id).val with _ | (w | y) <;> rw [he] at hx
    · exact shutV es T h x hx
    · simp only [val_bind, val_pure] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · have g := h.get he
        exact g
      · exact shutV es T h x hx
    · exact shutV es T h x hx

/-! ### The birth -/

theorem cellsV_birth (hK : KitIn K q C m S G) (hCY : C ≤ Y) (hmY : (m : ℤ) + 1 ≤ Y) (hV : 14 * Y + 5 ≤ V) (s : ℕ) : ∀ (es : List Item) (T : Table (Little.Cell σs σl)), (∀ e ∈ es, entIn C e ∧ e.pts.length ≤ m) → tabV (cellV n Y V (S 0) (G 0)) T →
    tabV (cellV n Y V (S 0) (G 0)) (cellsBuildT K q s es T).val
  | [], _, _, h => h
  | e :: es, T, he, h => by
    simp only [cellsBuildT, val_bind]
    exact cellsV_birth hK hCY hmY hV s es _ (fun e h => he e (List.mem_cons_of_mem _ h)) (h.put _ (cellV_birth hK hCY hmY hV s (he e List.mem_cons_self).1 (he e List.mem_cons_self).2))

theorem fastsV_birth (hCY : C ≤ Y) (hV : 2 * Y + 3 ≤ V) {S : σs → Prop} {G : σl → Prop} (s : ℕ) {D : Table (Little.Cell σs σl)} (hD : tabV (cellV n Y V S G) D) : ∀ (es : List Item) (T : Table Few.Fast), (∀ e ∈ es, entIn C e) → tabV (fastV V) T →
    tabV (fastV V) (Few.fastsT K q s D es T).val
  | [], _, _, h => h
  | e :: es, T, he, h => by
    have go : ∀ {T' : Table Few.Fast}, tabV (fastV V) T' → tabV (fastV V) (Few.fastsT K q s D es T').val := fastsV_birth hCY hV s hD es _ fun e h => he e (List.mem_cons_of_mem _ h)
    simp only [Few.fastsT, val_bind]
    rcases hc : (D.get e.id).val with _ | (o | c)
    · exact go h
    · exact go h
    · simp only [val_bind]
      exact go (h.put _ (fastV_birth hCY hV s (he e List.mem_cons_self) (hD.get hc)))

theorem wrapV {S : σs → Prop} {G : σl → Prop} (s : ℕ) {D : Few.Quad σs σl} (hc : tabV (cellV n Y V S G) D.tri.cells) (hE : tabV (fastV V) D.fast) (e : Item) : ∀ x ∈ (wrapT q s D e).val, smallV n Y V S G x := by
  intro x hx
  unfold wrapT at hx
  simp only [val_bind] at hx
  rcases a : (D.tri.cells.get e.id).val with _ | (o | c) <;> rw [a] at hx
  · cases hx
  · cases hx; exact hc.get a
  · rcases b : (D.fast.get e.id).val with _ | E <;> rw [b] at hx
    · cases hx
    · cases hx; exact ⟨hc.get a, hE.get b, fun l hl => by cases hl⟩

theorem wrapsV {S : σs → Prop} {G : σl → Prop} (s : ℕ) {D : Few.Quad σs σl} (hc : tabV (cellV n Y V S G) D.tri.cells) (hE : tabV (fastV V) D.fast) : ∀ (es : List Item) (T : Table (Small σs σl)), tabV (smallV n Y V S G) T →
    tabV (smallV n Y V S G) (wrapsT q s D es T).val.1 ∧ ∀ x ∈ (wrapsT q s D es T).val.2, smallV n Y V S G x.2
  | [], _, h => ⟨h, fun x hx => absurd hx List.not_mem_nil⟩
  | e :: es, T, h => by
    have w := wrapV (q := q) s hc hE e
    simp only [wrapsT, val_bind]
    rcases hx : (wrapT q s D e).val with _ | x
    · exact wrapsV s hc hE es T h
    · have hx' := w x (by rw [hx]; rfl)
      obtain ⟨a, b⟩ := wrapsV s hc hE es _ (h.put e.id hx')
      simp only [val_bind, val_pure]
      exact ⟨a, fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hx') (b y)⟩

/-- **The birth.** -/
theorem stV_birth {p : Plot} (hK : KitIn K (siteAt p) C m S G) (hCY : C ≤ Y) (hmY : (m : ℤ) + 1 ≤ Y) (hV : 14 * Y + 5 ≤ V) (hp : ∀ e ∈ (partOf (siteAt p) p.pts).entries, entIn C e ∧ e.pts.length ≤ m) : let r := (smallBuildT K p).val
    stV n Y V (S 0) (G 0) r.1 ∧ (∀ x ∈ r.2, smallV n Y V (S 0) (G 0) x.2) ∧ r.1.D.tri.part = partOf (siteAt p) p.pts ∧ r.1.q = siteAt p := by
  have ew : (mapL id p.fx.sd.χ.toList).val = p.fx.sd.χ.toList := by rw [val_mapL, List.map_id]
  have items : (itemsT (partOf (siteAt p) p.pts) []).val = (partOf (siteAt p) p.pts).entries := by rw [(Few.items_spec _ _).1, List.append_nil]
  have hc : tabV (cellV n Y V (S 0) (G 0)) (triBuildT K (siteAt p) p.D p.pts).val.cells := by
    simp only [triBuildT, val_bind, val_pure]
    exact cellsV_birth hK hCY hmY hV _ _ _ (fun e he => hp e (items ▸ he)) (tabV_start _ _)
  have hf : tabV (fastV V) (Few.quadBuildT K (siteAt p) p.D p.pts).val.fast := by
    simp only [Few.quadBuildT, Few.addT, val_bind, val_pure]
    exact fastsV_birth hCY (by omega) p.D hc _ _ (fun e he => (hp e (items ▸ he)).1) (tabV_start _ _)
  obtain ⟨w1, w2⟩ := wrapsV (q := siteAt p) (D := (Few.quadBuildT K (siteAt p) p.D p.pts).val) p.D hc hf (itemsT (partOf (siteAt p) p.pts) []).val _ (tabV_start (triBuildT K (siteAt p) p.D p.pts).val.cells.lo (triBuildT K (siteAt p) p.D p.pts).val.cells.hi)
  simp only [smallBuildT, val_bind, val_pure, ew]
  exact ⟨⟨hc, hf, w1⟩, w2, rfl, trivial⟩

end RangeLIS.Curve.Size
