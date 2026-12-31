import RangeLIS.Curve.KSizeFindSelLay

/-!
# The size of the stored numbers, the versions of the small terms (3): the cells and their selectors, birth and events

**Paper:** `sec:formal`, "The size of the numbers".

`cellV`, `fastV`: every version in the log of a term, and in the log of its selectors, has the predicate of `KSizeFindSel.lean`, after at most `k` events on its span.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps WaveLIS
open RangeLIS.BelowHalf (layersS)
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.BelowHalf.Piece (winOf rects)
open RangeLIS.Curve.Little

variable {σs σl α : Type} {V Y C : ℤ} {K : Kit σs σl} {q : Site} {n m k k' : ℕ} {S : ℕ → σs → Prop} {G : ℕ → σl → Prop} {P Q : α → Prop}

/-- Every entry of a table, also one that no reading finds. -/
def tabV (P : α → Prop) (T : Table α) : Prop := ∀ x ∈ T.t.leaves, P x

/-- Every version of a log. -/
def logV (P : α → Prop) (L : Log α) : Prop := tabV (fun x => P x.2) L.tab

theorem tabV.imp {T : Table α} (h : tabV P T) (f : ∀ x, P x → Q x) : tabV Q T := fun x hx => f x (h x hx)

theorem tabV.put {T : Table α} (h : tabV P T) (i : ℤ) {x : α} (hx : P x) : tabV P (T.put i x).val := fun y hy => (leaves_put _ _ _ _ _ _ y hy).elim (fun e => e ▸ hx) (h y)

theorem tabV.get {T : Table α} (h : tabV P T) {i : ℤ} {x : α} (e : (T.get i).val = some x) : P x := h x (look_mem i _ _ _ x e)

theorem tabV_start (lo hi : ℤ) : tabV P (Table.start (α := α) lo hi).val := fun x hx => absurd hx List.not_mem_nil

theorem logV.imp {L : Log α} (h : logV P L) (f : ∀ x, P x → Q x) : logV Q L := tabV.imp h fun x hx => f x.2 hx

theorem logV.push {L : Log α} (h : logV P L) (s : ℕ) {x : α} (hx : P x) : logV P (L.push s x).val := tabV.put h _ hx

theorem logV_start (n s : ℕ) {x : α} (hx : P x) : logV P (Log.start n s x).val := (tabV_start _ _).put 0 hx

theorem logV.top {L : Log α} (h : logV P L) {x : α} (e : L.top.val = some x) : P x := by
  simp only [Log.top, val_bind, val_pure, Option.map_eq_some_iff] at e
  obtain ⟨y, hy, rfl⟩ := e
  exact tabV.get h hy

/-! ### The predicates -/

/-- An ordinary term: **every version in its log**. -/
def ordV (n : ℕ) (Y V : ℤ) (S : σs → Prop) (o : Ordi σs) : Prop := tmIn Y o.t ∧ logV (ordVerIn n V S) o.log

/-- A high term: every layer, and **every version in its log**. -/
def highV (Y V : ℤ) (G : σl → Prop) (c : High σl) : Prop := tmIn Y c.t ∧ (∀ l ∈ c.lays, layOk Y l) ∧ logV (fun v => ∀ x ∈ v, layVerIn V G x) c.log

def cellV (n : ℕ) (Y V : ℤ) (S : σs → Prop) (G : σl → Prop) : Little.Cell σs σl → Prop
  | .ord o => ordV n Y V S o
  | .high c => highV Y V G c

/-- **Every version of the selectors of a high term.** -/
def fastV (V : ℤ) (E : Few.Fast) : Prop := logV (fun v => ∀ s ∈ v, selIn V E.D s) E.log

theorem ordV.imp {S S' : σs → Prop} (h : ∀ s, S s → S' s) {o : Ordi σs} (a : ordV n Y V S o) : ordV n Y V S' o := ⟨a.1, a.2.imp fun _ b => ⟨h _ b.1, b.2⟩⟩
theorem highV.imp {G G' : σl → Prop} (h : ∀ s, G s → G' s) {c : High σl} (a : highV Y V G c) : highV Y V G' c := ⟨a.1, a.2.1, a.2.2.imp fun _ b x hx => ⟨h _ (b x hx).1, (b x hx).2⟩⟩
theorem cellV.up (hK : KitIn K q C m S G) (h : k ≤ k') {c : Little.Cell σs σl} (a : cellV n Y V (S k) (G k) c) : cellV n Y V (S k') (G k') c := by
  cases c <;> [exact ordV.imp (fun _ => hK.short_mono h) a; exact highV.imp (fun _ => hK.leg_mono h) a]

/-! ### One event -/

theorem ordV_event (hK : KitIn K q C m S G) (hn : (q.n : ℤ) + 1 ≤ V) (hV : Y + 1 ≤ V) (s : ℕ) (up : Bool) (z : Point) {o : Ordi σs} (h : ordV q.n Y V (S k) o) : ordV q.n Y V (S (k + 1)) (ordEventT K q s up z o).val := by
  have old := h.imp fun _ => hK.short_mono (Nat.le_succ k)
  unfold ordEventT
  simp only [val_bind]
  rcases hv : o.log.top.val with _ | v
  · exact old
  · obtain ⟨term, log⟩ := o
    obtain ⟨kd, tl, th, tv, tw⟩ := term
    refine ⟨h.1, old.2.push s ⟨hK.short_event z up (h.2.top hv).1, fun D hD => ?_⟩⟩
    cases hD
    exact BelowHalf.Piece.short_mask (Y := Y) (t := ⟨kd, tl, th, tv, tw⟩) h.1 hV hn z.2 _ 0

theorem lays_step (hK : KitIn K q C m S G) (hmY : (m : ℤ) + 1 ≤ Y) (hV : 14 * Y + 5 ≤ V) {t : BelowHalf.Term} (ht : tmIn Y t) (up : Bool) (z : Point) : ∀ (B : List Lay) (v : List (LayVer σl)), (∀ l ∈ B, layOk Y l) → (∀ x ∈ v, layVerIn V (G k) x) →
    ∀ x ∈ (laysEventT K q t up z B v).val, layVerIn V (G (k + 1)) x
  | l :: B, v :: L, hl, hv => by
    simp only [laysEventT, val_bind, val_pure]
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact lay_step hK hmY hV ht (hl l List.mem_cons_self) up z (hv v List.mem_cons_self)
    · exact lays_step hK hmY hV ht up z B L (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (fun y hy => hv y (List.mem_cons_of_mem _ hy)) x hx
  | [], _, _, _ => by simp [laysEventT]
  | _ :: _, [], _, _ => by simp [laysEventT]

theorem highV_event (hK : KitIn K q C m S G) (hmY : (m : ℤ) + 1 ≤ Y) (hV : 14 * Y + 5 ≤ V) (s : ℕ) (up : Bool) (z : Point) {c : High σl} (h : highV Y V (G k) c) : highV Y V (G (k + 1)) (highEventT K q s up z c).val := by
  have old := h.imp fun _ => hK.leg_mono (Nat.le_succ k)
  unfold highEventT
  simp only [val_bind]
  rcases hv : c.log.top.val with _ | v
  · exact old
  · exact ⟨h.1, h.2.1, old.2.2.push s (lays_step hK hmY hV h.1 up z _ v h.2.1 (h.2.2.top hv))⟩

theorem cellV_event (hK : KitIn K q C m S G) (hmY : (m : ℤ) + 1 ≤ Y) (hn : (q.n : ℤ) + 1 ≤ V) (hV : 14 * Y + 5 ≤ V) (s : ℕ) (up : Bool) (z : Point) : ∀ {c : Little.Cell σs σl}, cellV q.n Y V (S k) (G k) c → cellV q.n Y V (S (k + 1)) (G (k + 1)) (cellEventT K q s up z c).val
  | .ord _, h => ordV_event hK hn (by omega) s up z h
  | .high _, h => highV_event hK hmY hV s up z h

theorem starts_in {t : BelowHalf.Term} (ht : tmIn Y t) (hV : 2 * Y + 3 ≤ V) (D : ℕ) : ∀ (B : List Lay) (v : List (LayVer σl)), (∀ l ∈ B, layOk Y l) → ∀ s ∈ (Few.startsT K q t D B v).val, selIn V D s
  | l :: B, v :: L, hl => by
    simp only [Few.startsT, val_bind, val_pure]
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact sel_new _ (geo_in ht (hl l List.mem_cons_self)) hV
    · exact starts_in ht hV D B L (fun y hy => hl y (List.mem_cons_of_mem _ hy)) x hx
  | [], _, _ => by simp [Few.startsT]
  | _ :: _, [], _ => by simp [Few.startsT]

theorem turns_in {t : BelowHalf.Term} (ht : tmIn Y t) (hY : 1 ≤ Y) (hV : 2 * Y + 3 ≤ V) (D : ℕ) {G : σl → Prop} : ∀ (B : List Lay) (v : List (LayVer σl)) (u : List Rates.Selector), (∀ l ∈ B, layOk Y l) → (∀ x ∈ v, layVerIn V G x) → (∀ s ∈ u, selIn V D s) →
    ∀ s ∈ (Few.turnsT K q t D B v u).val, selIn V D s
  | l :: B, v :: L, s :: U, hl, hv, hu => by
    have one := hl l List.mem_cons_self
    have w := (hv v List.mem_cons_self).2.1
    obtain ⟨a1, a2⟩ := spread_in (V := V) (by omega) l.ps.size 0 v.VA fun x hx => ⟨(w.1.2 x hx).2.1, (w.1.2 x hx).2.2.1⟩
    obtain ⟨c1, c2⟩ := spread_in (V := V) (by omega) l.ps.size 0 v.VC fun x hx => ⟨(w.2.2 x hx).2.1, (w.2.2 x hx).2.2.1⟩
    have len := one.2
    simp only [Few.turnsT, val_bind, val_pure]
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact sel_step _ (geo_in ht one) hV (hu s List.mem_cons_self) ⟨by rw [a1]; omega, a2⟩ ⟨by rw [c1]; omega, c2⟩
    · exact turns_in ht hY hV D B L U (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (fun y hy => hv y (List.mem_cons_of_mem _ hy)) (fun y hy => hu y (List.mem_cons_of_mem _ hy)) x hx
  | [], _, _, _, _, _ => by simp [Few.turnsT]
  | _ :: _, [], _, _, _, _ => by simp [Few.turnsT]
  | _ :: _, _ :: _, [], _, _, _ => by simp [Few.turnsT]

theorem top_of {G : σl → Prop} {c : High σl} (h : highV Y V G c) : ∀ x ∈ c.log.top.val.getD [], layVerIn V G x := by
  rcases hv : c.log.top.val with _ | v
  · simp
  · exact h.2.2.top hv

theorem fastV_event (hY : 1 ≤ Y) (hV : 2 * Y + 3 ≤ V) {G : σl → Prop} (s : ℕ) {c : High σl} (hc : highV Y V G c) {E : Few.Fast} (h : fastV V E) : fastV V (Few.fastEventT K q s c E).val := by
  unfold Few.fastEventT
  simp only [val_bind]
  rcases hu : E.log.top.val with _ | u
  · exact h
  · exact logV.push h s (turns_in hc.1 hY hV E.D _ _ u hc.2.1 (top_of hc) (logV.top h hu))

/-! ### The birth -/

theorem ordV_birth (hK : KitIn K q C m S G) (hCY : C ≤ Y) (s : ℕ) {e : Item} (he : entIn C e) (hl : e.pts.length ≤ m) : ordV n Y V (S 0) (ordBuildT K q s e).val := by
  obtain ⟨t1, t2, t3, t4⟩ := he.1
  exact ⟨⟨t1.trans hCY, t2.trans hCY, t3.trans hCY, t4.trans hCY⟩, logV_start _ _ ⟨hK.short_new e.term e.pts t1 hl, fun D hD => by cases hD⟩⟩

theorem highV_birth (hK : KitIn K q C m S G) (hCY : C ≤ Y) (hmY : (m : ℤ) + 1 ≤ Y) (hV : 14 * Y + 5 ≤ V) (s : ℕ) {e : Item} (he : entIn C e) (hl : e.pts.length ≤ m) : highV Y V (G 0) (highBuildT K q s e).val := by
  have sub : ∀ P ∈ (fullT (layersS q.M q.ws e.pts).val.2).val, (∀ z ∈ P, z ∈ e.pts) ∧ P.length ≤ e.pts.length := fun P hP => by
    have each : ∀ R ∈ (layersS q.M q.ws e.pts).val.2, (∀ z ∈ R, z ∈ e.pts) ∧ R.length ≤ e.pts.length := fun R hR => ⟨BelowHalf.Piece.layers_subset hR, BelowHalf.Piece.layer_length _ _ _ R hR⟩
    simp only [fullT, val_bind, val_filterL, val_mapL, List.mem_map] at hP
    obtain ⟨R, hR, rfl⟩ := hP
    split_ifs
    · rcases hF : List.filter (fun P : List Point => !P.isEmpty) (layersS q.M q.ws e.pts).val.2 with _ | ⟨F, Fs⟩
      · simp
      · exact each F (List.mem_of_mem_filter (hF ▸ List.mem_cons_self))
    · exact each R hR
  obtain ⟨t1, t2, t3, t4⟩ := he.1
  have new := fun j P hP => lay_new hK hCY hmY hV he hl j (P := P) (fun z hz => he.2 z ((sub P hP).1 z hz)) ((sub P hP).2.trans hl)
  unfold highBuildT
  simp only [val_bind, val_pure, val_mapL, val_traverseL, val_toArrayL]
  refine ⟨⟨t1.trans hCY, t2.trans hCY, t3.trans hCY, t4.trans hCY⟩, fun l h => ?_, logV_start _ _ fun x h => ?_⟩
  · simp only [High.lays, List.map_map, List.mem_map, Function.comp] at h
    obtain ⟨P, hP, rfl⟩ := h
    exact (new _ P hP).1
  · simp only [List.map_map, List.mem_map, Function.comp] at h
    obtain ⟨P, hP, rfl⟩ := h
    exact (new _ P hP).2

theorem cellV_birth (hK : KitIn K q C m S G) (hCY : C ≤ Y) (hmY : (m : ℤ) + 1 ≤ Y) (hV : 14 * Y + 5 ≤ V) (s : ℕ) {e : Item} (he : entIn C e) (hl : e.pts.length ≤ m) : cellV n Y V (S 0) (G 0) (cellBuildT K q s e).val := by
  unfold cellBuildT
  split_ifs <;> [exact highV_birth hK hCY hmY hV s he hl; exact ordV_birth hK hCY s he hl]

theorem fastV_birth (hCY : C ≤ Y) (hV : 2 * Y + 3 ≤ V) {G : σl → Prop} (s : ℕ) {e : Item} (he : entIn C e) {c : High σl} (hc : highV Y V G c) : fastV V (Few.fastBuildT K q s e c).val := by
  obtain ⟨t1, t2, t3, t4⟩ := he.1
  exact logV_start _ _ (starts_in ⟨t1.trans hCY, t2.trans hCY, t3.trans hCY, t4.trans hCY⟩ hV _ _ _ hc.2.1)

end RangeLIS.Curve.Size
