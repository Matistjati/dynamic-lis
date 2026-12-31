import RangeLIS.Short.LeafGiven
import RangeLIS.Short.LeafBirth

/-!
# Leaf units, part 16: the state along a life

**Paper (short proof):** `lem:small`, `lem:prices`, `sec:periods`.

`birth_state`: the state after the birth.  **`life_state`**: after each prefix of the commands the state is right for the dates `Life.saved`, `Life.date`; **`act_cost`**: the price of one command.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Leaf

open RangeLIS.Steps WaveLIS
open RangeLIS.Curve hiding Place Term
open RangeLIS.Curve.Little
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.BelowHalf (Term band partS)
open RangeLIS.BelowHalf.Piece (Keep band_self)
open RangeLIS.BelowHalf.Store (Table tableGood)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {P : Little.Parts} {b : ℕ} {W : Truth} {I : Place} {q : Site} {s₀ now : ℕ}

/-- The fixed parts of all terms. -/
noncomputable def infos (K : Kit σs σl) (q : Site) (W : Truth) (I : Place) (s₀ : ℕ) : Array Info := ((ents q W I s₀).map fun e => (infoT (triOf K q W I s₀ s₀) e).val).toArray

/-- The state and what never changes. -/
structure Full (K : Kit σs σl) (q : Site) (W : Truth) (I : Place) (s₀ u D κ N : ℕ) (fin : Prop) (s : St σs σl) : Prop where
  st : StIs K q W I s₀ u D κ N fin s
  ids : s.ids = (ents q W I s₀).map BelowHalf.Entry.id
  info : s.info = infos K q W I s₀

theorem StIs.weak {u D κ N : ℕ} {fin fin' : Prop} {s : St σs σl} (h : StIs K q W I s₀ u D κ N fin s) (hf : fin' → fin) : StIs K q W I s₀ u D κ N fin' s := by
  obtain ⟨F, f1, f2, f3, f4⟩ := h.gaps
  refine ⟨h.same, h.tri, h.empty, F, f1, f2, f3, fun e he => ?_⟩
  obtain ⟨x, x1, x2⟩ := f4 e he
  refine ⟨x, x1, ?_⟩
  revert x2
  generalize F e.id = g
  intro x2
  match x, g, x2 with
  | _, none, x2 => exact x2
  | .ord _, some (.ord a), x2 => exact ⟨x2.1, x2.2.1, fun h => x2.2.2 (hf h)⟩
  | .high c, some (.high G), x2 => exact ⟨x2.1, x2.2.1, fun h => x2.2.2 (hf h)⟩

theorem tri_zero (K : Kit σs σl) (q : Site) (W : Truth) (I : Place) (s₀ : ℕ) : triOf K q W I s₀ s₀ = (triBuildT K q s₀ (listOf W I s₀)).val := by unfold triOf; rw [Nat.sub_self]; rfl

/-! ### The birth -/

variable {E : Env} {r : Life}

/-- The program of the birth with its known values. -/
theorem birth_eq (hP : P.Good K V) (h : Alive W E r) : let q := siteOf r.G; let I := r.G.I; let s₀ := r.G.I.D₀; let es := ents q W I s₀; let D := triOf K q W I s₀ s₀
    ((leafOf K siteOf).birth r.G).val = ⟨q, s₀, s₀, D, es.map BelowHalf.Entry.id, infos K q W I s₀, (Table.start 0 (es.length : ℤ)).val, (Table.start 0 (es.length : ℤ)).val, []⟩ ∧
    ((leafOf K siteOf).birth r.G).cost = r.G.sd.χ.toList.length + 1 + (triBuildT K q s₀ (listOf W I s₀)).cost + (itemsT (partOf q (listOf W I s₀)) []).cost + (traverseL (infoT D) es).cost + 3 * (es.length + 1) + (Table.start (α := Gap) 0 (es.length : ℤ)).cost := by
  obtain ⟨S, hZ⟩ := sit_of h
  have hG := S.given
  have pt : (triBuildT K (siteOf r.G) r.G.I.D₀ (listOf W r.G.I r.G.I.D₀)).val.part = partOf (siteOf r.G) (listOf W r.G.I r.G.I.D₀) := (tri_build hP triangleGood.2 hG).1.part
  obtain ⟨i1, -⟩ := items_spec (partOf (siteOf r.G) (listOf W r.G.I r.G.I.D₀)) []
  rw [List.append_nil] at i1
  have hw : List.map id r.G.sd.χ.toList = (siteOf r.G).ws := by rw [List.map_id]; rfl
  have eta : ∀ q : Site, (⟨q.n, q.S, q.M, q.ws, q.a, q.b, q.d, q.e, q.L, q.η, q.deep, q.span⟩ : Site) = q := fun _ => rfl
  intro q I s₀ es D
  have hD : D = (triBuildT K q s₀ (listOf W I s₀)).val := tri_zero K q W I s₀
  have hI : infos K q W I s₀ = (es.map fun e => (infoT D e).val).toArray := rfl
  have he : es = (partOf q (listOf W I s₀)).entries := rfl
  rw [hI]
  change (birthT K siteOf r.G).val = _ ∧ (birthT K siteOf r.G).cost = _
  clear_value D
  subst hD
  rw [← he] at i1
  clear_value es
  simp only [birthT, val_bind, cost_bind, val_pure, cost_pure, hZ, val_mapL, hw, eta, pt, i1, val_traverseL, val_toArrayL, cost_toArrayL, cost_mapL, val_lenL, cost_lenL, List.length_map]
  exact ⟨rfl, by ring⟩

theorem birth_state (hP : P.Good K V) (h : Alive W E r) (κ N : ℕ) : Full K (siteOf r.G) W r.G.I r.G.I.D₀ r.G.I.D₀ r.G.I.D₀ κ N False ((leafOf K siteOf).birth r.G).val := by
  obtain ⟨S, -⟩ := sit_of h
  rw [(birth_eq hP h).1]
  obtain ⟨⟨t1, -⟩, -⟩ := tableGood.2 Gap (ents (siteOf r.G) W r.G.I r.G.I.D₀).length 0 (ents (siteOf r.G) W r.G.I r.G.I.D₀).length (Int.natCast_nonneg _) (by omega)
  refine ⟨⟨⟨rfl, rfl, rfl⟩, rfl, t1, _, t1, ⟨List.nodup_nil, fun j => ⟨fun a => absurd a List.not_mem_nil, fun a => absurd rfl a⟩⟩, fun i a => absurd rfl a, fun e he => ?_⟩, rfl, rfl⟩
  obtain ⟨x, x1, -⟩ := cell_get S hP le_rfl S.given.story.span he
  exact ⟨x, x1, seen_self _ _ _⟩

/-! ### The commands -/

theorem fin_false_event {k D : ℕ} {v : Ev} (e : r.cs[k]? = some (D, .event v)) : ¬ r.fin (k + 1) := fun h => by have := (Life.fin_succ e).1 h; cases this
theorem fin_false_renew {k D : ℕ} (e : r.cs[k]? = some (D, .renew)) : ¬ r.fin (k + 1) := fun h => by have := (Life.fin_succ e).1 h; cases this

/-- One command: the next state, and the price. -/
theorem one_step (hP : P.Good K V) (h : Alive W E r) {κ N : ℕ} (hN : Nice4 P (siteOf r.G) κ N) {k : ℕ} {c : ℕ × Cmd} (e : r.cs[k]? = some c) {s : St σs σl}
    (hs : Full K (siteOf r.G) W r.G.I r.G.I.D₀ (r.saved k) (r.date k) κ N (r.fin k) s) :
    Full K (siteOf r.G) W r.G.I r.G.I.D₀ (r.saved (k + 1)) (r.date (k + 1)) κ N (r.fin (k + 1)) (s.act K c.1 c.2).val ∧
      (s.act K c.1 c.2).cost ≤ (match c.2 with | .event _ => eventUnit P (siteOf r.G) κ N | .finish => finishUnit (siteOf r.G) κ N * (r.G.I.own W (r.saved k) c.1).length | .renew => 0) := by
  obtain ⟨S, -⟩ := sit_of h
  have hr := h.ok.right
  have sl := hr.saved_le k
  have le := hr.le_succ e
  have nw : c.1 ≤ r.now := (hr.inside c (List.mem_of_getElem? e)).2
  rw [Life.saved_succ e, Life.date_succ e]
  obtain ⟨D, c⟩ := c
  dsimp only at le nw ⊢
  cases c with
  | event v =>
    obtain ⟨t, rfl, h1, h2, h3⟩ := hr.event_step e
    have st := st_still S hP hN sl.1 sl.2 h1 (by omega) h2 hs.st
    obtain ⟨a1, a2, a3, a4⟩ := act_event S hP hN sl.1 (sl.2.trans h1) (by omega) h3 st
    rw [act_now] at a1 a2 a3 a4
    exact ⟨⟨a1.weak fun h => fin_false_event e h, a3.trans hs.ids, a4.trans hs.info⟩, a2⟩
  | finish =>
    have h2 := hr.calm_step e rfl
    have st := st_still S hP hN sl.1 sl.2 le nw h2 hs.st
    obtain ⟨a1, a2, a3, a4⟩ := act_finish S hP hN sl.1 (sl.2.trans le) nw st (hr.finish k D e).1
    rw [act_now] at a1 a2 a3 a4
    exact ⟨⟨a1.weak fun _ => trivial, a3.trans hs.ids, a4.trans hs.info⟩, a2⟩
  | renew =>
    have h2 := hr.calm_step e rfl
    have st := st_still S hP hN sl.1 sl.2 le nw h2 hs.st
    obtain ⟨a1, a2, a3, a4⟩ := act_renew st
    rw [act_now] at a1 a2 a3 a4
    exact ⟨⟨a1.weak fun h => fin_false_renew e h, a3.trans hs.ids, a4.trans hs.info⟩, a2.le⟩

/-- **The state after `k` commands.** -/
theorem life_state (hP : P.Good K V) (h : Alive W E r) {κ N : ℕ} (hN : Nice4 P (siteOf r.G) κ N) : ∀ k ≤ r.cs.length, Full K (siteOf r.G) W r.G.I r.G.I.D₀ (r.saved k) (r.date k) κ N (r.fin k) (r.gplay (leafOf K siteOf) k)
  | 0, _ => by
    rw [Life.saved_zero, Life.date_zero]
    have := birth_state hP h κ N
    exact ⟨this.st.weak fun h => Life.fin_zero h, this.ids, this.info⟩
  | k + 1, hk => by
    have ih := life_state hP h hN k (by omega)
    have e : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem (by omega)
    have := (one_step hP h hN e ih).1
    simp only [Life.gplay, e]
    exact this

end RangeLIS.Short.Leaf
