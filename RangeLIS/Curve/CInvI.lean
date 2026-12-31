import RangeLIS.Curve.CInvH

/-!
# The invariant, ninth part: one more event, and the birth

**Paper:** `thm:levels`.

`Track.event`, `track_birth`.  `cut` is what `fresh_cut` says of new regions.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev bits)
open Place (own_split own_self loc_add loc_mono loc_birth date_spec date_le date_mono date_birth dated_birth)
open WaveLIS (Point)

variable {T : Tools} {A A' : Maker} {W : Truth} {I : Place} {N : Num} {B now K K₂ m D : ℕ} {Z : List Point} {mk : ℕ → List Gen} {v : Ev}

/-- What the owners of the terms say of new regions. -/
def Fresh (T : Tools) (A A' : Maker) (W : Truth) (I : Place) (N : Num) (now K : ℕ) : Prop := ∀ (s u : ℕ) (P : Plan) (g : Gen), (I.D₀ ≤ u ∧ u ≤ now ∧ I.loc W u = s) → I.date W s = u → PlanOk W I N now s u P →
  (g.dom = P.dom ∧ g.birth = s) → g.terms.map Term.dom = (cellList T A A' (fxOf W I N) P u [] none).map Prod.fst → g.Cut K ∧ g.terms.length * N.S ≤ K * (N.S + P.p)

variable {s : GroupSt T A A'} {H : ℕ → Option (Entry T)}

/-- The new generations fit their regions. -/
theorem fits_new (hF : Fresh T A A' W I N now K) (hi : Inv (fxOf W I N) s H) {nb : List Base} (hb : ∀ b ∈ nb, b ∈ bases s) {u c : ℕ} {Ps : List Plan} {gs : List Gen} (hn : Births u c Ps gs nb)
    (hu : I.D₀ ≤ u ∧ u ≤ now ∧ I.loc W u = c) (hd : I.date W c = u) (hP : ∀ P ∈ Ps, PlanOk W I N now c u P) :
    List.Forall₂ (fun P g => (g.dom = P.dom ∧ g.birth = c) ∧ g.Cut K ∧ g.terms.length * N.S ≤ K * (N.S + P.p)) Ps gs := by
  obtain ⟨n1, n2, n3⟩ := hn
  rw [← n1, ← n2, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro b hbn
  obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.1 (hb b hbn)
  rw [hi.base] at hi'
  obtain ⟨E, e1, e2⟩ := Option.map_eq_some_iff.1 hi'
  obtain ⟨⟨-, a1⟩, a2, -⟩ := hi.ok i E e1
  rw [e2] at a1 a2
  have g1 : b.g.dom = b.P.dom ∧ b.g.birth = c := ⟨a1, (n3 b hbn).2⟩
  refine ⟨g1, hF c u b.P b.g hu hd (hP _ (by rw [← n1]; exact List.mem_map_of_mem hbn)) g1 ?_⟩
  rw [a2]
  unfold Entry.list
  rw [cellList_fst, cellList_fst, e2, (n3 b hbn).1]
  refine List.ext_getElem (by simp) fun j _ _ => ?_
  simp only [List.getElem_map, List.getElem_mapIdx]

/-- A list of generations after a command, by the clock readings of their births. -/
theorem named_of (hi : Inv (fxOf W I N) s H) (hf : Flat s) (ha : (bases s).map Base.g = (List.range (m + 1)).flatMap mk) {Pl : ℕ → List Plan}
    (hs : ∀ t ≤ m, List.Forall₂ (fun P g => (g.dom = P.dom ∧ g.birth = t) ∧ g.Cut K ∧ g.terms.length * N.S ≤ K * (N.S + P.p)) (Pl t) (mk t)) : Named N.S K mk Pl m := by
  obtain ⟨n1, n2⟩ := names_of hi hf
  rw [ha] at n1 n2
  exact ⟨hs, n1, n2⟩

/-- The height of the event in the history. -/
theorem logG_y (L : LogKit) (hD : I.D₀ ≤ now) (hv : (I.dated W I.D₀ now)[m]? = some (D, v)) : (logG L W I D).y (m + 1) = v.c.2 := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := event_get hD hv
  dsimp only at a1 a2 a3 a4
  have e : I.own W I.D₀ D = I.own W I.D₀ (D - 1) ++ [v] := by rw [own_split (show I.D₀ ≤ D - 1 by omega) (Nat.sub_le D 1), a3]
  show (if m + 1 = 0 then I.d else ((I.own W I.D₀ D)[m + 1 - 1]?.map fun v => v.c.2).getD I.d) = _
  rw [if_neg (Nat.succ_ne_zero m), e, Nat.add_sub_cancel, List.getElem?_append_right (by unfold Place.loc at a4; omega)]
  have : m - (I.own W I.D₀ (D - 1)).length = 0 := by unfold Place.loc at a4; omega
  rw [this]; rfl

theorem logX_succ (hv : (I.dated W I.D₀ now)[m]? = some (D, v)) : logX T W I N now Z mk (m + 1) = (T.log.put (mk (m + 1)) (T.log.event (fxOf W I N) D v (logX T W I N now Z mk m)).val.1).val := by
  show (match (I.dated W I.D₀ now)[m]? with | some v => _ | none => _ : T.log.St) = _
  rw [hv]

theorem outX_eq (hv : (I.dated W I.D₀ now)[m]? = some (D, v)) : outX T W I N now Z mk m = (T.log.event (fxOf W I N) D v (logX T W I N now Z mk m)).val.2 := by
  show (match (I.dated W I.D₀ now)[m]? with | some v => _ | none => _ : List Gen × List (Gen × List Plan)) = _
  rw [hv]

/-- **The state before the closings**, and the new table. -/
theorem Track.turn (h : Track T W I N now Z mk K m s H) (hL : Logs T W I N now Z mk K K₂) (hD : I.D₀ ≤ now) (hv : (I.dated W I.D₀ now)[m]? = some (D, v)) :
    let O := outX T W I N now Z mk m
    ∃ nb, Births D (m + 1) (plansX T W I N now Z mk (m + 1)) (closed D v s).1 nb ∧ bases (turned D v s) = bases s ++ nb ∧ Flat (turned D v s) ∧ (turned D v s).clock = m + 1 ∧
      (turned D v s).logs = (T.log.put (closed D v s).1 (T.log.event (fxOf W I N) D v (logX T W I N now Z mk m)).val.1).val ∧
      Inv (fxOf W I N) (turned D v s) (ext (fun i => ((H i).map (touchE (hear D v) O.1)).map (touchE (shutAt D) (O.2.map Prod.fst))) s.gens.size nb) := by
  have hm : m ≤ I.loc W now := by rw [← dated_len hD]; exact (List.getElem?_eq_some_iff.1 hv).1.le
  obtain ⟨n1, n2, -⟩ := hL.next m hm h.named _ hv
  have good := hL.good m hm h.named
  have ho : (T.log.event s.fx D v s.logs).val.2 = outX T W I N now Z mk m := by rw [h.inv.nums, h.logs]; exact (outX_eq hv).symm
  have ho1 : (T.log.event s.fx D v s.logs).val.1 = (T.log.event (fxOf W I N) D v (logX T W I N now Z mk m)).val.1 := by rw [h.inv.nums, h.logs]
  intro O
  have inv₀ : Inv (fxOf W I N) (told D v s) H := h.inv.other rfl rfl rfl
  have mem : ∀ g ∈ O.1, ∃ E, H g.name = some E ∧ E.b.g = g ∧ E.shut = none := fun g hg => by
    rw [show O.1 = _ from n1] at hg
    have g1 := (List.mem_filter.1 hg).1
    obtain ⟨E, e1, e2⟩ := h.entry hL hm le_rfl g1
    exact ⟨E, e1, e2, ((h.life _ E e1).isOpen (by rw [e2]; exact g1)).1⟩
  have nd : O.1.Nodup := by rw [show O.1 = _ from n1]; exact (good.nodup m).filter _
  obtain ⟨k1, -, k3⟩ := inv₀.events (L := O.1) ⟨nd, mem⟩ D v
  have cells : (eachT (genEventT D v) O.1 (told D v s)).val.cells.size = s.cells.size := (inv₀.events (L := O.1) ⟨nd, mem⟩ D v).2.1
  set s₁ := (eachT (genEventT D v) O.1 (told D v s)).val with hs₁
  have b1 : bases s₁ = bases s := (events_grow D v O.1 (told D v s)).1
  obtain ⟨nb, ⟨c1, c2⟩, c3, c4, c5⟩ := k1.closes D O.2 ⟨nd.sublist n2, fun g hg => by
    obtain ⟨E, e1, e2, e3⟩ := mem g (n2.subset hg)
    refine ⟨hear D v E, ?_, e2, e3⟩
    show (H g.name).map _ = _
    rw [e1, Option.map_some, touchE_yes (by rw [e2]; exact n2.subset hg)]⟩
  have hc : closed D v s = (closesT D O.2 s₁).val := by unfold closed; rw [ho]
  have cl : s₁.clock = m + 1 := k3.1.trans (congrArg (· + 1) h.clock)
  rw [cl] at c2
  have z : s₁.gens.size = s.gens.size := by rw [← bases_len, ← bases_len, b1]
  refine ⟨nb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc]; exact c2
  · show bases (closed D v s).2 = _
    rw [hc, ← b1]; exact c1
  · show Flat (closed D v s).2
    rw [hc]
    refine c4 ?_
    have hf := h.flat
    unfold Flat at hf ⊢
    rw [b1, cells]; exact hf
  · show (closed D v s).2.clock = _
    rw [hc]; exact c5.1.trans cl
  · show (T.log.put (closed D v s).1 (closed D v s).2.logs).val = _
    rw [← ho1]
    have : (closed D v s).2.logs = (T.log.event s.fx D v s.logs).val.1 := by rw [hc]; exact c5.2.1.trans k3.2.1
    rw [this]
  · rw [← z]
    refine Inv.other ?_ rfl rfl rfl (s := (closed D v s).2)
    rw [hc]; exact c3

end RangeLIS.Curve.Ind.Comp
