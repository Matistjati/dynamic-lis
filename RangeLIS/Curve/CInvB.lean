import RangeLIS.Curve.CInvA

/-!
# The invariant, second part: large crossings, births, and the commands

**Paper:** `thm:levels`.

`Inv.genEvent`, `Inv.genClose`: one event, one closing at a generation; `Inv.bear`: a new generation.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {A A' : Maker} {fx : Fix} {s s' : GroupSt T A A'} {H : ℕ → Option (Entry T)} {i : ℕ} {E E' : Entry T}

/-! ### A large crossing -/

theorem Inv.terms_get (h : Inv fx s H) (hE : H i = some E) (j : ℕ) : E.b.g.terms[j]? = ((E.list fx A A')[j]?).map fun c => (⟨E.b.o + j, c.1⟩ : Term) := by
  rw [(h.ok i E hE).2.1, List.getElem?_mapIdx, List.getElem?_map, Option.map_map]; rfl

/-- The terms of a generation have consecutive names. -/
theorem Inv.terms_row (h : Inv fx s H) (hE : H i = some E) : E.b.g.terms.map Term.name = List.range' E.b.o E.b.m := by
  have ln : E.b.g.terms.length = E.b.m := by rw [(h.ok i E hE).2.1, List.length_mapIdx, List.length_map, (h.ok i E hE).2.2.1]
  refine List.ext_getElem (by rw [List.length_map, List.length_range', ln]) fun j h1 h2 => ?_
  rw [List.length_map] at h1
  have e1 := h.terms_get hE j
  rw [List.getElem?_eq_getElem h1] at e1
  obtain ⟨c, -, e2⟩ := Option.map_eq_some_iff.1 e1.symm
  rw [List.getElem_map, List.getElem_range', ← e2]
  show E.b.o + j = _; omega

theorem Inv.terms_nodup (h : Inv fx s H) (hE : H i = some E) : (E.b.g.terms.map Term.name).Nodup := by
  rw [h.terms_row hE]; exact List.nodup_range'

open Classical in
/-- The programs `fh`, `fl` at the terms `L` of a large crossing. -/
theorem Inv.large (h : Inv fx s H) (hE : H i = some E) (hs : ¬ E.b.P.dom.Small) (hb : E'.b = E.b) (hn : E'.names = E.names) (fh : (T.high A).St → Steps (T.high A).St) (fl : (T.low A').St → Steps (T.low A').St)
    (L : List Term) (hL : L.Sublist E.b.g.terms)
    (hx : ∀ c ∈ plotsOf T fx E.b.P E.b.D, ∀ t : Term, t ∈ E.b.g.terms → t.dom = c.2.dom → largeCell T A A' c (heard c.2.dom E'.evs) E'.shut =
      if t ∈ L then (onCell fh fl (largeCell T A A' c (heard c.2.dom E.evs) E.shut)).val else largeCell T A A' c (heard c.2.dom E.evs) E.shut) :
    Inv fx { s with cells := (cellsT fh fl L s.cells).val } (Function.update H i (some E')) := by
  obtain ⟨a1, a2, a3, a4⟩ := h.ok i E hE
  have li : ∀ F : Entry T, F.b = E.b → F.list fx A A' = (plotsOf T fx E.b.P E.b.D).map fun c => (c.2.dom, largeCell T A A' c (heard c.2.dom F.evs) F.shut) := fun F hF => by
    unfold Entry.list cellList; rw [hF, if_neg hs]
  have ln : (plotsOf T fx E.b.P E.b.D).length = E.b.m := by rw [← a3, li E rfl, List.length_map]
  have nd := h.terms_nodup hE
  obtain ⟨⟨b1, b2, b3⟩, -⟩ := cellsT_spec fh fl L s.cells (nd.sublist (hL.map _))
  have nm : ∀ t ∈ E.b.g.terms, ∃ j < E.b.m, E.b.g.terms[j]? = some t ∧ t.name = E.b.o + j := fun t ht => by
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ht
    have e := h.terms_get hE j
    rw [hj] at e
    obtain ⟨c, c1, c2⟩ := Option.map_eq_some_iff.1 e.symm
    exact ⟨j, by rw [← a3]; exact (List.getElem?_eq_some_iff.1 c1).1, hj, by rw [← c2]⟩
  refine h.set hE hb h.nums (fun j => ?_) b1 (fun j hj => ?_) (fun j hj => b3 j fun hm => ?_)
  · by_cases hj : j = i
    · subst hj; rw [if_pos rfl]
      show s.gens[j]? = _
      rw [(h.get hE).1]; unfold Entry.rec_ triOf; rw [hb, hn, if_neg hs, if_neg hs]
    · rw [if_neg hj]
  · obtain ⟨c, hc⟩ : ∃ c, (plotsOf T fx E.b.P E.b.D)[j]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hE1 : (E.list fx A A')[j]? = some (c.2.dom, largeCell T A A' c (heard c.2.dom E.evs) E.shut) := by rw [li E rfl, List.getElem?_map, hc]; rfl
    have ht : E.b.g.terms[j]? = some ⟨E.b.o + j, c.2.dom⟩ := by rw [h.terms_get hE, hE1]; rfl
    have hm := List.mem_of_getElem? ht
    have old := h.cells i E hE j hj
    rw [hE1] at old
    rw [li E' hb, List.getElem?_map, hc]
    show _ = some (largeCell T A A' c (heard c.2.dom E'.evs) E'.shut)
    rw [hx c (List.mem_of_getElem? hc) _ hm rfl]
    by_cases hj' : (⟨E.b.o + j, c.2.dom⟩ : Term) ∈ L
    · rw [if_pos hj']
      have := b2 _ hj'
      rw [show (⟨E.b.o + j, c.2.dom⟩ : Term).name = E.b.o + j from rfl, old] at this
      exact this
    · rw [if_neg hj', ← show some (largeCell T A A' c (heard c.2.dom E.evs) E.shut) = _ from rfl, ← show _ = some (largeCell T A A' c (heard c.2.dom E.evs) E.shut) from old]
      refine b3 _ fun hk => hj' ?_
      obtain ⟨t, t1, t2⟩ := List.mem_map.1 hk
      have := List.inj_on_of_nodup_map nd (hL.subset t1) hm t2
      rwa [this] at t1
  · obtain ⟨t, t1, t2⟩ := List.mem_map.1 hm
    obtain ⟨x, x1, -, x2⟩ := nm t (hL.subset t1)
    omega

/-! ### One event, one closing -/

theorem smallLife_event (q : Plot) (evs : List (ℕ × Ev)) (v : ℕ × Ev) : let y := (smallLife T.small q evs none).val; let r := (T.small.event q.fx v.1 v.2 y.1).val
    (smallLife T.small q (evs ++ [v]) none).val = (r.1, (storeL r.2 y.2).val) := (lifeL_event evs v).1

theorem smallLife_close (q : Plot) (evs : List (ℕ × Ev)) (D : ℕ) : let y := (smallLife T.small q evs none).val; let r := (T.small.close q.fx D y.1).val
    (smallLife T.small q evs (some D)).val = (r.1, (storeL r.2 y.2).val) := (lifeL_close evs D).1

/-- **An event at a generation.** -/
theorem Inv.genEvent (h : Inv fx s H) (hE : H i = some E) (ho : E.shut = none) (D : ℕ) (v : Ev) :
    Inv fx (genEventT D v E.b.g s).val (Function.update H i (some { E with evs := E.evs ++ [(D, v)] })) := by
  have hf := h.nums; subst hf
  have hi := (h.ok i E hE).1.1
  have hg := (h.get hE).1
  by_cases hs : E.b.P.dom.Small
  · have e : s.gens[E.b.g.name]? = some ⟨E.b, some (smallLife T.small (plotOf s.fx E.b.P E.b.D) E.evs none).val.1, E.names⟩ := by
      rw [hi, hg]; unfold Entry.rec_ triOf; rw [if_pos hs, ho]
    have k := h.small hE hs (E' := { E with evs := E.evs ++ [(D, v)] }) rfl rfl (T.small.event s.fx D v (smallLife T.small (plotOf s.fx E.b.P E.b.D) E.evs none).val.1).val (by
      show (smallLife T.small (plotOf s.fx E.b.P E.b.D) (E.evs ++ [(D, v)]) E.shut).val = _
      rw [ho]; exact smallLife_event _ E.evs (D, v))
    have k2 : genEventT D v E.b.g s = (do
        let r ← T.small.event s.fx D v (smallLife T.small (plotOf s.fx E.b.P E.b.D) E.evs none).val.1
        let C ← storeT E.b.o E.b.m r.2 s.cells
        let G ← writeA s.gens E.b.g.name ⟨E.b, some r.1, E.names⟩
        return { s with gens := G, cells := C }) := by unfold genEventT; rw [e]
    rw [k2, hi]; exact k
  · have e : s.gens[E.b.g.name]? = some ⟨E.b, none, E.names⟩ := by rw [hi, hg]; unfold Entry.rec_ triOf; rw [if_neg hs]
    have k := h.large hE hs (E' := { E with evs := E.evs ++ [(D, v)] }) rfl rfl ((T.high A).event s.fx D v) ((T.low A').event s.fx D v) (E.b.g.terms.filter fun C : Term => decide (C.dom.Sees v.c.2)) List.filter_sublist (by
      intro c hc t ht htd
      obtain ⟨c₀, -, rfl⟩ := List.mem_map.1 hc
      have m : (t ∈ E.b.g.terms.filter fun C : Term => decide (C.dom.Sees v.c.2)) ↔ c₀.1.Sees v.c.2 := by
        rw [List.mem_filter, decide_eq_true_eq, htd]; exact and_iff_right ht
      show largeCell T A A' _ (heard c₀.1 (E.evs ++ [(D, v)])) E.shut = _
      unfold heard
      rw [List.filter_append, ho]
      by_cases hc : c₀.1.Sees v.c.2
      · rw [if_pos (m.2 hc), List.filter_cons_of_pos (by simpa using hc), List.filter_nil]
        unfold largeCell
        rcases hk : c₀.2.1 with _ | _
        · simp only [Bool.false_eq_true, if_false]; rw [(lifeL_event _ (D, v)).1]; rfl
        · simp only [if_true]; rw [(lifeL_event _ (D, v)).1]; rfl
      · rw [if_neg (fun h' => hc (m.1 h')), List.filter_cons_of_neg (by simpa using hc), List.filter_nil, List.append_nil])
    have k2 : genEventT D v E.b.g s = (do
        let L ← filterL (fun C : Term => decide (C.dom.Sees v.c.2)) E.b.g.terms
        let C ← cellsT ((T.high A).event s.fx D v) ((T.low A').event s.fx D v) L s.cells
        return { s with cells := C }) := by unfold genEventT; rw [e]
    rw [k2]; exact k

/-- **The closing of a generation.** -/
theorem Inv.genClose (h : Inv fx s H) (hE : H i = some E) (ho : E.shut = none) (D : ℕ) :
    Inv fx (genCloseT D E.b.g s).val (Function.update H i (some { E with shut := some D })) := by
  have hf := h.nums; subst hf
  have hi := (h.ok i E hE).1.1
  have hg := (h.get hE).1
  by_cases hs : E.b.P.dom.Small
  · have e : s.gens[E.b.g.name]? = some ⟨E.b, some (smallLife T.small (plotOf s.fx E.b.P E.b.D) E.evs none).val.1, E.names⟩ := by
      rw [hi, hg]; unfold Entry.rec_ triOf; rw [if_pos hs, ho]
    have k := h.small hE hs (E' := { E with shut := some D }) rfl rfl (T.small.close s.fx D (smallLife T.small (plotOf s.fx E.b.P E.b.D) E.evs none).val.1).val (by
      show (smallLife T.small (plotOf s.fx E.b.P E.b.D) E.evs (some D)).val = _
      rw [ho]; exact smallLife_close _ E.evs D)
    have k2 : genCloseT D E.b.g s = (do
        let r ← T.small.close s.fx D (smallLife T.small (plotOf s.fx E.b.P E.b.D) E.evs none).val.1
        let C ← storeT E.b.o E.b.m r.2 s.cells
        let G ← writeA s.gens E.b.g.name ⟨E.b, some r.1, E.names⟩
        return { s with gens := G, cells := C }) := by unfold genCloseT; rw [e]
    rw [k2, hi]; exact k
  · have e : s.gens[E.b.g.name]? = some ⟨E.b, none, E.names⟩ := by rw [hi, hg]; unfold Entry.rec_ triOf; rw [if_neg hs]
    have k := h.large hE hs (E' := { E with shut := some D }) rfl rfl ((T.high A).close s.fx D) ((T.low A').close s.fx D) E.b.g.terms (List.Sublist.refl _) (by
      intro c hc t ht htd
      obtain ⟨c₀, -, rfl⟩ := List.mem_map.1 hc
      rw [if_pos ht]
      show largeCell T A A' _ (heard c₀.1 E.evs) (some D) = _
      rw [ho]
      unfold largeCell
      rcases hk : c₀.2.1 with _ | _
      · simp only [Bool.false_eq_true, if_false]; rw [(lifeL_close _ D).1]; rfl
      · simp only [if_true]; rw [(lifeL_close _ D).1]; rfl)
    have k2 : genCloseT D E.b.g s = (do
        let C ← cellsT ((T.high A).close s.fx D) ((T.low A').close s.fx D) E.b.g.terms s.cells
        return { s with cells := C }) := by unfold genCloseT; rw [e]
    rw [k2]; exact k

/-! ### Births -/

/-- The cells of a new region. -/
theorem bearT_val (P : Plan) (D : ℕ) (s : GroupSt T A A') : let l := cellList T A A' s.fx P D [] none
    let g : Gen := ⟨s.gens.size, P.dom, s.clock, (l.map Prod.fst).mapIdx fun j c => (⟨s.cells.size + j, c⟩ : Term)⟩
    ∃ C : Array (Cell T A A'), C.toList = s.cells.toList ++ l.map Prod.snd ∧
      (bearT P D s).val = (g, { s with gens := s.gens.push ⟨⟨g, P, D, s.cells.size, l.length⟩, triOf T s.fx P D [] none, none⟩, cells := C }) := by
  intro l g
  -- both kinds of regions add the list `l`
  have key : ∀ (L : List (Box × Cell T A A')) (x : Option T.small.St), L = l → x = triOf T s.fx P D [] none → let u := (addCellsT L s.cells).val
      u.2.toList = s.cells.toList ++ l.map Prod.snd ∧ ((⟨s.gens.size, P.dom, s.clock, u.1⟩ : Gen), { s with gens := s.gens.push ⟨⟨⟨s.gens.size, P.dom, s.clock, u.1⟩, P, D, s.cells.size, u.2.size - s.cells.size⟩, x, none⟩, cells := u.2 }) =
        (g, { s with gens := s.gens.push ⟨⟨g, P, D, s.cells.size, l.length⟩, triOf T s.fx P D [] none, none⟩, cells := u.2 }) := by
    intro L x hL hx u
    obtain ⟨h1, h2, -⟩ := addCellsT_spec L s.cells
    have e1 : u.1 = (l.map Prod.fst).mapIdx fun j c => (⟨s.cells.size + j, c⟩ : Term) := by
      rw [show u.1 = _ from h2, hL]
      refine List.ext_getElem (by simp) fun j _ _ => ?_
      simp only [List.getElem_mapIdx, List.getElem_map]
    have e2 : u.2.size - s.cells.size = l.length := by
      have := congrArg List.length h1
      rw [List.length_append, List.length_map, Array.length_toList, Array.length_toList] at this
      have hL' := congrArg List.length hL
      show (addCellsT L s.cells).val.2.size - _ = _
      omega
    refine ⟨by rw [← hL]; exact h1, ?_⟩
    rw [e1, e2, hx]
  by_cases hs : P.dom.Small
  · obtain ⟨k1, k2⟩ := key ((T.small.build (plotOf s.fx P D)).val.2.map fun x => (x.1, smallCell x.2)) (some (T.small.build (plotOf s.fx P D)).val.1) (by
      show _ = cellList T A A' s.fx P D [] none
      unfold cellList; rw [if_pos hs]
      show _ = List.zip _ (((T.small.build (plotOf s.fx P D)).val.2.map Prod.snd).map smallCell)
      rw [List.map_map, List.zip_map']; rfl) (by unfold triOf; rw [if_pos hs]; rfl)
    refine ⟨_, k1, ?_⟩
    rw [← k2]
    unfold bearT; rw [if_pos hs]; rfl
  · obtain ⟨k1, k2⟩ := key ((traverseL (largeCellT P D s.fx) (T.cut (plotOf s.fx P D)).val).val) none (by
      show _ = cellList T A A' s.fx P D [] none
      unfold cellList plotsOf; rw [if_neg hs, val_traverseL, List.map_map]
      refine List.map_congr_left fun c _ => ?_
      unfold largeCellT largeCell
      rcases hk : c.2.1 with _ | _
      · simp only [Bool.false_eq_true, if_false, Function.comp, hk]; rfl
      · simp only [if_true, Function.comp, hk]; rfl) (by unfold triOf; rw [if_neg hs])
    refine ⟨_, k1, ?_⟩
    rw [← k2]
    unfold bearT; rw [if_neg hs]; rfl

/-- **A new generation.** -/
theorem Inv.bear (h : Inv fx s H) (P : Plan) (D : ℕ) : let r := (bearT P D s).val
    (r.1.dom = P.dom ∧ r.1.birth = s.clock ∧ r.1.name = s.gens.size) ∧ (r.2.clock = s.clock ∧ r.2.logs = s.logs ∧ r.2.fam = s.fam ∧ r.2.opens = s.opens ∧ r.2.gens.size = s.gens.size + 1) ∧
    ∃ b : Base, (b.g = r.1 ∧ b.P = P ∧ b.D = D) ∧ (∃ x : GenRec T, x.b = b ∧ r.2.gens = s.gens.push x) ∧ (b.o = s.cells.size ∧ r.2.cells.size = s.cells.size + b.m) ∧ Inv fx r.2 (Function.update H s.gens.size (some ⟨b, [], none, none⟩)) := by
  have hf := h.nums; subst hf
  obtain ⟨C, hC, e⟩ := bearT_val P D s
  intro r
  rw [show r = _ from e]
  set l := cellList T A A' s.fx P D [] none with hl
  have hs : C.size = s.cells.size + l.length := by have := congrArg List.length hC; simpa using this
  have hg : ∀ j : ℕ, C[j]? = if j < s.cells.size then s.cells[j]? else (l[j - s.cells.size]?).map Prod.snd := fun j => by
    rw [← Array.getElem?_toList, hC, List.getElem?_append, Array.length_toList]
    split_ifs
    · rw [Array.getElem?_toList]
    · rw [List.getElem?_map]
  have hn : H s.gens.size = none := h.fresh le_rfl
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, by simp⟩, ⟨_, P, D, s.cells.size, l.length⟩, ⟨rfl, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨rfl, hs⟩, ?_⟩
  have g : ∀ j F, Function.update H s.gens.size (some (⟨⟨⟨s.gens.size, P.dom, s.clock, (l.map Prod.fst).mapIdx fun j c => (⟨s.cells.size + j, c⟩ : Term)⟩, P, D, s.cells.size, l.length⟩, [], none, none⟩ : Entry T)) j = some F →
      (j = s.gens.size ∧ F = ⟨⟨⟨s.gens.size, P.dom, s.clock, (l.map Prod.fst).mapIdx fun j c => (⟨s.cells.size + j, c⟩ : Term)⟩, P, D, s.cells.size, l.length⟩, [], none, none⟩) ∨ (j < s.gens.size ∧ H j = some F) := fun j F hF => by
    by_cases hj : j = s.gens.size
    · subst hj; rw [Function.update_self] at hF; exact .inl ⟨rfl, (Option.some.inj hF).symm⟩
    · rw [Function.update_of_ne hj] at hF; exact .inr ⟨(h.get hF).2, hF⟩
  refine ⟨rfl, fun j => ?_, fun j F hF => ?_, fun j F hF x hx => ?_, fun j j' F F' hj hF hF' => ?_⟩
  · show (s.gens.push _)[j]? = _
    rw [Array.getElem?_push]
    by_cases hj : j = s.gens.size
    · subst hj; rw [if_pos rfl, Function.update_self]; rfl
    · rw [if_neg hj, Function.update_of_ne hj]; exact h.gens j
  · rcases g j F hF with ⟨p, q⟩ | ⟨-, p⟩
    · subst q; exact ⟨⟨p.symm, rfl⟩, rfl, rfl, by show s.cells.size + l.length ≤ C.size; omega⟩
    · obtain ⟨a1, a2, a3, a4⟩ := h.ok j F p
      exact ⟨a1, a2, a3, a4.trans (by show _ ≤ C.size; omega)⟩
  · show C[F.b.o + x]? = _
    rcases g j F hF with ⟨p, q⟩ | ⟨-, p⟩
    · subst q; rw [hg, if_neg (by simp), Nat.add_sub_cancel_left]; rfl
    · have := (h.ok j F p).2.2.2
      rw [hg, if_pos (by omega)]; exact h.cells j F p x hx
  · rcases g j F hF with ⟨p, q⟩ | ⟨p₀, p⟩ <;> rcases g j' F' hF' with ⟨p', q'⟩ | ⟨p₀', p'⟩
    · omega
    · omega
    · rw [q']; exact (h.ok j F p).2.2.2
    · exact h.apart j j' F F' hj p p'

end RangeLIS.Curve.Ind.Comp
