import RangeLIS.Curve.HonestAll
import RangeLIS.Curve.WTouch

/-!
# D6: births and closings

**Paper:** `lem:setup`.

`bear`: a new generation, from its region: its programs and its loops are in `pay`, with 5 steps to spare.  `closes_loop`: all closings of one date with what comes after them.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp.Honest

open Steps
open RangeLIS.PaperText.Below (Ev bits)
open WaveLIS (Point)

variable {T : Tools} {A A' : Maker}

/-- What a birth writes: the state `s'` has the generations of `s`, then those of `N`, born at the date `D` and without searches. -/
structure Grow (D : ℕ) (s s' : GroupSt T A A') (N : List Base) : Prop where
  rest : s'.fx = s.fx ∧ s'.clock = s.clock ∧ s'.logs = s.logs ∧ s'.fam = s.fam ∧ s'.opens = s.opens
  keys : keys s' = keys s ++ N.map fun b => (b, none)
  date : ∀ b ∈ N, b.D = D

theorem Grow.refl (D : ℕ) (s : GroupSt T A A') : Grow D s s [] := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, by simp, by simp⟩

theorem Grow.trans {D : ℕ} {s s' s'' : GroupSt T A A'} {N N' : List Base} (h : Grow D s s' N) (h' : Grow D s' s'' N') : Grow D s s'' (N ++ N') := by
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6, a7⟩ := h; obtain ⟨⟨b1, b2, b3, b4, b5⟩, b6, b7⟩ := h'
  exact ⟨⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩, by rw [b6, a6, List.map_append, List.append_assoc], fun b hb => (List.mem_append.1 hb).elim (a7 b) (b7 b)⟩

theorem Same.grow {D : ℕ} {s s' s'' : GroupSt T A A'} {N : List Base} (h : Same s s') (h' : Grow D s' s'' N) : Grow D s s'' N := by
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩ := h; obtain ⟨⟨b1, b2, b3, b4, b5⟩, b6, b7⟩ := h'
  exact ⟨⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩, by rw [b6, a6], b7⟩

theorem triL_birth (q : Plot) : (triL T q [] none).val = ((T.small.build q).val.1, (T.small.build q).val.2.map Prod.snd) ∧ (triL T q [] none).cost = (T.small.build q).cost + 1 := by
  refine ⟨rfl, ?_⟩
  unfold triL; rw [lifeL_birth.2]; simp only [cost_bind, cost_pure]

theorem cellL_birth (fx : Fix) (b : Base) (c : Box × Bool × List Point) : let r := largeCellT (T := T) (A := A) (A' := A') b.P b.D fx c
    r.val.1 = c.1 ∧ (cellL T A A' fx b [] none c).val = r.val.2 ∧ (cellL T A A' fx b [] none c).cost = r.cost + 1 := by
  unfold cellL largeCellT
  by_cases hh : c.2.1 = true
  · simp only [hh, if_true]
    refine ⟨rfl, rfl, ?_⟩
    simp only [cost_bind, cost_pure, seenBy, List.filter_nil, lifeL_birth.2]
  · simp only [hh, Bool.false_eq_true, if_false]
    refine ⟨rfl, rfl, ?_⟩
    simp only [cost_bind, cost_pure, seenBy, List.filter_nil, lifeL_birth.2]

/-- One more generation at the end of the arrays. -/
theorem All.push {s : GroupSt T A A'} {h : Hist} (ha : All s h) (y : GenRec T) (C : Array (Cell T A A')) (l : List (Cell T A A')) (hC : C.toList = s.cells.toList ++ l) (hy : y.b.g.name = s.gens.size ∧ BaseOk T s.fx y.b) (ho : y.b.o = s.cells.size)
    (hk : Kept s.fx C y [] none) : let s' : GroupSt T A A' := { s with gens := s.gens.push y, cells := C }
    All s' h ∧ pot s' h = pot s h + pay T A A' s.fx y.b ([], none) := by
  intro s'
  have hs : s.cells.size ≤ C.size := by rw [← Array.length_toList, ← Array.length_toList, hC, List.length_append]; omega
  have old : ∀ (i : ℕ) (x : GenRec T), (s.gens.push y)[i]? = some x → (s.gens[i]? = some x) ∨ (i = s.gens.size ∧ x = y) := fun i x hx => by
    rw [Array.getElem?_push] at hx
    split_ifs at hx with hi
    · exact .inr ⟨hi, (Option.some.inj hx).symm⟩
    · exact .inl hx
  have f0 := ha.fresh _ le_rfl
  refine ⟨⟨fun i x hx => ?_, fun i x hx => ?_, fun i j x z hij hx hz => ?_, fun i hi => ha.fresh i ?_⟩, ?_⟩
  · rcases old i x hx with h1 | ⟨rfl, rfl⟩
    · exact ha.base i x h1
    · exact hy
  · rcases old i x hx with h1 | ⟨rfl, rfl⟩
    · have hb := (ha.base i x h1).2
      have hr := (ha.kept i x h1).room
      refine (ha.kept i x h1).congr rfl rfl hs (fun j h2 h3 => ?_) fun a => (hb.cut a).1
      rw [← Array.getElem?_toList, ← Array.getElem?_toList, hC, List.getElem?_append_left (by rw [Array.length_toList]; omega)]
    · rw [f0]; exact hk
  · rcases old j z hz with h1 | ⟨rfl, rfl⟩
    · rcases old i x hx with h2 | ⟨rfl, rfl⟩
      · exact ha.apart i j x z hij h2 h1
      · have := (Array.getElem?_eq_some_iff.1 h1).1; omega
    · rcases old i x hx with h2 | ⟨rfl, rfl⟩
      · rw [ho]; exact (ha.kept i x h2).room
      · omega
  · have : (s.gens.push y).size ≤ i := hi
    rw [Array.size_push] at this; omega
  · show ∑ i ∈ Finset.range (s.gens.push y).size, ((s.gens.push y)[i]?.map fun x => pay T A A' s.fx x.b (h i)).getD 0 = _
    rw [Array.size_push, Finset.sum_range_succ]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by rw [Array.getElem?_push, if_neg (by have := Finset.mem_range.1 hi; omega)]
    · rw [Array.getElem?_push, if_pos rfl, Option.map_some, Option.getD_some, f0]

/-- **A new generation.** -/
theorem bear (P : Plan) (D : ℕ) {s : GroupSt T A A'} {h : Hist} (ha : All s h) : let r := bearT P D s
    All r.val.2 h ∧ (∃ b : Base, Grow D s r.val.2 [b] ∧ r.val.1 = b.g ∧ b.P = P) ∧ pot s h + r.cost + 5 ≤ pot r.val.2 h := by
  intro r
  have szc : ∀ (C : Array (Cell T A A')) (l : List (Cell T A A')), C.toList = s.cells.toList ++ l → C.size = s.cells.size + l.length := fun C l h => by
    rw [← Array.length_toList, h, List.length_append, Array.length_toList]
  by_cases hS : P.dom.Small
  · -- a small triangle
    have e : r = bearT P D s := rfl
    unfold bearT at e; simp only [if_pos hS] at e
    generalize hR : T.small.build ⟨s.fx, P.dom, P.p, D, P.pts⟩ = R at e
    obtain ⟨h1, h2, h3⟩ := addCellsT_spec (R.val.2.map fun x => (x.1, (smallCell x.2 : Cell T A A'))) s.cells
    generalize hU : addCellsT (R.val.2.map fun x => (x.1, (smallCell x.2 : Cell T A A'))) s.cells = U at h1 h2 h3
    have sz := szc _ _ h1
    simp only [List.length_map] at sz h3
    let b : Base := ⟨⟨s.gens.size, P.dom, s.clock, U.val.1⟩, P, D, s.cells.size, U.val.2.size - s.cells.size⟩
    have bm : b.m = R.val.2.length := by show U.val.2.size - s.cells.size = _; omega
    have hb : BaseOk T s.fx b := by
      refine ⟨rfl, ?_, ?_⟩
      · rw [bm]; unfold boxes; rw [if_pos (show b.P.dom.Small from hS)]; show _ = (List.map _ (T.small.build ⟨s.fx, P.dom, P.p, D, P.pts⟩).val.2).length; rw [hR, List.length_map]
      · unfold boxes; rw [if_pos (show b.P.dom.Small from hS)]; show U.val.1 = List.mapIdx _ (List.map _ (T.small.build ⟨s.fx, P.dom, P.p, D, P.pts⟩).val.2)
        rw [hR, h2]; exact List.ext_getElem (by simp) fun i _ _ => by simp [b]
    have tb := triL_birth (T := T) (plot s.fx b)
    rw [show T.small.build (plot s.fx b) = R from hR] at tb
    have hk : Kept s.fx U.val.2 ⟨b, some R.val.1, none⟩ [] none := by
      refine ⟨by show s.cells.size + b.m ≤ _; omega, fun _ => ?_, fun a => absurd hS a⟩
      rw [show (⟨b, some R.val.1, none⟩ : GenRec T).b = b from rfl, tb.1]
      refine ⟨⟨rfl, by rw [List.length_map, bm]⟩, fun i hi => ?_⟩
      show U.val.2[s.cells.size + i]? = _
      rw [← Array.getElem?_toList, h1, List.getElem?_append_right (by rw [Array.length_toList]; omega), Array.length_toList, Nat.add_sub_cancel_left]
      simp only [List.getElem?_map, List.map_map, Option.map_map]; rfl
    obtain ⟨p1, p2⟩ := ha.push ⟨b, some R.val.1, none⟩ U.val.2 _ h1 ⟨rfl, hb⟩ rfl hk
    have ev : r.val = (b.g, { s with gens := s.gens.push ⟨b, some R.val.1, none⟩, cells := U.val.2 }) := by
      rw [e]; simp only [val_bind, val_mapL, val_pure, hU, pushT]; rfl
    have ec : r.cost = R.cost + (R.val.2.length + 1) + U.cost + 1 := by
      rw [e]; simp only [cost_bind, val_bind, val_mapL, cost_mapL, cost_pure, cost_tick, hU, pushT]; omega
    rw [ev]
    refine ⟨p1, ⟨b, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, by simp [keys, key], fun b' hb' => by rw [List.mem_singleton.1 hb']⟩, rfl, rfl⟩, ?_⟩
    rw [p2, ec]
    have := hb.names.2
    have gc : gcost T A A' s.fx b [] none = R.cost + 1 := by unfold gcost; rw [if_pos (show b.P.dom.Small from hS)]; exact tb.2
    unfold pay
    simp only [gc, this, bm]
    omega
  · -- a large crossing
    have e : r = bearT P D s := rfl
    unfold bearT at e; simp only [if_neg hS] at e
    generalize hR : T.cut ⟨s.fx, P.dom, P.p, D, P.pts⟩ = R at e
    obtain ⟨h1, h2, h3⟩ := addCellsT_spec (R.val.map fun c => (largeCellT (T := T) (A := A) (A' := A') P D s.fx c).val) s.cells
    generalize hU : addCellsT (R.val.map fun c => (largeCellT (T := T) (A := A) (A' := A') P D s.fx c).val) s.cells = U at h1 h2 h3
    have sz := szc _ _ h1
    simp only [List.length_map] at sz h3
    let b : Base := ⟨⟨s.gens.size, P.dom, s.clock, U.val.1⟩, P, D, s.cells.size, U.val.2.size - s.cells.size⟩
    have bm : b.m = R.val.length := by show U.val.2.size - s.cells.size = _; omega
    have cb := fun c => cellL_birth (T := T) (A := A) (A' := A') s.fx b c
    have hb : BaseOk T s.fx b := by
      refine ⟨rfl, ?_, ?_⟩
      · rw [bm]; unfold boxes; rw [if_neg (show ¬ b.P.dom.Small from hS)]; show _ = (List.map _ (T.cut ⟨s.fx, P.dom, P.p, D, P.pts⟩).val).length; rw [hR, List.length_map]
      · unfold boxes; rw [if_neg (show ¬ b.P.dom.Small from hS)]; show U.val.1 = List.mapIdx _ (List.map _ (T.cut ⟨s.fx, P.dom, P.p, D, P.pts⟩).val)
        rw [hR, h2]; refine List.ext_getElem (by simp) fun i _ _ => ?_
        simp only [List.getElem_mapIdx, List.getElem_map]; rw [show (largeCellT P D s.fx _).val.1 = _ from (cb _).1]
    have hk : Kept s.fx U.val.2 ⟨b, none, none⟩ [] none := by
      refine ⟨by show s.cells.size + b.m ≤ _; omega, fun a => absurd a hS, fun _ => ⟨rfl, fun i c hc => ?_⟩⟩
      have hc : R.val[i]? = some c := by rw [← hR]; exact hc
      show U.val.2[s.cells.size + i]? = _
      rw [← Array.getElem?_toList, h1, List.getElem?_append_right (by rw [Array.length_toList]; omega), Array.length_toList, Nat.add_sub_cancel_left]
      rw [List.getElem?_map, List.getElem?_map, hc]; exact congrArg some (cb c).2.1.symm
    obtain ⟨p1, p2⟩ := ha.push ⟨b, none, none⟩ U.val.2 _ h1 ⟨rfl, hb⟩ rfl hk
    have ev : r.val = (b.g, { s with gens := s.gens.push ⟨b, none, none⟩, cells := U.val.2 }) := by
      rw [e]; simp only [val_bind, val_traverseL, val_pure, hU, pushT]; rfl
    have ec : r.cost = R.cost + ((R.val.map fun c => (largeCellT (T := T) (A := A) (A' := A') P D s.fx c).cost).sum + R.val.length + 1) + U.cost + 1 := by
      rw [e]; simp only [cost_bind, val_bind, val_traverseL, cost_traverseL, cost_pure, cost_tick, hU, pushT]; omega
    rw [ev]
    refine ⟨p1, ⟨b, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, by simp [keys, key], fun b' hb' => by rw [List.mem_singleton.1 hb']⟩, rfl, rfl⟩, ?_⟩
    rw [p2, ec]
    have := hb.names.2
    have gc : gcost T A A' s.fx b [] none = (R.val.map fun c => (largeCellT (T := T) (A := A) (A' := A') P D s.fx c).cost).sum + R.val.length := by
      unfold gcost; rw [if_neg (show ¬ b.P.dom.Small from hS), show cutOf T s.fx b = R.val from congrArg Steps.val hR, List.map_congr_left fun c _ => (cb c).2.2]
      show (R.val.map fun c => (largeCellT P D s.fx c).cost + 1).sum = _
      rw [sum_map_add']; simp
    have cc : (T.cut (plot s.fx b)).cost = R.cost := congrArg Steps.cost hR
    unfold pay
    simp only [gc, this, bm, cc, if_neg (show ¬ b.P.dom.Small from hS)]
    omega

theorem born_loop (D : ℕ) : ∀ (L : List Plan) (s : GroupSt T A A') (h : Hist), All s h → let r := bornT D L s
    All r.val.2 h ∧ (∃ N : List Base, Grow D s r.val.2 N ∧ r.val.1 = N.map Base.g) ∧ pot s h + r.cost + 4 * r.val.1.length ≤ pot r.val.2 h + 1
  | [], s, h, ha => ⟨ha, ⟨[], .refl D s, rfl⟩, by simp [bornT]⟩
  | P :: L, s, h, ha => by
    obtain ⟨a1, ⟨b, a2, a3, _⟩, a4⟩ := bear P D ha
    obtain ⟨b1, ⟨N, b2, b3⟩, b4⟩ := born_loop D L _ h a1
    refine ⟨b1, ⟨b :: N, a2.trans b2, ?_⟩, ?_⟩
    · show (bearT P D s).val.1 :: (bornT D L (bearT P D s).val.2).val.1 = _
      rw [a3, b3]; rfl
    · show pot s h + (1 + ((bearT P D s).cost + ((bornT D L (bearT P D s).val.2).cost + 0))) + 4 * ((bornT D L (bearT P D s).val.2).val.1.length + 1) ≤ pot (bornT D L (bearT P D s).val.2).val.2 h + 1
      omega

end RangeLIS.Curve.Ind.Comp.Honest
