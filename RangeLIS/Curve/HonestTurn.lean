import RangeLIS.Curve.HonestGen

/-!
# D6: an event and a closing at one generation

**Paper:** `lem:setup`.

`genEvent`, `genClose`: what `genEventT`, `genCloseT` do to the one generation `x`, and that they cost at most 4 times what the lives of its terms cost more.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp.Honest

open Steps
open RangeLIS.PaperText.Below (Ev bits)
open WaveLIS (Point)

variable {T : Tools} {A A' : Maker} {s : GroupSt T A A'} {x : GenRec T} {evs : List (ℕ × Ev)}

theorem genEventT_small (D : ℕ) (v : Ev) (hx : s.gens[x.b.g.name]? = some x) {t : T.small.St} (ht : x.tri = some t) : genEventT D v x.b.g s = (do
    let r ← T.small.event s.fx D v t; let C ← storeT x.b.o x.b.m r.2 s.cells; let G ← writeA s.gens x.b.g.name ⟨x.b, some r.1, x.names⟩; return { s with gens := G, cells := C }) := by
  obtain ⟨b, tr, n⟩ := x
  obtain rfl : tr = some t := ht
  unfold genEventT; simp only at hx ⊢; rw [hx]

theorem genEventT_large (D : ℕ) (v : Ev) (hx : s.gens[x.b.g.name]? = some x) (ht : x.tri = none) : genEventT D v x.b.g s = (do
    let L ← filterL (fun C : Term => decide (C.dom.Sees v.c.2)) x.b.g.terms
    let C ← cellsT ((T.high A).event s.fx D v) ((T.low A').event s.fx D v) L s.cells
    return { s with cells := C }) := by
  obtain ⟨b, tr, n⟩ := x
  obtain rfl : tr = none := ht
  unfold genEventT; simp only at hx ⊢; rw [hx]

theorem genCloseT_small (D : ℕ) (hx : s.gens[x.b.g.name]? = some x) {t : T.small.St} (ht : x.tri = some t) : genCloseT D x.b.g s = (do
    let r ← T.small.close s.fx D t; let C ← storeT x.b.o x.b.m r.2 s.cells; let G ← writeA s.gens x.b.g.name ⟨x.b, some r.1, x.names⟩; return { s with gens := G, cells := C }) := by
  obtain ⟨b, tr, n⟩ := x
  obtain rfl : tr = some t := ht
  unfold genCloseT; simp only at hx ⊢; rw [hx]

theorem genCloseT_large (D : ℕ) (hx : s.gens[x.b.g.name]? = some x) (ht : x.tri = none) : genCloseT D x.b.g s = (do
    let C ← cellsT ((T.high A).close s.fx D) ((T.low A').close s.fx D) x.b.g.terms s.cells
    return { s with cells := C }) := by
  obtain ⟨b, tr, n⟩ := x
  obtain rfl : tr = none := ht
  unfold genCloseT; simp only at hx ⊢; rw [hx]

/-- **The event `v` at a generation.** -/
theorem genEvent (D : ℕ) (v : Ev) (hx : s.gens[x.b.g.name]? = some x) (hb : BaseOk T s.fx x.b) (hk : Kept s.fx s.cells x evs none) : let r := genEventT D v x.b.g s
    ∃ x', Turn s r.val x.b.g.name x x' ∧ Kept s.fx r.val.cells x' (evs ++ [(D, v)]) none ∧
      r.cost + 4 * gcost T A A' s.fx x.b evs none ≤ 4 * gcost T A A' s.fx x.b (evs ++ [(D, v)]) none + (if x.b.g.dom.Small then 0 else x.b.g.terms.length) + 2 := by
  intro r
  by_cases hS : x.b.P.dom.Small
  · have e : r = _ := genEventT_small D v hx (hk.small hS).1.1
    obtain ⟨h1, h2⟩ := triL_event (evs := evs) (plot s.fx x.b) (D, v)
    obtain ⟨x', a1, a2, a3⟩ := small_turn hx hS hk (T.small.event s.fx D v (triL T (plot s.fx x.b) evs none).val.1) (evs' := evs ++ [(D, v)]) (shut := none) h1
    rw [e]
    refine ⟨x', a1, a2, ?_⟩
    unfold gcost; rw [if_pos hS, if_pos hS, h2]
    simp only at a3 ⊢
    omega
  · have e : r = _ := genEventT_large D v hx (hk.large hS).1
    obtain ⟨c1, c2⟩ := hb.cut hS
    obtain ⟨n1, n2⟩ := hb.names
    have room := hk.room
    have nd : ((x.b.g.terms.filter fun C : Term => decide (C.dom.Sees v.c.2)).map Term.name).Nodup :=
      List.Nodup.sublist (List.filter_sublist.map _) (n1 ▸ List.nodup_range')
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := cellsT_spec ((T.high A).event s.fx D v) ((T.low A').event s.fx D v) _ s.cells nd
    have inn : ∀ j ∈ (x.b.g.terms.filter fun C : Term => decide (C.dom.Sees v.c.2)).map Term.name, x.b.o ≤ j ∧ j < x.b.o + x.b.m := fun j hj => by
      have : j ∈ x.b.g.terms.map Term.name := (List.filter_sublist.map _).subset hj
      rw [n1, List.mem_range'_1] at this; exact this
    have mem : ∀ i c, (cutOf T s.fx x.b)[i]? = some c → (⟨x.b.o + i, c.1⟩ : Term) ∈ x.b.g.terms := fun i c hc => by
      rw [c2]; refine List.mem_of_getElem? (i := i) ?_; rw [List.getElem?_mapIdx, hc]; rfl
    refine ⟨x, ?_, ?_, ?_⟩
    · rw [e]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, h1⟩, fun _ _ => rfl, hx, ⟨rfl, rfl⟩, fun j hj => h3 j fun hj' => by have := inn j hj'; omega⟩
    · rw [e]
      refine ⟨?_, fun a => absurd a hS, fun _ => ⟨(hk.large hS).1, fun i c hc => ?_⟩⟩
      · show _ ≤ (cellsT _ _ _ s.cells).val.size
        exact room.trans_eq h1.symm
      · show (cellsT _ _ _ s.cells).val[x.b.o + i]? = _
        have old := (hk.large hS).2 i c hc
        have ev := cellL_event (T := T) (A := A) (A' := A') (evs := evs) (fx := s.fx) (b := x.b) D v c
        by_cases hs : c.1.Sees v.c.2
        · refine (h2 ⟨x.b.o + i, c.1⟩ (List.mem_filter.2 ⟨mem i c hc, by simpa using hs⟩)).trans ?_
          simp only [if_pos hs] at ev
          simp only [old, Option.map_some, ev.1]
        · simp only [if_neg hs] at ev
          rw [ev]
          refine (h3 _ fun hj => ?_).trans old
          obtain ⟨t, ht, hn⟩ := List.mem_map.1 hj
          obtain ⟨ht1, ht2⟩ := List.mem_filter.1 ht
          rw [c2] at ht1
          obtain ⟨k, hk1, hk2⟩ := List.getElem_of_mem ht1
          rw [List.getElem_mapIdx] at hk2
          rw [← hk2] at hn ht2
          have hki : k = i := by simpa using hn
          subst hki
          rw [List.getElem?_eq_some_iff] at hc
          obtain ⟨_, hc⟩ := hc
          rw [hc] at ht2
          exact hs (by simpa using ht2)
    · have dS : ¬ x.b.g.dom.Small := by rw [hb.dom]; exact hS
      have hsum := filter_sum (fun C : Term => decide (C.dom.Sees v.c.2)) (fun t => (s.cells[t.name]?.map fun c => (onCell ((T.high A).event s.fx D v) ((T.low A').event s.fx D v) c).cost).getD 0) x.b.g.terms
      have ec : (x.b.g.terms.map fun t => if decide (t.dom.Sees v.c.2) = true then (s.cells[t.name]?.map fun c => (onCell ((T.high A).event s.fx D v) ((T.low A').event s.fx D v) c).cost).getD 0 + 2 else 0) =
          (cutOf T s.fx x.b).mapIdx fun i c => if c.1.Sees v.c.2 then (s.cells[x.b.o + i]?.map fun c => (onCell ((T.high A).event s.fx D v) ((T.low A').event s.fx D v) c).cost).getD 0 + 2 else 0 := by
        rw [c2]; refine List.ext_getElem (by simp) fun i _ _ => by simp
      have hm := mapIdx_sum_le (fun c => 4 * (cellL T A A' s.fx x.b evs none c).cost) (fun c => 4 * (cellL T A A' s.fx x.b (evs ++ [(D, v)]) none c).cost) (cutOf T s.fx x.b)
        (fun i c => if c.1.Sees v.c.2 then (s.cells[x.b.o + i]?.map fun c => (onCell ((T.high A).event s.fx D v) ((T.low A').event s.fx D v) c).cost).getD 0 + 2 else 0) fun i c hc => by
          have old := (hk.large hS).2 i c hc
          have ev := cellL_event (T := T) (A := A) (A' := A') (evs := evs) (fx := s.fx) (b := x.b) D v c
          by_cases hs : c.1.Sees v.c.2
          · simp only [if_pos hs] at ev ⊢
            rw [old, Option.map_some, Option.getD_some, ev.2]; omega
          · simp only [if_neg hs] at ev ⊢
            rw [ev]; omega
      rw [List.sum_map_mul_left, List.sum_map_mul_left] at hm
      rw [ec] at hsum
      rw [e]
      unfold gcost; rw [if_neg hS, if_neg hS, if_neg dS]
      simp only [cost_bind, cost_filterL, val_filterL, cost_pure] at h4 ⊢
      omega

/-- **The closing.** -/
theorem genClose (D : ℕ) (hx : s.gens[x.b.g.name]? = some x) (hb : BaseOk T s.fx x.b) (hk : Kept s.fx s.cells x evs none) : let r := genCloseT D x.b.g s
    ∃ x', Turn s r.val x.b.g.name x x' ∧ Kept s.fx r.val.cells x' evs (some D) ∧
      r.cost + 4 * gcost T A A' s.fx x.b evs none ≤ 4 * gcost T A A' s.fx x.b evs (some D) + 2 * (if x.b.g.dom.Small then 0 else x.b.g.terms.length) + 2 := by
  intro r
  by_cases hS : x.b.P.dom.Small
  · have e : r = _ := genCloseT_small D hx (hk.small hS).1.1
    obtain ⟨h1, h2⟩ := triL_close (evs := evs) (plot s.fx x.b) D
    obtain ⟨x', a1, a2, a3⟩ := small_turn hx hS hk (T.small.close s.fx D (triL T (plot s.fx x.b) evs none).val.1) (evs' := evs) (shut := some D) h1
    rw [e]
    refine ⟨x', a1, a2, ?_⟩
    unfold gcost; rw [if_pos hS, if_pos hS, h2]
    simp only at a3 ⊢
    omega
  · have e : r = _ := genCloseT_large D hx (hk.large hS).1
    obtain ⟨c1, c2⟩ := hb.cut hS
    obtain ⟨n1, n2⟩ := hb.names
    have room := hk.room
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := cellsT_spec ((T.high A).close s.fx D) ((T.low A').close s.fx D) x.b.g.terms s.cells (n1 ▸ List.nodup_range')
    have mem : ∀ i c, (cutOf T s.fx x.b)[i]? = some c → (⟨x.b.o + i, c.1⟩ : Term) ∈ x.b.g.terms := fun i c hc => by
      rw [c2]; refine List.mem_of_getElem? (i := i) ?_; rw [List.getElem?_mapIdx, hc]; rfl
    refine ⟨x, ?_, ?_, ?_⟩
    · rw [e]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, h1⟩, fun _ _ => rfl, hx, ⟨rfl, rfl⟩, fun j hj => h3 j fun hj' => by rw [n1, List.mem_range'_1] at hj'; omega⟩
    · rw [e]
      refine ⟨?_, fun a => absurd a hS, fun _ => ⟨(hk.large hS).1, fun i c hc => ?_⟩⟩
      · show _ ≤ (cellsT _ _ _ s.cells).val.size
        exact room.trans_eq h1.symm
      · show (cellsT _ _ _ s.cells).val[x.b.o + i]? = _
        refine (h2 ⟨x.b.o + i, c.1⟩ (mem i c hc)).trans ?_
        simp only [(hk.large hS).2 i c hc, Option.map_some, (cellL_close D c).1]
    · have ec : (x.b.g.terms.map fun t => (s.cells[t.name]?.map fun c => (onCell ((T.high A).close s.fx D) ((T.low A').close s.fx D) c).cost).getD 0) =
          (cutOf T s.fx x.b).mapIdx fun i _ => (s.cells[x.b.o + i]?.map fun c => (onCell ((T.high A).close s.fx D) ((T.low A').close s.fx D) c).cost).getD 0 := by
        rw [c2]; refine List.ext_getElem (by simp) fun i _ _ => by simp
      have hm := mapIdx_sum_le (fun c => (cellL T A A' s.fx x.b evs none c).cost) (fun c => (cellL T A A' s.fx x.b evs (some D) c).cost) (cutOf T s.fx x.b)
        (fun i _ => (s.cells[x.b.o + i]?.map fun c => (onCell ((T.high A).close s.fx D) ((T.low A').close s.fx D) c).cost).getD 0) fun i c hc => by
          rw [(hk.large hS).2 i c hc, Option.map_some, Option.getD_some]
          exact ((Nat.add_comm _ _).trans (cellL_close D c).2).le
      rw [ec] at h4
      rw [e]
      unfold gcost; rw [if_neg hS, if_neg hS, if_neg (show ¬ x.b.g.dom.Small by rw [hb.dom]; exact hS)]
      simp only [cost_bind, cost_pure] at h4 ⊢
      omega

end RangeLIS.Curve.Ind.Comp.Honest
