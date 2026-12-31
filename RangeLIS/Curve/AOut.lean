import RangeLIS.Curve.AKit

/-!
# What an event reports (D2)

**Paper:** `def:group`, `lem:regions`.

`Parts.node`: every region of a dyadic partition is a triangle or a crossing of a node.  `new_nodes`: the regions born at an event are regions of the next partition, so they are such.  `out_spec`: the generations that see the event, those that close, and the regions that replace them.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Logs

open RangeLIS.PaperText.Below (Ev)
open WaveLIS (Point)

variable {n N S Qs K m : ℕ} {fx : Fix} {Q : ℕ → List Point} {v : ℕ → ℕ × Ev} {st : LogSt}

/-- A triangle or a crossing of a node of the tree over `d … e`. -/
def AtNode (d e : ℤ) (b : Box) : Prop := ∃ l h, Comp.Dyad d e l h ∧ l ≤ h ∧ (b = tri l h ∨ l < h ∧ b = cross l h)

theorem parts_node {d e : ℤ} {l h : ℤ} {X : List Box} (P : RangeLIS.Curve.Parts l h X) (H : Comp.Dyad d e l h) : ∀ b ∈ X, AtNode d e b := by
  induction P with
  | leaf c => intro b hb; rw [List.mem_singleton] at hb; exact ⟨_, _, H, c, Or.inl hb⟩
  | node c _ _ i1 i2 =>
    intro b hb
    rcases List.mem_cons.1 hb with e | hb
    · exact ⟨_, _, H, c.le, Or.inr ⟨c, e⟩⟩
    · rcases List.mem_append.1 hb with hb | hb
      · exact i1 (.left H c) b hb
      · exact i2 (.right H c) b hb

/-- The state after an event with any generations for the new regions. -/
def mockOf (st : LogSt) (s : ℕ) (L : List Plan) (i : ℕ) : Gen := if i < st.gens.size then genOf st.gens i else ⟨i, (L.getD (i - st.gens.size) ⟨⟨0, 0, 0, 0⟩, 0, []⟩).dom, s, []⟩

/-- **What an event reports.** -/
theorem out_spec (L : Live n N fx Q v) (hm : m < N) (I : Inv n S Qs K fx Q v m st) (hS : fx.N.S = S) : let o := (eventT fx (v m).1 (v m).2 st).val
    o.2.1 = (st.V m).filter (fun g => decide (g.dom.Sees (v m).2.c.2)) ∧ (o.2.2.map Prod.fst).Sublist o.2.1 ∧ o.2.2.flatMap Prod.snd = o.1.wait ∧ (∀ P ∈ o.1.wait, AtNode fx.I.d fx.I.e P.dom) := by
  intro o
  obtain ⟨s0, s1, s2, s3, s4, _⟩ := mid_see L hm I
  obtain ⟨u1, _, F', t⟩ := mid_turn L hm I hS
  have ev := (event_val I).1
  have ran := (I.fits m le_rfl).2.2
  have eo : o = _ := ev
  set z := (v m).2.c
  set P := ((st.tree m).pathT z.2 fx.I.d fx.I.e).val
  set G := (seeT z (v m).2.ins P st.gens).val
  set R := (st.recs.addT fx.b 0 z.2).val
  set tt := (turnT fx.N.S fx.b R G z.2 (st.tree m) fx.I.d fx.I.e st.gens.size).val
  have e1 : o.2.1 = (st.V m).filter (fun g => decide (g.dom.Sees z.2)) := by
    rw [eo]; show P.map (genOf st.gens) = _
    rw [show P = _ from s0]; unfold LogSt.V; rw [List.filter_map]; rfl
  refine ⟨e1, ?_, ?_, ?_⟩
  · rw [eo]
    show ((tt.2.1.map fun x => (x.g, x.plans)).map Prod.fst).Sublist (P.map (genOf st.gens))
    have h := t.moved.order.map (genOf st.gens)
    rw [show P = _ from s0]
    have a1 : (tt.2.1.map fun x => (x.g, x.plans)).map Prod.fst = (tt.2.1.map Shut.i).map (genOf st.gens) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      obtain ⟨r, r1, r2, _⟩ := (t.moved.shut x hx).gen
      show x.g = genOf st.gens x.i
      rw [← s3 x.i, r2]; exact (genOf_some r1).symm
    have a2 : (st.tree m).list.filter (fun i => decide ((genOf G i).dom.Sees z.2)) = (st.tree m).list.filter fun i => decide ((genOf st.gens i).dom.Sees z.2) := List.filter_congr fun i _ => by rw [show genOf G i = _ from s3 i]
    rw [a1, ← a2]; exact h
  · rw [eo]
    show (tt.2.1.map fun x => (x.g, x.plans)).flatMap Prod.snd = newOf tt.2.1
    rw [List.flatMap_map]; rfl
  · rw [eo]
    show ∀ P ∈ newOf tt.2.1, _
    set M := newOf tt.2.1 with hM
    have fed : Fed (mockOf st (m + 1) M) (m + 1) st.gens.size M := fun i hi => by
      unfold mockOf
      rw [if_neg (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact ⟨rfl, rfl⟩
    have agr : ∀ i ∈ (st.tree m).list, mockOf st (m + 1) M i = genOf G i := fun i hi => by
      unfold mockOf; rw [if_pos (ran i hi)]; exact (s3 i).symm
    have fit := (t.fits _ _ agr fed).parts
    have nd := parts_node fit .root
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    refine nd _ (List.mem_map.2 ⟨st.gens.size + i, (t.moved.mem _).2 (Or.inr ⟨by omega, ?_⟩), (fed i hi).1⟩)
    rw [t.moved.next]; exact Nat.add_lt_add_left hi _

/-- **Those that close** are those that are not in the next partition. -/
theorem shut_iff (L : Live n N fx Q v) (hm : m < N) (I : Inv n S Qs K fx Q v m st) (hS : 1 ≤ S ∧ fx.N.S = S) (hQ : 1 ≤ Qs) {E : List Gen} (hE : Born K (m + 1) st.gens.size (eventT fx (v m).1 (v m).2 st).val.1.wait E) :
    let o := (eventT fx (v m).1 (v m).2 st).val; ∀ g ∈ o.2.1, g ∈ o.2.2.map Prod.fst ↔ g ∉ (putT E o.1).val.V (m + 1) := by
  intro o g hg
  obtain ⟨J, j1, j2, _, _⟩ := inv_step L hm I hS hQ hE
  obtain ⟨s0, s1, s2, s3, s4, _⟩ := mid_see L hm I
  obtain ⟨_, _, _, t⟩ := mid_turn L hm I hS.2
  have ev := (event_val I).1
  have ran := (I.fits m le_rfl).2.2
  have eo : o = _ := ev
  set st' := (putT E o.1).val
  rw [(out_spec L hm I hS.2).1] at hg
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h1
  have hs : (genOf st.gens i).dom.Sees (v m).2.c.2 := of_decide_eq_true h2
  obtain ⟨r, r1, M⟩ := s4 i hi
  have er : r.g = genOf st.gens i := by rw [← s3 i, genOf_some r1]
  have rm : ∃ r', st'.gens[i]? = some r' ∧ r'.g = r.g := by
    obtain ⟨r', a1, a2, a3⟩ := J.record (s := m) (Nat.le_succ m) (g := genOf st'.gens i) (List.mem_map_of_mem (by rw [j1 m le_rfl]; exact hi))
    have a4 := j2 i (ran i hi)
    have nm : (genOf st'.gens i).name = i := by rw [a4, ← er]; exact M.log.name
    rw [nm] at a1; exact ⟨r', a1, by rw [a2, a4, er]⟩
  obtain ⟨r', a1, a2⟩ := rm
  rw [← er, ← a2, J.mem_V le_rfl a1, a2]
  have sh := (J.logs i r' a1).2
  have bi := M.log.birth
  have q0 := M.log
  have lg' := (J.logs i r' a1).1
  have eq : r'.quota = r.quota := by rw [lg'.quota, q0.quota, a2]
  have k1 : r.seen = cnt fx.I.d v r.g.dom r.g.birth (m + 1) := M.alive.seen
  have left : r.g ∈ o.2.2.map Prod.fst ↔ r.quota ≤ r.seen := by
    have e1 : o.2.2.map Prod.fst = (turnT fx.N.S fx.b (st.recs.addT fx.b 0 (v m).2.c.2).val (seeT (v m).2.c (v m).2.ins ((st.tree m).pathT (v m).2.c.2 fx.I.d fx.I.e).val st.gens).val (v m).2.c.2 (st.tree m) fx.I.d fx.I.e st.gens.size).val.2.1.map Shut.g := by
      rw [eo]; exact List.map_map
    rw [e1]
    constructor
    · intro h
      obtain ⟨x, hx, e⟩ := List.mem_map.1 h
      obtain ⟨r₂, b1, b2, _, b4⟩ := (t.moved.shut x hx).gen
      have hxi := t.moved.shut_mem (List.mem_map_of_mem hx)
      obtain ⟨r₃, c1, M₃⟩ := s4 x.i hxi
      rw [c1] at b1; obtain rfl := Option.some.inj b1
      have e' : r₃.g = r.g := by rw [← b2]; exact e
      have : x.i = i := by rw [← M₃.log.name, ← M.log.name, e']
      rw [this, r1] at c1; obtain rfl := Option.some.inj c1; exact b4
    · intro h
      obtain ⟨x, hx, e⟩ := List.mem_map.1 (t.moved.all i hi r r1 (by rw [er]; exact hs) h)
      obtain ⟨r₂, b1, b2, _⟩ := (t.moved.shut x hx).gen
      rw [e, r1] at b1; obtain rfl := Option.some.inj b1
      exact List.mem_map.2 ⟨x, hx, b2⟩
  rw [left]
  rcases sh with ⟨a, b, c⟩ | ⟨w, a, c⟩
  · rw [a.seen, a2, ← k1, eq] at b
    constructor
    · intro h; omega
    · intro h; exact absurd ((c (m + 1) le_rfl).2 (by rw [a2]; omega)) h
  · have d := a.dates
    have old := (c m (Nat.le_succ m)).1 (by rw [j1 m le_rfl]; exact hi)
    have w' : w = m + 1 := by omega
    subst w'
    constructor
    · intro _ h; have := (c (m + 1) le_rfl).1 h; omega
    · intro _; have := a.after; rw [a2, ← k1, eq] at this; exact this

end RangeLIS.Curve.Ind.Logs
