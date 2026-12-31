import RangeLIS.Curve.AInv

/-!
# One event, first half: the generations that see it, and those that reach their quota

**Paper:** `lem:regions`, `def:group`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Logs

open Steps
open WaveLIS (Point Sorted)
open RangeLIS.BelowHalf.Piece (Turns)
open RangeLIS.BelowHalf.Route (Shelf)
open RangeLIS.PaperText.Below (Ev)
open DynLIS.CubeOuter (lg)

variable {n N S Qs K m : ℕ} {fx : Fix} {Q : ℕ → List Point} {v : ℕ → ℕ × Ev} {st : LogSt}

theorem LogOf.later {i : ℕ} {r : GenLog} (h : LogOf S Qs K fx Q v m i r) {m' : ℕ} (hm : m ≤ m') : LogOf S Qs K fx Q v m' i r := { h with birth := h.birth.trans hm }

/-- What the shelf of a generation in use gives. -/
theorem Alive.list (L : Live n N fx Q v) (hm : m ≤ N) {r : GenLog} (h : Alive n fx Q v m r) :
    (r.shelf.list).val = ptsOf r.g.dom (Q m) ∧ (r.shelf.list).cost ≤ (2 * lg n + 2) * (held (recOf Q v r.g.birth) r.g.dom + r.seen) + 1 := by
  obtain ⟨k, k1, k2⟩ := h.shelf
  obtain ⟨a, b⟩ := Shelf.list_spec L.slab.1 k2 (ptsOf_sorted (L.pts m hm).1.sorted) fun z hz => ((L.span hm r.g.dom).inside z hz).1
  exact ⟨a, b.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ k1) 1)⟩

/-- The log of a generation after the event, before the quotas are read. -/
structure Mid (n S Qs K : ℕ) (fx : Fix) (Q : ℕ → List Point) (v : ℕ → ℕ × Ev) (m i : ℕ) (r : GenLog) : Prop where
  log : LogOf S Qs K fx Q v (m + 1) i r
  alive : Alive n fx Q v (m + 1) r
  before : cnt fx.I.d v r.g.dom r.g.birth m < r.quota
  born : r.g.birth ≤ m

/-- `T4`: the event at the path. -/
theorem mid_see (L : Live n N fx Q v) (hm : m < N) (I : Inv n S Qs K fx Q v m st) :
    let z := (v m).2.c; let P := ((st.tree m).pathT z.2 fx.I.d fx.I.e).val; let G := (seeT z (v m).2.ins P st.gens).val
    P = (st.tree m).list.filter (fun i => decide ((genOf st.gens i).dom.Sees z.2)) ∧ G.size = st.gens.size ∧
      (∀ i, i ∉ (st.tree m).list → G[i]? = st.gens[i]?) ∧ (∀ i, genOf G i = genOf st.gens i) ∧
      (∀ i ∈ (st.tree m).list, ∃ r, G[i]? = some r ∧ Mid n S Qs K fx Q v m i r) ∧ (seeT z (v m).2.ins P st.gens).cost ≤ (lg n + 4) * P.length + 1 := by
  intro z P G
  obtain ⟨F, nd, ran⟩ := I.fits m le_rfl
  obtain ⟨p1, p2⟩ := Dyad.path_spec (y := z.2) F
  obtain ⟨t1, t2, t3⟩ := L.turn m hm
  have sp : ∀ b : Box, _ := fun b => turns_span (b := b) (L.pts m hm.le).1.sorted (L.pts (m + 1) hm).1.sorted t1
  -- the records of the tree are in use
  have al : ∀ i ∈ (st.tree m).list, ∃ r, st.gens[i]? = some r ∧ LogOf S Qs K fx Q v m i r ∧ Alive n fx Q v m r ∧ r.seen < r.quota := fun i hi => by
    refine ⟨st.gens[i]'(ran i hi), Array.getElem?_eq_getElem _, ?_⟩
    obtain ⟨a, b⟩ := I.logs i _ (Array.getElem?_eq_getElem (ran i hi))
    rcases b with b | ⟨w, b, c⟩
    · exact ⟨a, b.1, b.2.1⟩
    · have := (c m le_rfl).1 hi; have := b.dates; omega
  have memP : ∀ i, i ∈ P ↔ i ∈ (st.tree m).list ∧ (genOf st.gens i).dom.Sees z.2 := fun i => by
    rw [show P = _ from p1, List.mem_filter, decide_eq_true_eq]; rfl
  have put : ∀ i ∈ P, ∀ r, st.gens[i]? = some r → (∃ k ≤ held (recOf Q v r.g.birth) r.g.dom + r.seen + 1, (r.shelf.put z (v m).2.ins).val.Is n fx.I.a fx.I.b (ptsOf r.g.dom (Q (m + 1))) k) ∧ (r.shelf.put z (v m).2.ins).cost ≤ lg n + 2 := fun i hi r hr => by
    obtain ⟨h1, h2⟩ := (memP i).1 hi
    rw [genOf_some hr] at h2
    obtain ⟨r', e, _, a, _⟩ := al i h1
    rw [hr] at e; obtain rfl := Option.some.inj e
    obtain ⟨k, k1, k2⟩ := a.shelf
    obtain ⟨a, b⟩ := Shelf.put_spec L.slab.2 k2 ((sp r.g.dom).1 h2) (ptsOf_sorted (L.pts m hm.le).1.sorted) (ptsOf_sorted (L.pts (m + 1) hm).1.sorted) ⟨t2.1.le, t2.2⟩
    exact ⟨⟨k + 1, by omega, a⟩, b⟩
  obtain ⟨s1, s2, s3⟩ := see_spec z (v m).2.ins (lg n + 2) P st.gens (by rw [show P = _ from p1]; exact nd.filter _) (fun i hi => ran i ((memP i).1 hi).1) fun i hi r hr => (put i hi r hr).2
  refine ⟨p1, s1, fun i hi => ?_, fun i => ?_, fun i hi => ?_, s3⟩
  · show (seeT z (v m).2.ins P st.gens).val[i]? = _
    rw [s2, if_neg fun q => hi ((memP i).1 q).1]
  · unfold genOf
    rw [show G[i]? = _ from s2 i]
    split_ifs
    · cases st.gens[i]? <;> rfl
    · rfl
  · obtain ⟨r, e, lo, a, q⟩ := al i hi
    have bf : cnt fx.I.d v r.g.dom r.g.birth m < r.quota := by rw [← a.seen]; exact q
    by_cases c : i ∈ P
    · have se := ((memP i).1 c).2
      rw [genOf_some e] at se
      refine ⟨seenLog z (v m).2.ins r, by rw [show G[i]? = _ from s2 i, if_pos c, e]; rfl, ⟨?_, ⟨a.stop, a.index, ?_, ?_⟩, bf, lo.birth⟩⟩
      · exact ⟨lo.name, lo.dom, lo.birth.trans (Nat.le_succ _), lo.cut, lo.quota, lo.size, lo.base, lo.tabs⟩
      · show r.seen + 1 = cnt fx.I.d v r.g.dom r.g.birth (m + 1)
        rw [cnt_succ _ _ lo.birth, a.seen]; exact (congrArg _ (if_pos se)).symm
      · obtain ⟨k, k1, k2⟩ := (put i c r e).1
        exact ⟨k, by show k ≤ held (recOf Q v r.g.birth) r.g.dom + (r.seen + 1); omega, k2⟩
    · have se : ¬ r.g.dom.Sees z.2 := fun q => c ((memP i).2 ⟨hi, by rw [genOf_some e]; exact q⟩)
      refine ⟨r, by rw [show G[i]? = _ from s2 i, if_neg c, e], ⟨lo.later (Nat.le_succ _), ⟨a.stop, a.index, ?_, ?_⟩, bf, lo.birth⟩⟩
      · rw [cnt_succ _ _ lo.birth, a.seen, if_neg se]; rfl
      · rw [(sp r.g.dom).2 se]; exact a.shelf

/-- **The quotas after the event.** -/
theorem mid_turn (L : Live n N fx Q v) (hm : m < N) (I : Inv n S Qs K fx Q v m st) (hS : fx.N.S = S) :
    let z := (v m).2.c; let P := ((st.tree m).pathT z.2 fx.I.d fx.I.e).val; let G := (seeT z (v m).2.ins P st.gens).val; let R := (st.recs.addT fx.b 0 z.2).val
    R.Ok fx.b 0 (recOf Q v (m + 1)) ∧ (st.recs.addT fx.b 0 z.2).cost = fx.b + 1 ∧ (st.tree m).Fits (fun i => (genOf G i).dom) fx.I.d fx.I.e ∧
      Turned S fx.b (Nat.clog 2 (fx.I.e - fx.I.d + 1).toNat + 1) (recOf Q v (m + 1)) G z.2 (st.tree m) fx.I.d fx.I.e st.gens.size (turnT fx.N.S fx.b R G z.2 (st.tree m) fx.I.d fx.I.e st.gens.size).val (turnT fx.N.S fx.b R G z.2 (st.tree m) fx.I.d fx.I.e st.gens.size).cost := by
  intro z P G R
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := mid_see L hm I
  obtain ⟨F, nd, ran⟩ := I.fits m le_rfl
  obtain ⟨t1, t2, t3⟩ := L.turn m hm
  have lb := L.labels
  obtain ⟨a, b⟩ := Count.add_spec I.recs (y := z.2) (by have := lb.1.1; show 0 ≤ (v m).2.c.2; omega) (by have := lb.2.2; show (v m).2.c.2 < _; omega)
  rw [← rec_succ] at a
  have F' : (st.tree m).Fits (fun i => (genOf G i).dom) fx.I.d fx.I.e := F.congr fun i _ => by rw [show genOf G i = _ from s3 i]; rfl
  refine ⟨a, b, F', ?_⟩
  rw [hS]
  refine turn_spec a lb.1.1 lb.2.2 le_rfl F' ⟨fun i hi => by rw [show G.size = _ from s1]; exact ran i hi, nd, fun i hi ns => ?_, fun i hi r hr y hy => ?_⟩ (by rw [show G.size = _ from s1])
  · obtain ⟨r, e, M⟩ := s4 i hi
    rw [genOf_some e] at ns ⊢
    have := M.log.size
    rw [if_neg ns] at this
    exact this.trans_le (held_mono (rec_mono M.log.birth) _)
  · obtain ⟨r', e, M⟩ := s4 i hi
    rw [show G[i]? = some r' from e] at hr
    obtain rfl := Option.some.inj hr
    rw [(M.alive.list L hm).1] at hy
    exact (mem_ptsOf.1 hy).2

end RangeLIS.Curve.Ind.Logs
