import RangeLIS.Curve.AMid

/-!
# One event, second half: the retirements, the new generations, and the next state (`inv_step`)

**Paper:** `lem:regions`, `def:group`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Logs

open Steps
open WaveLIS (Point Sorted)
open RangeLIS.BelowHalf.Route (Shelf)
open RangeLIS.PaperText.Below (Ev)
open DynLIS.CubeOuter (lg)

variable {n N S Qs K m : ℕ} {fx : Fix} {Q : ℕ → List Point} {v : ℕ → ℕ × Ev} {st : LogSt}

theorem ptsOf_part {b c : Box} (h : b.Within c) (Z : List Point) : ptsOf b (ptsOf c Z) = ptsOf b Z := by
  unfold ptsOf
  rw [List.filter_filter]
  refine List.filter_congr fun z _ => ?_
  by_cases q : b.Sees z.2
  · simp [q, h.sees q]
  · simp [q]

/-- **What is known of a new region** after `m` events. -/
structure Fresh (S : ℕ) (fx : Fix) (Q : ℕ → List Point) (v : ℕ → ℕ × Ev) (m : ℕ) (P : Plan) : Prop where
  dom : P.dom.Proper ∧ P.dom.Within (tri fx.I.d fx.I.e)
  p : P.p = held (recOf Q v m) P.dom
  pts : P.pts = ptsOf P.dom (Q m)
  size : if P.dom.Small then P.p ≤ S ^ 2 else S ^ 2 < P.p

/-- The new generations of the clock `m`, for the regions `L`; the first one has the number `o`. -/
structure Born (K m o : ℕ) (L : List Plan) (E : List Gen) : Prop where
  len : L.length = E.length
  each : ∀ i (h : i < L.length) (h' : i < E.length), (E[i].dom = L[i].dom ∧ E[i].birth = m) ∧ E[i].Cut K ∧ E[i].name = o + i

/-- A new generation has the right log. -/
theorem enter_ok (L : Live n N fx Q v) (hm : m ≤ N) (hS : 1 ≤ S ∧ fx.N.S = S) (hQ : 1 ≤ Qs) {P : Plan} (F : Fresh S fx Q v m P) {g : Gen} {i : ℕ} (hg : (g.dom = P.dom ∧ g.birth = m) ∧ g.Cut K ∧ g.name = i) :
    let r := (enterT fx Qs P g).val
    r.g = g ∧ LogOf S Qs K fx Q v m i r ∧ Alive n fx Q v m r ∧ r.seen < r.quota := by
  obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hg
  obtain ⟨a, b⟩ := Shelf.fill_spec L.slab.1 L.slab.2 (ptsOf_sorted (b := P.dom) (L.pts m hm).1.sorted) fun z hz => ((L.span hm P.dom).inside z hz).1
  have q : (enterT fx Qs P g).val.quota = if g.dom.Small then Qs else P.p / fx.N.S := rfl
  intro r
  refine ⟨rfl, ⟨g4, by rw [show r.g = g from rfl, g1]; exact F.dom, g2.le, g3, ?_, ?_, ?_, rfl, rfl, rfl⟩, ⟨rfl, rfl, ?_, P.pts.length, ?_, ?_⟩, ?_⟩
  · show (if g.dom.Small then Qs else P.p / fx.N.S) = if g.dom.Small then Qs else held (recOf Q v g.birth) g.dom / S
    rw [g1, g2, hS.2, F.p]
  · show if g.dom.Small then held (recOf Q v g.birth) g.dom ≤ S ^ 2 else S ^ 2 < held (recOf Q v g.birth) g.dom
    rw [g1, g2, ← F.p]; exact F.size
  · show (triangleT P.pts fx.I.b g.dom.r₁ g.dom.c₂).val.2 = (triangleT (ptsOf g.dom (Q g.birth)) fx.I.b g.dom.r₁ g.dom.c₂).val.2
    rw [g2, g1, F.pts]
  · show 0 = cnt fx.I.d v g.dom g.birth m
    rw [g2, cnt_self]
  · show P.pts.length ≤ held (recOf Q v g.birth) g.dom + 0
    rw [g2, g1, F.pts]; exact L.few hm _
  · show (Shelf.fill fx.I.a fx.I.b P.pts).val.Is n fx.I.a fx.I.b (ptsOf g.dom (Q m)) P.pts.length
    rw [g1, F.pts]; exact a
  · show 0 < if g.dom.Small then Qs else P.p / fx.N.S
    have := F.size
    rw [g1, hS.2]
    split_ifs with c
    · omega
    · rw [if_neg c] at this
      exact Nat.div_pos ((Nat.le_self_pow (by norm_num) _).trans this.le) (by omega)

/-- The parts of `eventT`. -/
theorem event_val (I : Inv n S Qs K fx Q v m st) :
    let z := (v m).2.c; let P := ((st.tree m).pathT z.2 fx.I.d fx.I.e).val; let G := (seeT z (v m).2.ins P st.gens).val; let R := (st.recs.addT fx.b 0 z.2).val
    let t := (turnT fx.N.S fx.b R G z.2 (st.tree m) fx.I.d fx.I.e st.gens.size).val; let G₂ := (endT fx.I.b (m + 1) t.2.1 G).val; let o := eventT fx (v m).1 (v m).2 st
    o.val = ({ st with ys := st.ys.push z.2, dates := st.dates.push ((v m).1 : ℤ), trees := st.trees.push t.1, recs := R, gens := G₂, wait := newOf t.2.1 }, P.map (genOf st.gens), t.2.1.map fun x => (x.g, x.plans)) ∧
      o.cost = 3 + (st.recs.addT fx.b 0 z.2).cost + ((st.tree m).pathT z.2 fx.I.d fx.I.e).cost + (seeT z (v m).2.ins P st.gens).cost + (turnT fx.N.S fx.b R G z.2 (st.tree m) fx.I.d fx.I.e st.gens.size).cost +
        (endT fx.I.b (m + 1) t.2.1 G).cost + (P.length + 1) + (t.2.1.length + 1) + ((t.2.1.map fun x => x.plans.length + 2).sum + 1) := by
  have sz : st.dates.size = m := by rw [I.dates]; simp
  have bv := fun L => bindT_val (fun x : Shut => (return x.plans : Steps (List Plan))) L
  have bc := fun L => bindT_cost (fun x : Shut => (return x.plans : Steps (List Plan))) L
  constructor
  · simp only [eventT, val_bind, val_pure, sz, val_mapL, bv]; rfl
  · simp only [eventT, val_bind, cost_bind, val_pure, cost_pure, sz, cost_mapL, bc, Comp.pushT, cost_tick, val_mapL, Nat.zero_add]; omega

theorem tree_push {st : LogSt} {T : Dyad} {s : ℕ} (h : s < st.trees.size) : (st.trees.push T).getD s (.leaf 0) = st.tree s := by
  unfold LogSt.tree; rw [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt h, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]

/-- The regions of an event. -/
theorem fresh_step (L : Live n N fx Q v) (hm : m < N) (I : Inv n S Qs K fx Q v m st) (hS : fx.N.S = S) : ∀ P ∈ (eventT fx (v m).1 (v m).2 st).val.1.wait, Fresh S fx Q v (m + 1) P := by
  intro P hP
  rw [(event_val I).1] at hP
  obtain ⟨x, hx, hP⟩ := List.mem_flatMap.1 hP
  obtain ⟨_, _, _, _, s4, _⟩ := mid_see L hm I
  obtain ⟨_, _, _, t⟩ := mid_turn L hm I hS
  have sh := t.moved.shut x hx
  obtain ⟨r, r1, r2, r3, _⟩ := sh.gen
  obtain ⟨r', e, M⟩ := s4 x.i (t.moved.shut_mem (List.mem_map_of_mem hx))
  rw [e] at r1; obtain rfl := Option.some.inj r1
  have O := sh.rule P hP
  have w : P.dom.Within r'.g.dom := by rw [← r2]; exact sh.parts.within (List.mem_map_of_mem hP)
  have pr : P.dom.Proper := by
    have q := sh.parts
    rw [r2] at q
    generalize hR : x.plans.map Plan.dom = Rs at q
    have mP : P.dom ∈ Rs := hR ▸ List.mem_map_of_mem hP
    have pc := M.log.dom.1
    generalize r'.g.dom = c at q w pc
    cases q with
    | same => rw [List.mem_singleton.1 mP]; exact pc
    | split q => exact (q.mem mP).1
  refine ⟨⟨pr, w.trans M.log.dom.2⟩, O.p, ?_, ?_⟩
  · rw [O.pts, r3, (M.alive.list L hm).1, ptsOf_part w]
  · split_ifs with c
    · exact O.small c
    · exact O.large c

end RangeLIS.Curve.Ind.Logs
