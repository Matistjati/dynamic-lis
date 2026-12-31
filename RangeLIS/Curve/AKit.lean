import RangeLIS.Curve.APick

/-!
# T4: reading the logs after `m` events (`kit_path` … `kit_near`)

**Paper:** `lem:regions`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Logs

open Steps
open WaveLIS (Point Sorted)
open RangeLIS.PaperText.Below (Ev)
open DynLIS.CubeOuter (lg)

variable {n N S Qs K m : ℕ} {fx : Fix} {Q : ℕ → List Point} {v : ℕ → ℕ × Ev} {st : LogSt}

/-- The record of a generation in use at `s`. -/
theorem Inv.record (I : Inv n S Qs K fx Q v m st) {s : ℕ} (hs : s ≤ m) {g : Gen} (hg : g ∈ st.V s) : ∃ r, st.gens[g.name]? = some r ∧ r.g = g ∧ g.name ∈ (st.tree s).list := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
  have e : st.gens[i]? = some (st.gens[i]'((I.fits s hs).2.2 i hi)) := Array.getElem?_eq_getElem _
  have nm := (I.logs i _ e).1.name
  rw [genOf_some e, nm]
  exact ⟨_, e, rfl, hi⟩

theorem Inv.mem_V (I : Inv n S Qs K fx Q v m st) {s : ℕ} (hs : s ≤ m) {i : ℕ} {r : GenLog} (hr : st.gens[i]? = some r) : r.g ∈ st.V s ↔ i ∈ (st.tree s).list := by
  constructor
  · intro h
    obtain ⟨r', _, _, h3⟩ := I.record hs h
    rwa [(I.logs i r hr).1.name] at h3
  · intro h
    exact List.mem_map.2 ⟨i, h, genOf_some hr⟩

/-- The spans of the terms are inside of the group. -/
theorem LogOf.term {i : ℕ} {r : GenLog} (h : LogOf S Qs K fx Q v m i r) {C : Term} (hC : C ∈ r.g.terms) : (r.g.dom.r₁ ≤ C.dom.r₁ ∧ C.dom.c₂ ≤ r.g.dom.c₂) ∧ r.g.dom.c₁ ≤ C.dom.c₁ ∧ fx.I.d ≤ C.dom.r₁ ∧ C.dom.c₂ ≤ fx.I.e := by
  have p := h.cut.proper C hC
  have a := (h.cut.sub C hC _ _ p.low).1
  have b := (h.cut.sub C hC _ _ p.high).1
  have w := h.dom.2
  unfold Box.Has at a b; unfold Box.Within tri at w; dsimp only at w
  omega

theorem kit_path (I : Inv n S Qs K fx Q v m st) (s : ℕ) : ((kitOf st).path (s + 1)).val = (if s < m then (st.V s).filter (fun g => decide (g.dom.Sees (yOf fx.I.d v (s + 1)))) else []) ∧
    ((kitOf st).path (s + 1)).cost ≤ 2 * ((kitOf st).path (s + 1)).val.length + 3 := by
  have sz : st.dates.size = m := by rw [I.dates]; simp
  simp only [kitOf, val_bind, cost_bind, cost_tick, sz, val_ite, cost_ite, I.fix.1]
  by_cases h : s < m
  · have y : st.ys.getD (s + 1) fx.I.d = yOf fx.I.d v (s + 1) := by
      rw [I.ys, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_range (by omega)]; rfl
    obtain ⟨a, b⟩ := Dyad.path_spec (y := yOf fx.I.d v (s + 1)) (I.fits s h.le).1
    simp only [if_pos h, y, val_bind, cost_bind, val_mapL, cost_mapL, List.length_map]
    refine ⟨?_, by omega⟩
    rw [a, LogSt.V, List.filter_map]; rfl
  · simp only [if_neg h, val_pure, cost_pure, List.length_nil]; exact ⟨trivial, by omega⟩

theorem kit_stop (I : Inv n S Qs K fx Q v m st) {s t : ℕ} (hs : s ≤ m) {g : Gen} (hg : g ∈ st.V s) : ((kitOf st).stop g t).cost = 1 ∧
    (∀ w, ((kitOf st).stop g t).val = some w → (w ≤ t ∧ w ≤ m) ∧ ∃ u, w = u + 1 ∧ g ∈ st.V u ∧ g ∉ st.V w) ∧ (((kitOf st).stop g t).val = none → s ≤ t → g ∈ st.V (min t m)) := by
  obtain ⟨r, r1, r2, r3⟩ := I.record hs hg
  subst r2
  obtain ⟨lo, b⟩ := I.logs _ r r1
  have e : ((kitOf st).stop r.g t).val = r.stop.bind fun v => if v ≤ t then some v else none := by
    simp only [kitOf, val_bind, val_pure, r1, Option.bind_some]
  refine ⟨rfl, fun w hw => ?_, fun hw hst => ?_⟩
  · rw [e] at hw
    rcases b with b | ⟨w', b, c⟩
    · rw [b.1.stop] at hw; cases hw
    · rw [b.stop, Option.bind_some] at hw
      split_ifs at hw with q
      obtain rfl := Option.some.inj hw
      have d := b.dates
      refine ⟨⟨q, d.2⟩, w' - 1, by omega, (I.mem_V (by omega) r1).2 ((c _ (by omega)).2 (by omega)), fun h => ?_⟩
      have := (c _ d.2).1 ((I.mem_V d.2 r1).1 h); omega
  · rw [e] at hw
    refine (I.mem_V (min_le_right _ _) r1).2 ?_
    rcases b with b | ⟨w', b, c⟩
    · exact (b.2.2 _ (min_le_right _ _)).2 (le_min (((b.2.2 s hs).1 r3).trans hst) lo.birth)
    · rw [b.stop, Option.bind_some] at hw
      split_ifs at hw with q
      have := (c s hs).1 r3
      exact (c _ (min_le_right _ _)).2 ⟨by omega, by omega⟩

theorem kit_hit (L : Live n N fx Q v) (he : fx.I.e + 1 < 2 ^ fx.b) (I : Inv n S Qs K fx Q v m st) {s : ℕ} (hs : s ≤ m) {g : Gen} (hg : g ∈ st.V s) (y : ℤ) :
    ((kitOf st).hit g y).val = g.terms.filter (fun C => decide (C.dom.Sees y)) ∧ ((kitOf st).hit g y).cost ≤ (2 * fx.b + 12 * lg K + 21) * (((kitOf st).hit g y).val.length + 1) := by
  obtain ⟨r, r1, r2, r3⟩ := I.record hs hg
  subst r2
  obtain ⟨lo, _⟩ := I.logs _ r r1
  have fe : (fun C : Term => decide ((hitsOf C).1 ≤ y ∧ y ≤ (hitsOf C).2)) = fun C => decide (C.dom.Sees y) := funext fun C => decide_eq_decide.2 (by unfold hitsOf Box.Sees; dsimp only; omega)
  obtain ⟨a, b⟩ := pick_spec (k := fx.b) hitsOf r.g.terms (c := K) y (Or.inr fun C hC => by
    have := lo.term hC; have := L.labels.1.1; unfold hitsOf; dsimp only; omega) (by rw [fe]; exact lo.cut.few y)
  rw [fe] at a
  have ev : (kitOf st).hit r.g y = (do tick; pickT fx.b r.g.terms.toArray (Stab.fillT fx.b hitsOf r.g.terms 0 .nil).val y) := by
    simp only [kitOf, r1, I.fix.1, lo.tabs.1, lo.tabs.2.1]
  rw [ev]; simp only [val_bind, cost_bind, cost_tick]
  refine ⟨a, ?_⟩
  rw [show (2 * fx.b + 12 * lg K + 21) = (2 * fx.b + 12 * lg K + 20) + 1 from rfl, Nat.add_mul, one_mul]
  omega

/-- "form one R1 index of its retirement minus birth difference". -/
theorem kit_index (L : Live n N fx Q v) (hm : m ≤ N) (I : Inv n S Qs K fx Q v m st) {s : ℕ} (hs : s ≤ m) {g : Gen} (hg : g ∈ st.V s) {w : ℕ} (hw : w ≤ m) (h1 : s < w) (h2 : g ∉ st.V w) (h3 : ∀ u < w, s ≤ u → g ∈ st.V u) :
    ExactOn ((kitOf st).index g) g.dom (fun x z => trans (ptsOf g.dom (Q w)) fx.I.a fx.I.b x z - trans (ptsOf g.dom (Q g.birth)) fx.I.a fx.I.b x z) (changeGood.1.unit n 0 + 1) := by
  obtain ⟨r, r1, r2, r3⟩ := I.record hs hg
  subst r2
  obtain ⟨lo, b⟩ := I.logs _ r r1
  have h2' : r.g.name ∉ (st.tree w).list := fun q => h2 ((I.mem_V hw r1).2 q)
  rcases b with b | ⟨w', b, c⟩
  · exact absurd ((b.2.2 w hw).2 (((b.2.2 s hs).1 r3).trans h1.le)) h2'
  have cs := (c s hs).1 r3
  have ew : w' = w := by
    have a1 : ¬ (r.g.birth ≤ w ∧ w < w') := fun q => h2' ((c w hw).2 q)
    by_contra ne
    have := (c w' b.dates.2).1 ((I.mem_V b.dates.2 r1).1 (h3 w' (by omega) (by omega)))
    omega
  subst ew
  have pr := lo.dom.1
  have wi := lo.dom.2
  have lb := L.labels
  have de : r.g.dom.r₁ ≤ r.g.dom.c₂ := by have := pr.1.1; have := pr.2.2; omega
  have df : r.g.dom.c₂ - r.g.dom.r₁ ≤ n := by unfold Box.Within tri at wi; dsimp only at wi; omega
  have ln : ∀ u ≤ N, (ptsOf r.g.dom (Q u)).length ≤ n := fun u hu => (List.length_filter_le _ _).trans (L.pts u hu).2
  have C := changeGood.2 n (ptsOf r.g.dom (Q r.g.birth)) (ptsOf r.g.dom (Q w')) fx.I.a fx.I.b r.g.dom.r₁ r.g.dom.c₂ (L.span (lo.birth.trans hm) _) (L.span (hw.trans hm) _) L.slab.1 de df (ln _ (lo.birth.trans hm)) (ln _ (hw.trans hm))
  have E := C.1
  intro z hz zw
  have ev : (kitOf st).index r.g z = (do tick; (changeT r.g.dom.r₁ r.g.dom.c₂ (triangleT (ptsOf r.g.dom (Q w')) fx.I.b r.g.dom.r₁ r.g.dom.c₂).val.2 (triangleT (ptsOf r.g.dom (Q r.g.birth)) fx.I.b r.g.dom.r₁ r.g.dom.c₂).val.2).val.testT z) := by
    simp only [kitOf, r1, Option.bind_some, b.index, lo.base]
  rw [ev]; simp only [val_bind, cost_bind, cost_tick]
  obtain ⟨e1, e2⟩ := E z ⟨hz.1, fun p j h => by
    have := zw.has h
    refine feas_full.2 ?_
    unfold Box.Has at this; have := pr.1; have := pr.2; omega⟩
  refine ⟨fun c' hc => (e1 c').1 hc, fun hn hf => ?_, by omega⟩
  obtain ⟨c', hc⟩ := hf
  have := (e1 c').2 hc
  rw [this] at hn; cases hn

end RangeLIS.Curve.Ind.Logs
