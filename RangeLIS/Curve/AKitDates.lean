import RangeLIS.Curve.AKit

/-!
# T4: reading the logs at a date (`kit_clock`, `kit_all`, `kit_near`, `sees_ok`)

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

theorem kit_date (I : Inv n S Qs K fx Q v m st) {s : ℕ} (hs : s ≤ m) : ((kitOf st).date s).val = (if s = 0 then fx.I.D₀ else (v (s - 1)).1) ∧ ((kitOf st).date s).cost = 1 := by
  cases s with
  | zero => simp only [kitOf, val_bind, cost_bind, cost_tick, val_pure, cost_pure, I.fix.1, if_pos]; exact ⟨trivial, trivial⟩
  | succ s =>
    have e : st.dates.getD s 0 = ((v s).1 : ℤ) := by
      rw [I.dates, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_range (by omega)]; rfl
    simp only [kitOf, val_bind, cost_bind, cost_tick, val_pure, cost_pure, e, Int.toNat_natCast]
    exact ⟨by simp, trivial⟩

theorem countP_below {m c : ℕ} (h : c ≤ m) (p : ℕ → Bool) (h1 : ∀ i < c, p i = true) (h2 : ∀ i, c ≤ i → i < m → p i = false) : (List.range m).countP p = c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.countP_append, List.countP_eq_length.2 fun i hi => h1 i (List.mem_range.1 hi), List.length_range]
  have : ((List.range k).map (c + ·)).countP p = 0 := List.countP_eq_zero.2 fun i hi => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    rw [h2 _ (Nat.le_add_right _ _) (by have := List.mem_range.1 hj; omega)]; simp
  omega

/-- `c` of the first `m` events have come by the date `t`. -/
def Reads (v : ℕ → ℕ × Ev) (m t c : ℕ) : Prop := c ≤ m ∧ (∀ i < c, (v i).1 ≤ t) ∧ ∀ i, c ≤ i → i < m → t < (v i).1

theorem kit_clock (I : Inv n S Qs K fx Q v m st) (mono : ∀ i j, i ≤ j → j < m → (v i).1 ≤ (v j).1) (hm : m ≤ N) {t c : ℕ} (h : Reads v m t c) : (clockT st t).val = c ∧ (clockT st t).cost ≤ lg N + 1 := by
  have so : ((List.range m).map fun i => ((v i).1 : ℤ)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem fun {a b} _ hb hab => ?_
    exact_mod_cast mono a b hab.le (List.mem_range.1 hb)
  obtain ⟨a, b⟩ := rankT_spec so (n := N) (by simpa using hm) t
  have e : below ((List.range m).map fun i => ((v i).1 : ℤ)) t = c := by
    unfold below; rw [List.countP_map]
    refine countP_below h.1 _ (fun i hi => ?_) fun i h1 h2 => ?_
    · simpa using h.2.1 i hi
    · simpa using h.2.2 i h1 h2
  simp only [clockT, val_bind, cost_bind, val_pure, cost_pure, I.dates]
  rw [a, e]; exact ⟨by simp, by omega⟩

theorem kit_all (I : Inv n S Qs K fx Q v m st) {t c : ℕ} (hc : (clockT st t).val = c) : ((kitOf st).all t).val = st.V c ∧ ((kitOf st).all t).cost = (clockT st t).cost + (2 * (st.V c).length + 1) := by
  obtain ⟨a, b⟩ := Dyad.list_spec (st.tree c) []
  simp only [kitOf, val_bind, cost_bind, val_mapL, cost_mapL, hc, a, b, List.append_nil, LogSt.V, List.length_map]
  exact ⟨trivial, by omega⟩

theorem flatMap_filter {α β : Type} (p : α → Bool) (f : α → List β) : ∀ {L : List α}, (∀ a ∈ L, p a = false → f a = []) → (L.filter p).flatMap f = L.flatMap f
  | [], _ => rfl
  | a :: L, h => by
    have ih := flatMap_filter p f (L := L) fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [List.filter_cons]
    split_ifs with c
    · rw [List.flatMap_cons, List.flatMap_cons, ih]
    · rw [List.flatMap_cons, h a List.mem_cons_self (by simpa using c), ih, List.nil_append]

/-- At most one term more has an exit than sees it. -/
theorem exits_few {g : Gen} (h : g.Cut K) (j : ℤ) : g.terms.countP (fun C => One.exit j C.dom) ≤ K + 1 := by
  have a : ∀ L : List Term, (∀ C ∈ L, C.dom.Proper) → L.countP (fun C => One.exit j C.dom) ≤ L.countP (fun C => decide (C.dom.Sees j)) + L.countP (fun C => decide (C.dom.Owns j j)) := fun L => by
    induction L with
    | nil => simp
    | cons C L ih =>
      intro hp
      have i := ih fun C hC => hp C (List.mem_cons_of_mem _ hC)
      have p := hp C List.mem_cons_self
      rw [List.countP_cons, List.countP_cons, List.countP_cons]
      have : (if One.exit j C.dom = true then 1 else 0) ≤ (if decide (C.dom.Sees j) = true then 1 else 0) + if decide (C.dom.Owns j j) = true then 1 else 0 := by
        by_cases c : One.exit j C.dom = true
        · have c' : C.dom.c₁ ≤ j ∧ j ≤ C.dom.c₂ := of_decide_eq_true c
          rcases lt_or_ge C.dom.r₁ j with q | q
          · rw [if_pos c, if_pos (decide_eq_true (show C.dom.Sees j from ⟨q, c'.2⟩))]; omega
          · have o : C.dom.Owns j j := by unfold Box.Owns Box.Has; have := p.1; have := p.2; omega
            rw [if_pos c, if_pos (decide_eq_true o)]; omega
        · rw [if_neg c]; exact Nat.zero_le _
      omega
  have b := a g.terms h.proper
  have c := h.few j
  have d : g.terms.countP (fun C => decide (C.dom.Owns j j)) ≤ 1 := by
    by_cases q : g.dom.Owns j j
    · exact (h.one j j q).le
    · rw [List.countP_eq_zero.2 fun C hC => by simpa using fun o => q (h.sub C hC _ _ o)]; exact Nat.zero_le _
  omega

theorem kit_near (L : Live n N fx Q v) (he : fx.I.e + 1 < 2 ^ fx.b) (I : Inv n S Qs K fx Q v m st) {t c : ℕ} (hm : c ≤ m) (hc : (clockT st t).val = c) {j : ℤ} (h1 : fx.I.d ≤ j) (h2 : j ≤ fx.I.e) :
    ((kitOf st).near t j).val = (st.V c).flatMap (fun g => (g.terms.filter fun C => One.exit j C.dom).map fun C => (g, C)) ∧
      ((kitOf st).near t j).cost ≤ (clockT st t).cost + (Nat.clog 2 (fx.I.e - fx.I.d + 1).toNat + 1) * ((2 * fx.b + 12 * lg (K + 1) + 25) * (K + 2)) + (Nat.clog 2 (fx.I.e - fx.I.d + 1).toNat + 1) + 1 := by
  obtain ⟨F, _, ran⟩ := I.fits c hm
  obtain ⟨a, b, l⟩ := Dyad.exit_spec F h1 h2
  have fe : (fun C : Term => decide ((exitsOf C).1 ≤ j ∧ j ≤ (exitsOf C).2)) = fun C => One.exit j C.dom := rfl
  have one : ∀ i ∈ (st.tree c).list, (nearT st j i).val = ((genOf st.gens i).terms.filter fun C => One.exit j C.dom).map (fun C => (genOf st.gens i, C)) ∧ (nearT st j i).cost + (nearT st j i).val.length + 2 ≤ (2 * fx.b + 12 * lg (K + 1) + 25) * (K + 2) := fun i hi => by
    have e : st.gens[i]? = some (st.gens[i]'(ran i hi)) := Array.getElem?_eq_getElem _
    set r := st.gens[i]'(ran i hi)
    obtain ⟨lo, _⟩ := I.logs i r e
    have lb := L.labels
    have few := exits_few lo.cut j
    obtain ⟨p1, p2⟩ := pick_spec (k := fx.b) exitsOf r.g.terms (c := K + 1) j (Or.inl ⟨by omega, by omega⟩) (by rw [fe]; exact few)
    rw [fe] at p1
    have ev : nearT st j i = (do tick; let L ← pickT fx.b r.g.terms.toArray (Stab.fillT fx.b exitsOf r.g.terms 0 .nil).val j; mapL (fun C => (r.g, C)) L) := by
      simp only [nearT, e, I.fix.1, lo.tabs.1, lo.tabs.2.2]
    rw [ev, genOf_some e]
    simp only [val_bind, cost_bind, cost_tick, val_mapL, cost_mapL, List.length_map]
    rw [p1] at p2 ⊢
    refine ⟨rfl, ?_⟩
    rw [List.countP_eq_length_filter] at few
    have m1 := Nat.mul_le_mul_left (2 * fx.b + 12 * lg (K + 1) + 20) (Nat.succ_le_succ few)
    have e1 : (2 * fx.b + 12 * lg (K + 1) + 25) * (K + 2) = (2 * fx.b + 12 * lg (K + 1) + 20) * (K + 1 + 1) + 5 * (K + 2) := by ring
    simp only [Nat.succ_eq_add_one] at m1
    omega
  have sub : ∀ i ∈ (Dyad.exitT j (st.tree c) fx.I.d fx.I.e).val, i ∈ (st.tree c).list := fun i hi => by rw [a] at hi; exact (List.mem_filter.1 hi).1
  constructor
  · simp only [kitOf, val_bind, hc, I.fix.1, bindT_val]
    rw [a, flatMap_filter]
    · rw [LogSt.V, List.flatMap_map]
      exact List.flatMap_congr fun i hi => (one i hi).1
    · intro i hi q
      rw [(one i hi).1, List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro C hC x
      have e : st.gens[i]? = some (st.gens[i]'(ran i hi)) := Array.getElem?_eq_getElem _
      have lo := (I.logs i _ e).1
      rw [genOf_some e] at hC
      have x' : C.dom.c₁ ≤ j ∧ j ≤ C.dom.c₂ := of_decide_eq_true x
      have t := lo.term hC
      refine absurd ?_ (of_decide_eq_false q)
      show Dyad.Exits (genOf st.gens i).dom j
      rw [genOf_some e]; unfold Dyad.Exits; omega
  · simp only [kitOf, cost_bind, hc, I.fix.1, bindT_cost]
    have s := List.sum_le_card_nsmul ((Dyad.exitT j (st.tree c) fx.I.d fx.I.e).val.map fun i => (nearT st j i).cost + (nearT st j i).val.length + 2) ((2 * fx.b + 12 * lg (K + 1) + 25) * (K + 2)) fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx; exact (one i (sub i hi)).2
    rw [List.length_map, smul_eq_mul] at s
    have := Nat.mul_le_mul_right ((2 * fx.b + 12 * lg (K + 1) + 25) * (K + 2)) l
    omega

theorem sees_ok (I : Inv n S Qs K fx Q v m st) (y : ℤ) : (seesT st y).val = (st.V m).filter (fun g => decide (g.dom.Sees y)) ∧ (seesT st y).cost ≤ 2 * Nat.clog 2 (fx.I.e - fx.I.d + 1).toNat + 2 := by
  have sz : st.dates.size = m := by rw [I.dates]; simp
  have F := (I.fits m le_rfl).1
  obtain ⟨a, b⟩ := Dyad.path_spec (y := y) F
  have c := F.parts.path y
  rw [List.countP_map, List.countP_eq_length_filter] at c
  have c' : (Dyad.pathT y (st.tree m) fx.I.d fx.I.e).val.length ≤ Nat.clog 2 (fx.I.e - fx.I.d + 1).toNat := by rw [a]; exact c
  simp only [seesT, val_bind, cost_bind, val_mapL, cost_mapL, sz, I.fix.1]
  refine ⟨?_, by omega⟩
  rw [a, LogSt.V, List.filter_map]; rfl

end RangeLIS.Curve.Ind.Logs
