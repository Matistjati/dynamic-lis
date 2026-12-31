import RangeLIS.Curve.ANext

/-!
# D2 at the birth of the group (`inv_start`)

**Paper:** `def:group`, `lem:regions`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Logs

open Steps
open WaveLIS (Point Sorted)
open RangeLIS.PaperText.Below (Ev)

variable {n N S Qs K : ℕ} {fx : Fix} {Q : ℕ → List Point} {v : ℕ → ℕ × Ev}

/-- The records and the rule at the birth. -/
theorem start_spec (L : Live n N fx Q v) (hS : fx.N.S = S) : let R := (Count.fillT fx.b (Q 0) .nil).val; let p := plansT S fx.b R ((fx.I.e - fx.I.d).toNat + 1) fx.I.d fx.I.e (Q 0) 0
    R.Ok fx.b 0 (recOf Q v 0) ∧ Planned S (recOf Q v 0) (Q 0) fx.I.d fx.I.e 0 p.val ∧
      (startT fx (Q 0)).val = (⟨fx, fx.N.S / (256 * fx.b ^ 6), #[fx.I.d], #[], #[p.val.2.1], R, #[], p.val.1⟩, p.val.1) ∧
      (startT fx (Q 0)).cost ≤ 1 + ((fx.b + 2) * (Q 0).length + 1) + (Nat.clog 2 (fx.I.e - fx.I.d + 1).toNat + 1) * ((2 * fx.b + 8) * p.val.1.length + 3 * (Q 0).length) := by
  have lb := L.labels
  have ins := (L.pts 0 (Nat.zero_le _)).1.inside
  obtain ⟨a, b⟩ := Count.fill_spec (k := fx.b) (Z := Q 0) (Count.ok_nil fx.b 0) fun c hc => ⟨by have := (ins c hc).2; have := lb.1.1; omega, by have := (ins c hc).2; have := lb.2.2; omega⟩
  have e : recOf Q v 0 = ∅ ∪ ((Q 0).map Prod.snd).toFinset := by unfold recOf; simp
  rw [← e] at a
  intro R p
  obtain ⟨c, d⟩ := plans_spec (S := S) a ((fx.I.e - fx.I.d).toNat + 1) (Z := Q 0) (i := 0) lb.1.1 lb.1.2 lb.2.2 (Nat.lt_succ_self _) fun z hz => (ins z hz).2
  refine ⟨a, c, by simp only [startT, val_bind, val_pure, hS]; rfl, ?_⟩
  simp only [startT, val_bind, cost_bind, cost_tick, cost_pure, hS, b]
  rw [Nat.add_zero, ← Nat.add_assoc]; exact Nat.add_le_add_left d _

theorem Planned.parts {R : Finset ℤ} {Z : List Point} {l h : ℤ} {i : ℕ} {o : List Plan × Dyad × ℕ} (p : Planned S R Z l h i o) : RangeLIS.Curve.Parts l h (o.1.map Plan.dom) := by
  have e : o.2.1.list.map (fun k => (o.1.map Plan.dom).getD (k - i) (tri 0 0)) = o.1.map Plan.dom := by
    rw [p.names]; refine List.ext_getElem (by simp) fun k n1 n2 => ?_
    simp only [List.length_map] at n2
    simp [n2]
  have := (p.fits _ e).parts
  rwa [e] at this

theorem fresh_start (L : Live n N fx Q v) (hS : fx.N.S = S) : ∀ P ∈ (startT fx (Q 0)).val.2, Fresh S fx Q v 0 P := by
  obtain ⟨_, p, e, _⟩ := start_spec L hS
  rw [e]
  intro P hP
  have O := p.rule P hP
  refine ⟨p.parts.mem (List.mem_map_of_mem hP), O.p, O.pts, ?_⟩
  split_ifs with c
  · exact O.small c
  · exact O.large c

theorem inv_start (L : Live n N fx Q v) (hS : 1 ≤ S ∧ fx.N.S = S) (hQ : 1 ≤ Qs) (hq : Qs = S / (256 * fx.b ^ 6)) {E : List Gen} (hE : Born K 0 0 (startT fx (Q 0)).val.2 E) : let st := (putT E (startT fx (Q 0)).val.1).val
    Inv n S Qs K fx Q v 0 st ∧ st.gens.size = E.length ∧ (∀ i (h : i < E.length), genOf st.gens i = E[i]) := by
  obtain ⟨a, p, e, _⟩ := start_spec L hS.2
  have fr := fresh_start L hS.2
  rw [e] at hE fr
  set o := (plansT S fx.b (Count.fillT fx.b (Q 0) .nil).val ((fx.I.e - fx.I.d).toNat + 1) fx.I.d fx.I.e (Q 0) 0).val
  obtain ⟨n1, _, n3, _⟩ := enters_spec fx Qs o.1 E #[] hE.len
  set G := (entersT fx Qs o.1 E #[]).val
  have z : G.size = o.1.length := by rw [show G.size = _ from n1]; simp
  have ev : (putT E (startT fx (Q 0)).val.1).val = ⟨fx, Qs, #[fx.I.d], #[], #[o.2.1], (Count.fillT fx.b (Q 0) .nil).val, G, []⟩ := by
    rw [e]; simp only [putT, val_bind, val_pure, hS.2, ← hq]; rfl
  have new : ∀ i (h : i < o.1.length) (h' : i < E.length), G[i]? = some (enterT fx Qs o.1[i] E[i]).val := fun i h h' => by have := n3 i h h'; simpa using this
  have hEi := fun i (h : i < o.1.length) (h' : i < E.length) => by have := hE.each i h h'; rwa [Nat.zero_add] at this
  have newOk := fun i (h : i < o.1.length) (h' : i < E.length) => enter_ok L (Nat.zero_le _) hS hQ (fr _ (List.getElem_mem h)) (hEi i h h')
  have gn : ∀ i (h : i < E.length), genOf G i = E[i] := fun i h => by
    have h1 : i < o.1.length := by rw [show o.1.length = _ from hE.len]; exact h
    rw [genOf_some (new i h1 h)]; exact (newOk i h1 h).1
  intro st
  have hst : st = _ := ev
  have tr : st.tree 0 = o.2.1 := by rw [hst]; rfl
  have mem : ∀ i, i ∈ (st.tree 0).list ↔ i < o.1.length := fun i => by rw [tr, p.names, List.mem_range'_1]; omega
  refine ⟨⟨by rw [hst]; exact ⟨rfl, rfl, rfl⟩, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; rfl, by rw [hst]; exact a, fun i r hr => ?_, fun s hs => ?_, fun s hs => absurd hs (Nat.not_lt_zero _)⟩, by rw [hst]; exact z.trans hE.len, fun i h => by rw [hst]; exact gn i h⟩
  · rw [hst] at hr
    have h1 : i < o.1.length := by
      by_contra c
      rw [show (LogSt.mk fx Qs #[fx.I.d] #[] #[o.2.1] (Count.fillT fx.b (Q 0) .nil).val G []).gens = G from rfl, Array.getElem?_eq_none (by omega)] at hr; cases hr
    have h2 : i < E.length := by rw [← show o.1.length = _ from hE.len]; exact h1
    have hr' : G[i]? = some r := hr
    rw [new i h1 h2] at hr'
    obtain rfl := Option.some.inj hr'
    obtain ⟨a, b, c, d⟩ := newOk i h1 h2
    refine ⟨b, Or.inl ⟨c, d, fun s hs => ?_⟩⟩
    obtain rfl : s = 0 := by omega
    exact ⟨fun _ => by rw [a, (hEi i h1 h2).1.2], fun _ => (mem i).2 h1⟩
  · obtain rfl : s = 0 := by omega
    refine ⟨?_, by rw [tr, p.names]; exact List.nodup_range', fun i hi => ?_⟩
    · rw [tr]
      refine p.fits _ ?_
      rw [p.names]; refine List.ext_getElem (by simp) fun k n1 n2 => ?_
      simp only [List.length_map] at n2
      simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul]
      unfold boxAt
      rw [hst]
      have h2 : k < E.length := by rw [← show o.1.length = _ from hE.len]; exact n2
      rw [show genOf (LogSt.mk fx Qs #[fx.I.d] #[] #[o.2.1] (Count.fillT fx.b (Q 0) .nil).val G []).gens k = _ from gn k h2]
      exact (hEi k n2 h2).1.1
    · have := (mem i).1 hi
      rw [hst]; show i < G.size; omega

end RangeLIS.Curve.Ind.Logs
