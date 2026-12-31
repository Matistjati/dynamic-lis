module

public import RangeLIS.Corridor.CostAnswerRound

/-!
# All rounds of `profGo`

`profGo_cost`: every round has at most `E = (4 a + 8) d` intervals, costs at most `roundB` and adds at most `E` runs. `go_total`: with
`fuel ≤ D` this is the term of `profiles_arith`, with room for two more passes over the runs.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.W6

open Steps V6 W1

variable {C : Type} {n K M D a F : ℕ} {S : Block C → View → Prop} {V : Lvl C} {b : Block C} {v : View} {rev : Bool}

theorem partVal_one (l : List (Part × (Pane × Option ℤ))) : One (l.map partVal) := by
  intro o ho r hr
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 ho
  rw [partVal] at hr
  split_ifs at hr with h
  · rw [← Option.some.inj hr]; simp
  · obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.1 hr
    simp

/-- The steps of one round and of the rest. -/
theorem profGo_step (V : Lvl C) (b : Block C) (rev : Bool) (fuel : ℕ) {qs : List Part} (hne : qs ≠ []) {ps : List Pane}
    {os : List (Option ℤ)} (e1 : ps = (panes V b rev (partAsks qs).val).val) (e2 : os = (agree V b rev ps).val)
    (l1 : ps.length = qs.length) :
    let low := profGo V b rev fuel (nextOf (qs.zip (ps.zip os)))
    (profGo V b rev (fuel + 1) qs).cost ≤ (panes V b rev (partAsks qs).val).cost + (agree V b rev ps).cost + low.cost +
        returned low.val + (8 * qs.length + 8) ∧
      returned (profGo V b rev (fuel + 1) qs).val ≤ qs.length + returned low.val := by
  intro low
  set qv := qs.zip (ps.zip os) with hqv
  have he : qs.isEmpty = false := by cases qs <;> simp_all
  have hn : (partHalves (qs.zip (qv.map partVal))).val = nextOf qv := by
    rw [zip_zip_map, val_partHalves, List.filter_map, List.flatMap_map]; rfl
  have f1 := fill2_runs (qv.map partVal) low.val (partVal_one qv)
  have k1 : (ps.zip os).length ≤ qs.length := by rw [List.length_zip]; omega
  have k2 : qv.length ≤ qs.length := by rw [hqv, List.length_zip]; omega
  rw [List.length_map] at f1
  have hv : (profGo V b rev (fuel + 1) qs).val = (fill2 (qv.map partVal) low.val).val := by
    simp only [profGo, val_bind, he, val_zipL, val_mapL, Bool.false_eq_true, ite_false, ← e1, ← e2, ← hqv, hn, low]
  refine ⟨?_, by rw [hv]; omega⟩
  have z1 := zipL_cost ps os
  have z2 := zipL_cost qs (ps.zip os)
  have z3 := zipL_cost qs (qv.map partVal)
  have z4 := partHalves_cost (qs.zip (qv.map partVal))
  have z5 : (qs.zip (qv.map partVal)).length ≤ qs.length := by rw [List.length_zip]; omega
  simp only [profGo, cost_bind, cost_tick, he, val_zipL, val_mapL, cost_mapL, Bool.false_eq_true, ite_false, ← e1, ← e2, ← hqv, hn,
    partAsks_cost, z4]
  rw [show profGo V b rev fuel (nextOf qv) = low from rfl]
  omega

/-- What one round may cost, with `E` intervals and at most `R` runs below it. -/
def roundB (n K D F k d E R : ℕ) : ℕ :=
  unitU n D * K * (13 * (2 * E) + 21 * D * d) + 2 * D * F * d + 2 * (unitU n D * K * (2 * E + 2) + F * d) +
    (2 * E * (unitU n D * (k + 1) + 2) + 5 * E + 9) + R + (8 * E + 8)

theorem profGo_nil (V : Lvl C) (b : Block C) (rev : Bool) (fuel : ℕ) :
    (profGo V b rev fuel []).cost = 1 ∧ returned (profGo V b rev fuel []).val = 0 := by
  cases fuel <;> simp [profGo]

theorem profGo_cost (H : Ctx n K M D a F S V) (hb : S b v) {R : ℕ} : ∀ (fuel : ℕ) (qs : List Part),
    (∀ p ∈ qs, PartOK n b rev p ∧ 2 * (p.hi + 1 - p.lo) ≤ 2 ^ fuel) → qs.Pairwise PLe → qs.length ≤ (4 * a + 8) * v.d →
    pot n v rev qs ≤ 4 * v.d → fuel * ((4 * a + 8) * v.d) ≤ R →
    (profGo V b rev fuel qs).cost ≤ fuel * roundB n K D F v.k v.d ((4 * a + 8) * v.d) R + 1 ∧
      returned (profGo V b rev fuel qs).val ≤ fuel * ((4 * a + 8) * v.d) := by
  intro fuel
  induction fuel with
  | zero => intro qs _ _ _ _ _; simp [profGo]
  | succ fuel ih =>
    intro qs h hs hl hp hR
    rcases eq_or_ne qs [] with rfl | hne
    · obtain ⟨e1, e2⟩ := profGo_nil V b rev (fuel + 1)
      rw [e1, e2]; exact ⟨Nat.le_add_left _ _, Nat.zero_le _⟩
    obtain ⟨l1, l2, l3, l4⟩ := round_ok H hb hne (fun p hp => (h p hp).1) hs hl hp
    obtain ⟨ps, e1⟩ : ∃ ps, ps = (panes V b rev (partAsks qs).val).val := ⟨_, rfl⟩
    obtain ⟨os, e2⟩ : ∃ os, os = (agree V b rev ps).val := ⟨_, rfl⟩
    rw [← e1] at l1 l2 l3 l4
    rw [← e2] at l2 l3
    obtain ⟨s1, s2⟩ := profGo_step V b rev fuel hne e1 e2 l1
    have g1 : qs.length = (ps.zip os).length := by rw [List.length_zip]; omega
    have hlp : (qs.zip (ps.zip os)).Pairwise fun t t' => PLe t.1 t'.1 := by
      rw [← List.pairwise_map, List.map_fst_zip g1.le]; exact hs
    have hm : ∀ t ∈ (qs.zip (ps.zip os)).filter fun t => (partVal t).isNone,
        (PartOK n b rev t.1 ∧ 2 * (t.1.hi + 1 - t.1.lo) ≤ 2 ^ (fuel + 1)) ∧ t.1.lo ≠ t.1.hi := fun t ht => by
      obtain ⟨c, c'⟩ := List.mem_filter.1 ht
      exact ⟨h _ (List.of_mem_zip c).1, partVal_none (Option.isNone_iff_eq_none.1 c')⟩
    have hR' : (fuel + 1) * ((4 * a + 8) * v.d) = fuel * ((4 * a + 8) * v.d) + (4 * a + 8) * v.d := Nat.succ_mul _ _
    obtain ⟨r1, r2⟩ := ih (nextOf (qs.zip (ps.zip os))) (fun p hp => by
      obtain ⟨t, ht, hp⟩ := List.mem_flatMap.1 hp
      obtain ⟨⟨c, c'⟩, c''⟩ := hm t ht
      have r := half_ok c c' c''
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact r.1
      · exact r.2) (halves_pairwise (fun t ht => ⟨(hm t ht).1.1, (hm t ht).2⟩) (hlp.sublist List.filter_sublist))
      ((nextOf_length qs ps os).trans l3) ((pot_nextOf (fun p hp => (h p hp).1.2.2.2.1) g1).trans hp) (by omega)
    have hR'' : (fuel + 1) * roundB n K D F v.k v.d ((4 * a + 8) * v.d) R =
        fuel * roundB n K D F v.k v.d ((4 * a + 8) * v.d) R + roundB n K D F v.k v.d ((4 * a + 8) * v.d) R := Nat.succ_mul _ _
    rw [hR', hR'']
    refine ⟨?_, by omega⟩
    have : (panes V b rev (partAsks qs).val).cost + (agree V b rev ps).cost + fuel * ((4 * a + 8) * v.d) + (8 * qs.length + 8) ≤
        roundB n K D F v.k v.d ((4 * a + 8) * v.d) R := by
      unfold roundB
      omega
    omega

/-- All rounds, and two more passes over the runs that they return. -/
theorem go_total (H : Ctx n K M D a F S V) (hb : S b v) (hd : 1 ≤ v.d) {fuel : ℕ} (hf : fuel ≤ D) {qs : List Part}
    (h : ∀ p ∈ qs, PartOK n b rev p ∧ 2 * (p.hi + 1 - p.lo) ≤ 2 ^ fuel) (hs : qs.Pairwise PLe)
    (hl : qs.length ≤ (4 * a + 8) * v.d) (hp : pot n v rev qs ≤ 4 * v.d) :
    (profGo V b rev fuel qs).cost + 2 * returned (profGo V b rev fuel qs).val ≤
      D * (3 * unitU n D * (v.k + 1) * ((4 * a + 8) * v.d) + (unitU n D * K * (13 * (2 * ((4 * a + 8) * v.d)) + 21 * D * v.d) +
        2 * D * F * v.d) + 2 * (unitU n D * K * (2 * ((4 * a + 8) * v.d) + 2) + F * v.d)) + 1 := by
  obtain ⟨r1, r2⟩ := profGo_cost H hb (R := D * ((4 * a + 8) * v.d)) fuel qs h hs hl hp (Nat.mul_le_mul_right _ hf)
  obtain ⟨-, u1, u2, u3⟩ := unit_ge H.par
  set E := (4 * a + 8) * v.d
  set U := unitU n D
  set u := D * sig n
  have hE : 8 ≤ E := (Nat.mul_le_mul (show 8 ≤ 4 * a + 8 by omega) hd)
  have t1 := Nat.mul_le_mul_right (roundB n K D F v.k v.d E (D * E)) hf
  have t2 := Nat.mul_le_mul_right E hf
  have key : roundB n K D F v.k v.d E (D * E) + 2 * E ≤ 3 * U * (v.k + 1) * E + (U * K * (13 * (2 * E) + 21 * D * v.d) +
      2 * D * F * v.d) + 2 * (U * K * (2 * E + 2) + F * v.d) := by
    have w1 : (D + 40) * E ≤ U * (v.k + 1) * E := by
      refine Nat.mul_le_mul_right E (le_trans ?_ (Nat.le_mul_of_pos_right U (Nat.succ_pos _)))
      omega
    have w2 : (D + 40) * E = D * E + 40 * E := by ring
    have w3 : 2 * E * (U * (v.k + 1) + 2) = 2 * (U * (v.k + 1) * E) + 4 * E := by ring
    have w4 : 3 * U * (v.k + 1) * E = 3 * (U * (v.k + 1) * E) := by ring
    unfold roundB
    rw [show unitU n D = U from rfl, w3, w4]
    omega
  have t3 := Nat.mul_le_mul_left D key
  rw [Nat.mul_add] at t3
  have t4 : D * (2 * E) = 2 * (D * E) := by ring
  omega

end RangeLIS.Corridor.Alg.W6
