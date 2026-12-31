module

public import RangeLIS.Corridor.CostAnswerCount
public import RangeLIS.Corridor.CostArith

/-!
# The steps of `profGo`

* `Ctx`: the contracts of the level, as they stand in `AnswerCostStmt`.
* `round_ok`: one round with at most `E = (4 a + 8) d` intervals: the steps of `panes` and `agree`, and how many answers stay open.
* `profGo_cost`: at most `D` rounds, each with at most `E` intervals, and at most `E` returned runs for every round.
* `go_total`: the same in the form of `profiles_arith`.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.W6

open Steps V6 W1

variable {C : Type} {n K M D a F : ℕ} {S : Block C → View → Prop} {V : Lvl C} {b : Block C} {v : View} {rev : Bool}

/-- What the level below the procedures promises. -/
structure Ctx (n K M D a F : ℕ) (S : Block C → View → Prop) (V : Lvl C) : Prop where
  par : ParOK n K M D
  fit : 2 * (4 * a + 8) * M ≤ 2 ^ (D - 2)
  dM : ∀ b v, S b v → v.d ≤ M
  good : LvlGood n S V
  pathsG : PathsGood n S V
  lvl : LvlCost n (2 ^ (D - 2)) K (unitU n D) a F S V
  pathsC : PathsCost n (2 ^ (D - 2)) K (unitU n D) D F S V

/-- The unit `U` against the small unit `u = D * sig n`. -/
theorem unit_ge (h : ParOK n K M D) : unitU n D = 4 * D * (D * sig n) ∧ 48 * (D * sig n) ≤ unitU n D ∧ 1200 * D ≤ D * sig n ∧
    14400 ≤ D * sig n := by
  have h1 := h.D12
  have h2 := (sig_ge n).2
  have e : unitU n D = 4 * D * (D * sig n) := by unfold unitU; ring
  have h3 : D * 1200 ≤ D * sig n := Nat.mul_le_mul_left D h2
  refine ⟨e, ?_, by omega, by omega⟩
  rw [e]
  exact Nat.mul_le_mul_right _ (by omega)

/-- A batch that is not longer than the bound for the intervals of a round, twice, fits. -/
theorem Ctx.fits (H : Ctx n K M D a F S V) (hb : S b v) {m : ℕ} (hm : m ≤ (4 * a + 8) * v.d) : 2 * m ≤ 2 ^ (D - 2) := by
  have h1 := Nat.mul_le_mul_left (4 * a + 8) (H.dM b v hb)
  have h2 := H.fit
  rw [Nat.mul_assoc] at h2
  omega

theorem count_false (l : List Bool) : l.count false = l.countP fun c => !c := by
  rw [List.count]; exact List.countP_congr fun c _ => by cases c <;> simp

theorem length_partAsks (qs : List Part) : (partAsks qs).val.length = 2 * qs.length := by
  rw [val_partAsks, length_flatMap_two, List.length_map]

/-- One round: the panes, their verdicts, and the steps of both. -/
theorem round_ok (H : Ctx n K M D a F S V) (hb : S b v) {qs : List Part} (hne : qs ≠ []) (h : ∀ p ∈ qs, PartOK n b rev p)
    (hs : qs.Pairwise PLe) (hl : qs.length ≤ (4 * a + 8) * v.d) (hp : pot n v rev qs ≤ 4 * v.d) :
    let ps := (panes V b rev (partAsks qs).val).val
    let E := (4 * a + 8) * v.d
    ps.length = qs.length ∧ (agree V b rev ps).val.length = qs.length ∧ 2 * (agree V b rev ps).val.count none ≤ E ∧
      (panes V b rev (partAsks qs).val).cost + (agree V b rev ps).cost ≤
        unitU n D * K * (13 * (2 * E) + 21 * D * v.d) + 2 * D * F * v.d + 2 * (unitU n D * K * (2 * E + 2) + F * v.d) +
          (2 * E * (unitU n D * (v.k + 1) + 2) + 5 * E + 9) := by
  intro ps E
  have hf := H.good.frame b v hb
  have hm : 1 ≤ qs.length := List.length_pos_iff.2 hne
  have hd : 1 ≤ v.d := by
    rcases Nat.eq_zero_or_pos v.d with h0 | h0
    · rw [h0, Nat.mul_zero] at hl; omega
    · exact h0
  have hA : ∀ a ∈ qs.map ends, AskOK n b rev a.1 ∧ AskOK n b rev a.2 := fun a ha => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    exact ends_ok (h p hp)
  have hO := ends_pairwise h hs
  have g := V5.panes_spec H.good H.pathsG hb hA hO
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := V5.panes_ordered factsStmt hf hA hO g
  have eA : V5.flat2 (qs.map ends) = (partAsks qs).val := (val_partAsks qs).symm
  rw [eA] at g a1 a2 a3 a4
  change List.Forall₂ _ _ ps at g
  change ∀ p ∈ ps.map V5.nowPair, _ at a1
  change (ps.map V5.nowPair).Pairwise _ at a2
  change ∀ p ∈ ps.map V5.oldPair, _ at a3
  change (ps.map V5.oldPair).Pairwise _ at a4
  have l1 : ps.length = qs.length := by rw [← g.length_eq, List.length_map]
  have hN := H.fits hb hl
  -- the certificates
  have c1 := H.lvl.certs b v hb hd rev _ a1 a2 (by rw [List.length_map]; omega) (by rw [List.length_map]; omega)
  have c2 := H.lvl.certs b v hb hd rev _ a3 a4 (by rw [List.length_map]; omega) (by rw [List.length_map]; omega)
  have k1 := (H.good.certs b v hb rev _ a1 a2).length_eq
  have k2 := (H.good.certs b v hb rev _ a3 a4).length_eq
  rw [List.length_map, l1] at c1 c2 k1 k2
  -- the number of open answers
  have o1 := V5.agree_count' V b rev ps
  rw [count_false, count_false] at o1
  have o2 := splits_le (rev := rev) (fun p hp => (h p hp).2.2.2.1) g
  have l2 : (agree V b rev ps).val.length = qs.length := by
    rw [V5.agree_val, List.length_map, List.length_zip, List.length_zip, l1, ← k1, ← k2]; omega
  -- the paths
  have hall : ∀ a ∈ (partAsks qs).val, AskOK n b rev a := fun a ha => by
    rw [← eA] at ha
    obtain ⟨c, hc, rfl | rfl⟩ := V5.mem_flat2.1 ha
    · exact (hA c hc).1
    · exact (hA c hc).2
  have l3 := length_partAsks qs
  have p1 := H.pathsC b v hb hd rev _ hall (by rw [← eA]; exact hO) (by rw [l3]; exact hN)
  have p2 := cost_traverseL_le (V.old b rev) (partAsks qs).val _ fun a ha => H.lvl.old b v hb rev a (hall a ha)
  have p3 := pair4_cost (paths V b rev (partAsks qs).val).val ((partAsks qs).val.map fun a => (V.old b rev a).val)
  rw [List.length_map, l3] at p3
  rw [l3] at p1 p2
  refine ⟨l1, l2, ?_, ?_⟩
  · have e : E = 2 * (a * v.d + a * v.d + 4 * v.d) := by simp only [E]; ring
    rw [e]
    exact Nat.mul_le_mul_left 2 (o1.trans (Nat.add_le_add (Nat.add_le_add c1.2 c2.2) (o2.trans hp)))
  · have q1 : (panes V b rev (partAsks qs).val).cost ≤ unitU n D * K * (13 * (2 * E) + 21 * D * v.d) + 2 * D * F * v.d +
        (2 * E * (unitU n D * (v.k + 1) + 2) + 3) := by
      have r1 : unitU n D * K * (13 * (2 * qs.length) + 21 * D * v.d) ≤ unitU n D * K * (13 * (2 * E) + 21 * D * v.d) :=
        Nat.mul_le_mul_left _ (by omega)
      have r2 : 2 * qs.length * (unitU n D * (v.k + 1) + 2) ≤ 2 * E * (unitU n D * (v.k + 1) + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      have r3 : (unitU n D * (v.k + 1) + 1) * (2 * qs.length) + 2 * qs.length = 2 * qs.length * (unitU n D * (v.k + 1) + 2) := by ring
      simp only [panes, cost_bind, cost_tick, val_traverseL]
      omega
    have q2 : (agree V b rev ps).cost ≤ 2 * (unitU n D * K * (2 * E + 2) + F * v.d) + (5 * E + 6) := by
      have r1 : unitU n D * K * (2 * qs.length + 2) ≤ unitU n D * K * (2 * E + 2) := Nat.mul_le_mul_left _ (by omega)
      have z1 := zipL_cost (V.certs b rev (ps.map V5.nowPair)).val (V.certs b rev (ps.map V5.oldPair)).val
      have z2 := zipL_cost ps ((V.certs b rev (ps.map V5.nowPair)).val.zip (V.certs b rev (ps.map V5.oldPair)).val)
      have z3 : (ps.zip ((V.certs b rev (ps.map V5.nowPair)).val.zip (V.certs b rev (ps.map V5.oldPair)).val)).length ≤ ps.length := by
        rw [List.length_zip]; omega
      have c1' := c1.1
      have c2' := c2.1
      change (agree V b rev ps).cost ≤ _
      have e : (agree V b rev ps).cost = 1 + (ps.length + 1) + (ps.length + 1) + (V.certs b rev (ps.map V5.nowPair)).cost +
          (V.certs b rev (ps.map V5.oldPair)).cost +
          (zipL (V.certs b rev (ps.map V5.nowPair)).val (V.certs b rev (ps.map V5.oldPair)).val).cost +
          (zipL ps ((V.certs b rev (ps.map V5.nowPair)).val.zip (V.certs b rev (ps.map V5.oldPair)).val)).cost +
          ((ps.zip ((V.certs b rev (ps.map V5.nowPair)).val.zip (V.certs b rev (ps.map V5.oldPair)).val)).length + 1) := by
        simp only [agree, cost_bind, cost_tick, cost_mapL, val_mapL, V5.zipL_val]
        change _ = 1 + (ps.length + 1) + (ps.length + 1) + (V.certs b rev (ps.map fun p => (p.now0.bd, p.now1.bd))).cost +
          (V.certs b rev (ps.map fun p => (p.old0.bd, p.old1.bd))).cost + (zipL (V.certs b rev (ps.map fun p => (p.now0.bd,
          p.now1.bd))).val (V.certs b rev (ps.map fun p => (p.old0.bd, p.old1.bd))).val).cost + (zipL ps ((V.certs b rev
          (ps.map fun p => (p.now0.bd, p.now1.bd))).val.zip (V.certs b rev (ps.map fun p => (p.old0.bd, p.old1.bd))).val)).cost +
          ((ps.zip ((V.certs b rev (ps.map fun p => (p.now0.bd, p.now1.bd))).val.zip (V.certs b rev (ps.map fun p => (p.old0.bd,
          p.old1.bd))).val)).length + 1)
        omega
      rw [e, z1, z2]
      omega
    omega

end RangeLIS.Corridor.Alg.W6
