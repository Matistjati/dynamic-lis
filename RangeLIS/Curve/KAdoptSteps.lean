import RangeLIS.Curve.PCellMove
import RangeLIS.Curve.ITotal

/-!
# D4, one adoption: the lists that the groups get

**Paper:** `lem:high-step`.

| text | here |
|---|---|
| "Its magnitude is at most `H` and its variation at most `2 H` … It supplies only `O(H)` unit intervals" | `steps_name`, `steps_units`: the runs of a change as suffixes with the jumps |
| "For each source follow its route" | `sendT_spec`: one name; its list at the entrance of each role of its route |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open RangeLIS.BelowHalf.Store (Table Splits tableGood)
open RangeLIS.Curve.Net (Role)

/-- The runs with their values: 9 units for 3 events. -/
theorem values_cost : unitsOf [(0, 1, 1, 1), (0, 2, 2, 2), (0, 3, 9, 3)] = 9 := rfl

/-- The same change as jumps: 6 units. -/
theorem jumps_cost : unitsOf (stepsT 9 0 0 [(1, 1, 1), (2, 2, 2), (3, 9, 3)]).val = 6 := rfl

theorem nameLine_cons (u : Shift) (L : List Shift) (i x : ℤ) : nameLine (u :: L) i x = (if u.1 = i ∧ u.2.1 ≤ x ∧ x ≤ u.2.2.1 then u.2.2.2 else 0) + nameLine L i x := by
  simp only [nameLine, List.map_cons, List.sum_cons]

theorem nameLine_append (L L' : List Shift) (i x : ℤ) : nameLine (L ++ L') i x = nameLine L i x + nameLine L' i x := by
  simp only [nameLine, List.map_append, List.sum_append]

theorem unitsOf_append (L L' : List Shift) : unitsOf (L ++ L') = unitsOf L + unitsOf L' := by
  simp only [unitsOf, List.map_append, List.sum_append]

/-- **The jumps add up to the change.** -/
theorem steps_name {g : ℤ → ℤ} {e : ℤ} (i : ℤ) : ∀ (P : List Piece) (lo v : ℤ), Splits g e lo P →
    (∀ x, lo ≤ x → x ≤ e → nameLine (stepsT e i v P).val i x = g x - v) ∧ (∀ x, x < lo → nameLine (stepsT e i v P).val i x = 0) ∧ (∀ i' x, i' ≠ i → nameLine (stepsT e i v P).val i' x = 0) ∧
      (stepsT e i v P).val.length ≤ P.length ∧ (stepsT e i v P).cost ≤ P.length + 1
  | [], lo, v, h => by
    have h : e < lo := h
    refine ⟨fun x a b => by omega, fun _ _ => rfl, fun _ _ _ => rfl, le_rfl, le_rfl⟩
  | r :: P, lo, v, ⟨⟨h1, h2, h3⟩, h4, h5⟩ => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := steps_name i P (r.2.1 + 1) r.2.2 h5
    have c : (stepsT e i v (r :: P)).cost ≤ (r :: P).length + 1 := by
      simp only [stepsT, cost_bind, cost_tick, List.length_cons]; split_ifs <;> simp only [cost_pure] <;> omega
    by_cases q : r.2.2 = v
    · have ev : (stepsT e i v (r :: P)).val = (stepsT e i r.2.2 P).val := by simp only [stepsT, val_bind]; rw [if_pos q]; rfl
      rw [ev]
      refine ⟨fun x b1 b2 => ?_, fun x b => a2 x (by omega), a3, a4.trans (Nat.le_succ _), c⟩
      rcases le_or_gt x r.2.1 with d | d
      · rw [a2 x (by omega), h4 x b1 d, q, sub_self]
      · rw [a1 x (by omega) b2, q]
    · have ev : (stepsT e i v (r :: P)).val = (i, r.1, e, r.2.2 - v) :: (stepsT e i r.2.2 P).val := by simp only [stepsT, val_bind]; rw [if_neg q]; rfl
      rw [ev]
      refine ⟨fun x b1 b2 => ?_, fun x b => ?_, fun i' x b => ?_, Nat.succ_le_succ a4, c⟩ <;> rw [nameLine_cons] <;> dsimp only
      · rw [if_pos ⟨rfl, by omega, b2⟩]
        rcases le_or_gt x r.2.1 with d | d
        · rw [a2 x (by omega), h4 x b1 d, add_zero]
        · rw [a1 x (by omega) b2]; ring
      · rw [if_neg (by omega), a2 x (by omega), add_zero]
      · rw [if_neg fun z => b z.1.symm, a3 i' x b, add_zero]

/-- **`O(H)` units**: the first jump, the variation, and one for each run. -/
theorem steps_units {g : ℤ → ℤ} {e : ℤ} (i : ℤ) : ∀ (P : List Piece) (lo v : ℤ), lo ≤ e → Splits g e lo P → unitsOf (stepsT e i v P).val ≤ (g lo - v).natAbs + vary g lo e + P.length
  | [], lo, v, hl, h => by have h : e < lo := h; omega
  | r :: P, lo, v, hl, ⟨⟨h1, h2, h3⟩, h4, h5⟩ => by
    have g0 : g lo = r.2.2 := h4 lo le_rfl h2
    have head : unitsOf (stepsT e i v (r :: P)).val ≤ (g lo - v).natAbs + 1 + unitsOf (stepsT e i r.2.2 P).val := by
      simp only [stepsT, val_bind]
      split_ifs with q
      · exact Nat.le_add_left _ _
      · show unitsOf ((i, r.1, e, r.2.2 - v) :: _) ≤ _
        unfold unitsOf; rw [List.map_cons, List.sum_cons, g0]
    have tail : unitsOf (stepsT e i r.2.2 P).val ≤ vary g lo e + P.length := by
      rcases eq_or_lt_of_le h3 with q | q
      · cases P with
        | nil => exact Nat.zero_le _
        | cons s P => have := h5.1; omega
      · have ih := steps_units i P (r.2.1 + 1) r.2.2 (by omega) h5
        have gb : g r.2.1 = r.2.2 := h4 _ h2 le_rfl
        have cut : vary g lo e = vary g lo r.2.1 + ((g (r.2.1 + 1) - g r.2.1).natAbs + vary g (r.2.1 + 1) e) := by
          have sp : ∀ a b c : ℤ, a ≤ b → b ≤ c → vary g a c = vary g a b + vary g b c := fun a b c h h' => by
            unfold vary; rw [← Finset.Ico_union_Ico_eq_Ico h h', Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c)]
          rw [sp _ _ _ h2 h3, sp r.2.1 (r.2.1 + 1) e (by omega) (by omega)]
          congr 2
          unfold vary
          have : Finset.Ico r.2.1 (r.2.1 + 1) = {r.2.1} := by ext z; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
          rw [this, Finset.sum_singleton]
        rw [gb] at cut; omega
    rw [List.length_cons]; omega

/-! ### One name -/

/-- The list of the role in a table. -/
def got (G : ℤ → Option (List Shift)) (r : Role) : List Shift := (G r.id).getD []

/-- **One name along its route**: each role of the route gets the jumps in front, the others nothing. -/
theorem sendT_spec {n : ℕ} {lo hi : ℤ} (hlo : lo ≤ hi) (hn : hi - lo ≤ n) (e i : ℤ) : ∀ (R : List Role) (V : List (List Piece)) (S : Table (List Shift)) (G : ℤ → Option (List Shift)),
    Table.Is lo hi S G → (∀ r ∈ R, lo ≤ (r.id : ℤ) ∧ (r.id : ℤ) ≤ hi) → (R.map Role.id).Nodup → R.length ≤ V.length → let s := sendT e i R V S
    ∃ G', Table.Is lo hi s.val G' ∧ (∀ (k : ℕ) (r : Role), R[k]? = some r → got G' r = (stepsT e i 0 (V.getD k [])).val ++ got G r) ∧ (∀ r : Role, r.id ∉ R.map Role.id → got G' r = got G r) ∧
      s.cost ≤ ((List.range R.length).map fun k => (stepsT e i 0 (V.getD k [])).cost + (stepsT e i 0 (V.getD k [])).val.length + (2 * tableGood.1.unit n 0 + 2)).sum + 1
  | [], V, S, G, h, _, _, _ => by
    refine ⟨G, ?_, fun k r e => by simp at e, fun _ _ => rfl, ?_⟩ <;> cases V <;> simp only [sendT, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
    · exact h
    · exact h
    all_goals simp
  | r :: R, [], S, G, _, _, _, hl => by simp at hl
  | r :: R, P :: V, S, G, h, hr, nd, hl => by
    obtain ⟨b1, b2⟩ := hr r List.mem_cons_self
    obtain ⟨⟨g1, g2⟩, p⟩ := (tableGood.2 (List Shift) n lo hi hlo hn).2 S G h r.id b1 b2
    set l := (stepsT e i 0 P).val with hl'
    obtain ⟨p1, p2⟩ := p (l ++ (G r.id).getD [])
    rw [List.map_cons, List.nodup_cons] at nd
    obtain ⟨G', a1, a2, a3, a4⟩ := sendT_spec hlo hn e i R V _ _ p1 (fun r' h' => hr r' (List.mem_cons_of_mem _ h')) nd.2 (by simpa using hl)
    have ev : (sendT e i (r :: R) (P :: V) S).val = (sendT e i R V (S.put r.id (l ++ (G r.id).getD [])).val).val := by simp only [sendT, val_bind, val_appendL, g1]; rfl
    have ec : (sendT e i (r :: R) (P :: V) S).cost = 1 + ((stepsT e i 0 P).cost + ((S.get r.id).cost + ((l.length + 1) + ((S.put r.id (l ++ (G r.id).getD [])).cost + (sendT e i R V (S.put r.id (l ++ (G r.id).getD [])).val).cost)))) := by
      simp only [sendT, cost_bind, cost_tick, cost_appendL, val_appendL, g1]; rfl
    have ne : ∀ r' : Role, r'.id ≠ r.id → got (fun j => if j = (r.id : ℤ) then some (l ++ (G r.id).getD []) else G j) r' = got G r' := fun r' q => by
      unfold got; beta_reduce; rw [if_neg (by exact_mod_cast q)]
    refine ⟨G', by rw [ev]; exact a1, fun k r' q => ?_, fun r' q => ?_, ?_⟩
    · match k with
      | 0 =>
        obtain rfl : r = r' := by simpa using q
        rw [a3 r nd.1]
        show ((if (r.id : ℤ) = r.id then some (l ++ (G r.id).getD []) else G r.id)).getD [] = _
        rw [if_pos rfl]; rfl
      | k + 1 =>
        have q : R[k]? = some r' := by simpa using q
        rw [a2 k r' q, ne r' fun z => nd.1 (by rw [← z]; exact List.mem_map_of_mem (List.mem_of_getElem? q))]
        rfl
    · rw [List.map_cons, List.mem_cons, not_or] at q
      rw [a3 r' q.2, ne r' q.1]
    · rw [ec, List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      have e1 : ((List.range R.length).map ((fun k => (stepsT e i 0 ((P :: V).getD k [])).cost + (stepsT e i 0 ((P :: V).getD k [])).val.length + (2 * tableGood.1.unit n 0 + 2)) ∘ Nat.succ)) = (List.range R.length).map fun k => (stepsT e i 0 (V.getD k [])).cost + (stepsT e i 0 (V.getD k [])).val.length + (2 * tableGood.1.unit n 0 + 2) := List.map_congr_left fun k _ => rfl
      rw [e1]
      have e2 : (P :: V).getD 0 [] = P := rfl
      rw [e2, ← hl']
      omega

end RangeLIS.Curve.Ind.Tall
