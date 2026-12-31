import RangeLIS.Curve.USFamily
import RangeLIS.Curve.IClaims

/-!
# The changes of a family at one term: the lists

**Paper:** `lem:joint`, `lem:layer-solvers`.

`localT` gives the intervals of `localOf` for the names in question; `unitsByT` gives them name by name as signed unit intervals, "`u_i` signed unit interval changes to the individual input `i`" (R5).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps
open RangeLIS.BelowHalf (Dual.sign)
open RangeLIS.BelowHalf.Store (Table TableGood)
open RangeLIS.Curve.Ind (unitsOf)
open DynLIS.CubeOuter (Price)

variable {n κ : ℕ} {n₀ n₁ r₁ r₂ : ℤ} {lo : ℤ → ℤ}

/-! ### The intervals of one term -/

theorem unitsOf_cons (u : Shift) (L : List Shift) : unitsOf (u :: L) = u.2.2.2.natAbs + 1 + unitsOf L := by simp only [unitsOf, List.map_cons, List.sum_cons]

theorem length_units (L : List Shift) : L.length ≤ unitsOf L := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons u L ih => rw [unitsOf_cons, List.length_cons]; omega

theorem localize_units (l : ℤ) (u : Shift) : unitsOf (localize r₁ r₂ l u).toList ≤ u.2.2.2.natAbs + 1 ∧ ∀ v ∈ (localize r₁ r₂ l u).toList, v.1 = u.1 := by
  unfold localize
  split_ifs <;> simp [unitsOf]

/-- The changes of the names `n₀ … n₁`. -/
def named (n₀ n₁ : ℤ) (L : List Shift) : List Shift := L.filter fun u => decide (n₀ ≤ u.1 ∧ u.1 ≤ n₁)

theorem localT_spec {low : ℤ → Steps ℤ} (hl : ∀ i, n₀ ≤ i → i ≤ n₁ → (low i).val = lo i ∧ (low i).cost ≤ κ) (L : List Shift) :
    (localT low r₁ r₂ n₀ n₁ L).val = localOf lo r₁ r₂ (named n₀ n₁ L) ∧ (localT low r₁ r₂ n₀ n₁ L).cost ≤ (κ + 1) * L.length + 1 ∧
      unitsOf (localOf lo r₁ r₂ (named n₀ n₁ L)) ≤ unitsOf L ∧ ∀ v ∈ localOf lo r₁ r₂ (named n₀ n₁ L), n₀ ≤ v.1 ∧ v.1 ≤ n₁ := by
  induction L with
  | nil => exact ⟨rfl, by simp [localT], le_rfl, fun v hv => absurd hv List.not_mem_nil⟩
  | cons u L ih =>
    obtain ⟨a1, a2, a3, a4⟩ := ih
    rw [unitsOf_cons, List.length_cons]
    by_cases c : n₀ ≤ u.1 ∧ u.1 ≤ n₁
    · obtain ⟨l1, l2⟩ := hl u.1 c.1 c.2
      have e : localOf lo r₁ r₂ (named n₀ n₁ (u :: L)) = (localize r₁ r₂ (lo u.1) u).toList ++ localOf lo r₁ r₂ (named n₀ n₁ L) := by
        unfold named; rw [List.filter_cons_of_pos (by simpa using c)]; rfl
      obtain ⟨b1, b2⟩ := localize_units (r₁ := r₁) (r₂ := r₂) (lo u.1) u
      refine ⟨?_, ?_, ?_, fun v hv => ?_⟩
      · simp only [localT, val_bind, if_pos c, l1, val_pure, a1, e]
        cases localize r₁ r₂ (lo u.1) u <;> rfl
      · simp only [localT, cost_bind, cost_tick, if_pos c, cost_pure]
        have : (κ + 1) * (L.length + 1) = (κ + 1) * L.length + κ + 1 := by ring
        omega
      · rw [e]
        have : ∀ A B : List Shift, unitsOf (A ++ B) = unitsOf A + unitsOf B := fun A B => by simp only [unitsOf, List.map_append, List.sum_append]
        rw [this]; omega
      · rw [e] at hv
        rcases List.mem_append.1 hv with hv | hv
        · rw [b2 v hv]; exact c
        · exact a4 v hv
    · have e : named n₀ n₁ (u :: L) = named n₀ n₁ L := by unfold named; rw [List.filter_cons_of_neg (by simpa using c)]
      rw [e]
      refine ⟨?_, ?_, by omega, a4⟩
      · simp only [localT, val_bind, if_neg c, val_pure, a1]
      · simp only [localT, cost_bind, cost_tick, if_neg c, cost_pure]
        have : (κ + 1) * (L.length + 1) = (κ + 1) * L.length + κ + 1 := by ring
        omega

/-- Other names do not matter. -/
theorem named_line {i : ℤ} (hi : n₀ ≤ i ∧ i ≤ n₁) (x : ℤ) (L : List Shift) : nameLine (localOf lo r₁ r₂ (named n₀ n₁ L)) i x = nameLine (localOf lo r₁ r₂ L) i x := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    have app : ∀ A B : List Shift, nameLine (A ++ B) i x = nameLine A i x + nameLine B i x := fun A B => by simp only [nameLine, List.map_append, List.sum_append]
    have e : ∀ v (M : List Shift), localOf lo r₁ r₂ (v :: M) = (localize r₁ r₂ (lo v.1) v).toList ++ localOf lo r₁ r₂ M := fun _ _ => rfl
    by_cases c : n₀ ≤ u.1 ∧ u.1 ≤ n₁
    · have e' : named n₀ n₁ (u :: L) = u :: named n₀ n₁ L := by unfold named; rw [List.filter_cons_of_pos (by simpa using c)]
      rw [e', e, e, app, app, ih]
    · have e' : named n₀ n₁ (u :: L) = named n₀ n₁ L := by unfold named; rw [List.filter_cons_of_neg (by simpa using c)]
      rw [e', e, app, ih, nameLine_none x (localize r₁ r₂ (lo u.1) u).toList fun w hw k => ?_, zero_add]
      rw [(localize_units (lo u.1) u).2 w hw] at k
      exact c (k ▸ hi)

/-! ### Name by name -/

theorem sum_bump (g : ℤ → ℕ) (a : ℤ) (c : ℕ) : ∀ N : List ℤ, N.Nodup → (N.map fun i => g i + if i = a then c else 0).sum ≤ (N.map g).sum + if a ∈ N then c else 0
  | [], _ => by simp
  | i :: N, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    have := sum_bump g a c N h2
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    by_cases e : i = a
    · subst e
      rw [if_neg h1] at this
      simp only [if_true, true_or]; omega
    · have e' : ¬ a = i := fun k => e k.symm
      simp only [if_neg e, e', false_or]; omega

/-- What the table knows of the list `L`. -/
structure TabIs (n₀ n₁ : ℤ) (L : List Shift) (T : Table (List (Bool × ℤ × ℤ))) (N : List ℤ) (F : ℤ → Option (List (Bool × ℤ × ℤ))) : Prop where
  tab : Table.Is n₀ n₁ T F
  once : N.Nodup
  mem : ∀ i, i ∈ N ↔ F i ≠ none
  inside : ∀ i ∈ N, n₀ ≤ i ∧ i ≤ n₁
  sum : ∀ i x, total ((F i).getD []) x = nameLine L i x
  few : (N.map fun i => ((F i).getD []).length + 1).sum ≤ unitsOf L ∧ N.length ≤ L.length

theorem unitTabT_spec {P : Price} (hP : TableGood Table.Is P) (h0 : n₀ ≤ n₁) (hn : n₁ - n₀ ≤ n) (L : List Shift) (hL : ∀ v ∈ L, n₀ ≤ v.1 ∧ v.1 ≤ n₁) :
    (∃ F, TabIs n₀ n₁ L (unitTabT n₀ n₁ L).val.1 (unitTabT n₀ n₁ L).val.2 F) ∧ (unitTabT n₀ n₁ L).cost ≤ (2 * P.unit n 0 + 1) * unitsOf L + P.unit n 0 := by
  obtain ⟨g0, g⟩ := hP (List (Bool × ℤ × ℤ)) n n₀ n₁ h0 hn
  induction L with
  | nil => exact ⟨⟨_, g0.1, List.nodup_nil, fun i => by simp [unitTabT], fun i hi => absurd hi List.not_mem_nil, fun _ _ => rfl, by simp [unitTabT]⟩, by simp only [unitTabT, cost_bind, cost_pure]; have := g0.2; omega⟩
  | cons u L ih =>
    obtain ⟨⟨F, k⟩, c⟩ := ih fun v hv => hL v (List.mem_cons_of_mem _ hv)
    obtain ⟨u1, u2⟩ := hL u List.mem_cons_self
    obtain ⟨⟨t1, t2⟩, t3⟩ := g _ F k.tab u.1 u1 u2
    set R := (unitTabT n₀ n₁ L).val with eR
    have c1 := copiesT_spec (decide (0 < u.2.2.2), u.2.1, u.2.2.1) ((F u.1).getD []) u.2.2.2.natAbs
    set v := List.replicate u.2.2.2.natAbs (decide (0 < u.2.2.2), u.2.1, u.2.2.1) ++ (F u.1).getD [] with ev
    obtain ⟨t4, t5⟩ := t3 v
    have e : (unitTabT n₀ n₁ (u :: L)).val = ((R.1.put u.1 v).val, match F u.1 with | none => u.1 :: R.2 | some _ => R.2) := by
      simp only [unitTabT, val_bind, val_pure, ← eR, t1, c1.1]
      cases F u.1 <;> rfl
    have ec : (unitTabT n₀ n₁ (u :: L)).cost ≤ (2 * P.unit n 0 + 1) * unitsOf (u :: L) + P.unit n 0 := by
      simp only [unitTabT, cost_bind, cost_pure, ← eR, t1, c1.1, c1.2, unitsOf_cons]
      have : (2 * P.unit n 0 + 1) * (u.2.2.2.natAbs + 1 + unitsOf L) = (2 * P.unit n 0 + 1) * unitsOf L + 2 * P.unit n 0 * (u.2.2.2.natAbs + 1) + (u.2.2.2.natAbs + 1) := by ring
      have : 2 * P.unit n 0 ≤ 2 * P.unit n 0 * (u.2.2.2.natAbs + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    have sg : (u.2.2.2.natAbs : ℤ) * Dual.sign (decide (0 < u.2.2.2)) = u.2.2.2 := by
      unfold Dual.sign
      by_cases h : 0 < u.2.2.2
      · simp only [decide_eq_true h, if_true]; omega
      · simp only [decide_eq_false h, Bool.false_eq_true, if_false]; omega
    have tot : ∀ i x, total ((if i = u.1 then some v else F i).getD []) x = nameLine (u :: L) i x := fun i x => by
      rw [nameLine_cons]
      by_cases h : i = u.1
      · subst h
        rw [if_pos rfl, Option.getD_some, ev, total_append, total_replicate, k.sum]
        simp only [oneShift, true_and, sg]
      · have : ¬ u.1 = i := fun a => h a.symm
        rw [if_neg h, k.sum]; simp [oneShift, this]
    have len : ∀ i, ((if i = u.1 then some v else F i).getD []).length + 1 = ((F i).getD []).length + 1 + if i = u.1 then u.2.2.2.natAbs else 0 := fun i => by
      by_cases h : i = u.1
      · subst h; simp only [if_true, Option.getD_some, ev, List.length_append, List.length_replicate]; omega
      · simp only [if_neg h, add_zero]
    have b := sum_bump (fun i => ((F i).getD []).length + 1) u.1 u.2.2.2.natAbs R.2 k.once
    refine ⟨⟨fun i => if i = u.1 then some v else F i, ?_⟩, ec⟩
    rw [e]
    cases hF : F u.1 with
    | none =>
      have nin : u.1 ∉ R.2 := fun h => (k.mem _).1 h hF
      rw [if_neg nin] at b
      refine ⟨t4, List.nodup_cons.2 ⟨nin, k.once⟩, fun i => ?_, fun i hi => ?_, tot, ?_, ?_⟩
      · rw [List.mem_cons, k.mem]
        by_cases h : i = u.1
        · simp [h]
        · simp [h]
      · rcases List.mem_cons.1 hi with rfl | hi
        · exact ⟨u1, u2⟩
        · exact k.inside i hi
      · simp only [len, List.map_cons, List.sum_cons, if_true, unitsOf_cons, hF, Option.getD_none, List.length_nil]
        have := k.few.1; omega
      · simp only [List.length_cons]; have := k.few.2; omega
    | some w =>
      have yin : u.1 ∈ R.2 := (k.mem _).2 (by rw [hF]; exact Option.some_ne_none _)
      rw [if_pos yin] at b
      refine ⟨t4, k.once, fun i => ?_, k.inside, tot, ?_, ?_⟩
      · by_cases h : i = u.1
        · subst h; simp [yin]
        · rw [if_neg h]; exact k.mem i
      · simp only [len, unitsOf_cons]; have := k.few.1; omega
      · have := k.few.2; simp only [List.length_cons]; omega

/-- **The unit intervals of the affected names**, as `ReweighGood` asks for them. -/
theorem unitsByT_spec {P : Price} (hP : TableGood Table.Is P) (h0 : n₀ ≤ n₁) (hn : n₁ - n₀ ≤ n) (L : List Shift) (hL : ∀ v ∈ L, n₀ ≤ v.1 ∧ v.1 ≤ n₁) : let U := (unitsByT n₀ n₁ L).val
    U.Pairwise (fun u v => u.1 ≠ v.1) ∧ (∀ u ∈ U, (n₀ ≤ u.1 ∧ u.1 ≤ n₁) ∧ ∀ x, total u.2 x = nameLine L u.1 x) ∧ (∀ i, (∀ u ∈ U, u.1 ≠ i) → ∀ x, nameLine L i x = 0) ∧
      (U.map fun u => u.2.length + 1).sum ≤ unitsOf L ∧ (unitsByT n₀ n₁ L).cost ≤ (3 * P.unit n 0 + 2) * (unitsOf L + 1) := by
  obtain ⟨⟨F, k⟩, c⟩ := unitTabT_spec hP h0 hn L hL
  obtain ⟨-, g⟩ := hP (List (Bool × ℤ × ℤ)) n n₀ n₁ h0 hn
  set R := (unitTabT n₀ n₁ L).val with eR
  have go : ∀ N : List ℤ, (∀ i ∈ N, n₀ ≤ i ∧ i ≤ n₁) → (unitsByT.go R.1 N).val = N.map (fun i => (i, (F i).getD [])) ∧ (unitsByT.go R.1 N).cost ≤ (P.unit n 0 + 1) * N.length + 1 := fun N => by
    induction N with
    | nil => exact fun _ => ⟨rfl, by simp [unitsByT.go]⟩
    | cons i N ih =>
      intro h
      obtain ⟨a1, a2⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
      obtain ⟨⟨b1, b2⟩, -⟩ := g _ F k.tab i (h i List.mem_cons_self).1 (h i List.mem_cons_self).2
      refine ⟨by simp only [unitsByT.go, val_bind, val_pure, a1, b1, List.map_cons], ?_⟩
      simp only [unitsByT.go, cost_bind, cost_tick, cost_pure, List.length_cons]
      have : (P.unit n 0 + 1) * (N.length + 1) = (P.unit n 0 + 1) * N.length + P.unit n 0 + 1 := by ring
      omega
  obtain ⟨a1, a2⟩ := go R.2 k.inside
  have e : (unitsByT n₀ n₁ L).val = R.2.map fun i => (i, (F i).getD []) := by simp only [unitsByT, val_bind, ← eR, a1]
  have ec : (unitsByT n₀ n₁ L).cost = (unitTabT n₀ n₁ L).cost + (unitsByT.go R.1 R.2).cost := by simp only [unitsByT, cost_bind, ← eR]
  intro U
  have eU : U = R.2.map fun i => (i, (F i).getD []) := e
  refine ⟨?_, fun u hu => ?_, fun i hi x => ?_, ?_, ?_⟩
  · rw [eU, List.pairwise_map]; exact k.once
  · rw [eU] at hu
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
    exact ⟨k.inside i hi, fun x => k.sum i x⟩
  · rw [← k.sum i x]
    have : F i = none := by
      by_contra h
      exact hi (i, (F i).getD []) (by rw [eU]; exact List.mem_map.2 ⟨i, (k.mem i).2 h, rfl⟩) rfl
    rw [this]; rfl
  · rw [eU, List.map_map]; exact k.few.1
  · rw [ec]
    have := k.few.2.trans (length_units L)
    have := Nat.mul_le_mul_left (P.unit n 0 + 1) this
    have : (3 * P.unit n 0 + 2) * (unitsOf L + 1) = (2 * P.unit n 0 + 1) * unitsOf L + (P.unit n 0 + 1) * unitsOf L + 3 * P.unit n 0 + 2 := by ring
    omega

end RangeLIS.Curve.Quest
