import RangeLIS.Curve.KAdoptSteps

/-!
# D4, one adoption: the new families of all groups, from all sources

**Paper:** `lem:high-step`.

| text | here |
|---|---|
| "For each source follow its route"; "each family is ordered by its sources" | `sendsT_spec`: the list of a role is the concatenation over the names whose way passes it |
| "the changes at the entrance of the group" | `share_line`: the sum over the list, for one name of the role |
| "It supplies only `O(H)` unit intervals" for each incidence | `share_units` |
| (28), "the incidences of sources and groups" are counted twice: by names and by groups | `incidences` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open RangeLIS.BelowHalf.Store (Table Splits tableGood)
open RangeLIS.Curve.Net (Role)

variable {A : Maker}

/-- What the name `i` with the changes `V` along its roles `R` gives to the role `r`. -/
def part (e i : ℤ) (R : List Role) (V : List (List Piece)) (r : Role) : List Shift :=
  if r.id ∈ R.map Role.id then (stepsT e i 0 (V.getD ((R.map Role.id).idxOf r.id) [])).val else []

/-- What all names `I` give to the role `r`. -/
def share (F : Flank A) (W : ℤ → List (List Piece)) (I : List ℤ) (r : Role) : List Shift := I.flatMap fun i => part F.J.e i (F.way i).roles (W i) r

/-- The steps of one name in `sendT`. -/
def toll (n : ℕ) (e i : ℤ) (R : List Role) (V : List (List Piece)) : ℕ :=
  ((List.range R.length).map fun k => (stepsT e i 0 (V.getD k [])).cost + (stepsT e i 0 (V.getD k [])).val.length + (2 * tableGood.1.unit n 0 + 2)).sum + 1

theorem sendT_part {n : ℕ} {lo hi : ℤ} (hlo : lo ≤ hi) (hn : hi - lo ≤ n) (e i : ℤ) {R : List Role} {V : List (List Piece)} {S : Table (List Shift)} {G : ℤ → Option (List Shift)} (h : Table.Is lo hi S G)
    (hr : ∀ r ∈ R, lo ≤ (r.id : ℤ) ∧ (r.id : ℤ) ≤ hi) (nd : (R.map Role.id).Nodup) (hl : R.length ≤ V.length) :
    ∃ G', Table.Is lo hi (sendT e i R V S).val G' ∧ (∀ r, got G' r = part e i R V r ++ got G r) ∧ (sendT e i R V S).cost ≤ toll n e i R V := by
  obtain ⟨G', a1, a2, a3, a4⟩ := sendT_spec hlo hn e i R V S G h hr nd hl
  refine ⟨G', a1, fun r => ?_, a4⟩
  unfold part
  split_ifs with q
  · have hk := List.idxOf_lt_length_of_mem q
    set k := (R.map Role.id).idxOf r.id with hk'
    have hk2 : k < R.length := by rwa [List.length_map] at hk
    have e1 : R[k].id = r.id := by
      have : (R.map Role.id)[k] = r.id := List.getElem_idxOf hk
      rwa [List.getElem_map] at this
    have := a2 k R[k] (List.getElem?_eq_getElem hk2)
    unfold got at this ⊢
    rwa [e1] at this
  · rw [a3 r q]; rfl

/-- **All names.** -/
theorem sendsT_spec {F : Flank A} {n : ℕ} {lo hi : ℤ} (hlo : lo ≤ hi) (hn : hi - lo ≤ n) (W : ℤ → List (List Piece)) {S : Table (List Shift)} {G : ℤ → Option (List Shift)} (h : Table.Is lo hi S G) : ∀ I : List ℤ,
    (∀ i ∈ I, (∀ r ∈ (F.way i).roles, lo ≤ (r.id : ℤ) ∧ (r.id : ℤ) ≤ hi) ∧ ((F.way i).roles.map Role.id).Nodup ∧ (F.way i).roles.length ≤ (W i).length) → let s := F.sendsT (I.map fun i => (i, W i)) S
    ∃ G', Table.Is lo hi s.val G' ∧ (∀ r, got G' r = share F W I r ++ got G r) ∧ s.cost ≤ (I.map fun i => toll n F.J.e i (F.way i).roles (W i) + 1).sum + 1
  | [], _ => ⟨G, h, fun _ => rfl, le_rfl⟩
  | i :: I, hI => by
    obtain ⟨G₁, a1, a2, a3⟩ := sendsT_spec hlo hn W h I fun i hi => hI i (List.mem_cons_of_mem _ hi)
    obtain ⟨h1, h2, h3⟩ := hI i List.mem_cons_self
    obtain ⟨G₂, b1, b2, b3⟩ := sendT_part hlo hn F.J.e i a1 h1 h2 h3
    have ev : (F.sendsT ((i :: I).map fun i => (i, W i)) S).val = (sendT F.J.e i (F.way i).roles (W i) (F.sendsT (I.map fun i => (i, W i)) S).val).val := rfl
    have ec : (F.sendsT ((i :: I).map fun i => (i, W i)) S).cost = 1 + ((F.sendsT (I.map fun i => (i, W i)) S).cost + (sendT F.J.e i (F.way i).roles (W i) (F.sendsT (I.map fun i => (i, W i)) S).val).cost) := rfl
    refine ⟨G₂, by rw [ev]; exact b1, fun r => ?_, ?_⟩
    · rw [b2, a2, ← List.append_assoc]; rfl
    · rw [ec, List.map_cons, List.sum_cons]; omega

/-! ### One role -/

/-- What is known of the changes of the names along their routes. -/
structure Sent (F : Flank A) (g : ℤ → ℤ → ℤ → ℤ) (H : ℕ) (W : ℤ → List (List Piece)) (i : ℤ) : Prop where
  roles : (F.way i).roles = F.net.route i ∧ ((F.net.route i).map Role.id).Nodup
  length : (W i).length = (F.net.route i).length + 1
  low : (F.at_ i).2 ≤ F.J.e
  /-- `g c i x`: the change at the cut `c` -/
  runs : ∀ (j : ℕ) (r : Role), (F.net.route i)[j]? = some r → Splits (g r.x i) F.J.e (F.at_ i).2 ((W i).getD j []) ∧ ((W i).getD j []).length ≤ 2 * H + 1
  zero : ∀ c, g c i (F.at_ i).2 = 0
  vary : ∀ r ∈ F.net.route i, vary (g r.x i) (F.at_ i).2 F.J.e ≤ 2 * H

variable {F : Flank A} {g : ℤ → ℤ → ℤ → ℤ} {H : ℕ} {W : ℤ → List (List Piece)}

/-- A name off the role gives nothing, a name on the role its jumps. -/
theorem Sent.part {i : ℤ} (h : Sent F g H W i) {r : Role} : (r ∈ F.net.route i → (∀ x, (F.at_ i).2 ≤ x → x ≤ F.J.e → nameLine (part F.J.e i (F.way i).roles (W i) r) i x = g r.x i x) ∧ unitsOf (part F.J.e i (F.way i).roles (W i) r) ≤ 4 * H + 1) ∧
    ∀ i' x, i' ≠ i → nameLine (Tall.part F.J.e i (F.way i).roles (W i) r) i' x = 0 := by
  unfold Tall.part
  rw [h.roles.1]
  refine ⟨fun hr => ?_, fun i' x ne => ?_⟩
  · rw [if_pos (List.mem_map_of_mem hr)]
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    have e : ((F.net.route i).map Role.id).idxOf (F.net.route i)[j].id = j := by
      have hj' : j < ((F.net.route i).map Role.id).length := by rwa [List.length_map]
      have := h.roles.2.idxOf_getElem j hj'
      rwa [List.getElem_map] at this
    rw [e]
    obtain ⟨s, l⟩ := h.runs j _ (List.getElem?_eq_getElem hj)
    obtain ⟨a, -⟩ := steps_name i _ _ 0 s
    have u := steps_units i _ _ 0 h.low s
    have v := h.vary _ hr
    rw [h.zero] at u
    exact ⟨fun x h1 h2 => (a x h1 h2).trans (sub_zero _), by simp only [sub_zero, Int.natAbs_zero] at u; omega⟩
  · split_ifs with q
    · have hk := List.idxOf_lt_length_of_mem q
      rw [List.length_map] at hk
      obtain ⟨s, -⟩ := h.runs _ _ (List.getElem?_eq_getElem hk)
      exact (steps_name i _ _ 0 s).2.2.1 i' x ne
    · rfl

/-- **The list of a role is the change at its entrance.** -/
theorem share_line {r : Role} {i x : ℤ} : ∀ I : List ℤ, I.Nodup → (∀ i ∈ I, Sent F g H W i) → i ∈ I → r ∈ F.net.route i → (F.at_ i).2 ≤ x → x ≤ F.J.e → nameLine (share F W I r) i x = g r.x i x
  | j :: I, nd, h, hi, hr, h1, h2 => by
    have off : ∀ I : List ℤ, (∀ i ∈ I, Sent F g H W i) → i ∉ I → nameLine (share F W I r) i x = 0 := fun I => by
      induction I with
      | nil => exact fun _ _ => rfl
      | cons k I ih =>
        intro h q
        rw [List.mem_cons, not_or] at q
        show nameLine (_ ++ share F W I r) i x = 0
        rw [nameLine_append, (h k List.mem_cons_self).part.2 i x q.1, ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) q.2, add_zero]
    rw [List.nodup_cons] at nd
    show nameLine (_ ++ share F W I r) i x = _
    rw [nameLine_append]
    rcases List.mem_cons.1 hi with rfl | hi
    · rw [((h i List.mem_cons_self).part.1 hr).1 x h1 h2, off I (fun i hi => h i (List.mem_cons_of_mem _ hi)) nd.1, add_zero]
    · rw [(h j List.mem_cons_self).part.2 i x fun z => nd.1 (z ▸ hi), zero_add]
      exact share_line I nd.2 (fun i hi => h i (List.mem_cons_of_mem _ hi)) hi hr h1 h2

open Classical in
/-- **`O(H)` units for each incidence.** -/
theorem share_units {r : Role} : ∀ I : List ℤ, (∀ i ∈ I, r.id ∈ (F.net.route i).map Role.id → r ∈ F.net.route i) → (∀ i ∈ I, Sent F g H W i) → unitsOf (share F W I r) ≤ (I.countP fun i => decide (r ∈ F.net.route i)) * (4 * H + 1)
  | [], _, _ => Nat.zero_le _
  | i :: I, hm, h => by
    have ih := share_units I (fun i hi => hm i (List.mem_cons_of_mem _ hi)) fun i hi => h i (List.mem_cons_of_mem _ hi)
    have hi := h i List.mem_cons_self
    show unitsOf (Tall.part F.J.e i (F.way i).roles (W i) r ++ share F W I r) ≤ _
    rw [unitsOf_append, List.countP_cons]
    by_cases q : r ∈ F.net.route i
    · have := (hi.part.1 q).2
      rw [if_pos (by simpa using q), add_mul, one_mul]; omega
    · have e : Tall.part F.J.e i (F.way i).roles (W i) r = [] := by unfold Tall.part; rw [hi.roles.1, if_neg fun z => q (hm i List.mem_cons_self z)]
      rw [if_neg (by simpa using q), e, add_zero]; exact (Nat.zero_add _).trans_le ih

/-! ### The two ways to count -/

open Classical in
/-- **(28)**: the incidences by groups and by names. -/
theorem incidences {roles : List Role} {route : ℤ → List Role} (nr : roles.Nodup) : ∀ I : List ℤ, (∀ i ∈ I, (route i).Nodup ∧ ∀ r ∈ route i, r ∈ roles) →
    (roles.map fun r => I.countP fun i => decide (r ∈ route i)).sum = (I.map fun i => (route i).length).sum
  | [], _ => by simp
  | i :: I, h => by
    have ih := incidences nr I fun i hi => h i (List.mem_cons_of_mem _ hi)
    obtain ⟨h1, h2⟩ := h i List.mem_cons_self
    have e : (roles.map fun r => if decide (r ∈ route i) = true then 1 else 0).sum = (route i).length := by
      have c : ∀ L : List Role, (L.map fun r => if decide (r ∈ route i) = true then 1 else 0).sum = (L.filter fun r => decide (r ∈ route i)).length := fun L => by
        induction L with
        | nil => rfl
        | cons a L ih => rw [List.map_cons, List.sum_cons, ih, List.filter_cons]; split_ifs <;> [(rw [List.length_cons]; omega); omega]
      rw [c]
      refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup (nr.filter _) h1).2 fun r => ?_)
      simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun z => z.2, fun z => ⟨h2 r z, z⟩⟩
    simp only [List.countP_cons, List.map_cons, List.sum_cons]
    rw [List.sum_map_add, ih]
    simp only [decide_eq_true_eq] at e ⊢
    rw [e, Nat.add_comm]

end RangeLIS.Curve.Ind.Tall
