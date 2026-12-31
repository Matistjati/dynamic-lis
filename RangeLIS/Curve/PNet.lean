import RangeLIS.Curve.PNest

/-!
# The roles of a layer — routes, numbers, events

**Paper:** `lem:sources`.

`netGood`: the laws of P6 (`QRole.lean`).  `rolesFew`: "The total number of roles is `O(g+r)`".  `rolesEvents`: every depth has its events once.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open RangeLIS.PaperText.Below
open RangeLIS.Curve.Net (Role Visit Linked)
open Steps

/-! ### Lists -/

theorem Linked.append : ∀ {L L' : List Role} {c z z' : ℤ}, Linked c L z → Linked z L' z' → Linked c (L ++ L') z'
  | [], _, _, _, _, h, h' => by cases h; exact h'
  | _ :: _, _, _, _, _, h, h' => ⟨h.1, Linked.append h.2 h'⟩

theorem linked_groups {cut a : ℕ → ℤ} {n₁ : ℤ} {id : ℕ → ℕ} : ∀ (m s : ℕ), (∀ k < s + m, cut k ≤ cut (k + 1)) → Linked (cut s) ((List.range' s m).map (roleOf cut a n₁ id)) (cut (s + m))
  | 0, _, _ => rfl
  | m + 1, s, h => by
    rw [List.range'_succ, List.map_cons]
    refine ⟨⟨rfl, h s (by omega)⟩, ?_⟩
    have := linked_groups (cut := cut) (a := a) (n₁ := n₁) (id := id) m (s + 1) fun k hk => h k (by omega)
    rwa [show s + 1 + m = s + (m + 1) by omega] at this

/-- Of disjoint slabs only one contains a slot. -/
theorem sum_one {u v : ℕ → ℤ} {f : ℕ → ℕ} {M n : ℕ} {c : ℤ} (hd : ∀ k k', k < k' → k' < n → v k ≤ u k') (hf : ∀ k < n, f k ≤ M) (hz : ∀ k < n, f k ≠ 0 → u k < c ∧ c ≤ v k) : ∑ k ∈ Finset.range n, f k ≤ M := by
  by_cases h : ∃ k < n, f k ≠ 0
  · obtain ⟨k, hk, h0⟩ := h
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hk)]
    · exact hf k hk
    · intro k' hk' hne
      by_contra h1
      have a := hz k hk h0
      have b := hz k' (Finset.mem_range.1 hk') h1
      rcases Nat.lt_or_gt_of_ne hne with q | q
      · have := hd k' k q hk; omega
      · have := hd k k' q (Finset.mem_range.1 hk'); omega
  · rw [Finset.sum_eq_zero fun k hk => by by_contra h1; exact h ⟨k, Finset.mem_range.1 hk, h1⟩]; exact Nat.zero_le _

theorem startOf_eq {g : ℕ} {a : ℕ → ℤ} {i : ℤ} {k : ℕ} (hk : k ≤ g) (h1 : a k ≤ i) (h2 : ∀ k' < k, i < a k') : startOf g a i = k := by
  have : (List.range (g + 1)).find? (fun k => decide (a k ≤ i)) = some k := by
    rw [List.find?_range_eq_some]
    exact ⟨decide_eq_true h1, List.mem_range.2 (by omega), fun j hj => by simpa using h2 j hj⟩
  unfold startOf; rw [this]; rfl

namespace Nest

variable {W : Field} {F : ℕ} {w y lo hi : ℤ}

theorem Tight.width_le {h : ℕ} {N : Nest h} (hN : N.Tight F) : N.width ≤ F := by
  cases N with
  | zero => exact Nat.zero_le _
  | row => exact (Nat.le_succ _).trans hN.1

theorem Cuts.apart {g : ℕ} {cut a : ℕ → ℤ} {n₁ : ℤ} (h : Cuts W w g cut a n₁) (k k' : ℕ) (h1 : k < k') (h2 : k' < g + 1) : cut k ≤ west w cut k' := by
  cases k' with
  | zero => omega
  | succ k' => exact up_all (c := cut) h.cuts (Nat.le_of_lt_succ h1) (by omega)

theorem mem_roles_row {h g : ℕ} {w' : ℤ} {cut a : ℕ → ℤ} {n₁ : ℤ} {id : ℕ → ℕ} {kid : ℕ → Nest h} {r : Role} :
    r ∈ (row w' g cut a n₁ id kid).roles ↔ (∃ k < g, r = roleOf cut a n₁ id k) ∨ ∃ k ≤ g, r ∈ (kid k).roles := by
  rw [roles, List.mem_append, List.mem_map, List.mem_flatMap]
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, h⟩)
    · exact Or.inl ⟨k, List.mem_range.1 hk, rfl⟩
    · exact Or.inr ⟨k, Nat.lt_succ_iff.1 (List.mem_range.1 hk), h⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, h⟩)
    · exact Or.inl ⟨k, List.mem_range.2 hk, rfl⟩
    · exact Or.inr ⟨k, List.mem_range.2 (Nat.lt_succ_of_le hk), h⟩

/-- The roles of a node lie in its slab and have names of the node only. -/
theorem Ok.role : ∀ {h : ℕ} {N : Nest h} {w y lo hi : ℤ}, N.Ok W w y lo hi → ∀ r ∈ N.roles, (w ≤ r.x ∧ r.x ≤ r.y ∧ r.y ≤ y) ∧ lo ≤ r.p ∧ r.q ≤ hi
  | _, zero, _, _, _, _, _, r, hr => by simp [roles] at hr
  | _, row w' g cut a n₁ id kid, w, y, lo, hi, h, r, hr => by
    have cs := h.cuts
    obtain ⟨⟨-, rfl, rfl, rfl, -⟩, h3, h4⟩ := h
    rcases mem_roles_row.1 hr with ⟨k, hk, rfl⟩ | ⟨k, hk, hr⟩
    · exact ⟨⟨cs.first.trans (up_all (c := cut) cs.cuts (Nat.zero_le k) hk.le), cs.cuts k hk, up_all (c := cut) cs.cuts hk le_rfl⟩, down_all (a := a) cs.names hk.le le_rfl, le_rfl⟩
    · obtain ⟨⟨b1, b2, b3⟩, b4, b5⟩ := Ok.role (h4 k hk) r hr
      exact ⟨⟨(west_ge cs.first cs.cuts hk).trans b1, b2, b3.trans (up_all (c := cut) cs.cuts hk le_rfl)⟩, (down_all (a := a) cs.names hk le_rfl).trans b4, b5.trans (top_le cs.names cs.last hk)⟩

/-- Every role has at least one slot. -/
theorem Ok.solid : ∀ {h : ℕ} {N : Nest h} {w y lo hi : ℤ}, N.Ok W w y lo hi → ∀ r ∈ N.roles, r.x < r.y
  | _, zero, _, _, _, _, _, r, hr => by simp [roles] at hr
  | _, row w' g cut a n₁ id kid, w, y, lo, hi, h, r, hr => by
    rcases mem_roles_row.1 hr with ⟨k, hk, rfl⟩ | ⟨k, hk, hr⟩
    · exact (h.2.1 k hk).1
    · exact Ok.solid (h.2.2 k hk) r hr

/-- **The route of a source**: "first its bottom suffix and then, at each level, the whole later siblings". -/
theorem Ok.linked : ∀ {h : ℕ} {N : Nest h} {w y lo hi : ℤ}, N.Ok W w y lo hi → ∀ i, lo ≤ i → i ≤ hi → Linked (W.p i).1 (N.route i) y
  | _, zero, _, _, _, _, h, i, h1, h2 => by
    obtain ⟨-, a2, a3⟩ := h
    have e : i = _ := le_antisymm (h2.trans a2) h1
    rw [e]; exact a3 (le_antisymm (h1.trans h2) a2)
  | _, row w' g cut a n₁ id kid, w, y, lo, hi, h, i, h1, h2 => by
    have cs := h.cuts
    obtain ⟨⟨-, rfl, rfl, rfl, -⟩, h3, h4⟩ := h
    obtain ⟨k, hk, a1, a2, a3⟩ := start_exists cs.names h1 h2
    rw [route, startOf_eq hk a1 a3]
    refine Linked.append (Ok.linked (h4 k hk) i a1 a2) ?_
    have := linked_groups (cut := cut) (a := a) (n₁ := n₁) (id := id) (g - k) k fun k' hk' => cs.cuts k' (by omega)
    rwa [Nat.add_sub_cancel' hk] at this

/-- **Every role has a contiguous list of names traversing it.** -/
theorem Ok.whole : ∀ {h : ℕ} {N : Nest h} {w y lo hi : ℤ}, N.Ok W w y lo hi → ∀ i, lo ≤ i → i ≤ hi → ∀ r, r ∈ N.route i ↔ r ∈ N.roles ∧ r.p ≤ i ∧ i ≤ r.q
  | _, zero, _, _, _, _, _, i, _, _, r => by simp [roles, route]
  | _, row w' g cut a n₁ id kid, w, y, lo, hi, h, i, h1, h2, r => by
    have cs := h.cuts
    obtain ⟨⟨-, rfl, rfl, rfl, -⟩, h3, h4⟩ := h
    obtain ⟨k, hk, a1, a2, a3⟩ := start_exists cs.names h1 h2
    rw [route, startOf_eq hk a1 a3, List.mem_append, List.mem_map, mem_roles_row, Ok.whole (h4 k hk) i a1 a2 r]
    constructor
    · rintro (⟨hr, h5⟩ | ⟨k', hk', rfl⟩)
      · exact ⟨Or.inr ⟨k, hk, hr⟩, h5⟩
      · obtain ⟨b1, b2⟩ := List.mem_range'_1.1 hk'
        exact ⟨Or.inl ⟨k', by omega, rfl⟩, (down_all (a := a) cs.names b1 (by omega)).trans a1, h2⟩
    · rintro ⟨⟨k', hk', rfl⟩ | ⟨k', hk', hr⟩, h5, h6⟩
      · have : k ≤ k' := by by_contra c; exact absurd h5 (not_le.2 (a3 k' (by omega)))
        exact Or.inr ⟨k', List.mem_range'_1.2 ⟨this, by omega⟩, rfl⟩
      · obtain ⟨-, b4, b5⟩ := (h4 k' hk').role r hr
        have e : k' = k := by
          rcases lt_trichotomy k' k with c | c | c
          · exact absurd (b4.trans h5) (not_le.2 (a3 k' c))
          · exact c
          · have q : i ≤ top n₁ a k' := h6.trans b5
            cases k' with
            | zero => omega
            | succ k' => have q : i ≤ a k' - 1 := q; have := down_all (a := a) cs.names (Nat.le_of_lt_succ c) (by omega); omega
        subst e
        exact Or.inl ⟨hr, h5, h6⟩

/-- "A slot lies in at most one role per depth." -/
theorem Ok.few : ∀ {h : ℕ} {N : Nest h} {w y lo hi : ℤ}, N.Ok W w y lo hi → ∀ c : ℤ, N.roles.countP (fun r => decide (r.Holds c)) ≤ h
  | _, zero, _, _, _, _, _, c => by simp [roles]
  | h + 1, row w' g cut a n₁ id kid, w, y, lo, hi, hN, c => by
    have cs := hN.cuts
    have h4 := hN.2.2
    rw [roles, List.countP_append, List.countP_map, List.countP_flatMap, List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    have e1 : (List.range g).countP ((fun r : Role => decide (r.Holds c)) ∘ roleOf cut a n₁ id) = ∑ k ∈ Finset.range g, if cut k < c ∧ c ≤ cut (k + 1) then 1 else 0 := by
      rw [← sum_range_list, List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      induction List.range g with
      | nil => rfl
      | cons k L ih =>
        rw [List.countP_cons, ih, List.map_cons, List.sum_cons, Nat.add_comm]
        congr 1
        by_cases q : cut k < c ∧ c ≤ cut (k + 1)
        · rw [ite_eq_left q]; exact ite_eq_left (decide_eq_true q)
        · rw [ite_eq_right q]; exact ite_eq_right fun z => q (of_decide_eq_true z)
    have s1 : ∑ k ∈ Finset.range g, (if cut k < c ∧ c ≤ cut (k + 1) then 1 else 0) ≤ 1 := sum_one (u := cut) (v := fun k => cut (k + 1)) (c := c) (fun k k' h1 h2 => up_all (c := cut) cs.cuts h1 h2.le) (fun k _ => by split_ifs <;> omega) (fun k _ h => by by_contra q; exact h (ite_eq_right q))
    have s2 : ∑ k ∈ Finset.range (g + 1), ((kid k).roles.countP fun r => decide (r.Holds c)) ≤ h := sum_one (u := west w cut) (v := cut) (c := c) cs.apart (fun k hk => Ok.few (h4 k (Nat.lt_succ_iff.1 hk)) c) fun k hk h => by
      obtain ⟨r, hr, h5⟩ := List.countP_pos_iff.1 (Nat.pos_of_ne_zero h)
      obtain ⟨⟨b1, -, b3⟩, -⟩ := (h4 k (Nat.lt_succ_iff.1 hk)).role r hr
      have h5 : r.x < c ∧ c ≤ r.y := of_decide_eq_true h5
      exact ⟨lt_of_le_of_lt b1 h5.1, h5.2.trans b3⟩
    rw [e1]
    have e2 : (List.map (List.countP fun r : Role => decide (r.Holds c)) (List.map (fun k => (kid k).roles) (List.range (g + 1)))).sum = ∑ k ∈ Finset.range (g + 1), ((kid k).roles.countP fun r => decide (r.Holds c)) := by
      rw [List.map_map, ← sum_range_list]; rfl
    first
      | (rw [e2]; omega)
      | (rw [show ((List.range (g + 1)).map ((List.countP fun r : Role => decide (r.Holds c)) ∘ fun k => (kid k).roles)).sum = _ from sum_range_list _ _]; exact (Nat.add_le_add s1 s2).trans (by omega))

/-- "A source visits `O(1+g+F)` roles." -/
theorem route_length : ∀ {h : ℕ} (N : Nest h), N.Below F → ∀ i, (N.route i).length ≤ N.width + h * F
  | _, zero, _, i => by simp [route]
  | h + 1, row w' g cut a n₁ id kid, hB, i => by
    have hs : startOf g a i ≤ g := by
      unfold startOf
      cases e : (List.range (g + 1)).find? fun k => decide (a k ≤ i) with
      | none => exact le_rfl
      | some k => have := List.mem_range.1 (List.mem_of_find?_eq_some e); exact Nat.lt_succ_iff.1 this
    have ih := route_length (kid (startOf g a i)) (hB _ hs).below i
    have := (hB _ hs).width_le
    rw [route, List.length_append, List.length_map, List.length_range']
    change _ ≤ g + (h + 1) * F
    rw [add_mul, one_mul]; omega

/-! ### The number of roles -/

theorem telescope {a : ℕ → ℤ} {n₁ : ℤ} : ∀ g : ℕ, ∑ k ∈ Finset.range (g + 1), (top n₁ a k - a k + 1) = n₁ - a g + 1
  | 0 => by rw [Finset.sum_range_one]; rfl
  | g + 1 => by rw [Finset.sum_range_succ, telescope g]; change _ + (a g - 1 - a (g + 1) + 1) = _; ring

theorem Leaf.roles {h : ℕ} {N : Nest h} (hN : N.Leaf) : N.roles = [] := by
  cases N with
  | zero => rfl
  | row => exact hN.elim

theorem roles_length_row {h g : ℕ} {w' : ℤ} {cut a : ℕ → ℤ} {n₁ : ℤ} {id : ℕ → ℕ} {kid : ℕ → Nest h} : (row w' g cut a n₁ id kid).roles.length = g + ∑ k ∈ Finset.range (g + 1), (kid k).roles.length := by
  rw [roles, List.length_append, List.length_map, List.length_range, List.length_flatMap, sum_range_list]

/-- "by branching at least twice and retaining only used roles": a starting tree has fewer than two roles for each source. -/
theorem Tight.few : ∀ {h : ℕ} {N : Nest h} {w y lo hi : ℤ}, N.Ok W w y lo hi → N.Tight F → (lo ≤ hi → (N.roles.length : ℤ) ≤ 2 * (hi - lo + 1) - 1) ∧ (hi < lo → N.roles.length = 0)
  | _, zero, _, _, _, _, _, _ => ⟨fun h => by simp [roles]; omega, fun _ => rfl⟩
  | _, row w' g cut a n₁ id kid, w, y, lo, hi, h, hT => by
    obtain ⟨⟨-, rfl, rfl, rfl, h0, -⟩, h3, h4⟩ := h
    refine ⟨fun _ => ?_, fun h => absurd h0 (not_le.2 h)⟩
    rw [roles_length_row]
    rcases hT.2.1 with ⟨e, h1, h2⟩ | h2
    · rw [Finset.sum_eq_zero fun k hk => by rw [(h2 k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).roles]; rfl]
      push_cast; omega
    · have : ∑ k ∈ Finset.range (g + 1), ((kid k).roles.length : ℤ) ≤ ∑ k ∈ Finset.range (g + 1), (2 * (top n₁ a k - a k + 1) - 1) := Finset.sum_le_sum fun k hk => by
        have hk := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact (Tight.few (h4 k hk) (hT.2.2 k hk)).1 (h2 k hk)
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, telescope, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
      push_cast at this ⊢; omega

end Nest

/-! ### The statements -/

theorem netGood : NetGood := fun W m F N w y lo hi hW hN hB hi' => {
  solid := hN.solid
  order := fun i i' h1 h2 h3 => by
    rcases eq_or_lt_of_le h2 with rfl | h2
    · exact ⟨le_rfl, le_rfl⟩
    · have := hW.order i i' h1 h2 h3; exact ⟨this.1, this.2.le⟩
  labels := hW.labels
  route := hN.linked
  whole := hN.whole
  ids := hi'
  few := hN.few
  visits := fun i _ _ => N.route_length hB i }

theorem rolesFew : RolesFew := by
  intro W m F N w y lo hi hN hB hlo
  cases N with
  | zero => simp [Nest.roles, Nest.width]; omega
  | row w' g cut a n₁ id kid =>
    have cs := hN.cuts
    obtain ⟨⟨-, rfl, rfl, rfl, h0, h0'⟩, h3, h4⟩ := hN
    rw [Nest.roles_length_row]
    have : ∑ k ∈ Finset.range (g + 1), ((kid k).roles.length : ℤ) ≤ ∑ k ∈ Finset.range (g + 1), 2 * (top n₁ a k - a k + 1) := Finset.sum_le_sum fun k hk => by
      have hk := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      obtain ⟨b1, b2⟩ := Nest.Tight.few (h4 k hk) (hB k hk)
      have b3 : a k ≤ top n₁ a k + 1 := by
        cases k with
        | zero => exact h0'
        | succ k => have := cs.names k (by omega); show a (k + 1) ≤ a k - 1 + 1; omega
      rcases le_or_gt (a k) (top n₁ a k) with c | c
      · have := b1 c; omega
      · rw [b2 c]; push_cast; omega
    rw [← Finset.mul_sum, Nest.telescope] at this
    show ((g + _ : ℕ) : ℤ) ≤ (g : ℤ) + _
    push_cast at this ⊢; omega

theorem rolesEvents : RolesEvents := by
  intro W m N
  induction N with
  | zero => intro w y lo hi _; simp [Nest.roles]
  | @row h w' g cut a n₁ id kid ih =>
    intro w y lo hi hN
    have cs := hN.cuts
    obtain ⟨⟨-, rfl, rfl, rfl, -⟩, h3, h4⟩ := hN
    rw [Nest.roles, List.map_append, List.sum_append, List.map_map, sum_flatMap_list, sum_range_list, sum_range_list]
    have s1 : ∀ m ≤ g, ∑ k ∈ Finset.range m, W.count (cut k) (cut (k + 1)) ≤ W.count (cut 0) (cut m) := fun m => by
      induction m with
      | zero => intro _; exact Nat.zero_le _
      | succ m im =>
        intro hm
        rw [Finset.sum_range_succ]
        exact (Nat.add_le_add_right (im (by omega)) _).trans (Field.count_add (up_all (c := cut) cs.cuts (Nat.zero_le m) (by omega)) (cs.cuts m (by omega)))
    have s2 : ∑ k ∈ Finset.range (g + 1), (((kid k).roles.map fun r => W.count r.x r.y).sum) ≤ h * W.count w (cut g) := by
      refine (Finset.sum_le_sum fun k hk => ih k _ _ _ _ (h4 k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))).trans ?_
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (counts_le g cs.first cs.cuts)
    have s3 : ∑ k ∈ Finset.range g, W.count (cut k) (cut (k + 1)) ≤ W.count w (cut g) := (s1 g le_rfl).trans (Field.count_mono cs.first le_rfl)
    calc _ ≤ W.count w (cut g) + h * W.count w (cut g) := Nat.add_le_add s3 s2
      _ = _ := by ring

end RangeLIS.Curve.Pass
