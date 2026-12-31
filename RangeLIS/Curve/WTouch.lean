import RangeLIS.Curve.IGoals

/-!
# For the accounts of D6: sums over the generations in use

**Paper:** `lem:setup`.

| text | here |
|---|---|
| R5, "Nonuniform changes straddle at least one original boundary and have polylogarithmic incidence" | `touch_sum`: all regions of one tree together are touched `2 · levels` times by each unit |
| "An event in a group visits one vertical path" | `count_ge`: every event is counted by some generation; the other direction is `Good.count_total` |
| D6, "The initial vertical partition of a group with `m` records has large ratios summing to `≲ m/S²`.  The small triangles … number `≲ 1 + m/S²`" | `births_sum`: `Σ (S + p_g) ≤ S + 3 · levels · m` over the regions in use |
| the records of the root region are those of its parts | `records_seen` |
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve

variable {G : History} {w S Qs : ℕ} {rec : ℕ → Finset ℤ}

/-! ### Sums over a list -/

theorem sum_map_add' {α : Type} (f g : α → ℕ) (L : List α) : (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_mul' {α : Type} (c : ℕ) (f : α → ℕ) (L : List α) : (L.map fun x => c * f x).sum = c * (L.map f).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_map_const' {α : Type} (c : ℕ) (L : List α) : (L.map fun _ => c).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring

/-- One unit on two different ways at most: a sum of a filtered list, over all boxes. -/
theorem sum_filter_le {α : Type} (p : Box → α → Bool) (f : α → ℕ) (n : ℕ) (Bs : List Box) : ∀ L : List α, (∀ u ∈ L, Bs.countP (fun b => p b u) ≤ n) →
    (Bs.map fun b => ((L.filter (p b)).map f).sum).sum ≤ n * (L.map f).sum
  | [], _ => by
    have : (Bs.map fun b => (([] : List α).filter (p b) |>.map f).sum) = Bs.map fun _ => 0 := rfl
    rw [this, sum_map_const']; simp
  | u :: L, h => by
    have ih := sum_filter_le p f n Bs L fun v hv => h v (List.mem_cons_of_mem _ hv)
    have hu := h u List.mem_cons_self
    have e : ∀ b, (((u :: L).filter (p b)).map f).sum = (if p b u = true then f u else 0) + ((L.filter (p b)).map f).sum := fun b => by
      rw [List.filter_cons]; split_ifs <;> simp
    have e' : (Bs.map fun b => if p b u = true then f u else 0).sum = Bs.countP (fun b => p b u) * f u := by
      clear ih hu h
      induction Bs with
      | nil => simp
      | cons b Bs ih =>
        rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
        split_ifs <;> ring
    simp only [e]
    rw [sum_map_add', e', List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hu) ih

/-! ### Changes of a family and the tree -/

/-- **One change `[x, y]` begins or ends inside the rows of at most two regions on each level**, so all generations in use together see at most `2 · levels` times the units of the list. -/
theorem Ind.touch_sum (h : G.Good w) (s : ℕ) (L : List Shift) : ((G.V s).map fun g => Ind.touch L g.dom).sum ≤ 2 * G.levels * Ind.unitsOf L := by
  have P := h.parts s
  have key := sum_filter_le (fun (b : Box) (u : Shift) => decide ((b.r₁ < u.2.1 ∧ u.2.1 ≤ b.r₂) ∨ (b.r₁ ≤ u.2.2.1 ∧ u.2.2.1 < b.r₂))) (fun u => u.2.2.2.natAbs + 1) (2 * G.levels) ((G.V s).map Gen.dom) L fun u _ => by
    have h1 := P.path u.2.1
    have h2 := P.path (u.2.2.1 + 1)
    have h3 : ((G.V s).map Gen.dom).countP (fun b => decide ((b.r₁ < u.2.1 ∧ u.2.1 ≤ b.r₂) ∨ (b.r₁ ≤ u.2.2.1 ∧ u.2.2.1 < b.r₂))) ≤
        ((G.V s).map Gen.dom).countP (fun b => decide (b.Sees u.2.1)) + ((G.V s).map Gen.dom).countP fun b => decide (b.Sees (u.2.2.1 + 1)) := by
      have sub : ∀ b ∈ (G.V s).map Gen.dom, b.r₂ ≤ b.c₂ := fun b hb => (P.mem hb).1.2.2
      generalize (G.V s).map Gen.dom = Bs at sub
      induction Bs with
      | nil => simp
      | cons b Bs ih =>
        have ih := ih fun b hb => sub b (List.mem_cons_of_mem _ hb)
        have hb := sub b List.mem_cons_self
        rw [List.countP_cons, List.countP_cons, List.countP_cons]
        have : (if decide ((b.r₁ < u.2.1 ∧ u.2.1 ≤ b.r₂) ∨ (b.r₁ ≤ u.2.2.1 ∧ u.2.2.1 < b.r₂)) = true then 1 else 0) ≤ (if decide (b.Sees u.2.1) = true then 1 else 0) + if decide (b.Sees (u.2.2.1 + 1)) = true then 1 else 0 := by
          simp only [decide_eq_true_eq, Box.Sees]
          split_ifs <;> omega
        omega
    have : G.levels = Nat.clog 2 (G.e - G.d + 1).toNat + 1 := rfl
    omega
  rw [List.map_map] at key
  exact key

/-! ### Records and events -/

/-- Every label of the group is seen by some generation in use. -/
theorem History.Good.seer (h : G.Good w) (s : ℕ) {y : ℤ} (h1 : G.d < y) (h2 : y ≤ G.e) : ∃ g ∈ G.V s, g.dom.Sees y := by
  obtain ⟨g, hg, ho⟩ := h.owner s (x := y - 1) (j := y) (by omega) (by omega) h2
  exact ⟨g, hg, by unfold Box.Owns Box.Has at ho; unfold Box.Sees; omega⟩

/-- The regions in use hold all records. -/
theorem records_seen (h : G.Good w) (s : ℕ) (R : Finset ℤ) (hR : ∀ y ∈ R, G.d < y ∧ y ≤ G.e) : R.card ≤ ((G.V s).map fun g => held R g.dom).sum := by
  have e := held_sum_eq R ((G.V s).map Gen.dom)
  rw [List.map_map] at e
  change ((G.V s).map fun g => held R g.dom).sum = _ at e
  rw [e, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun y hy => List.countP_pos_iff.2 ?_
  obtain ⟨g, hg, h1⟩ := h.seer s (hR y hy).1 (hR y hy).2
  exact ⟨g.dom, List.mem_map_of_mem hg, decide_eq_true h1⟩

/-- **Every event is counted by at least one generation.** -/
theorem count_ge (h : G.Good w) (t : ℕ) (hy : ∀ s < t, G.d < G.y (s + 1) ∧ G.y (s + 1) ≤ G.e) : t ≤ ∑ g ∈ G.made t, G.count g.dom g.birth (G.last g t) := by
  classical
  have e0 : ∀ g : Gen, G.count g.dom g.birth (G.last g t) = ∑ s ∈ Finset.Ico g.birth (G.last g t), if g.dom.Sees (G.y (s + 1)) then 1 else 0 := fun g => by rw [G.count_eq, Finset.card_filter]
  rw [Finset.sum_congr rfl fun g _ => e0 g]
  have e : ∀ g ∈ G.made t, ∑ s ∈ Finset.range t, (if (g.birth ≤ s ∧ s < G.last g t) ∧ g.dom.Sees (G.y (s + 1)) then 1 else 0) ≤ ∑ s ∈ Finset.Ico g.birth (G.last g t), if g.dom.Sees (G.y (s + 1)) then 1 else 0 := by
    intro g _
    rw [← Finset.card_filter, ← Finset.card_filter]
    refine Finset.card_le_card fun s hs => ?_
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨Finset.mem_Ico.2 hs.2.1, hs.2.2⟩
  refine le_trans ?_ (Finset.sum_le_sum e)
  rw [Finset.sum_comm]
  calc t = ∑ _s ∈ Finset.range t, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun s hs => ?_
  have hs := Finset.mem_range.1 hs
  obtain ⟨g, hg, h1⟩ := h.seer s (hy s hs).1 (hy s hs).2
  have hm : g ∈ G.made t := History.mem_made.2 ⟨s, hs.le, hg⟩
  have hl : g.birth ≤ s ∧ s < G.last g t := by
    refine ⟨h.birth_le hg, ?_⟩
    have := (h.active_iff (u := s) (t := t) (Finset.mem_Ico.2 ⟨le_rfl, hs⟩) hg s).1 ⟨Finset.mem_Ico.2 ⟨le_rfl, hs⟩, hg⟩
    exact (Finset.mem_Ico.1 this).2
  refine le_trans ?_ (Finset.single_le_sum (f := fun g : Gen => if (g.birth ≤ s ∧ s < G.last g t) ∧ g.dom.Sees (G.y (s + 1)) then 1 else 0) (fun _ _ => Nat.zero_le _) hm)
  rw [if_pos ⟨hl, h1⟩]

/-- **All generations in use together**: with the records at their births, `Σ (S + p_g) ≤ S + 3 · levels · |R|`. -/
theorem births_sum (h : G.Good w) (hr : Ruled G S Qs rec) (s : ℕ) : ((G.V s).map fun g => S + held (rec g.birth) g.dom).sum ≤ S + 3 * (G.levels * (rec s).card) := by
  have P := h.parts s
  have mono : ∀ g ∈ G.V s, held (rec g.birth) g.dom ≤ held (rec s) g.dom := fun g hg => (held_grow hr g.dom (h.birth_le hg)).1
  have h1 := regions_le P (rec s) hr.pos.1 fun b hb hs => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hb
    exact (hr.large s g hg hs).trans_le (mono g hg)
  have h2 := held_sum_le P (rec s)
  have h3 : (Nat.clog 2 (G.e - G.d + 1).toNat + 1) * held (rec s) (tri G.d G.e) ≤ G.levels * (rec s).card := Nat.mul_le_mul le_rfl (held_le_card _ _)
  have h4 : ((G.V s).map fun g => S + held (rec g.birth) g.dom).sum ≤ ((G.V s).map fun g => S + held (rec s) g.dom).sum := sum_map_le_sum_map fun g hg => Nat.add_le_add_left (mono g hg) _
  have e4 := sum_map_add' (fun _ => S) (fun g => held (rec s) g.dom) (G.V s)
  rw [sum_map_const'] at e4
  rw [List.map_map] at h2
  change ((G.V s).map fun g => held (rec s) g.dom).sum ≤ _ at h2
  rw [List.length_map] at h1
  generalize G.levels * (rec s).card = z at *
  have h6 : (G.V s).length * S ≤ S + 2 * z := by
    have hS := hr.pos.1
    refine Nat.le_of_mul_le_mul_right (c := S) ?_ hS
    have : 2 * z ≤ 2 * z * S := Nat.le_mul_of_pos_right _ hS
    calc (G.V s).length * S * S = (G.V s).length * S ^ 2 := by ring
      _ ≤ S ^ 2 + 2 * z * S := by omega
      _ = _ := by ring
  omega

end RangeLIS.Curve
