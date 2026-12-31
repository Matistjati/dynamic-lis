import RangeLIS.Short.CalcBox

/-!
# Short proof, thm:calc: all boxes of an ordered list

**Paper:** `sec:calc-helper`, "*Boxes*": "We solve the first and last corner of each, all in one ordered list."

`boxes_spec`: `boxesT` gives right constants; the flags add up as `t + t k + Σ_c C_c`, the numbers `C_c` of the parts are counted once.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Calcul

open RangeLIS.Steps
open RangeLIS.Curve (Screen Box Ordered full full_feas)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {T : Trio τ} {dep ψ : ℕ}

local notation "EE" => envOf T n C W K X u D dep

/-- First and last corners. -/
def corners : List Box → List (ℤ × ℤ)
  | [] => []
  | b :: L => (b.r₁, b.c₁) :: (b.r₂, b.c₂) :: corners L

theorem corners_spec : ∀ L : List Box, ((cornersT L).val = corners L ∧ (cornersT L).cost = L.length + 1) ∧ (corners L).length = 2 * L.length
  | [] => ⟨⟨rfl, rfl⟩, rfl⟩
  | b :: L => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := corners_spec L
    simp only [cornersT, corners, val_bind, cost_bind, cost_tick, val_pure, cost_pure, h1, h2, h3, List.length_cons]
    exact ⟨⟨trivial, by omega⟩, by omega⟩

theorem mem_corners {p : ℤ × ℤ} : ∀ {L : List Box}, p ∈ corners L → ∃ b ∈ L, p = (b.r₁, b.c₁) ∨ p = (b.r₂, b.c₂)
  | [], h => by simp [corners] at h
  | b :: L, h => by
    simp only [corners, List.mem_cons] at h
    rcases h with h | h | h
    · exact ⟨b, List.mem_cons_self, Or.inl h⟩
    · exact ⟨b, List.mem_cons_self, Or.inr h⟩
    · obtain ⟨b', h1, h2⟩ := mem_corners h; exact ⟨b', List.mem_cons_of_mem _ h1, h2⟩

/-- The corners are an ordered list of pairs. -/
theorem corners_ok {L : List Box} (h : ∀ b ∈ L, b.In (C.shape C.I C.t)) (o : Ordered L) : PairsOk C (corners L) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨b, hb, e⟩ := mem_corners hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := h b hb
    rcases e with rfl | rfl
    · exact full_feas.1 (h3 b.r₁ b.c₁ ⟨⟨le_rfl, h1⟩, le_rfl, h2⟩)
    · exact full_feas.1 (h3 b.r₂ b.c₂ ⟨⟨h1, le_rfl⟩, h2, le_rfl⟩)
  · induction L with
    | nil => exact .nil
    | cons b L ih =>
      rw [Ordered, List.pairwise_cons] at o
      have hb := (h b List.mem_cons_self).1
      have far : ∀ p ∈ corners L, Le (b.r₂, b.c₂) p := fun p hp => by
        obtain ⟨b', h1, e⟩ := mem_corners hp
        have hb' := (h b' (List.mem_cons_of_mem _ h1)).1
        have := o.1 b' h1
        rcases e with rfl | rfl
        · exact this
        · exact ⟨this.1.trans hb'.1, this.2.trans hb'.2⟩
      simp only [corners, List.pairwise_cons, List.mem_cons]
      refine ⟨fun p hp => ?_, far, ih (fun b' h' => h b' (List.mem_cons_of_mem _ h')) o.2⟩
      rcases hp with rfl | hp
      · exact hb
      · exact Le.trans (q := (b.r₂, b.c₂)) hb (far p hp)

/-- **Each box gets its two paths.** -/
theorem items_ok {up : Option Way} : ∀ (L : List Box) (A : List (Way × ℤ)) (lo : Option Way), (∀ b ∈ L, b.r₁ ≤ b.r₂ ∧ b.c₁ ≤ b.c₂) → A.map (fun a => a.1.pair) = corners L → (∀ a ∈ A, WayOk C W X D a.1) → Linked C W X D ψ lo (A.map Prod.fst) up →
    List.Forall₂ (fun b q => q.B = b ∧ ItemOk C W X D ψ q) L (itemsT L A).val ∧ (itemsT L A).cost ≤ L.length + 1
  | [], _, _, _, _, _, _ => by simp [itemsT]
  | b :: L, [], _, _, h, _, _ => by simp [corners] at h
  | b :: L, [v], _, _, h, _, _ => by simp [corners] at h
  | b :: L, v :: w :: A, lo, hL, h, r, l => by
    simp only [corners, List.map_cons, List.cons.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨-, l2, l3⟩ := l
    obtain ⟨a1, a2⟩ := items_ok L A (some w.1) (fun b' h' => hL b' (List.mem_cons_of_mem _ h')) h3 (fun a ha => r a (by simp [ha])) l3
    have hb := hL b List.mem_cons_self
    simp only [itemsT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons]
    exact ⟨.cons ⟨rfl, ⟨congrArg Prod.fst h1, congrArg Prod.fst h2, hb.1⟩, ⟨congrArg Prod.snd h1, congrArg Prod.snd h2, hb.2⟩, ⟨r v (by simp), r w (by simp)⟩, l2⟩ a1, by omega⟩

/-- The bound for all flags. -/
def allFlags (cφ M : ℕ) (C : Calc) (W : Truth) (u D : ℕ) : ℕ := C.t + C.t * (M * (C.I.own W u D).length) + 2 * M * cφ * ∑ g ∈ Finset.range (C.t + 1), C.evts W u D g

/-- The factor of the time. -/
def factor (M dep : ℕ) : ℕ := 180 * M * dep ^ 2 * (dep + 3)

/-- The time of all paths, in one number. -/
theorem ways_time {M N : ℕ} (hκ : 1 ≤ κ) (d1 : 1 ≤ dep) (hM : 1 ≤ M) : (dep + 3) * (118 * M * dep ^ 2 * allLoad κ cφ cρ C W u D N + 41 * (N + 1)) ≤ 159 * M * dep ^ 2 * (dep + 3) * allLoad κ cφ cρ C W u D N := by
  have h : N + 1 ≤ allLoad κ cφ cρ C W u D N := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (mul_load hκ)
  set S := allLoad κ cφ cρ C W u D N
  have h2 : S ≤ M * dep ^ 2 * S := Nat.le_mul_of_pos_left _ (Nat.mul_pos hM (Nat.pow_pos d1))
  calc _ ≤ (dep + 3) * (118 * M * dep ^ 2 * S + 41 * (M * dep ^ 2 * S)) := by gcongr; exact h.trans h2
    _ = _ := by ring

/-- **All boxes.** -/
theorem boxes_spec {M : ℕ} (A : At b n ω κ cφ cρ C W K X u D src) (hT : TrioOk n κ cφ cρ C W K X u D T M) (hd : 4 * n + 4 ≤ 2 ^ dep) (d1 : 1 ≤ dep) (hM : 1 ≤ M) (few : 4 * (dep + 3) ≤ L W.n ^ 3)
    {bs : List Box} (H : ∀ b ∈ bs, b.In (C.shape C.I C.t)) (o : Ordered bs) (h2 : 2 * bs.length ≤ n ^ 2) (h3 : 2 * bs.length + 1 ≤ 2 ^ (dep + 2)) :
    List.Forall₂ (fun b o => ∀ c ∈ o, ∀ i z, b.Has i z → C.F D C.t i z - C.F u C.t i z = c) bs (boxesT EE bs).val ∧ (boxesT EE bs).val.countP Option.isNone ≤ allFlags cφ M C W u D ∧
      (boxesT EE bs).cost ≤ factor M dep * allLoad κ cφ cρ C W u D (2 * bs.length) := by
  obtain ⟨⟨c1, c2⟩, c3⟩ := corners_spec bs
  obtain ⟨w1, w2⟩ := ways_spec (T := T) (dep := dep) A hT hd d1 hM few (corners_ok H o) (by rw [c3]; exact h2) (by rw [c3]; exact h3)
  obtain ⟨i1, i2⟩ := items_ok bs _ none (fun b hb => (H b hb).1) w1.same (fun a ha => (w1.right a ha).1) w1.link
  obtain ⟨f, ef⟩ := Grp.list_ofFn bs
  have i1' := i1
  nth_rewrite 1 [ef] at i1'
  obtain ⟨q, q1, q2⟩ := Grp.forall_ofFn i1'
  have o' : (List.ofFn f).Pairwise (fun a b => a.r₂ ≤ b.r₁ ∧ a.c₂ ≤ b.c₁) := ef ▸ o
  have Q : Items n C W X D (dep + 3) q := ⟨fun i => (q2 i).2, fun i j ij => by
    have := Grp.pairwise_ofFn'.1 o' i j ij
    unfold Item.Before; rw [(q2 i).1, (q2 j).1]; exact this, by omega, few⟩
  obtain ⟨s, s1, s2, s3, s4⟩ := const_spec (T := T) (dep := dep) A hT Q hM C.t le_rfl
  have ev : (boxesT EE bs).val = List.ofFn s := by
    unfold boxesT
    simp only [val_bind, c1]
    rw [q1]; exact s1
  refine ⟨?_, ?_, ?_⟩
  · rw [ev]; nth_rewrite 1 [ef]
    refine Grp.forall_ofFn' fun i c hc x z hx => ?_
    obtain ⟨e1, e2⟩ := q2 i
    refine (s2 i c hc).2 x z ?_
    obtain ⟨hx1, hx2, hx3⟩ := hx
    rw [← e1] at hx1 hx2 hx3
    refine ⟨hx1, ?_, ?_⟩
    · show (q i).w₁.out C.t C.t ≤ z; unfold Way.out; rw [if_pos rfl, e2.ends.1]; exact hx2
    · show z ≤ (q i).w₂.out C.t C.t; unfold Way.out; rw [if_pos rfl, e2.ends.2.1]; exact hx3
  · rw [ev, ← flag_sum, List.map_ofFn, List.sum_ofFn]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) s3
    show flag (s i) ≤ _
    unfold flag lostAt
    have n1 : C.fst C.t ≤ (q i).B.r₁ := by rw [← (q2 i).2.names.1]; exact (q2 i).2.ways.1.name.1
    cases e : s i with
    | none => rw [if_pos (show C.fst C.t ≤ (q i).B.r₁ ∧ (none : Option ℤ) = none from ⟨n1, rfl⟩)]; simp
    | some x => simp
  · unfold boxesT
    simp only [val_bind, cost_bind, c1, c2]
    rw [q1]
    rw [c3] at w2
    refine le_trans (Nat.add_le_add_left (Nat.add_le_add w2 (Nat.add_le_add i2 (s4.trans (Nat.mul_le_mul_left _ (allLoad_mono (show bs.length ≤ 2 * bs.length by omega)))))) _) ?_
    have hκ := A.size.2.2
    have t1 := ways_time (cφ := cφ) (cρ := cρ) (C := C) (W := W) (u := u) (D := D) (N := 2 * bs.length) hκ d1 hM
    have h : 2 * bs.length + 1 ≤ allLoad κ cφ cρ C W u D (2 * bs.length) := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (mul_load hκ)
    set S := allLoad κ cφ cρ C W u D (2 * bs.length)
    have a1 : 1 ≤ dep ^ 2 * (dep + 3) := Nat.mul_pos (Nat.pow_pos d1) (by omega)
    have a2 : S ≤ M * dep ^ 2 * (dep + 3) * S := Nat.le_mul_of_pos_left _ (by rw [Nat.mul_assoc]; exact Nat.mul_pos hM a1)
    have a3 : 11 * M * S ≤ 11 * (M * dep ^ 2 * (dep + 3) * S) := by
      calc 11 * M * S = 11 * (M * 1 * S) := by ring
        _ ≤ 11 * (M * (dep ^ 2 * (dep + 3)) * S) := by gcongr
        _ = _ := by ring
    have e : factor M dep * S = 159 * M * dep ^ 2 * (dep + 3) * S + 21 * (M * dep ^ 2 * (dep + 3) * S) := by unfold factor; ring
    rw [e]; omega

end

end RangeLIS.Short.Calcul
