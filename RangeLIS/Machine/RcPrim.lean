import RangeLIS.Machine.RcProg

/-!
# The primitive operations, with reference counts
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Rc

open RangeLIS.Final (Word Heap)
open RangeLIS.Machine.Sim (Closed In)

variable {R : Size} {Q H : Post} {r r' : Reg → ℕ} {m : ℕ → ℕ} {M : Final.Machine} {b N K K' : ℕ} {X : ℕ → ℕ} {h : Heap} {J : ℕ × ℕ × ℕ} {O : Slot → Option Word} {g : Place}
  {c x k e u v w : Word} {d : Slot} {z : ℤ}

/-- A number was put into the place `d`. -/
theorem Own.number (o : Own M b N K X h J O r m g) (hd : ok d = true) (no : O d = none) (h0 : r' (lo d) = tag (.num z)) (h1 : r' (hi d) = z.natAbs)
    (e : ∀ j ∉ [lo d, hi d, 22, 23, 31], r' j = r j) : Own M b N K X h J (put O d (some (.num z))) r' m g := by
  have ro : roots X (put O d (some (.num z))) = roots X O := funext fun x => by
    have := roots_put X O d (some (.num z)) x
    rw [no] at this; simp only [one', one_num] at this; omega
  obtain ⟨G, f1, f2, f3, f4⟩ := o.near
  refine ⟨o.gain (w := .num z) hd h0 h1 ⟨G, f1, f2, f3, f4, In.num _⟩ e, ?_⟩
  have := ok_ne hd (k := 9) (by decide)
  rw [ro, e 9 (by simp [this.1.symm, this.2.symm])]
  exact o.mem

theorem get_eq {b' : Bool} {o' : ℤ} (p : Final.prim M ⟨h, b', c, x, k⟩ o' x = some v) (k0 : o' ≠ 0) (k9 : o' ≠ 9) (k10 : o' ≠ 10) :
    ∃ u w, h.at x = some (u, w) ∧ (o' = 1 → v = u) ∧ (o' = 2 → v = w) ∧ (o' ≠ 1 → o' ≠ 2 → ∃ y z t : ℤ, u = .num y ∧ w = .num z ∧ v = .num t) := by
  unfold Final.prim at p
  rw [ite_eq_right k0, ite_eq_right k10, ite_eq_right k9] at p
  obtain ⟨⟨u, w⟩, g, p⟩ := Option.bind_eq_some_iff.1 p
  refine ⟨u, w, g, fun e => ?_, fun e => ?_, fun k1 k2 => ?_⟩
  · subst e; cases p; rfl
  · subst e; cases p; rfl
  · simp only [k1, k2, ite_false] at p
    split at p
    · obtain ⟨t, _, p⟩ := Option.bind_eq_some_iff.1 p
      split_ifs at p
      cases p
      exact ⟨_, _, _, rfl, rfl, rfl⟩
    · cases p

theorem prim_spec (F : Fit R M b N) {b' : Bool} {o' : ℤ} (o : Own M b N K X h J (put (put (words c x k e) 5 (some (.num 5))) 6 (some (.num o'))) r m g)
    (p : Final.prim M ⟨h, b', c, x, k⟩ o' x = some v) (q : ∀ r' m' g', Own M b N K X h J (words c v k e) r' m' g' → Q r' m') : wp R primC Q H r m := by
  have l := small F
  have nn := prim_nonneg p
  have h13 : r 13 = o'.natAbs := o.num (i := 6) rfl
  by_cases k0 : o' = 0
  · subst k0
    cases p
    exact wp_yes F o h13 (by norm_num) (by decide) fun r o _ => q _ _ _ (o.weak (by rest))
  refine wp_no F o (by omega) (by norm_num) (by decide) fun r o e1 => ?_
  have h13 : r 13 = o'.natAbs := o.num (i := 6) rfl
  by_cases k10 : o' = 10
  · subst k10
    cases p
    refine wp_yes F o h13 (by norm_num) (by decide) fun r o _ => ?_
    refine wp_drop F o (i := 1) rfl fun r m g o => ?_
    refine ⟨l 0 (by norm_num), q _ _ _ ((o.number (d := 1) (z := M.L) rfl rfl ?_ ?_ fun j hj => ?_).weak (by rest))⟩
    · simp [set, lo, tag_num]
    · have := o.word
      simp [set, hi, this]
    · simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hj
      have h2 : j ≠ 2 := hj.1
      have h3 : j ≠ 3 := hj.2.1
      simp only [set, h2, h3, ite_false]
  refine wp_no F o (by omega) (by norm_num) (by decide) fun r o e1 => ?_
  have h13 : r 13 = o'.natAbs := o.num (i := 6) rfl
  by_cases k9 : o' = 9
  · subst k9
    refine wp_yes F o h13 (by norm_num) (by decide) fun r o _ => ?_
    unfold Final.prim at p
    rw [ite_eq_right k0, ite_eq_right k10, ite_eq_left rfl] at p
    cases x with
    | ptr _ => cases p
    | num i =>
      simp only at p
      cases t : M.tape[i.toNat]? with
      | none => rw [t] at p; cases p
      | some z =>
        rw [t] at p
        cases p
        have low := (List.getElem?_eq_some_iff.1 t).1
        have lowb := o.mem.low
        have room := F.room
        have cell := o.mem.tape _ _ t
        obtain ⟨h2, h3⟩ := o.regs 1 _ rfl
        have h2 : r 2 = tag (.num i) := h2
        have h3 : r 3 = i.natAbs := h3
        have o₁ : Own M b N K X h J (put (words c (.num i) k e) 1 none) r m g := o.weak (by rest)
        have fin : ∀ a, a = i.toNat → a < R.cells ∧ wp R (.op (.const 2 0)) Q H (set (set (set r 23 1) 3 a) 3 (m a)) m := fun a ha => by
          subst ha
          refine ⟨by omega, l 0 (by norm_num), q _ _ _ ((o₁.number (d := 1) (z := (z : ℕ)) rfl rfl ?_ ?_ fun j hj => ?_).weak (by rest))⟩
          · simp [set, lo, tag_num]
          · simp [set, hi, cell]
          · simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hj
            have h2 : j ≠ 2 := hj.1
            have h3 : j ≠ 3 := hj.2.1
            simp only [set, h2, h3, hj, ite_false]
        rw [tag_num] at h2
        by_cases neg : i < 0
        · rw [ite_eq_left neg] at h2
          ev l [h2]
          have := fin 0 (by omega)
          simpa [wp, set] using this
        · rw [ite_eq_right neg] at h2
          ev l [h2]
          have := fin (r 3) (by omega)
          have e3 : set (set r 23 1) 3 (r 3) = set r 23 1 := funext fun j => by unfold set; split_ifs <;> simp_all
          rw [e3] at this
          simpa [wp, set] using this
  refine wp_no F o (by omega) (by norm_num) (by decide) fun r o e1 => ?_
  obtain ⟨u, w, eg, e1, e2, e3⟩ := get_eq p k0 k9 k10
  refine wp_read F o (i := 1) rfl eg rfl rfl rfl rfl (by decide) fun r m o => ?_
  refine wp_drop F o (i := 1) rfl fun r m g o => ?_
  have h13 : r 13 = o'.natAbs := o.num (i := 6) rfl
  by_cases k1 : o' = 1
  · cases e1 k1
    subst k1
    refine wp_yes F o h13 (by norm_num) (by decide) fun r o _ => ?_
    refine wp_drop F o (i := 8) rfl fun r m g o => ?_
    exact wp_move o (i := 7) rfl rfl rfl fun r o => q _ _ _ (o.weak (by rest))
  refine wp_no F o (by omega) (by norm_num) (by decide) fun r o _ => ?_
  have h13 : r 13 = o'.natAbs := o.num (i := 6) rfl
  by_cases k2 : o' = 2
  · cases e2 k2
    subst k2
    refine wp_yes F o h13 (by norm_num) (by decide) fun r o _ => ?_
    refine wp_drop F o (i := 7) rfl fun r m g o => ?_
    exact wp_move o (i := 8) rfl rfl rfl fun r o => q _ _ _ (o.weak (by rest))
  refine wp_no F o (by omega) (by norm_num) (by decide) fun r o _ => ?_
  have h13 : r 13 = o'.natAbs := o.num (i := 6) rfl
  obtain ⟨y, z, t, rfl, rfl, rfl⟩ := e3 k1 k2
  obtain ⟨a0, a1⟩ := o.regs 7 _ rfl
  obtain ⟨b0, b1⟩ := o.regs 8 _ rfl
  have o₁ : Own M b N K X h J (put (words c x k e) 1 none) r m g := o.weak (by rest)
  refine prim2C_spec F.four F.word a0 a1 b0 b1 h13 (show Final.State.get ⟨h, b', c, x, k⟩ x = _ from eg) k0 k10 k9 p fun r' K r2 r3 => ?_
  obtain ⟨s0, s1, s4, s5, s6, s7, s8, s9, s20, s21, s28, s29⟩ := K
  have o₂ : Own M b N K X h J (put (words c x k e) 1 none) r' m g := by
    refine ⟨⟨s7.trans o₁.free, s8.trans o₁.word, fun i w hw => ?_, o₁.most, o₁.full, o₁.near, o₁.few, ⟨s6.trans o₁.mode.1, s20.trans o₁.mode.2.1, s21.trans o₁.mode.2.2⟩, o₁.none'⟩,
      by rw [s9]; exact o₁.mem⟩
    have := o₁.regs i w hw
    have ii : i = 0 ∨ i = 2 ∨ i = 14 := by
      revert hw; fin_cases i <;> intro hw <;> first | (cases hw; done) | simp
    rcases ii with rfl | rfl | rfl
    · exact ⟨s0.trans this.1, s1.trans this.2⟩
    · exact ⟨s4.trans this.1, s5.trans this.2⟩
    · exact ⟨s28.trans this.1, s29.trans this.2⟩
  exact q r' m g ((o₂.number (d := 1) (z := t) rfl rfl r2 r3 fun _ _ => rfl).weak (by rest))

end RangeLIS.Ram.Rc
