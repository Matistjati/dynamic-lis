import RangeLIS.Machine.RcPrim

/-!
# One step of the heap machine, with reference counts

`code_spec`, `frame_spec`: the next state, with at most three more pairs within reach. All references are counted on the way, so nothing here speaks of cells or addresses.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Rc

open RangeLIS.Final (Word Heap)
open RangeLIS.Machine.Sim (Closed In StepR push2)

variable {R : Size} {Q H : Post} {r r' : Reg → ℕ} {m : ℕ → ℕ} {M : Final.Machine} {b N K K' : ℕ} {X : ℕ → ℕ} {h : Heap} {J : ℕ × ℕ × ℕ} {j : ℕ × ℕ} {O : Slot → Option Word} {g : Place}
  {c x k e v : Word} {s' : Final.State}

theorem Own.mono (o : Own M b N K X h J O r m g) (le : K ≤ K') : Own M b N K' X h J O r m g :=
  o.bound (let ⟨F, f1, f2, f3, f4⟩ := o.near; ⟨F, f1, f2.trans le, f3, f4⟩)

/-- What is wanted after a step. -/
def Done (M : Final.Machine) (b N K : ℕ) (X : ℕ → ℕ) (j : ℕ × ℕ) (e : Word) (s : Final.State) : Post := fun r m =>
  ∃ g, Own M b N K X s.heap (if s.busy then 1 else 2, j) (words s.code s.val s.stack e) r m g

theorem code_spec (F : Fit R M b N) (le : K + 3 ≤ N) (o : Own M b N K X h (1, j) (words c x k e) r m g) (st : StepR M ⟨h, true, c, x, k⟩ s') :
    wp R codeC (Done M b N (K + 3) X j e s') H r m := by
  unfold codeC
  rw [wp_seqs]
  cases st with
  | quote e0 =>
    refine wp_read F o (i := 0) rfl e0 rfl rfl rfl rfl (by decide) fun r m o => ?_
    refine wp_yes F o (o.num (i := 5) rfl) (by norm_num) (by decide) fun r o _ => ?_
    simp only [wp_seqs]
    refine wp_drop F o (i := 1) rfl fun r m g o => ?_
    refine wp_move o (i := 6) (d := 1) rfl rfl rfl fun r o => ?_
    exact wp_mode F o fun r o => ⟨g, (o.weak (by rest)).mono (by omega)⟩
  | seq e0 e1 =>
    refine wp_read F o (i := 0) rfl e0 rfl rfl rfl rfl (by decide) fun r m o => ?_
    refine wp_no F o (by rw [o.num (i := 5) rfl]; decide) (by norm_num) (by decide) fun r o _ => ?_
    refine wp_yes F o (o.num (i := 5) rfl) (by norm_num) (by decide) fun r o _ => ?_
    simp only [wp_seqs]
    refine wp_read F o (i := 6) rfl e1 rfl rfl rfl rfl (by decide) fun r m o => ?_
    refine wp_drop F o (i := 6) rfl fun r m g o => ?_
    refine wp_drop F o (i := 0) rfl fun r m g o => ?_
    refine wp_move o (i := 7) (d := 0) rfl rfl rfl fun r o => ?_
    refine wp_lit F o (z := 0) rfl rfl (fun r o => ?_)
    refine wp_new F o (by omega) (u := 9) (v := 8) rfl rfl (by decide) rfl rfl fun r m g o => ?_
    refine wp_new F o (by omega) (u := 8) (v := 2) rfl rfl (by decide) rfl rfl fun r m g o => ?_
    exact ⟨g, (o.weak (by rest)).mono (by omega)⟩
  | both e0 e1 =>
    refine wp_read F o (i := 0) rfl e0 rfl rfl rfl rfl (by decide) fun r m o => ?_
    refine wp_no F o (by rw [o.num (i := 5) rfl]; decide) (by norm_num) (by decide) fun r o _ => ?_
    refine wp_no F o (by rw [o.num (i := 5) rfl]; decide) (by norm_num) (by decide) fun r o _ => ?_
    refine wp_yes F o (o.num (i := 5) rfl) (by norm_num) (by decide) fun r o _ => ?_
    simp only [wp_seqs]
    refine wp_read F o (i := 6) rfl e1 rfl rfl rfl rfl (by decide) fun r m o => ?_
    refine wp_drop F o (i := 6) rfl fun r m g o => ?_
    refine wp_drop F o (i := 0) rfl fun r m g o => ?_
    refine wp_move o (i := 7) (d := 0) rfl rfl rfl fun r o => ?_
    refine wp_copy F o (i := 1) rfl rfl rfl fun r m o => ?_
    refine wp_new F o (by omega) (u := 8) (v := 7) rfl rfl (by decide) rfl rfl fun r m g o => ?_
    refine wp_lit F o (z := 1) rfl rfl (fun r o => ?_)
    refine wp_new F o (by omega) (u := 9) (v := 8) rfl rfl (by decide) rfl rfl fun r m g o => ?_
    refine wp_new F o (by omega) (u := 8) (v := 2) rfl rfl (by decide) rfl rfl fun r m g o => ?_
    exact ⟨g, o.weak (by rest)⟩
  | @branch _ _ _ _ d a a' t y e0 e1 e2 =>
    refine wp_read F o (i := 0) rfl e0 rfl rfl rfl rfl (by decide) fun r m o => ?_
    refine wp_no F o (by rw [o.num (i := 5) rfl]; decide) (by norm_num) (by decide) fun r o _ => ?_
    refine wp_no F o (by rw [o.num (i := 5) rfl]; decide) (by norm_num) (by decide) fun r o _ => ?_
    refine wp_no F o (by rw [o.num (i := 5) rfl]; decide) (by norm_num) (by decide) fun r o _ => ?_
    refine wp_yes F o (o.num (i := 5) rfl) (by norm_num) (by decide) fun r o _ => ?_
    simp only [wp_seqs]
    refine wp_read F o (i := 6) rfl e1 rfl rfl rfl rfl (by decide) fun r m o => ?_
    refine wp_drop F o (i := 6) rfl fun r m g o => ?_
    refine wp_drop F o (i := 0) rfl fun r m g o => ?_
    refine wp_read F o (i := 1) rfl e2 rfl rfl rfl rfl (by decide) fun r m o => ?_
    refine wp_drop F o (i := 1) rfl fun r m g o => ?_
    refine wp_move o (i := 9) (d := 1) rfl rfl rfl fun r o => ?_
    obtain ⟨t0, t1⟩ := o.regs 6 t rfl
    have key : t = .num 0 ↔ r (lo 6) = 0 ∧ r (hi 6) = 0 := by
      rw [t0, t1]
      cases t with
      | ptr _ => simp [tag]
      | num z =>
        rw [tag_num]
        constructor
        · intro h; cases h; simp [payOf]
        · intro h; rw [show z = 0 from Int.natAbs_eq_zero.1 h.2]
    by_cases ht : t = .num 0
    · simp only [ht, ite_true] at o ⊢
      obtain ⟨z0, z1⟩ := key.1 ht
      refine wp_yes F o z0 (by norm_num) (by decide) fun r o e => ?_
      refine wp_yes F o ((e _ (by decide)).trans z1) (by norm_num) (by decide) fun r o e => ?_
      simp only [wp_seqs]
      refine wp_drop F o (i := 7) rfl fun r m g o => ?_
      refine wp_move o (i := 8) (d := 0) rfl rfl rfl fun r o => ?_
      refine wp_drop F o (i := 6) rfl fun r m g o => ?_
      exact ⟨g, (o.weak (by rest)).mono (by omega)⟩
    · simp only [ht, ite_false]
      have fin : ∀ (r : Reg → ℕ) (g : Place), Own M b N K X h (1, j) (put (put (put (put (put (put (put (put (put (put (put (words c x k e) 5 (some (.num 3))) 6 (some d)) 7 (some a)) 8 (some a')) 6 none) 0 none)
          6 (some t)) 9 (some y)) 1 none) 9 none) 1 (some y)) r m g → wp R (dropC 8 ;; moveC 0 7) (wp R (dropC 6) (Done M b N (K + 3) X j e ⟨h, true, a, y, k⟩) H) H r m := fun r g o => by
        simp only [wp_seqs]
        refine wp_drop F o (i := 8) rfl fun r m g o => ?_
        refine wp_move o (i := 7) (d := 0) rfl rfl rfl fun r o => ?_
        refine wp_drop F o (i := 6) rfl fun r m g o => ?_
        exact ⟨g, (o.weak (by rest)).mono (by omega)⟩
      by_cases z0 : r (lo 6) = 0
      · refine wp_yes F o z0 (by norm_num) (by decide) fun r o e => ?_
        refine wp_no F o (fun z1 => ht (key.2 ⟨z0, (e _ (by decide)).symm.trans z1⟩)) (by norm_num) (by decide) fun r o e => fin r _ o
      · exact wp_no F o z0 (by norm_num) (by decide) fun r o e => fin r _ o
  | call e0 e1 e2 =>
    refine wp_read F o (i := 0) rfl e0 rfl rfl rfl rfl (by decide) fun r m o => ?_
    refine wp_no F o (by rw [o.num (i := 5) rfl]; decide) (by norm_num) (by decide) fun r o _ => ?_
    refine wp_no F o (by rw [o.num (i := 5) rfl]; decide) (by norm_num) (by decide) fun r o _ => ?_
    refine wp_no F o (by rw [o.num (i := 5) rfl]; decide) (by norm_num) (by decide) fun r o _ => ?_
    refine wp_no F o (by rw [o.num (i := 5) rfl]; decide) (by norm_num) (by decide) fun r o _ => ?_
    refine wp_yes F o (o.num (i := 5) rfl) (by norm_num) (by decide) fun r o _ => ?_
    simp only [wp_seqs]
    refine wp_drop F o (i := 6) rfl fun r m g o => ?_
    refine wp_drop F o (i := 0) rfl fun r m g o => ?_
    refine wp_read F o (i := 1) rfl e1 rfl rfl rfl rfl (by decide) fun r m o => ?_
    refine wp_drop F o (i := 8) rfl fun r m g o => ?_
    refine wp_read F o (i := 7) rfl e2 rfl rfl rfl rfl (by decide) fun r m o => ?_
    refine wp_drop F o (i := 9) rfl fun r m g o => ?_
    refine wp_drop F o (i := 7) rfl fun r m g o => ?_
    exact ⟨g, (o.weak (by rest)).mono (by omega)⟩
  | prim e0 e1 =>
    refine wp_read F o (i := 0) rfl e0 rfl rfl rfl rfl (by decide) fun r m o => ?_
    refine wp_no F o (by rw [o.num (i := 5) rfl]; decide) (by norm_num) (by decide) fun r o _ => ?_
    refine wp_no F o (by rw [o.num (i := 5) rfl]; decide) (by norm_num) (by decide) fun r o _ => ?_
    refine wp_no F o (by rw [o.num (i := 5) rfl]; decide) (by norm_num) (by decide) fun r o _ => ?_
    refine wp_no F o (by rw [o.num (i := 5) rfl]; decide) (by norm_num) (by decide) fun r o _ => ?_
    refine wp_no F o (by rw [o.num (i := 5) rfl]; decide) (by norm_num) (by decide) fun r o _ => ?_
    rw [wp_seqs]
    refine prim_spec F o e1 fun r m g o => ?_
    exact wp_mode F o fun r o => ⟨g, o.mono (by omega)⟩

theorem frame_spec (F : Fit R M b N) (le : K + 3 ≤ N) (o : Own M b N K X h (2, j) (words c x k e) r m g) (st : StepR M ⟨h, false, c, x, k⟩ s') (more : ∀ z, k ≠ .num z) :
    wp R frameC (Done M b N (K + 3) X j e s') H r m := by
  unfold frameC
  simp only [wp_seqs]
  cases st with
  | @stay _ _ _ z => exact absurd rfl (more z)
  | ret0 e0 e1 =>
    refine wp_read F o (i := 2) rfl e0 rfl rfl rfl rfl (by decide) fun r m o => ?_
    refine wp_drop F o (i := 2) rfl fun r m g o => ?_
    refine wp_move o (i := 6) (d := 2) rfl rfl rfl fun r o => ?_
    refine wp_read F o (i := 5) rfl e1 rfl rfl rfl rfl (by decide) fun r m o => ?_
    refine wp_drop F o (i := 5) rfl fun r m g o => ?_
    refine wp_yes F o (o.num (i := 7) rfl) (by norm_num) (by decide) fun r o _ => ?_
    simp only [wp_seqs]
    refine wp_drop F o (i := 0) rfl fun r m g o => ?_
    refine wp_move o (i := 8) (d := 0) rfl rfl rfl fun r o => ?_
    exact wp_mode F o fun r o => ⟨g, (o.weak (by rest)).mono (by omega)⟩
  | ret1 e0 e1 e2 =>
    refine wp_read F o (i := 2) rfl e0 rfl rfl rfl rfl (by decide) fun r m o => ?_
    refine wp_drop F o (i := 2) rfl fun r m g o => ?_
    refine wp_move o (i := 6) (d := 2) rfl rfl rfl fun r o => ?_
    refine wp_read F o (i := 5) rfl e1 rfl rfl rfl rfl (by decide) fun r m o => ?_
    refine wp_drop F o (i := 5) rfl fun r m g o => ?_
    refine wp_no F o (by rw [o.num (i := 7) rfl]; decide) (by norm_num) (by decide) fun r o _ => ?_
    refine wp_yes F o (o.num (i := 7) rfl) (by norm_num) (by decide) fun r o _ => ?_
    simp only [wp_seqs]
    refine wp_drop F o (i := 0) rfl fun r m g o => ?_
    refine wp_read F o (i := 8) rfl e2 rfl rfl rfl rfl (by decide) fun r m o => ?_
    refine wp_drop F o (i := 8) rfl fun r m g o => ?_
    refine wp_lit F o (z := 2) rfl rfl (fun r o => ?_)
    refine wp_new F o (by omega) (u := 5) (v := 1) rfl rfl (by decide) rfl rfl fun r m g o => ?_
    refine wp_move o (i := 9) (d := 1) rfl rfl rfl fun r o => ?_
    refine wp_new F o (by omega) (u := 5) (v := 2) rfl rfl (by decide) rfl rfl fun r m g o => ?_
    exact wp_mode F o fun r o => ⟨g, (o.weak (by rest)).mono (by omega)⟩
  | ret2 e0 e1 =>
    refine wp_read F o (i := 2) rfl e0 rfl rfl rfl rfl (by decide) fun r m o => ?_
    refine wp_drop F o (i := 2) rfl fun r m g o => ?_
    refine wp_move o (i := 6) (d := 2) rfl rfl rfl fun r o => ?_
    refine wp_read F o (i := 5) rfl e1 rfl rfl rfl rfl (by decide) fun r m o => ?_
    refine wp_drop F o (i := 5) rfl fun r m g o => ?_
    refine wp_no F o (by rw [o.num (i := 7) rfl]; decide) (by norm_num) (by decide) fun r o _ => ?_
    refine wp_no F o (by rw [o.num (i := 7) rfl]; decide) (by norm_num) (by decide) fun r o _ => ?_
    refine wp_new F o (by omega) (u := 8) (v := 1) rfl rfl (by decide) rfl rfl fun r m g o => ?_
    exact ⟨g, (o.weak (by rest)).mono (by omega)⟩

end RangeLIS.Ram.Rc
