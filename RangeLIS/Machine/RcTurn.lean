import RangeLIS.Machine.RcOp
import RangeLIS.Machine.HeapSpace

/-!
# One operation, from start to halt

`turn_rc`: the environment puts an operation into the registers and starts the program at instruction 0; it halts after at most `(length) (t + 2)` instructions if the heap machine takes
`t` steps, with the answer in `12 13`, and ready for the next operation.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Rc

open RangeLIS.Final (Word Heap Op Tree)
open RangeLIS.Machine.Sim

variable {R : Size} {Q H : Post} {r r' : Reg → ℕ} {m : ℕ → ℕ} {M : Final.Machine} {b N K S : ℕ} {X : ℕ → ℕ} {h h' : Heap} {j : ℕ} {g : Place} {c d d' x k e v p : Word} {boot : Cmd}

/-- The space of `Final.Runs`, seen from the RAM. -/
theorem near_of_runs {t : ℕ} (run : Final.Runs M S t h p x h' v) (hX : ∀ x, X x = 0) (i : ℕ) (hi : i ≤ t) (s : Final.State)
    (e : Final.steps M i ⟨h, true, p, x, .num 0⟩ = some s) : Near S X p s := by
  obtain ⟨F, f1, f2, f3⟩ := within_iff.1 (run.2 i hi s e)
  exact ⟨F, f3, f1, ⟨f2 _ (by simp), f2 _ (by simp), f2 _ (by simp), f2 _ (by simp)⟩, fun x hx => by rw [hX] at hx; omega⟩

theorem Own.near_to {J : ℕ × ℕ × ℕ} {s : Final.State} (o : Own M b N K X s.heap J (words s.code s.val s.stack e) r m g) (n : Near S X e s) :
    Own M b N S X s.heap J (words s.code s.val s.stack e) r m g :=
  o.bound (let ⟨F, f1, f2, f3, f4⟩ := n; ⟨F, f1, f2, words_in f3, f4⟩)

/-- Halting, in at most `n` instructions. -/
def Stops (R : Size) (P : Program) (n : ℕ) (H : Post) (r : Reg → ℕ) (m : ℕ → ℕ) : Prop := ∃ s', Halts R P n ⟨0, r, m⟩ s' ∧ H s'.reg s'.mem

/-- The number of instructions of the whole program. -/
abbrev size (c : Cmd) : ℕ := c.len + 1

/-- From the state after `opC`, or after the input was read, to the end. -/
theorem steps_rc (F : Fit R M b N) (le : K + 3 ≤ N) {t : ℕ} {z : ℤ} {j : ℕ × ℕ} {s : Final.State} (o : HoldsRc M b N K X j e s r m) (st : Final.steps M t s = some ⟨h', false, c, v, .num z⟩)
    (near : ∀ i ≤ t, ∀ s', Final.steps M i s = some s' → Near K X e s')
    (fin : ∀ r m g, Own M b N K X h' (2, j) (words c v (.num z) e) r m g → wp R endC (fun _ _ => False) H r m) : Stops R (loop (main boot)) (size (main boot) * (t + 1)) H r m := by
  obtain ⟨n, hn, r₁, m₁, h1, g, o⟩ := run_rc (boot := boot) F le t s r m st near o
  have w : wp R (main boot) (fun _ _ => False) H r₁ m₁ := by
    unfold main
    refine wp_no F o (by rw [o.mode.1]; simp) (by norm_num) (by decide) fun r o _ => ?_
    refine wp_yes F o o.mode.1 (by norm_num) (by decide) fun r o _ => ?_
    exact wp_no F o (by rw [(o.regs 2 _ rfl).1, tag_num]; split_ifs <;> omega) (by norm_num) (by decide) fun r o _ => fin r m₁ g o
  obtain ⟨n', hn', s', h2, h3 | h3⟩ := round_loop w
  · exact h3.2.elim
  · exact ⟨s', ⟨n + n', by unfold size; rw [Nat.mul_succ]; omega, steps_trans h1 h2, h3.1⟩, h3.2⟩

/-- After the operation: the answer, and everything is ready for the next one. -/
def After (M : Final.Machine) (b N S : ℕ) (X : ℕ → ℕ) (h' : Heap) (d' p : Word) (z : ℤ) (j : ℕ) : Post := fun r m =>
  r 12 = tag (.num z) ∧ r 13 = z.natAbs ∧ ∃ g, Own M b N S X h' (3, 1, j) (idle d' p) r m g

theorem turn_rc (F : Fit R M b N) (l1 : K + 4 ≤ N) (l2 : S + 3 ≤ N) (q : Op) {t : ℕ} {z : ℤ} (o : Own M b N K X h (3, 1, j) (idle d p) r m g) (hX : ∀ x, X x = 0)
    (run : Final.Runs M S t (Final.cons (q.tree.load h).1 d (q.tree.load h).2).1 p (Final.cons (q.tree.load h).1 d (q.tree.load h).2).2 h' v) (hv : h'.at v = some (d', .num z)) :
    Stops R (loop (main (isC 6 3 opC boot))) (size (main (isC 6 3 opC boot)) * (t + 2)) (After M b N S X h' d' p z j) (opRegs q r) m := by
  have six : opRegs q r 6 = 3 := by
    have := o.mode.1
    cases q with
    | query _ _ => simpa [opRegs, set] using this
    | assign _ v => cases v <;> simpa [opRegs, set] using this
  have l := small F
  have near := near_of_runs run hX
  have w : wp R (main (isC 6 3 opC boot)) (HoldsRc M b N S X (1, j) p ⟨(Final.cons (q.tree.load h).1 d (q.tree.load h).2).1, true, p, (Final.cons (q.tree.load h).1 d (q.tree.load h).2).2, .num 0⟩)
      (fun _ _ => False) (opRegs q r) m := by
    have ne : ∀ {n : ℕ} {r₀ : Reg → ℕ}, set r₀ 23 n 6 = r₀ 6 := set_ne' (by decide)
    have same : ∀ (r : Reg → ℕ) (n : ℕ), set (opRegs q r) 23 n = opRegs q (set r 23 n) := fun r n => by
      cases q with
      | query _ _ => funext i; simp only [opRegs, set]; split_ifs <;> simp_all
      | assign _ v => cases v <;> (funext i; simp only [opRegs, set]; split_ifs <;> simp_all)
    unfold main
    refine wp_isC (l 1 (by norm_num)) (by decide) (fun k => by rw [six] at k; omega) fun _ => ?_
    refine wp_isC (l 2 (by norm_num)) (by decide) (fun k => by rw [ne, six] at k; omega) fun _ => ?_
    refine wp_isC (l 3 (by norm_num)) (by decide) (fun _ => ?_) fun k => by rw [ne, ne, six] at k; exact absurd rfl k
    rw [same, same, same]
    have o' : Own M b N K X h (3, 1, j) (idle d p) (set (set (set r 23 1) 23 2) 23 3) m g := o.scratch fun i hi => by
      have : i ≠ 23 := by rintro rfl; simp at hi
      rw [set_ne' this, set_ne' this, set_ne' this]
    exact wp_mono (fun r m ⟨g, o⟩ => ⟨g, Own.near_to (s := ⟨_, true, p, _, .num 0⟩) o (near 0 (Nat.zero_le _) _ rfl)⟩) (fun _ _ h => h) _ _ _ (wp_opC F l1 q o')
  obtain ⟨n, hn, ⟨pc, r₁, m₁⟩, h1, ⟨rfl, h2⟩ | h2⟩ := round_loop w
  · obtain ⟨c', y, st⟩ := run.1
    obtain ⟨s', ⟨n', hn', h3, h4⟩, h5⟩ := steps_rc (boot := isC 6 3 opC boot) (H := After M b N S X h' d' p z j) F l2 h2 st near fun r m g o => wp_end₁ F o hv
    exact ⟨s', ⟨n + n', by unfold size at *; rw [show t + 2 = t + 1 + 1 by rfl, Nat.mul_succ]; omega, steps_trans h1 h3, h4⟩, h5⟩
  · exact h2.2.elim

end RangeLIS.Ram.Rc
