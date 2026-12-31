import RangeLIS.Machine.RcStep

/-!
# A run of the heap machine, with reference counts

`main boot`: the program is one loop. Register `6` says what to do in a round: `1`: a step of a program that runs; `2`: of one that has returned; if then nothing is left to do, `endC`
gives the result; other numbers: `boot`. `run_rc`: `t` steps are at most `t` rounds, and at no moment more than `K + 3` fives of cells were used, if at most `K` pairs can be reached **at
every moment between two steps**.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Rc

open RangeLIS.Final (Word Heap)
open RangeLIS.Machine.Sim

/-- The end of a run. After preprocessing (register `20` is `0`) the first state of the data structure is in the place 1, and stays there. After an operation, the place 1 has the pair of the
next state, which stays there, and the answer, which goes to the registers `12 13` (sign and size). -/
def endC : Cmd :=
  dropC 0 ;; .op (.const 6 3) ;; isC 20 1 (readC 1 5 6 ;; dropC 1 ;; moveC 1 5 ;; .halt) (.op (.const 20 1) ;; .halt)

def main (boot : Cmd) : Cmd := isC 6 1 codeC <| isC 6 2 (isC (lo 2) 2 frameC endC) boot

/-- `c` again and again. -/
def loop (c : Cmd) : Program := c.code 0 ++ [.jump 0]

variable {R : Size} {Q H : Post} {r r' : Reg → ℕ} {m : ℕ → ℕ} {M : Final.Machine} {b N K : ℕ} {X : ℕ → ℕ} {h h' : Heap} {j : ℕ × ℕ} {g : Place} {c d x k e v : Word} {boot : Cmd}

theorem at_loop (c : Cmd) : At (loop c) 0 (c.code 0) ∧ (loop c)[c.len]? = some (.jump 0) := by
  refine ⟨⟨[], [.jump 0], rfl, rfl⟩, ?_⟩
  have : At (loop c) (0 + (c.code 0).length) [.jump 0] := At.right (l := c.code 0) ⟨[], [], by simp [loop], rfl⟩
  rw [Cmd.length_code, Nat.zero_add] at this
  exact this.head

/-- One round. -/
theorem round_loop {c : Cmd} (w : wp R c Q H r m) : Ends R (loop c) (c.len + 1) 0 Q H ⟨0, r, m⟩ := by
  have := wp_run c 0 Q H r m (at_loop c).1 w
  rw [Nat.zero_add] at this
  exact this.jump (at_loop c).2

/-- At most `K` pairs can be reached from the state, the kept word, and `X`. -/
def Near (K : ℕ) (X : ℕ → ℕ) (e : Word) (s : Final.State) : Prop :=
  ∃ F, Closed F s.heap ∧ F.card ≤ K ∧ (In F s.code ∧ In F s.val ∧ In F s.stack ∧ In F e) ∧ ∀ x, 0 < X x → x ∈ F

theorem words_in {F : Finset ℕ} (a : In F c ∧ In F x ∧ In F k ∧ In F e) : ∀ i w, words c x k e i = some w → In F w := by
  intro i w hw
  unfold words at hw
  split_ifs at hw <;> cases hw
  exacts [a.1, a.2.1, a.2.2.1, a.2.2.2]

/-- The registers and the memory hold the state `s`, and the kept word `e`. -/
def HoldsRc (M : Final.Machine) (b N K : ℕ) (X : ℕ → ℕ) (j : ℕ × ℕ) (e : Word) (s : Final.State) : Post := fun r m =>
  ∃ g, Own M b N K X s.heap (if s.busy then 1 else 2, j) (words s.code s.val s.stack e) r m g

theorem step_rc (F : Fit R M b N) (le : K + 3 ≤ N) {s s' : Final.State} (o : HoldsRc M b N K X j e s r m) (st : StepR M s s') (go : s.busy = true ∨ ∀ z, s.stack ≠ .num z) (nr : Near K X e s') :
    wp R (main boot) (HoldsRc M b N K X j e s') H r m := by
  have back : ∀ r m, Done M b N (K + 3) X j e s' r m → HoldsRc M b N K X j e s' r m := fun r m ⟨g, o⟩ => by
    obtain ⟨G, f1, f2, f3, f4⟩ := nr
    exact ⟨g, o.bound ⟨G, f1, f2, words_in f3, f4⟩⟩
  obtain ⟨g, o⟩ := o
  obtain ⟨h, busy, c, x, k⟩ := s
  unfold main
  cases busy with
  | true =>
    refine wp_yes F o o.mode.1 (by norm_num) (by decide) fun r o _ => ?_
    exact wp_mono (fun r m => back r m) (fun _ _ h => h) _ _ _ (code_spec F le o st)
  | false =>
    have more := go.resolve_left (by simp)
    refine wp_no F o (by rw [o.mode.1]; simp) (by norm_num) (by decide) fun r o _ => ?_
    refine wp_yes F o o.mode.1 (by norm_num) (by decide) fun r o _ => ?_
    refine wp_yes F o ?_ (by norm_num) (by decide) fun r o _ => ?_
    · rw [(o.regs 2 k rfl).1]
      cases k with
      | num z => exact absurd rfl (more z)
      | ptr _ => rfl
    exact wp_mono (fun r m => back r m) (fun _ _ h => h) _ _ _ (frame_spec F le o st more)

/-- **`t` steps are at most `t` rounds**, in `K + 3` fives of cells. -/
theorem run_rc (F : Fit R M b N) (le : K + 3 ≤ N) {z : ℤ} : ∀ (t : ℕ) (s : Final.State) (r : Reg → ℕ) (m : ℕ → ℕ), Final.steps M t s = some ⟨h', false, c, v, .num z⟩ →
    (∀ i ≤ t, ∀ s', Final.steps M i s = some s' → Near K X e s') → HoldsRc M b N K X j e s r m →
      ∃ n ≤ ((main boot).len + 1) * t, ∃ r' m', steps R (loop (main boot)) n ⟨0, r, m⟩ = some ⟨0, r', m'⟩ ∧ HoldsRc M b N K X j e ⟨h', false, c, v, .num z⟩ r' m' := by
  intro t
  induction t with
  | zero => intro s r m e _ h; cases e; exact ⟨0, by simp, r, m, rfl, h⟩
  | succ t ih =>
    intro s r m e nr h
    obtain ⟨s₁, h1, h2⟩ := Option.bind_eq_some_iff.1 (show (Final.step M s).bind _ = some _ from e)
    have nr' : ∀ i ≤ t, ∀ s', Final.steps M i s₁ = some s' → Near K X _ s' := fun i hi s' hs => nr (i + 1) (by omega) s' (by
      change (Final.step M s).bind _ = _
      rw [h1]; exact hs)
    by_cases go : s.busy = true ∨ ∀ z, s.stack ≠ .num z
    · have w := step_rc (H := fun _ _ => False) (boot := boot) F le h (step_cases h1) go (nr' 0 (by omega) s₁ rfl)
      obtain ⟨n, hn, ⟨pc, r₁, m₁⟩, h3, ⟨rfl, h4⟩ | h4⟩ := round_loop w
      · obtain ⟨n', hn', r', m', h5, h6⟩ := ih s₁ r₁ m₁ h2 nr' h4
        exact ⟨n + n', by rw [Nat.mul_succ]; omega, r', m', steps_trans h3 h5, h6⟩
      · exact h4.2.elim
    · simp only [not_or, not_forall, not_not] at go
      obtain ⟨hp, bu, c', v', k⟩ := s
      obtain ⟨go, z', hz⟩ := go
      cases bu with
      | true => exact absurd rfl go
      | false =>
        cases hz
        cases h1
        obtain ⟨n, hn, x⟩ := ih _ r m h2 nr' h
        exact ⟨n, hn.trans (Nat.mul_le_mul_left _ (by omega)), x⟩

end RangeLIS.Ram.Rc
