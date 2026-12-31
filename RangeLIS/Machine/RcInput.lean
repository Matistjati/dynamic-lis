import RangeLIS.Machine.RcBoot

/-!
# The complete RAM program, and the two passes over the array

`whole cold two`: the RAM program; `cold` is its first round, which writes the programs of the heap machine into the memory (`RcTable.lean`). `pass_rc`, `back_rc`: each pass takes one round for each entry.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Rc

open RangeLIS.Final (Word Heap Op Tree cell)
open RangeLIS.Machine.Sim

/-- What to do with register `6` as `0`, `3`, `4`, `5`. -/
def boot (cold : Cmd) (two : Bool) : Cmd := isC 6 3 opC <| isC 6 0 cold <| isC 6 4 passC (backC two)

/-- **The RAM program**, as a loop. -/
def whole (cold : Cmd) (two : Bool) : Cmd := main (boot cold two)

/-- The parameters of `init`. -/
def param (two : Bool) (x y : ℕ) : Tree := if two then .pair (.num x) (.num y) else .num x

variable {R : Size} {Q Q' H : Post} {r r' : Reg → ℕ} {m m' : ℕ → ℕ} {M : Final.Machine} {a b E N K K' n x y k k' : ℕ} {h : Heap} {J : ℕ × ℕ × ℕ} {O O' : Slot → Option Word}
  {Y Y' : ℕ → Option Word} {Z Z' : ℕ → Option (ℕ × ℕ)} {g : Place} {w c p v : Word} {two : Bool} {C cold : Cmd}

/-! ### Rounds -/

/-- After at most `k` rounds of the loop. -/
def Reach (R : Size) (C : Cmd) (k : ℕ) (Q : Post) : Post := fun r m => ∃ i ≤ size C * k, ∃ r' m', steps R (loop C) i ⟨0, r, m⟩ = some ⟨0, r', m'⟩ ∧ Q r' m'

theorem Reach.one (w : wp R C Q (fun _ _ => False) r m) : Reach R C 1 Q r m := by
  obtain ⟨i, hi, ⟨pc, r', m'⟩, h1, ⟨rfl, h2⟩ | h2⟩ := round_loop w
  · exact ⟨i, by unfold size; omega, r', m', h1, h2⟩
  · exact h2.2.elim

theorem Reach.trans (h : Reach R C k Q r m) (h' : ∀ r m, Q r m → Reach R C k' Q' r m) : Reach R C (k + k') Q' r m := by
  obtain ⟨i, hi, r₁, m₁, h1, h2⟩ := h
  obtain ⟨i', hi', r₂, m₂, h3, h4⟩ := h' _ _ h2
  exact ⟨i + i', by rw [Nat.mul_add]; omega, r₂, m₂, steps_trans h1 h3, h4⟩

theorem Reach.stops (h : Reach R C k Q r m) (h' : ∀ r m, Q r m → Stops R (loop C) (size C * k') H r m) : Stops R (loop C) (size C * (k + k')) H r m := by
  obtain ⟨i, hi, r₁, m₁, h1, h2⟩ := h
  obtain ⟨s', ⟨i', hi', h3, h4⟩, h5⟩ := h' _ _ h2
  exact ⟨s', ⟨i + i', by rw [Nat.mul_add]; omega, steps_trans h1 h3, h4⟩, h5⟩

/-- The case for a value of register `6`. -/
theorem wp_whole (hw : 4 ≤ R.w) (q : ∀ r', (∀ j ≠ 23, r' j = r j) →
    r 6 = 0 ∧ wp R cold Q H r' m ∨ r 6 = 4 ∧ wp R passC Q H r' m ∨ r 6 = 5 ∧ wp R (backC two) Q H r' m) : wp R (whole cold two) Q H r m := by
  have l : ∀ n < 16, n < 2 ^ R.w := fun n hn => lt_of_lt_of_le hn (by have := Nat.pow_le_pow_right (n := 2) (by norm_num) hw; omega)
  have h6 : r 6 = 0 ∨ r 6 = 4 ∨ r 6 = 5 := (q r fun _ _ => rfl).imp And.left (Or.imp And.left And.left)
  have ne : ∀ {n : ℕ} {r₀ : Reg → ℕ}, set r₀ 23 n 6 = r₀ 6 := set_ne' (by decide)
  have same : ∀ {n : ℕ} {r₀ : Reg → ℕ} (_ : ∀ j ≠ 23, r₀ j = r j), ∀ j ≠ 23, set r₀ 23 n j = r j := fun e j hj => (set_ne' hj).trans (e j hj)
  unfold whole main boot
  refine wp_isC (l 1 (by norm_num)) (by decide) (fun k => by omega) fun _ => ?_
  refine wp_isC (l 2 (by norm_num)) (by decide) (fun k => by rw [ne] at k; omega) fun _ => ?_
  refine wp_isC (l 3 (by norm_num)) (by decide) (fun k => by rw [ne, ne] at k; omega) fun _ => ?_
  refine wp_isC (l 0 (by norm_num)) (by decide) (fun k => ?_) fun k0 => ?_
  · rw [ne, ne, ne] at k
    obtain q | q | q := q _ (same (same (same (same fun _ _ => rfl))))
    exacts [q.2, by omega, by omega]
  rw [ne, ne, ne] at k0
  refine wp_isC (l 4 (by norm_num)) (by decide) (fun k => ?_) fun k => ?_ <;> rw [ne, ne, ne, ne] at k <;>
    obtain q | q | q := q _ (same (same (same (same (same fun _ _ => rfl)))))
  exacts [by omega, q.2, by omega, by omega, by omega, q.2]

/-! ### The passes -/

theorem Waits.scratch {ws : List Word} {l : List (Option ℤ)} (o : Waits M a E N K h J O ws l r m) (e : ∀ j ≠ 23, r' j = r j) : Waits M a E N K h J O ws l r' m :=
  let ⟨g, o⟩ := o; ⟨g, o.scratch fun j hj => e j (by rintro rfl; simp at hj)⟩

theorem Waits.six {ws : List Word} {l : List (Option ℤ)} (o : Waits M a E N K h J O ws l r m) : r 6 = J.1 := let ⟨_, o⟩ := o; o.own.mode.1

/-- The first pass, and the round after it. -/
theorem pass_rc (F : Fit R M (a + 2 * E + 1) N) (hE : n ≤ E) : ∀ (l : List (Option ℤ)) (ws : List Word) {K : ℕ} {h : Heap} {r : Reg → ℕ} {m : ℕ → ℕ}, ws.length + l.length = n → K + l.length ≤ N →
    Waits M a E N K h (4, a + 2 * n, a + 2 * ws.length) (given a n x y (some c) (some p)) ws l r m → Reach R (whole cold two) (l.length + 1)
      (Waits M a E N (K + l.length) (cells l h).1 (5, a + 2 * n, a + 2 * (ws ++ (cells l h).2).length) (put (given a n x y (some c) (some p)) 5 (some (.num 0))) (ws ++ (cells l h).2) []) r m
  | [], ws, K, h, r, m, hl, _, o => by
    refine Reach.one (wp_whole F.four fun r' e => .inr (.inl ⟨o.six, ?_⟩))
    obtain ⟨g, o⟩ := o.scratch e
    unfold passC wp
    rw [ite_eq_left (by rw [o.own.mode.2.1, o.own.mode.2.2, ← hl]; simp)]
    simp only [wp_seqs]
    refine wp_lit F o.own (d := 5) (z := 0) rfl rfl fun r o' => wp_mode F o' fun r o' => ⟨g, ?_⟩
    simp only [cells, List.append_nil]
    exact o.regs o' rfl
  | e :: l, ws, K, h, r, m, hl, hK, o => by
    simp only [List.length_cons] at hl hK ⊢
    have one := Reach.one (C := whole cold two) (wp_whole (Q := Waits M a E N (K + 1) ((cell e).load h).1 (4, a + 2 * n, a + 2 * (ws ++ [((cell e).load h).2]).length)
      (given a n x y (some c) (some p)) (ws ++ [((cell e).load h).2]) l) F.four fun r' e => .inr (.inl ⟨o.six, wp_pass F (by omega) (by omega) hE (o.scratch e)⟩))
    have := one.trans fun r m o => pass_rc F hE l (ws ++ [((cell e).load h).2]) (by simp; omega) (by omega) o
    rw [show 1 + (l.length + 1) = l.length + 1 + 1 by omega, List.append_assoc, List.singleton_append, show K + 1 + l.length = K + (l.length + 1) by omega] at this
    exact this

/-- The second pass. -/
theorem back_rc (F : Fit R M (a + 2 * E + 1) N) (us : List Word) : ∀ {K : ℕ} {h : Heap} {v : Word} {r : Reg → ℕ} {m : ℕ → ℕ}, us.length ≤ E → K + us.length ≤ N →
    Waits M a E N K h (5, a + 2 * n, a + 2 * us.length) (put (given a n x y (some c) (some p)) 5 (some v)) us [] r m → Reach R (whole cold two) us.length
      (Waits M a E N (K + us.length) (link us (h, v)).1 (5, a + 2 * n, a) (put (given a n x y (some c) (some p)) 5 (some (link us (h, v)).2)) [] []) r m := by
  induction us using List.reverseRecOn with
  | nil => intro K h v r m _ _ o; exact ⟨0, by omega, r, m, rfl, o⟩
  | append_singleton us u ih =>
    intro K h v r m hE hK o
    rw [List.length_append, List.length_singleton] at hE hK
    have one := Reach.one (C := whole cold two) (wp_whole (Q := Waits M a E N (K + 1) (Final.cons h u v).1 (5, a + 2 * n, a + 2 * us.length)
      (put (given a n x y (some c) (some p)) 5 (some (Final.cons h u v).2)) us []) F.four fun r' e => .inr (.inr ⟨o.six, wp_back F (by omega) (by omega) (o.scratch e)⟩))
    have := one.trans fun r m o => ih (by omega) (by omega) o
    rw [link_last, List.length_append, List.length_singleton, show us.length + 1 = 1 + us.length by omega, ← Nat.add_assoc]
    exact this

end RangeLIS.Ram.Rc
