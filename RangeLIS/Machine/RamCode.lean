import RangeLIS.Machine.Ram
import Mathlib.Tactic.Linarith

/-!
# Programs with `if` instead of jumps, for the proofs

`Cmd` has sequences and cases; `Cmd.code` makes RAM instructions of it. `wp R c Q H r m`: started with registers `r` and memory `m`, the program `c` never stops without a
result, and either comes to its end in a state with `Q` or halts in a state with `H`. `wp_run`: then the RAM does this, in at most as many steps as `c` has instructions
(there are no loops in a `Cmd`).
-/

set_option autoImplicit false

namespace RangeLIS.Ram

inductive Cmd where
  | op (i : Instr)
  | skip
  | halt
  | seq (c d : Cmd)
  | ifEq (a b : Reg) (c d : Cmd)
  | ifLt (a b : Reg) (c d : Cmd)

infixr:60 " ;; " => Cmd.seq

namespace Cmd

def len : Cmd → ℕ
  | op _ => 1
  | skip => 0
  | halt => 1
  | seq c d => c.len + d.len
  | ifEq _ _ c d => c.len + d.len + 2
  | ifLt _ _ c d => c.len + d.len + 2

/-- The instructions, when the first one gets the number `p`. -/
def code : Cmd → ℕ → Program
  | op i, _ => [i]
  | skip, _ => []
  | halt, _ => [.halt]
  | seq c d, p => c.code p ++ d.code (p + c.len)
  | ifEq a b c d, p => .jeq a b (p + d.len + 2) :: (d.code (p + 1) ++ .jump (p + d.len + 2 + c.len) :: c.code (p + d.len + 2))
  | ifLt a b c d, p => .jlt a b (p + d.len + 2) :: (d.code (p + 1) ++ .jump (p + d.len + 2 + c.len) :: c.code (p + d.len + 2))

theorem length_code : ∀ (c : Cmd) (p : ℕ), (c.code p).length = c.len
  | op _, _ => rfl
  | skip, _ => rfl
  | halt, _ => rfl
  | seq c d, p => by simp only [code, len, List.length_append, length_code c, length_code d]
  | ifEq a b c d, p => by simp only [code, len, List.length_append, List.length_cons, length_code c, length_code d]; omega
  | ifLt a b c d, p => by simp only [code, len, List.length_append, List.length_cons, length_code c, length_code d]; omega

end Cmd

open Cmd

/-- A property of registers and memory. -/
abbrev Post := (Reg → ℕ) → (ℕ → ℕ) → Prop

def wp (R : Size) : Cmd → Post → Post → Post
  | op i, Q, _, r, m => match i with
    | .const d n => n < 2 ^ R.w ∧ Q (set r d n) m
    | .move d a => Q (set r d (r a)) m
    | .add d a b => r a + r b < 2 ^ R.w ∧ Q (set r d (r a + r b)) m
    | .sub d a b => r b ≤ r a ∧ Q (set r d (r a - r b)) m
    | .mul d a b => r a * r b < 2 ^ R.w ∧ Q (set r d (r a * r b)) m
    | .div d a b => r b ≠ 0 ∧ Q (set r d (r a / r b)) m
    | .load d a => r a < R.cells ∧ Q (set r d (m (r a))) m
    | .store a b => r a < R.cells ∧ Q r (set m (r a) (r b))
    | _ => False
  | skip, Q, _, r, m => Q r m
  | halt, _, H, r, m => H r m
  | seq c d, Q, H, r, m => wp R c (wp R d Q H) H r m
  | ifEq a b c d, Q, H, r, m => if r a = r b then wp R c Q H r m else wp R d Q H r m
  | ifLt a b c d, Q, H, r, m => if r a < r b then wp R c Q H r m else wp R d Q H r m

variable {R : Size} {P : Program}

theorem wp_mono {Q Q' H H' : Post} (hQ : ∀ r m, Q r m → Q' r m) (hH : ∀ r m, H r m → H' r m) : ∀ (c : Cmd) (r : Reg → ℕ) (m : ℕ → ℕ), wp R c Q H r m → wp R c Q' H' r m
  | op i, r, m, h => by cases i <;> first | exact hQ _ _ h | exact ⟨h.1, hQ _ _ h.2⟩ | exact h.elim
  | skip, r, m, h => hQ r m h
  | halt, r, m, h => hH r m h
  | seq c d, r, m, h => wp_mono (fun r m => wp_mono hQ hH d r m) hH c r m h
  | ifEq a b c d, r, m, h => by
    unfold wp at h ⊢
    split_ifs at h ⊢
    exacts [wp_mono hQ hH c r m h, wp_mono hQ hH d r m h]
  | ifLt a b c d, r, m, h => by
    unfold wp at h ⊢
    split_ifs at h ⊢
    exacts [wp_mono hQ hH c r m h, wp_mono hQ hH d r m h]

theorem steps_add (R : Size) (P : Program) : ∀ (i j : ℕ) (s : State), steps R P (i + j) s = (steps R P i s).bind (steps R P j)
  | 0, j, s => by simp [steps]
  | i + 1, j, s => by
    rw [Nat.succ_add]
    simp only [steps]
    cases step R P s with
    | none => rfl
    | some s' => exact steps_add R P i j s'

theorem steps_trans {i j : ℕ} {s s' s'' : State} (h : steps R P i s = some s') (h' : steps R P j s' = some s'') : steps R P (i + j) s = some s'' := by
  rw [steps_add, h]; exact h'

/-- The instructions `l` stand in `P` from number `p` on. -/
def At (P : Program) (p : ℕ) (l : Program) : Prop := ∃ A B, P = A ++ (l ++ B) ∧ A.length = p

theorem At.left {p : ℕ} {l l' : Program} : At P p (l ++ l') → At P p l
  | ⟨A, B, h, e⟩ => ⟨A, l' ++ B, by rw [h, List.append_assoc], e⟩

theorem At.right {p : ℕ} {l l' : Program} : At P p (l ++ l') → At P (p + l.length) l'
  | ⟨A, B, h, e⟩ => ⟨A ++ l, B, by simp [h], by simp [e]⟩

theorem At.head {p : ℕ} {i : Instr} {l : Program} : At P p (i :: l) → P[p]? = some i
  | ⟨A, B, h, e⟩ => by subst h e; simp

theorem At.tail {p : ℕ} {i : Instr} {l : Program} (h : At P p (i :: l)) : At P (p + 1) l := At.right (l := [i]) h

/-- Where the program is after `c`: at its end with `Q`, or it has halted with `H`. -/
def Ends (R : Size) (P : Program) (t p : ℕ) (Q H : Post) (s : State) : Prop :=
  ∃ k ≤ t, ∃ s', steps R P k s = some s' ∧ (s'.pc = p ∧ Q s'.reg s'.mem ∨ P[s'.pc]? = some .halt ∧ H s'.reg s'.mem)

theorem Ends.cons {t p : ℕ} {Q H : Post} {s s' : State} (h : step R P s = some s') (e : Ends R P t p Q H s') : Ends R P (t + 1) p Q H s :=
  let ⟨k, hk, s'', h1, h2⟩ := e
  ⟨k + 1, by omega, s'', by simp only [steps, h]; exact h1, h2⟩

theorem Ends.jump {t p q : ℕ} {Q H : Post} {s : State} (e : Ends R P t q Q H s) (h : P[q]? = some (.jump p)) : Ends R P (t + 1) p Q H s := by
  obtain ⟨k, hk, s', h1, h2 | h2⟩ := e
  · refine ⟨k + 1, by omega, { s' with pc := p }, steps_trans h1 ?_, .inl ⟨rfl, h2.2⟩⟩
    simp [steps, step, h2.1, h]
  · exact ⟨k, by omega, s', h1, .inr h2⟩

theorem Ends.mono {t t' p : ℕ} {Q H : Post} {s : State} (e : Ends R P t p Q H s) (h : t ≤ t') : Ends R P t' p Q H s :=
  let ⟨k, hk, x⟩ := e; ⟨k, hk.trans h, x⟩

theorem wp_run : ∀ (c : Cmd) (p : ℕ) (Q H : Post) (r : Reg → ℕ) (m : ℕ → ℕ), At P p (c.code p) → wp R c Q H r m → Ends R P c.len (p + c.len) Q H ⟨p, r, m⟩
  | op i, p, Q, H, r, m, a, h => by
    have e := a.head
    have go : ∀ (r' : Reg → ℕ) (m' : ℕ → ℕ), step R P ⟨p, r, m⟩ = some ⟨p + 1, r', m'⟩ → Q r' m' → Ends R P 1 (p + 1) Q H ⟨p, r, m⟩ := fun r' m' h1 h2 =>
      ⟨1, le_rfl, ⟨p + 1, r', m'⟩, by simp [steps, h1], .inl ⟨rfl, h2⟩⟩
    cases i with
    | const d n => exact go _ _ (by simp only [step, e]; exact ite_eq_left h.1) h.2
    | move d b => exact go _ _ (by simp only [step, e]; rfl) h
    | add d b c => exact go _ _ (by simp only [step, e]; exact ite_eq_left h.1) h.2
    | sub d b c => exact go _ _ (by simp only [step, e]; exact ite_eq_left h.1) h.2
    | mul d b c => exact go _ _ (by simp only [step, e]; exact ite_eq_left h.1) h.2
    | div d b c => exact go _ _ (by simp only [step, e]; exact ite_eq_left h.1) h.2
    | load d b => exact go _ _ (by simp only [step, e]; exact ite_eq_left h.1) h.2
    | store b c => exact go _ _ (by simp only [step, e]; exact ite_eq_left h.1) h.2
    | jump _ => exact h.elim
    | jlt _ _ _ => exact h.elim
    | jeq _ _ _ => exact h.elim
    | halt => exact h.elim
  | skip, p, Q, H, r, m, a, h => ⟨0, le_rfl, _, rfl, .inl ⟨rfl, h⟩⟩
  | halt, p, Q, H, r, m, a, h => ⟨0, by omega, _, rfl, .inr ⟨a.head, h⟩⟩
  | seq c d, p, Q, H, r, m, a, h => by
    obtain ⟨k, hk, ⟨p', r', m'⟩, h1, h2 | h2⟩ := wp_run c p _ H r m a.left h
    · obtain ⟨h3, h4⟩ := h2
      subst h3
      have a' := a.right
      rw [length_code] at a'
      obtain ⟨k', hk', s'', h5, h6⟩ := wp_run d (p + c.len) Q H r' m' a' h4
      refine ⟨k + k', by simp only [len]; omega, s'', steps_trans h1 h5, ?_⟩
      rwa [show p + (seq c d).len = p + c.len + d.len by simp only [len]; omega]
    · exact ⟨k, by simp only [len]; omega, _, h1, .inr h2⟩
  | ifEq a b c d, p, Q, H, r, m, at_, h => by
    have e := at_.head
    have a1 := at_.tail
    have a2 := a1.right
    rw [length_code] at a2
    unfold wp at h
    have hp : p + (ifEq a b c d).len = p + d.len + 2 + c.len := by simp only [len]; omega
    rw [hp]
    split_ifs at h with hab
    · have a3 := a2.tail
      rw [show p + 1 + d.len + 1 = p + d.len + 2 by omega] at a3
      exact ((wp_run c _ Q H r m a3 h).cons (s := ⟨p, r, m⟩) (by simp only [step, e, hab, ite_true])).mono (by simp only [len]; omega)
    · have := (wp_run d _ Q H r m a1.left h).jump a2.head
      exact (this.cons (s := ⟨p, r, m⟩) (by simp only [step, e, hab, ite_false])).mono (by simp only [len]; omega)
  | ifLt a b c d, p, Q, H, r, m, at_, h => by
    have e := at_.head
    have a1 := at_.tail
    have a2 := a1.right
    rw [length_code] at a2
    unfold wp at h
    have hp : p + (ifLt a b c d).len = p + d.len + 2 + c.len := by simp only [len]; omega
    rw [hp]
    split_ifs at h with hab
    · have a3 := a2.tail
      rw [show p + 1 + d.len + 1 = p + d.len + 2 by omega] at a3
      exact ((wp_run c _ Q H r m a3 h).cons (s := ⟨p, r, m⟩) (by simp only [step, e, hab, ite_true])).mono (by simp only [len]; omega)
    · have := (wp_run d _ Q H r m a1.left h).jump a2.head
      exact (this.cons (s := ⟨p, r, m⟩) (by simp only [step, e, hab, ite_false])).mono (by simp only [len]; omega)

end RangeLIS.Ram
