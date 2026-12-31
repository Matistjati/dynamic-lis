import RangeLIS.Machine.BelowAbove
import RangeLIS.Machine.HandPass

/-!
# A step of the machine that tests for overflow first

`sstep σ q`: as `step σ q`, but before `+ - * /` it tests the two numbers and the result against `2 ^ (L - 1)`, and ends in `trap` if one is larger. The program `sstepC` does this step on a stored state in constant
time and **never traps itself**, if the step would be possible in some setting above `σ` (`sstepC_ev`). A dead state is stored as `(2, 0)`.

* `sstep_same`: if the test is passed, the step is that of every setting above `σ`.
* `sstep_fine`: if all numbers in the state are at most `2 ^ (L - 1)` and `σ` allows no larger ones (`Tight`), the test is passed whenever `σ` can do the step.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open V State

/-- No number above `2 ^ (L - 1)` fits, and none is on the tape. -/
structure Tight (σ : Setting) : Prop where
  fits : ∀ z : ℤ, σ.fits z = true → z.natAbs ≤ 2 ^ (σ.L - 1)
  tape : ∀ (i : ℕ) (z : ℤ), σ.tape i = some z → z.natAbs ≤ 2 ^ (σ.L - 1)

/-- All numbers in a value are at most `N`. -/
def V.Bdd (N : ℕ) : V → Prop
  | int z => z.natAbs ≤ N
  | pair a b => a.Bdd N ∧ b.Bdd N

def State.Bdd (N : ℕ) : State → Prop
  | run c x s => c.Bdd N ∧ x.Bdd N ∧ s.Bdd N
  | ret x s => x.Bdd N ∧ s.Bdd N
  | trap => True

/-! ### The test -/

/-- The operation `o` on `a`, `b`: are they and the result at most `N`? -/
def Okay (N : ℕ) (o a b : ℤ) : Prop := a.natAbs ≤ N ∧ b.natAbs ≤ N ∧ (o = 3 → (a + b).natAbs ≤ N) ∧ (o = 4 → (a - b).natAbs ≤ N) ∧ (o = 5 → (a * b).natAbs ≤ N)

instance (N : ℕ) (o a b : ℤ) : Decidable (Okay N o a b) := by unfold Okay; infer_instance

/-- The same, computed without a number above `N`. -/
def okS (o M a b : ℤ) : Steps Bool :=
  if M < a then pure false else if a < -M then pure false else if M < b then pure false else if b < -M then pure false
  else if o = 3 then (if b < 0 then pure (decide (-M - b ≤ a)) else pure (decide (a ≤ M - b)))
  else if o = 4 then (if b < 0 then pure (decide (a ≤ M + b)) else pure (decide (b - M ≤ a)))
  else if o = 5 then
    (if b = 0 then pure true else if b < 0 then (if a < M / b then pure false else pure (decide (a ≤ -(M / b)))) else (if M / b < a then pure false else pure (decide (-(M / b) ≤ a))))
  else pure true

auto okS

theorem okS_cost (o M a b : ℤ) : (okS o M a b).cost = 0 := by unfold okS; split_ifs <;> rfl

theorem mul_le_iff {M a b : ℤ} (hb : 0 < b) : |a * b| ≤ M ↔ |a| ≤ M / b := by rw [abs_mul, abs_of_pos hb]; exact (Int.le_ediv_iff_mul_le hb).symm

theorem okS_val (N : ℕ) (o a b : ℤ) : (okS o N a b).val = decide (Okay N o a b) := by
  have key : 0 < b → ((a * b).natAbs ≤ N ↔ -((N : ℤ) / b) ≤ a ∧ a ≤ (N : ℤ) / b) := fun hb => by
    rw [← abs_le, ← mul_le_iff hb, Int.abs_eq_natAbs]; exact Int.ofNat_le.symm
  have key' : b < 0 → ((a * b).natAbs ≤ N ↔ (N : ℤ) / b ≤ a ∧ a ≤ -((N : ℤ) / b)) := fun hb => by
    have h : (0 : ℤ) < -b := by omega
    have e : (a * b).natAbs = (a * -b).natAbs := by rw [mul_neg, Int.natAbs_neg]
    have e' : (N : ℤ) / b = -((N : ℤ) / -b) := by rw [Int.ediv_neg, neg_neg]
    rw [e, e', neg_neg, ← abs_le, ← mul_le_iff h, Int.abs_eq_natAbs]; exact Int.ofNat_le.symm
  unfold okS Okay
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 <;> simp only [Steps.val_pure] <;> symm
  · exact decide_eq_false (by omega)
  · exact decide_eq_false (by omega)
  · exact decide_eq_false (by omega)
  · exact decide_eq_false (by omega)
  · exact decide_eq_decide.2 (by subst h5; simp; omega)
  · exact decide_eq_decide.2 (by subst h5; simp; omega)
  · exact decide_eq_decide.2 (by subst h7; simp; omega)
  · exact decide_eq_decide.2 (by subst h7; simp; omega)
  · exact decide_eq_true (by subst h9 h10; simp; omega)
  · exact decide_eq_false (by subst h9; simp [key' h11]; omega)
  · exact decide_eq_decide.2 (by subst h9; simp [key' h11]; omega)
  · exact decide_eq_false (by subst h9; simp [key (by omega)]; omega)
  · exact decide_eq_decide.2 (by subst h9; simp [key (by omega)]; omega)
  · exact decide_eq_true (by refine ⟨by omega, by omega, fun h => absurd h h5, fun h => absurd h h7, fun h => absurd h h9⟩)

theorem okS_safe (σ : Setting) (o a b : ℤ) : C.RangeLIS.Machine.okS.Safe σ o ((2 ^ (σ.L - 1) : ℕ) : ℤ) a b := by
  have f : ∀ z : ℤ, z.natAbs ≤ 2 ^ (σ.L - 1) → σ.fits z = true := σ.small
  unfold C.RangeLIS.Machine.okS.Safe
  generalize 2 ^ (σ.L - 1) = N at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> exact f _ (by omega)

/-- Is the state ready for its next step? Only `+ - * /` are tested. -/
def pass (N : ℕ) : State → Bool
  | run (pair (int i) (int o)) (pair (int a) (int b)) _ => if i = 5 ∧ (o = 3 ∨ o = 4 ∨ o = 5 ∨ o = 6) then decide (Okay N o a b) else true
  | _ => true

/-- A step after the test. -/
def sstep (σ : Setting) (q : State) : State := if pass (2 ^ (σ.L - 1)) q then step σ q else trap

variable {σ τ : Setting}

theorem natAbs_ediv_le (a b : ℤ) : (a / b).natAbs ≤ a.natAbs := by simpa using Int.natAbs_ediv_le_natAbs a b

theorem op_pass (h : Above σ τ) {o : ℕ} {x s v : V} (hp : pass (2 ^ (σ.L - 1)) (run (pair (int 5) (int o)) x s) = true) (e : op τ o x = some v) : op σ o x = some v := by
  have put : ∀ z : ℤ, z.natAbs ≤ 2 ^ (σ.L - 1) → τ.put z = some v → σ.put z = some v := fun z hz e => by
    unfold Setting.put at e ⊢
    rw [ite_eq_left (h.fits z (σ.small z hz))] at e
    rw [ite_eq_left (σ.small z hz)]; exact e
  unfold op at e ⊢
  split at e
  all_goals first
    | exact e
    | (rw [h.tape] at e; exact e)
    | (rw [h.word] at e; exact e)
    | skip
  all_goals
    simp only [pass, Okay] at hp
    simp at hp
    refine put _ ?_ e
  · exact hp.2.2
  · exact hp.2.2
  · exact hp.2.2
  · exact (natAbs_ediv_le _ _).trans hp.1

/-- After the test, the step of a setting above `σ`. -/
theorem sstep_same (h : Above σ τ) {q : State} (hp : pass (2 ^ (σ.L - 1)) q = true) (ne : step τ q ≠ trap) : step σ q = step τ q := by
  unfold step at ne ⊢
  split at ne <;> try rfl
  rename_i o x s
  cases h1 : op τ o x with
  | none => rw [h1] at ne; exact absurd rfl ne
  | some v =>
    have h2 := op_pass h (s := s) hp h1
    simp only [h2]

theorem sstep_eq (h : Above σ τ) {q : State} (ne : step τ q ≠ trap) (ns : sstep σ q ≠ trap) : sstep σ q = step τ q := by
  unfold sstep at ns ⊢
  split_ifs at ns ⊢ with hp
  · exact sstep_same h hp ne
  · exact absurd rfl ns

/-! ### All numbers stay small -/

theorem V.Bdd.mono {N N' : ℕ} (h : N ≤ N') : ∀ {v : V}, v.Bdd N → v.Bdd N'
  | int _, b => le_trans b h
  | pair _ _, ⟨a, b⟩ => ⟨a.mono h, b.mono h⟩

theorem op_bdd (tight : Tight σ) (word : σ.word = σ.L) {o : ℕ} {x v : V} (hx : x.Bdd (2 ^ (σ.L - 1))) (e : op σ o x = some v) : v.Bdd (2 ^ (σ.L - 1)) := by
  have put : ∀ z : ℤ, σ.put z = some v → v.Bdd (2 ^ (σ.L - 1)) := fun z e => by
    unfold Setting.put at e
    split_ifs at e with f
    cases e; exact tight.fits z f
  have one : (1 : ℕ) ≤ 2 ^ (σ.L - 1) := Nat.one_le_two_pow
  unfold op at e
  split at e
  · cases e; exact hx
  · cases e; exact hx.1
  · cases e; exact hx.2
  · exact put _ e
  · exact put _ e
  · exact put _ e
  · exact put _ e
  · cases e; change Int.natAbs _ ≤ _; split_ifs <;> simp [one]
  · cases e; change Int.natAbs _ ≤ _; split_ifs <;> simp [one]
  · obtain ⟨z, h1, rfl⟩ := Option.map_eq_some_iff.1 e
    exact tight.tape _ _ h1
  · cases e
    change (σ.word : ℤ).natAbs ≤ _
    rw [word, Int.natAbs_natCast]
    have : σ.L - 1 < 2 ^ (σ.L - 1) := Nat.lt_two_pow_self
    omega
  · cases e

theorem step_bdd (tight : Tight σ) (word : σ.word = σ.L) {q : State} (hq : q.Bdd (2 ^ (σ.L - 1))) : (step σ q).Bdd (2 ^ (σ.L - 1)) := by
  have z : ∀ z : ℤ, z.natAbs ≤ 2 → z.natAbs ≤ 2 ^ (σ.L - 1) := fun z hz => hz.trans (Nat.le_self_pow (by have := σ.pos; omega) 2)
  unfold step
  split
  case h_6 =>
    split
    · rename_i h; exact ⟨op_bdd tight word hq.2.1 h, hq.2.2⟩
    · trivial
  all_goals simp only [State.Bdd, V.Bdd] at hq ⊢
  case h_4 => split_ifs <;> simp_all [V.Bdd]
  all_goals first
    | trivial
    | (refine ⟨?_, ?_, ?_⟩ <;> first | tauto | (refine ⟨⟨z _ (by decide), ?_⟩, ?_⟩ <;> tauto))
    | (refine ⟨?_, ?_⟩ <;> tauto)

/-- **The test never fails in a good run.** -/
theorem sstep_fine (tight : Tight σ) {q : State} (hq : q.Bdd (2 ^ (σ.L - 1))) (ne : step σ q ≠ trap) : sstep σ q = step σ q := by
  unfold sstep
  refine ite_eq_left ?_
  unfold pass
  split
  · rename_i i o a b s
    split_ifs with h
    · obtain ⟨rfl, h⟩ := h
      have fit : ∀ z : ℤ, σ.put z ≠ none → z.natAbs ≤ 2 ^ (σ.L - 1) := fun z hz => by
        unfold Setting.put at hz
        split_ifs at hz with f
        · exact tight.fits z f
        · exact absurd rfl hz
      have key : ∀ k : ℕ, o = k → op σ k (pair (int a) (int b)) ≠ none := fun k e h0 => ne (by
        subst e
        change (match op σ k (pair (int a) (int b)) with | some v => ret v s | none => trap) = trap
        rw [h0])
      refine decide_eq_true ⟨hq.2.1.1, hq.2.1.2, fun e => fit _ (key 3 e), fun e => fit _ (key 4 e), fun e => fit _ (key 5 e)⟩
    · rfl
  · rfl

end RangeLIS.Machine
