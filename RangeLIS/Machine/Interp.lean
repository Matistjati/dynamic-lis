import RangeLIS.Machine.Rules

/-!
# The machine runs itself

A state of the machine is a value (`enc`), and there is a program `stepC` that makes one step of it, in constant time. `loopC` makes `j` steps, or
fewer if the state has halted. This is what `Later` needs: a computation that was started is a value, and going on with it for `k` steps is a
program. The stack of such a computation ends in the frame `bot`, on which a result rests for ever.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open V State

variable {σ : Setting}

/-- A state as a value. -/
def enc : State → V
  | run c x s => pair (int 0) (pair c (pair x s))
  | ret x s => pair (int 1) (pair x s)
  | trap => int 0

def bot : V := pair (pair (int 3) (int 0)) (int 0)

/-- The stacks that arise from `bot`. -/
inductive Stk : V → Prop where
  | bot : Stk bot
  | f0 {b s : V} : Stk s → Stk (pair (pair (int 0) b) s)
  | f1 {b x s : V} : Stk s → Stk (pair (pair (int 1) (pair b x)) s)
  | f2 {u s : V} : Stk s → Stk (pair (pair (int 2) u) s)

def Good : State → Prop
  | run _ _ s => Stk s
  | ret _ s => Stk s
  | trap => False

/-- Is the integer at `p` equal to `i`? Then `a`, else `b`, on the same argument. -/
def tst (p : List Bool) (i : ℕ) (a b : V) : V := seq (both (seq (both (path p) (quote (int i))) (prim 8)) ident) (branch a b)

theorem tst_true {p : List Bool} {i : ℕ} {a b x v : V} {t : ℕ} (hp : x.has p = true) (e : x.at p = int i) (h : Ev σ a x v t) :
    Ev σ (tst p i a b) x v (t + 3 * p.length + 20) := by
  have h1 : Ev σ (seq (both (path p) (quote (int i))) (prim 8)) x (int 1) _ :=
    Ev.arith (p := i) (q := i) (o := 8) ((e ▸ Ev.path p x hp).both (Ev.quote _ _)) (by change some (int (if _ then _ else _)) = _; simp)
  exact ((h1.both Ev.ident).seq (Ev.branch_true (by decide) h)).mono (by omega)

theorem tst_false {p : List Bool} {i : ℕ} {j : ℤ} {a b x v : V} {t : ℕ} (hp : x.has p = true) (e : x.at p = int j) (ne : j ≠ i) (h : Ev σ b x v t) :
    Ev σ (tst p i a b) x v (t + 3 * p.length + 20) := by
  have h1 : Ev σ (seq (both (path p) (quote (int i))) (prim 8)) x (int 0) _ :=
    Ev.arith (p := j) (q := i) (o := 8) ((e ▸ Ev.path p x hp).both (Ev.quote _ _)) (by change some (int (if _ then _ else _)) = _; simp [ne])
  exact ((h1.both Ev.ident).seq (Ev.branch_false h)).mono (by omega)

/-! ### One step; the paths are in `(0, (c, (x, s)))` and `(1, (v, (frame, s)))` -/

abbrev pc : List Bool := [true, false]
abbrev px : List Bool := [true, true, false]
abbrev ps : List Bool := [true, true, true]

/-- The state `run c x s` from programs for the parts. -/
def mkRun (c x s : V) : V := both (quote (int 0)) (both c (both x s))
def mkRet (v s : V) : V := both (quote (int 1)) (both v s)

def runC : V :=
  tst [true, false, false] 0 (mkRet (path [true, false, true]) (path ps)) <|
  tst [true, false, false] 1 (mkRun (path [true, false, true, false]) (path px) (both (both (quote (int 0)) (path [true, false, true, true])) (path ps))) <|
  tst [true, false, false] 2 (mkRun (path [true, false, true, false]) (path px)
    (both (both (quote (int 1)) (both (path [true, false, true, true]) (path px))) (path ps))) <|
  tst [true, false, false] 3 (seq (both (path [true, true, false, false]) ident) (branch
    (mkRun (path [true, false, true, false]) (path [true, true, false, true]) (path ps))
    (mkRun (path [true, false, true, true]) (path [true, true, false, true]) (path ps)))) <|
  tst [true, false, false] 4 (mkRun (path [true, true, false, false, false]) (path px) (path ps)) <|
  mkRet (seq (both (both (both (quote (int 1)) (both (quote snd) (path pc))) (quote (int 0))) (path px)) call) (path ps)

def retC : V :=
  tst [true, true, false, false] 0 (mkRun (path [true, true, false, true]) (path pc) (path ps)) <|
  tst [true, true, false, false] 1 (mkRun (path [true, true, false, true, false]) (path [true, true, false, true, true])
    (both (both (quote (int 2)) (path pc)) (path ps))) <|
  tst [true, true, false, false] 2 (mkRet (both (path [true, true, false, true]) (path pc)) (path ps)) ident

def stepC : V := seq (both (path [false]) ident) (branch retC runC)

/-- The part of `x` at `p`, computed. -/
theorem Ev.part (p : List Bool) {x v : V} (hp : x.has p = true) (e : x.at p = v) : Ev σ (Machine.path p) x v (3 * p.length + 1) := e ▸ Ev.path p x hp

macro "parts" : tactic => `(tactic| (
  repeat (first | exact Ev.quote _ _ | exact Ev.part _ rfl rfl | exact Ev.ident | apply Ev.both)))

theorem retC_ev {v s : V} (hs : Stk s) : Ev σ retC (enc (ret v s)) (enc (step σ (ret v s))) 200 ∧ Good (step σ (ret v s)) := by
  cases hs with
  | bot =>
    exact ⟨(tst_false (j := 3) rfl rfl (by decide) (tst_false (j := 3) rfl rfl (by decide) (tst_false (j := 3) rfl rfl (by decide) Ev.ident))).mono
      (by simp), Stk.bot⟩
  | f0 h =>
    exact ⟨(tst_true rfl rfl (by unfold mkRun; parts)).mono (by simp), h⟩
  | f1 h =>
    exact ⟨(tst_false (j := 1) rfl rfl (by decide) (tst_true rfl rfl (by unfold mkRun; parts))).mono (by simp), h.f2⟩
  | f2 h =>
    exact ⟨(tst_false (j := 2) rfl rfl (by decide) (tst_false (j := 2) rfl rfl (by decide) (tst_true rfl rfl (by unfold mkRet; parts)))).mono (by simp), h⟩

theorem runC_ev {c x s : V} (hs : Stk s) (h : step σ (run c x s) ≠ trap) :
    Ev σ runC (enc (run c x s)) (enc (step σ (run c x s))) 380 ∧ Good (step σ (run c x s)) := by
  match c, h with
  | int _, h => exact absurd rfl h
  | pair (pair _ _) _, h => exact absurd rfl h
  | pair (int (.negSucc _)) _, h => exact absurd rfl h
  | pair (int (.ofNat 0)) v, _ => exact ⟨(tst_true rfl rfl (by unfold mkRet; parts)).mono (by simp), hs⟩
  | pair (int (.ofNat 1)) (int _), h => exact absurd rfl h
  | pair (int (.ofNat 1)) (pair a b), _ =>
    exact ⟨(tst_false (j := 1) rfl rfl (by decide) (tst_true rfl rfl (by unfold mkRun; parts))).mono (by simp), hs.f0⟩
  | pair (int (.ofNat 2)) (int _), h => exact absurd rfl h
  | pair (int (.ofNat 2)) (pair a b), _ =>
    exact ⟨(tst_false (j := 2) rfl rfl (by decide) (tst_false (j := 2) rfl rfl (by decide) (tst_true rfl rfl (by unfold mkRun; parts)))).mono (by simp), hs.f1⟩
  | pair (int (.ofNat 3)) (int _), h => exact absurd rfl h
  | pair (int (.ofNat 3)) (pair a b), h =>
    match x, h with
    | int _, h => exact absurd rfl h
    | pair t y, _ =>
      have e : step σ (run (pair (int (.ofNat 3)) (pair a b)) (pair t y) s) = if t = int 0 then run b y s else run a y s := rfl
      rw [e]
      by_cases h0 : t = int 0
      · subst h0
        exact ⟨(tst_false (j := 3) rfl rfl (by decide) (tst_false (j := 3) rfl rfl (by decide) (tst_false (j := 3) rfl rfl (by decide) (tst_true rfl rfl
          (((Ev.part _ rfl rfl).both Ev.ident).seq (Ev.branch_false (by unfold mkRun; parts))))))).mono (by simp), hs⟩
      · rw [ite_eq_right h0]
        exact ⟨(tst_false (j := 3) rfl rfl (by decide) (tst_false (j := 3) rfl rfl (by decide) (tst_false (j := 3) rfl rfl (by decide) (tst_true rfl rfl
          (((Ev.part (v := t) _ rfl rfl).both Ev.ident).seq (Ev.branch_true h0 (by unfold mkRun; parts))))))).mono (by simp), hs⟩
  | pair (int (.ofNat 4)) d, h =>
    match x, h with
    | int _, h => exact absurd rfl h
    | pair (int _) _, h => exact absurd rfl h
    | pair (pair c e) y, _ =>
      exact ⟨(tst_false (j := 4) rfl rfl (by decide) (tst_false (j := 4) rfl rfl (by decide) (tst_false (j := 4) rfl rfl (by decide)
        (tst_false (j := 4) rfl rfl (by decide) (tst_true rfl rfl (by unfold mkRun; parts)))))).mono (by simp), hs⟩
  | pair (int (.ofNat 5)) (pair _ _), h => exact absurd rfl h
  | pair (int (.ofNat 5)) (int (.negSucc _)), h => exact absurd rfl h
  | pair (int (.ofNat 5)) (int (.ofNat o)), h =>
    have e : step σ (run (pair (int (.ofNat 5)) (int (.ofNat o))) x s) = match op σ o x with | some v => ret v s | none => trap := rfl
    rw [e] at h ⊢
    cases h1 : op σ o x with
    | none => rw [h1] at h; exact absurd rfl h
    | some v =>
      have h2 : Ev σ (seq (both (both (both (quote (int 1)) (both (quote snd) (path pc))) (quote (int 0))) (path px)) call)
          (enc (run (pair (int (.ofNat 5)) (int (.ofNat o))) x s)) v 60 := by
        refine Ev.mono (Ev.seq (y := pair (pair (seq snd (pair (int 5) (int (.ofNat o)))) (int 0)) x) (by parts) (Ev.call (Ev.snd.seq (Ev.prim h1)))) (by simp)
      exact ⟨(tst_false (j := 5) rfl rfl (by decide) (tst_false (j := 5) rfl rfl (by decide) (tst_false (j := 5) rfl rfl (by decide)
        (tst_false (j := 5) rfl rfl (by decide) (tst_false (j := 5) rfl rfl (by decide) ((Ev.quote _ _).both (h2.both (Ev.part _ rfl rfl)))))))).mono (by simp), hs⟩
  | pair (int (.ofNat (_ + 6))) _, h => exact absurd rfl h

theorem stepC_ev (q : State) (hq : Good q) (h : step σ q ≠ trap) : Ev σ stepC (enc q) (enc (step σ q)) 400 ∧ Good (step σ q) := by
  cases q with
  | trap => exact hq.elim
  | ret v s =>
    obtain ⟨h1, h2⟩ := retC_ev (σ := σ) (v := v) hq
    exact ⟨(((Ev.part (v := int 1) [false] rfl rfl).both Ev.ident).seq (Ev.branch_true (by decide) h1)).mono (by simp), h2⟩
  | run c x s =>
    obtain ⟨h1, h2⟩ := runC_ev (σ := σ) hq h
    exact ⟨(((Ev.part [false] rfl rfl).both Ev.ident).seq (Ev.branch_false h1)).mono (by simp), h2⟩

/-! ### Many steps -/

/-- Has the state halted? -/
def haltC (a b : V) : V := tst [false] 0 b (tst [true, true, false, false] 3 a b)

theorem step_halt (w : V) : step σ (ret w bot) = ret w bot := rfl

theorem halt_iter (w : V) (j : ℕ) : (step σ)^[j] (ret w bot) = ret w bot := Function.iterate_fixed (step_halt w) j

theorem haltC_true {w v a b : V} {t : ℕ} (h : Ev σ a (enc (ret w bot)) v t) : Ev σ (haltC a b) (enc (ret w bot)) v (t + 60) :=
  (tst_false (j := 1) rfl rfl (by decide) (tst_true rfl rfl h)).mono (by simp)

theorem haltC_false {q : State} {v a b : V} {t : ℕ} (hq : Good q) (ne : ∀ w, q ≠ ret w bot) (h : Ev σ b (enc q) v t) :
    Ev σ (haltC a b) (enc q) v (t + 60) := by
  cases q with
  | trap => exact hq.elim
  | run c x s => exact (tst_true rfl rfl h).mono (by simp)
  | ret w s =>
    cases hq with
    | bot => exact absurd rfl (ne w)
    | f0 _ => exact (tst_false (j := 1) rfl rfl (by decide) (tst_false (j := 0) rfl rfl (by decide) h)).mono (by simp)
    | f1 _ => exact (tst_false (j := 1) rfl rfl (by decide) (tst_false (j := 1) rfl rfl (by decide) h)).mono (by simp)
    | f2 _ => exact (tst_false (j := 1) rfl rfl (by decide) (tst_false (j := 2) rfl rfl (by decide) h)).mono (by simp)

/-- The body of the loop, on `((self, 0), (q, j))`. -/
def loopB : V := tst [true, true] 0 (path [true, false]) <|
  seq (both (path [true, false]) ident) <| seq (both (seq fst (haltC (quote (int 1)) (quote (int 0)))) snd) <|
    branch (path [true, false]) (seq (both (path [false]) (both (seq (path [true, false]) stepC) (seq (both (path [true, true]) (quote (int 1))) (prim 4)))) call)

/-- `(q, j)` to the state after `j` steps. -/
def loopC : V := seq (both (quote (pair loopB (int 0))) ident) call

theorem no_trap {q : State} {w : V} {r : ℕ} (h : (step σ)^[r + 1] q = ret w bot) : step σ q ≠ trap := fun e => by
  rw [iter_succ, e, Function.iterate_fixed (f := step σ) (x := trap) rfl] at h
  exact absurd h (by simp)

theorem halted {q : State} {w : V} {r : ℕ} (h : (step σ)^[r] q = ret w bot) {w' : V} (e : q = ret w' bot) : w' = w := by
  subst e
  rw [halt_iter] at h
  exact (State.ret.inj h).1

theorem loopB_ev (w : V) : ∀ (j r : ℕ) (q : State), σ.fits j → Good q → (step σ)^[r] q = ret w bot →
    Ev σ loopB (pair (pair loopB (int 0)) (pair (enc q) (int j))) (enc ((step σ)^[j] q)) (800 * min j r + 300) ∧ Good ((step σ)^[j] q)
  | 0, r, q, _, hq, _ => ⟨(tst_true rfl rfl (Ev.part _ rfl rfl)).mono (by simp), hq⟩
  | j + 1, r, q, small, hq, hr => by
    have small : σ.fits (j : ℤ) := σ.down _ _ (by omega) small
    by_cases halt : q = ret w bot
    · subst halt
      rw [halt_iter]
      refine ⟨(tst_false (j := ((j + 1 : ℕ) : ℤ)) rfl rfl (by simp; omega) (((Ev.part _ rfl rfl).both Ev.ident).seq
        ((((Ev.fst.seq (haltC_true (Ev.quote _ _))).both Ev.snd)).seq (Ev.branch_true (by decide) (Ev.part _ rfl rfl))))).mono (by simp), Stk.bot⟩
    · cases r with
      | zero => exact absurd hr halt
      | succ r =>
        obtain ⟨h1, h2⟩ := stepC_ev q hq (no_trap hr)
        rw [iter_succ] at hr ⊢
        obtain ⟨h3, h4⟩ := loopB_ev w j r _ small h2 hr
        have h5 : op σ 4 (pair (int ((j + 1 : ℕ) : ℤ)) (int 1)) = some (int (j : ℤ)) := by
          change σ.put _ = _
          rw [show ((j + 1 : ℕ) : ℤ) - 1 = j by push_cast; ring]
          exact Setting.put_fits small
        refine ⟨(tst_false (j := ((j + 1 : ℕ) : ℤ)) rfl rfl (by simp; omega) (((Ev.part _ rfl rfl).both Ev.ident).seq
          ((((Ev.fst.seq (haltC_false hq (fun w' e => halt (halted (by rw [iter_succ]; exact hr) e ▸ e)) (Ev.quote _ _))).both Ev.snd)).seq (Ev.branch_false
            (((Ev.part _ rfl rfl).both (((Ev.part _ rfl rfl).seq h1).both (Ev.arith ((Ev.part _ rfl rfl).both (Ev.quote _ _)) h5))).seq h3.call))))).mono ?_, h4⟩
        simp only [List.length_cons, List.length_nil, Nat.succ_min_succ]
        omega

theorem loopC_ev {w : V} {j r : ℕ} (small : σ.fits j) {q : State} (hq : Good q) (hr : (step σ)^[r] q = ret w bot) :
    Ev σ loopC (pair (enc q) (int j)) (enc ((step σ)^[j] q)) (800 * min j r + 320) ∧ Good ((step σ)^[j] q) := by
  obtain ⟨h1, h2⟩ := loopB_ev w j r q small hq hr
  exact ⟨(((Ev.quote _ _).both Ev.ident).seq h1.call).mono (by omega), h2⟩

end RangeLIS.Machine
