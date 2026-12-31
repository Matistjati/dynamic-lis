import RangeLIS.Machine.Interp
import RangeLIS.Machine.PassSafe
import RangeLIS.Corridor.Later

/-!
# Work that is paid in parts: `Later` on the machine

A started computation is a pair: a state of the machine (as a value), and the number of its counted steps that are paid. Each counted step of it
is worth `Q W` steps of the machine. `defer` makes the first `Q W` steps at once, for what comes before the first counted step; `work k` makes
`k Q W` steps with `loopC`, and counts as paid only what was needed, so this number stays below `σ.lim`; `take?` looks whether the state has halted and the number of counted steps, which is a part of the result, is paid.
So the assumption of `Corridor/Later.lean` (a program can be stopped and resumed) becomes a theorem, and there is nothing to assume about
aliasing, since values never change.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open V State Corridor

variable {σ : Setting} {n m K : ℕ} {ρ : V} {α : Type} {A : Ty α} {ca cb cc : V} {ka kb kc : ℕ}

@[cert_ty] def Ty.later (σ : Setting) (lK : ℕ) (A : Ty α) : Ty (Later α) := ⟨fun _ d v => ∃ (q : State) (P r C : ℕ) (w : V),
  v = pair (enc q) (V.int P) ∧ Machine.Good q ∧ r ≤ σ.W * lK * d.unpaid ∧ (step σ)^[r] q = ret (pair w (V.int C)) Machine.bot ∧ A.R σ.lim d.result w ∧
    d.unpaid = C - P ∧ P ≤ C ∧ C ≤ σ.lim, fun _ => id, fun _ => 0⟩

instance {Q : ℕ} : Free (Ty.later σ Q A) := ⟨fun _ => rfl⟩
instance {Q : ℕ} : Flat (Ty.later σ Q A) := ⟨id⟩

/-- A state is stored as it is. -/
def Ty.st : Ty State := ⟨fun _ q v => v = enc q, fun _ => id, fun _ => 0⟩
instance : Free Ty.st := ⟨fun _ => rfl⟩

theorem good_iter {q : State} {w : V} : ∀ {j r : ℕ}, Machine.Good q → (step σ)^[r] q = ret w bot → j ≤ r → Machine.Good ((step σ)^[j] q) ∧
      (step σ)^[r - j] ((step σ)^[j] q) = ret w bot
  | 0, r, h, h', _ => ⟨h, h'⟩
  | j + 1, r + 1, h, h', hj => by
    have h1 := (stepC_ev q h (no_trap h')).2
    rw [iter_succ] at h' ⊢
    have := good_iter h1 h' (by omega : j ≤ r)
    rwa [show r + 1 - (j + 1) = r - j by omega]

/-- After `j` steps. -/
theorem after {q : State} {w : V} {j r : ℕ} (h : Machine.Good q) (h' : (step σ)^[r] q = ret w bot) : Machine.Good ((step σ)^[j] q) ∧
    (step σ)^[r - j] ((step σ)^[j] q) = ret w bot := by
  by_cases hj : j ≤ r
  · exact good_iter h h' hj
  · have e : (step σ)^[j] q = ret w bot := by
      rw [show j = (j - r) + r by omega, Function.iterate_add_apply, h', halt_iter]
    rw [e, halt_iter]
    exact ⟨Stk.bot, rfl⟩

namespace LaterRule

theorem const {a : ℕ} (f : σ.fits a) : Cert σ n K ρ a (quote (int a)) (Ty.nat σ) 1 :=
  Cert.of_free fun _ => ⟨_, ⟨rfl, f⟩, (Ev.quote _ _).mono (tm0 σ.one le_rfl)⟩

theorem one_fits (σ : Setting) : σ.fits ((1 : ℕ) : ℤ) := Setting.nat Nat.one_le_two_pow

theorem wordSize (e : σ.word = σ.L) : Cert σ n K ρ σ.L (prim 10) (Ty.nat σ) 1 :=
  Cert.of_free fun _ => ⟨_, ⟨congrArg (fun k : ℕ => int k) e, Setting.nat (by have : σ.L - 1 < 2 ^ (σ.L - 1) := Nat.lt_two_pow_self; omega)⟩, (Ev.prim rfl).mono (tm0 σ.one le_rfl)⟩

/-- The number of steps of the machine for `k` counted steps. -/
def quantum (Q : ℕ) (k : V) : V := Rule.bin 5 (quote (int Q)) (Rule.bin 5 (prim 10) k)

theorem quantum_le {Q k : ℕ} (room : σ.Room Q) (hk : k ≤ σ.lim) : Q * (σ.L * k) ≤ 2 ^ (σ.L - 1) ∧ σ.L * k ≤ 2 ^ (σ.L - 1) ∧ Q ≤ 2 ^ (σ.L - 1) ∧
    512 * σ.lim ≤ 2 ^ (σ.L - 1) := by
  have h := room.le
  have h1 : σ.L * k ≤ σ.L * σ.lim := Nat.mul_le_mul_left _ hk
  have h2 : Q * (σ.L * k) ≤ Q * (σ.L * σ.lim) := Nat.mul_le_mul_left _ h1
  have h3 : 512 * σ.lim ≤ σ.L * σ.lim := Nat.mul_le_mul_right _ (by have := σ.pos; omega)
  have h4 : Q ≤ Q * (σ.L * σ.lim) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by have := σ.pos; omega) σ.lim_pos)
  rw [show (Q + 1) * σ.L * σ.lim = Q * (σ.L * σ.lim) + σ.L * σ.lim by ring] at h
  omega

theorem quantum_cert {Q k : ℕ} (room : σ.Room Q) (hk : k ≤ σ.lim) (h : Cert σ n K ρ k ca (Ty.nat σ) ka) :
    Cert σ n K ρ (Q * (σ.L * k)) (quantum Q ca) (Ty.nat σ) (ka + 14) := by
  obtain ⟨h1, h2, h3, _⟩ := quantum_le room hk
  exact (Rule.natMul (const (Setting.nat h3)) (Rule.natMul (wordSize room.word) h (Setting.nat h2)) (Setting.nat h1)).mono (by omega) le_rfl

/-! ### `defer` -/

def startC (c : V) : V := mkRun (quote c) ident (quote bot)

def deferC (Q : ℕ) (c : V) : V := both (seq (both (startC c) (quantum Q (quote (int (1 : ℕ))))) loopC) (quote (int 0))

@[cert] theorem defer {m : Steps α} {k₁ fK dK : ℕ} (room : σ.Room fK) (W : σ.W = σ.L)
    (hm : ∀ N, N = σ.lim → Cert σ N dK ρ m ca (Ty.steps A) k₁) (hc : m.cost ≤ σ.lim) (h1 : k₁ ≤ fK) (h2 : dK ≤ fK) :
    Cert σ n K ρ (Later.defer m) (deferC fK ca) (Ty.later σ fK A) (800 * fK + 500) := Cert.of_free fun hn => by
  obtain ⟨_, ⟨w, rfl, hw⟩, hv⟩ := hm _ rfl le_rfl hc
  obtain ⟨T, hT, hr⟩ := hv bot
  obtain ⟨_, ⟨rfl, _⟩, e1⟩ := (quantum_cert (K := K) (ρ := ρ) room σ.lim_pos (const (K := K) (one_fits σ))).free hn
  have e0 : Ev σ (startC ca) ρ (enc (run ca ρ bot)) 20 := by
    unfold startC mkRun; exact ((Ev.quote _ _).both ((Ev.quote _ _).both (Ev.ident.both (Ev.quote _ _)))).mono (by omega)
  obtain ⟨e2, _⟩ := loopC_ev (σ := σ) (j := fK * (σ.L * 1)) (Setting.nat (quantum_le room σ.lim_pos).1) (q := run ca ρ bot) Stk.bot hr
  obtain ⟨g, h3⟩ := after (j := fK * (σ.L * 1)) (q := run ca ρ bot) Stk.bot hr
  refine ⟨_, ⟨_, 0, _, m.cost, w, rfl, g, ?_, h3, hw, rfl, Nat.zero_le _, hc⟩, (((e0.both e1).seq e2).both (Ev.quote _ _)).mono ?_⟩
  · change T - _ ≤ σ.W * fK * m.cost
    have h4 : σ.W * (k₁ + dK * m.cost) ≤ σ.W * (fK + fK * m.cost) := Nat.mul_le_mul_left _ (Nat.add_le_add h1 (Nat.mul_le_mul_right _ h2))
    have h5 : σ.W * (fK + fK * m.cost) = fK * (σ.L * 1) + σ.W * fK * m.cost := by rw [W]; ring
    change T ≤ σ.W * (k₁ + dK * m.cost) at hT
    omega
  · have h4 : min (fK * (σ.L * 1)) T ≤ σ.W * fK := (min_le_left _ _).trans (by rw [W]; exact le_of_eq (by ring))
    have h5 := σ.one
    have h6 : σ.W * (800 * fK + 500 + K * 0) = 800 * (σ.W * fK) + 500 * σ.W := by ring
    rw [h6]
    simp only [Nat.mul_add, Nat.mul_zero, Nat.add_zero]
    omega

/-! ### `work` -/

/-- The part of the environment at `p`, a number. -/
theorem natAt {a : ℕ} (f : σ.fits a) (p : List Bool) (hp : ρ.has p = true) (e : ρ.at p = int a) :
    Cert σ n K ρ a (path p) (Ty.nat σ) (3 * p.length + 1) := Cert.var (A := Ty.nat σ) (v := int a) ⟨rfl, f⟩ p hp e rfl

/-- What a program for a number does. -/
theorem out {a k : ℕ} (h : Cert σ n K ρ a ca (Ty.nat σ) k) (hn : n ≤ σ.lim) : Ev σ ca ρ (int a) (σ.W * k) := by
  obtain ⟨_, ⟨rfl, _⟩, h⟩ := h.free hn
  rwa [Nat.mul_zero, Nat.add_zero] at h

def subC (a b : V) : V := seq (both (Rule.bin 7 a b) ident) (branch (quote (int 0)) (Rule.bin 4 a b))
def minC (a b : V) : V := seq (both (Rule.bin 7 a b) ident) (branch a b)

/-- On `(q', x)`: is `q'` halted? Then `a`, else `b`. -/
def ifHalt (a b : V) : V := seq (both (seq fst (haltC (quote (int 1)) (quote (int 0)))) ident) (branch a b)

theorem ifHalt_true {w x v a b : V} {t : ℕ} (h : Ev σ a (pair (enc (ret w bot)) x) v t) : Ev σ (ifHalt a b) (pair (enc (ret w bot)) x) v (t + 80) :=
  (((Ev.fst.seq (haltC_true (Ev.quote _ _))).both Ev.ident).seq (Ev.branch_true (by decide) h)).mono (by omega)

theorem ifHalt_false {q : State} {x v a b : V} {t : ℕ} (hq : Machine.Good q) (ne : ∀ w, q ≠ ret w bot) (h : Ev σ b (pair (enc q) x) v t) :
    Ev σ (ifHalt a b) (pair (enc q) x) v (t + 80) :=
  (((Ev.fst.seq (haltC_false hq ne (Ev.quote _ _))).both Ev.ident).seq (Ev.branch_false h)).mono (by omega)

/-- The cost, on `(q', ((q, P), k))`. -/
def costC : V := ifHalt (Rule.bin 3 (minC (path [true, true]) (subC (path [false, true, false, true]) (path [true, false, true]))) (quote (int (1 : ℕ))))
  (Rule.bin 3 (path [true, true]) (quote (int (1 : ℕ))))

/-- On `((q, P), k)`: the state `q'`, then the cost `c`, then `((q', P + (c - 1)), c)`. -/
def goC (Q : ℕ) : V := seq (both (seq (both (path [false, false]) (quantum Q (path [true]))) loopC) ident) (seq (both ident costC)
  (both (both (path [false, false]) (Rule.bin 3 (path [false, true, false, true]) (subC (path [true]) (quote (int (1 : ℕ)))))) (path [true])))

theorem costC_ev {q : State} {w q0 : V} {k C P r : ℕ} (hk : k < 2 ^ (σ.L - 1)) (hC : C ≤ 2 ^ (σ.L - 1)) (hP : P ≤ C)
    (hq : Machine.Good q) (hr : (step σ)^[r] q = ret (pair w (int C)) bot)
    (h : r ≠ 0 → k ≤ C - P) : Ev σ costC (pair (enc q) (pair (pair q0 (int P)) (int k))) (int ((min k (C - P) + 1 : ℕ) : ℤ)) (σ.W * 300) := by
  have h1 := σ.one
  have fk : σ.fits (k : ℤ) := Setting.nat hk.le
  by_cases halt : q = ret (pair w (int C)) bot
  · subst halt
    refine (ifHalt_true (out (n := 0) (K := 0) (Rule.natAdd (Rule.natMin (natAt fk _ rfl rfl) (Rule.natSub (natAt (Setting.nat hC) _ rfl rfl)
      (natAt (Setting.nat (hP.trans hC)) _ rfl rfl))) (const (one_fits σ)) (Setting.nat (by omega))) (Nat.zero_le _))).mono ?_
    simp only [List.length_cons, List.length_nil]; omega
  · have r0 : r ≠ 0 := fun h0 => halt (by subst h0; exact hr)
    rw [min_eq_left (h r0)]
    refine (ifHalt_false hq (fun w' e => halt (halted hr e ▸ e)) (out (n := 0) (K := 0) (Rule.natAdd (natAt fk _ rfl rfl)
      (const (one_fits σ)) (Setting.nat (by omega))) (Nat.zero_le _))).mono ?_
    simp only [List.length_cons, List.length_nil]; omega

@[cert] theorem work {k : ℕ} {d : Later α} {fK : ℕ} (room : σ.Room fK) (W : σ.W = σ.L) (ha : Cert σ n K ρ k ca (Ty.nat σ) ka)
    (hb : Cert σ n K ρ d cb (Ty.later σ fK A) kb) (hk : k ≤ σ.lim) (le : 800 * fK ≤ K) :
    Cert σ n K ρ (Later.work k d) (seq (both cb ca) (goC fK)) (Ty.steps (Ty.later σ fK A)) (ka + kb + 1100) := fun hn _ => by
  obtain ⟨_, ⟨q, P, r, C, w, rfl, hq, hr, h1, h2, h3, hP, hC⟩, e1⟩ := hb.free hn
  obtain ⟨b1, -, -, b2⟩ := quantum_le room hk
  have e2 := out ha hn
  have h0 := σ.one
  have hl := σ.lim_pos
  have h4 : fK * (σ.L * k) = σ.W * fK * k := by rw [W]; ring
  have e3 : Ev σ (quantum fK (path [true])) (pair (pair (enc q) (int P)) (int k)) (int ((fK * (σ.L * k) : ℕ) : ℤ)) _ :=
    out (n := 0) (K := 0) (quantum_cert room hk (natAt (σ.lim_fits hk) [true] rfl rfl)) (Nat.zero_le _)
  obtain ⟨e4, _⟩ := loopC_ev (σ := σ) (j := fK * (σ.L * k)) (Setting.nat b1) hq h1
  obtain ⟨g, h5⟩ := after (j := fK * (σ.L * k)) hq h1
  have h6 : r - fK * (σ.L * k) ≠ 0 → k ≤ C - P := fun h => by
    rw [← h3]
    by_contra h7
    have : σ.W * fK * d.unpaid ≤ σ.W * fK * k := Nat.mul_le_mul_left _ (by omega)
    omega
  have e5 := costC_ev (P := P) (k := k) (q0 := enc q) (by omega) (by omega) hP g h5 h6
  have e6 := out (n := 0) (K := 0)
    (ρ := pair (pair (enc ((step σ)^[fK * (σ.L * k)] q)) (pair (pair (enc q) (int P)) (int k))) (int ((min k (C - P) + 1 : ℕ) : ℤ)))
    (Rule.natAdd (natAt (a := P) (σ.lim_fits (by omega)) [false, true, false, true] rfl rfl)
      (Rule.natSub (natAt (a := min k (C - P) + 1) (Setting.nat (by omega)) [true] rfl rfl) (const (one_fits σ))) (σ.lim_fits (by omega))) (Nat.zero_le _)
  refine ⟨_, ⟨_, by rw [show (Later.work k d).cost = min k (C - P) + 1 from congrArg (min k · + 1) h3]; rfl, _, P + (min k (C - P) + 1 - 1), _, C, w, rfl, g, ?_, h5,
    h2, ?_, by omega, hC⟩, ((e1.both e2).seq (((((Ev.part _ rfl rfl).both e3).seq e4).both Ev.ident).seq ((Ev.ident.both e5).seq
      (((Ev.part _ rfl rfl).both e6).both (Ev.part _ rfl rfl))))).mono ?_⟩
  · change r - _ ≤ σ.W * fK * (d.unpaid - k)
    rw [Nat.mul_sub]; omega
  · change d.unpaid - k = _; omega
  · have h7 : 800 * min (fK * (σ.L * k)) r ≤ σ.W * (K * min k d.unpaid) := by
      calc _ ≤ 800 * (σ.W * fK * min k d.unpaid) := Nat.mul_le_mul_left _ (by rw [h4, ← Nat.mul_min_mul_left]; exact min_le_min le_rfl hr)
        _ = σ.W * ((800 * fK) * min k d.unpaid) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le)
    change _ ≤ σ.W * (ka + kb + 1100 + K * (min k d.unpaid + 1))
    simp only [List.length_cons, List.length_nil, Nat.mul_add, Nat.mul_zero, Nat.mul_one, Nat.add_zero]
    omega

/-! ### `take?` -/

@[cert] theorem take {d : Later α} {fK : ℕ} (hb : Cert σ n K ρ d cb (Ty.later σ fK A) kb) :
    Cert σ n K ρ (Later.take? d) (seq cb (ifHalt (seq (both (Rule.bin 7 (path [true]) (path [false, true, false, true])) ident)
      (branch (quote (int 0)) (both (path [false, true, false, false]) (quote (int 0))))) (quote (int 0)))) (Ty.opt A) (kb + 200) :=
  Cert.of_free fun hn => by
  obtain ⟨_, ⟨q, P, r, C, w, rfl, hq, hr, h1, h2, h3, hP, hC⟩, e1⟩ := hb.free hn
  have h0 := σ.one
  by_cases halt : q = ret (pair w (int C)) bot
  · subst halt
    obtain ⟨_, rfl, e2⟩ := (Rule.natLt (n := 0) (K := 0) (natAt (a := P) (ρ := pair (enc (ret (pair w (int C)) bot)) (int P)) (σ.lim_fits (hP.trans hC)) [true] rfl rfl)
      (natAt (σ.lim_fits hC) [false, true, false, true] rfl rfl)).free (Nat.zero_le _)
    by_cases h : P < C
    · have e : Later.take? d = none := ite_eq_right (by omega)
      rw [e]
      simp only [h, decide_true, ite_true] at e2
      refine ⟨_, rfl, (e1.seq (ifHalt_true ((e2.both Ev.ident).seq (Ev.branch_true (by decide) (Ev.quote _ _))))).mono ?_⟩
      simp only [List.length_cons, List.length_nil, Nat.mul_add, Nat.mul_zero, Nat.add_zero]; omega
    · have e : Later.take? d = some d.result := ite_eq_left (by omega)
      rw [e]
      simp only [h, decide_false, Bool.false_eq_true, ite_false] at e2
      refine ⟨_, ⟨w, rfl, A.mono hn h2⟩, (e1.seq (ifHalt_true ((e2.both Ev.ident).seq (Ev.branch_false ((Ev.part _ rfl rfl).both (Ev.quote _ _)))))).mono ?_⟩
      simp only [List.length_cons, List.length_nil, Nat.mul_add, Nat.mul_zero, Nat.add_zero]; omega
  · have h4 : d.unpaid ≠ 0 := fun h => halt (by
      rw [h, Nat.mul_zero, Nat.le_zero] at hr; subst hr; exact h1)
    have e : Later.take? d = none := ite_eq_right h4
    rw [e]
    refine ⟨_, rfl, (e1.seq (ifHalt_false hq (fun w' e => halt (halted h1 e ▸ e)) (Ev.quote _ _))).mono ?_⟩
    simp only [Nat.mul_add, Nat.mul_zero, Nat.add_zero]; omega

end LaterRule

end RangeLIS.Machine
