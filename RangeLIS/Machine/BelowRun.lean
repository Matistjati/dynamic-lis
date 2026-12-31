import RangeLIS.Machine.BelowStep

/-!
# The machine runs itself and does not trap when the inner run overflows

As `Interp.lean`, with the step of `BelowStep.lean`. `loopSC` on `(N, (q, j))`, `N = 2 ^ (L - 1)`: the state after `j` steps, fewer if the inner run has ended or is dead. The hypothesis is only that the inner run
ends in SOME setting `τ` above `σ` (after `r` steps); in `σ` it may overflow. Time: a constant times `min j r + 1`.
-/

set_option autoImplicit false

noncomputable section

namespace RangeLIS.Machine

open V State LaterRule

variable {σ τ : Setting}

/-- A state as a value; the dead state is not the one of `enc`, so that every state has a tag at `[false]`. -/
def encD : State → V
  | trap => pair (int 2) (int 0)
  | q => enc q

theorem encD_of {q : State} (h : q ≠ trap) : encD q = enc q := by cases q <;> first | rfl | exact absurd rfl h

/-! ### One step -/

/-- The argument is `(N, q)`; the step without a test. -/
def plainC : V := seq (path [true]) stepC

/-- The test, for `+ - * /`. -/
def testC : V := seq (seq (both (path [true, true, false, true]) (both (path [false]) (both (path [true, true, true, false, false]) (path [true, true, true, false, true]))))
  C.RangeLIS.Machine.okS.code) Machine.fst

def tryC : V := seq (both testC ident) (branch plainC (quote (encD trap)))

def sstepC : V := tst [true, false] 0 (tst [true, true, false, false] 5 (tst [true, true, false, true] 3 tryC <| tst [true, true, false, true] 4 tryC <|
  tst [true, true, false, true] 5 tryC <| tst [true, true, false, true] 6 tryC plainC) plainC) plainC

/-- The time of `sstepC`. -/
def stepT : ℕ := C.RangeLIS.Machine.okS.k + 1000

theorem plainC_ev {q : State} {n : V} (hq : Good q) (ne : step σ q ≠ trap) : Ev σ plainC (pair n (enc q)) (enc (step σ q)) 410 :=
  ((Ev.part [true] rfl rfl).seq (stepC_ev q hq ne).1).mono (by simp)

theorem testC_ev {o a b : ℤ} {s : V} (fo : σ.fits o = true) (fa : σ.fits a = true) (fb : σ.fits b = true) :
    Ev σ testC (pair (int ((2 ^ (σ.L - 1) : ℕ) : ℤ)) (enc (run (pair (int 5) (int o)) (pair (int a) (int b)) s))) (int (if Okay (2 ^ (σ.L - 1)) o a b then 1 else 0))
      (C.RangeLIS.Machine.okS.k + 100) := by
  have fN : σ.fits ((2 ^ (σ.L - 1) : ℕ) : ℤ) = true := Setting.nat le_rfl
  have v : ∀ {z : ℤ} {ρ : V} (p : List Bool), σ.fits z = true → ρ.has p = true → ρ.at p = int z →
      Cert σ.fast σ.fast.lim C.RangeLIS.Machine.okS.req ρ z (path p) (Ty.int σ.fast) (3 * p.length + 1) := fun p f hp e => at_ (A := Ty.int σ.fast) (v := int _) ⟨rfl, f⟩ p hp e
  obtain ⟨_, ⟨w, rfl, hw⟩, e⟩ := C.RangeLIS.Machine.okS.cert (σ := σ.fast) o ((2 ^ (σ.L - 1) : ℕ) : ℤ) a b (n := σ.fast.lim) (K := C.RangeLIS.Machine.okS.req)
    (ρ := pair (int ((2 ^ (σ.L - 1) : ℕ) : ℤ)) (enc (run (pair (int 5) (int o)) (pair (int a) (int b)) s)))
    (v [true, true, false, true] fo rfl rfl) (v [false] fN rfl rfl) (v [true, true, true, false, false] fa rfl rfl) (v [true, true, true, false, true] fb rfl rfl) le_rfl
    (okS_safe σ.fast o a b) le_rfl (by change (okS _ _ _ _).cost ≤ _; rw [okS_cost]; exact Nat.zero_le _)
  have hw : w = int (if (okS o ((2 ^ (σ.L - 1) : ℕ) : ℤ) a b).val then 1 else 0) := hw
  rw [okS_val] at hw
  subst hw
  have h := e.of_fast.seq Ev.fst
  have e0 : (okS o ((2 ^ (σ.L - 1) : ℕ) : ℤ) a b).cost = 0 := okS_cost _ _ _ _
  rw [show (int (if decide (Okay (2 ^ (σ.L - 1)) o a b) = true then 1 else 0) : V) = int (if Okay (2 ^ (σ.L - 1)) o a b then 1 else 0) by simp] at h
  refine h.mono ?_
  change 1 * (_ + _ * (okS o ((2 ^ (σ.L - 1) : ℕ) : ℤ) a b).cost) + 1 + 2 ≤ _
  rw [e0]
  simp only [List.length_cons, List.length_nil]
  omega

theorem plain_case (h : Above σ τ) {q : State} {n : V} (hq : Good q) (ne : step τ q ≠ trap) (hp : pass (2 ^ (σ.L - 1)) q = true) :
    Ev σ plainC (pair n (enc q)) (encD (sstep σ q)) 410 := by
  have e := sstep_same h hp ne
  have ne' : step σ q ≠ trap := by rw [e]; exact ne
  rw [show sstep σ q = step σ q from ite_eq_left hp, encD_of ne']
  exact plainC_ev hq ne'

theorem try_case (h : Above σ τ) {o a b : ℤ} {s : V} (ho : o = 3 ∨ o = 4 ∨ o = 5 ∨ o = 6) (fa : σ.fits a = true) (fb : σ.fits b = true) (hs : Stk s)
    (ne : step τ (run (pair (int 5) (int o)) (pair (int a) (int b)) s) ≠ trap) :
    Ev σ tryC (pair (int ((2 ^ (σ.L - 1) : ℕ) : ℤ)) (enc (run (pair (int 5) (int o)) (pair (int a) (int b)) s)))
      (encD (sstep σ (run (pair (int 5) (int o)) (pair (int a) (int b)) s))) (C.RangeLIS.Machine.okS.k + 520) := by
  have fo : σ.fits o = true := σ.small _ (by
    have : 6 ≤ 2 ^ (σ.L - 1) := le_trans (by norm_num : 6 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by have := σ.pos; omega))
    omega)
  have e := testC_ev (σ := σ) (s := s) fo fa fb
  have hp : pass (2 ^ (σ.L - 1)) (run (pair (int 5) (int o)) (pair (int a) (int b)) s) = decide (Okay (2 ^ (σ.L - 1)) o a b) := by
    unfold pass; exact ite_eq_left ⟨rfl, ho⟩
  by_cases ok : Okay (2 ^ (σ.L - 1)) o a b
  · rw [ite_eq_left ok] at e
    exact ((e.both Ev.ident).seq (Ev.branch_true (by decide) (plain_case h (q := run (pair (int 5) (int o)) (pair (int a) (int b)) s) hs ne (by rw [hp]; exact decide_eq_true ok)))).mono (by omega)
  · rw [ite_eq_right ok] at e
    have e1 : sstep σ (run (pair (int 5) (int o)) (pair (int a) (int b)) s) = trap := ite_eq_right (by rw [hp]; simpa using ok)
    rw [e1]
    exact ((e.both Ev.ident).seq (Ev.branch_false (Ev.quote _ _))).mono (by omega)

/-- **One step, whatever the result is.** `σ` need not be able to do it. -/
theorem sstepC_ev (h : Above σ τ) {q : State} (hq : Good q) (hb : q.Bdd (2 ^ (σ.L - 1))) (ne : step τ q ≠ trap) :
    Ev σ sstepC (pair (int ((2 ^ (σ.L - 1) : ℕ) : ℤ)) (enc q)) (encD (sstep σ q)) stepT := by
  cases q with
  | trap => exact hq.elim
  | ret v s => exact (tst_false (j := 1) rfl rfl (by decide) (plain_case h (q := ret v s) hq ne rfl)).mono (by unfold stepT; simp)
  | run c x s =>
    refine (tst_true (t := C.RangeLIS.Machine.okS.k + 900) rfl rfl ?_).mono (by unfold stepT; simp)
    match c, hb, ne with
    | int _, _, ne => exact absurd rfl ne
    | pair (pair _ _) _, _, ne => exact absurd rfl ne
    | pair (int i) d, hb, ne =>
      by_cases hi : i = 5
      · subst hi
        refine (tst_true (t := C.RangeLIS.Machine.okS.k + 850) rfl rfl ?_).mono (by simp)
        match d, hb, ne with
        | pair _ _, _, ne => exact absurd rfl ne
        | int o, hb, ne =>
          have nums : (o = 3 ∨ o = 4 ∨ o = 5 ∨ o = 6) → ∃ a b, x = pair (int a) (int b) := fun ho => by
            match x, ne with
            | int _, ne => rcases ho with rfl | rfl | rfl | rfl <;> exact absurd rfl ne
            | pair (pair _ _) _, ne => rcases ho with rfl | rfl | rfl | rfl <;> exact absurd rfl ne
            | pair (int _) (pair _ _), ne => rcases ho with rfl | rfl | rfl | rfl <;> exact absurd rfl ne
            | pair (int a) (int b), _ => exact ⟨a, b, rfl⟩
          have t : (o = 3 ∨ o = 4 ∨ o = 5 ∨ o = 6) → Ev σ tryC (pair (int ((2 ^ (σ.L - 1) : ℕ) : ℤ)) (enc (run (pair (int 5) (int o)) x s)))
              (encD (sstep σ (run (pair (int 5) (int o)) x s))) (C.RangeLIS.Machine.okS.k + 520) := fun ho => by
            obtain ⟨a, b, rfl⟩ := nums ho
            exact try_case h ho (σ.small _ hb.2.1.1) (σ.small _ hb.2.1.2) hq ne
          by_cases h3 : o = 3
          · exact (tst_true rfl (by subst h3; rfl) (t (by omega))).mono (by simp)
          by_cases h4 : o = 4
          · exact (tst_false rfl rfl h3 (tst_true rfl (by subst h4; rfl) (t (by omega)))).mono (by simp)
          by_cases h5 : o = 5
          · exact (tst_false rfl rfl h3 (tst_false rfl rfl h4 (tst_true rfl (by subst h5; rfl) (t (by omega))))).mono (by simp)
          by_cases h6 : o = 6
          · exact (tst_false rfl rfl h3 (tst_false rfl rfl h4 (tst_false rfl rfl h5 (tst_true rfl (by subst h6; rfl) (t (by omega)))))).mono (by simp)
          · refine (tst_false rfl rfl h3 (tst_false rfl rfl h4 (tst_false rfl rfl h5 (tst_false rfl rfl h6 (plain_case h hq ne ?_))))).mono (by simp)
            unfold pass
            split
            · rename_i heq
              obtain ⟨⟨-, rfl⟩, -⟩ : (_ ∧ _) ∧ _ := by simpa using heq
              exact ite_eq_right (by omega)
            · rfl
      · refine (tst_false rfl rfl hi (plain_case h hq ne ?_)).mono (by simp)
        unfold pass
        split
        · rename_i heq
          obtain ⟨⟨rfl, -⟩, -⟩ : (_ ∧ _) ∧ _ := by simpa using heq
          exact ite_eq_right (by omega)
        · rfl

/-! ### Many steps -/

/-- On `((self, 0), (N, (q, j)))`. -/
def loopSB : V := tst [true, true, true] 0 (path [true, true, false]) <| tst [true, true, false, false] 2 (path [true, true, false]) <|
  seq (both (path [true, true, false]) ident) <| ifHalt (path [false]) <|
    seq (both (path [true, false]) (both (path [true, true, false]) (both (seq (both (path [true, true, false]) (path [false])) sstepC)
      (seq (both (path [true, true, true, true]) (quote (int 1))) (prim 4))))) call

/-- `(N, (q, j))` to the state after `j` steps. -/
def loopSC : V := seq (both (quote (pair loopSB (int 0))) ident) call

/-- The time of one turn. -/
def turnT : ℕ := stepT + 500

theorem sstep_good (h : Above σ τ) {q : State} (hq : Good q) (ne : step τ q ≠ trap) : sstep σ q = trap ∨ Good (sstep σ q) := by
  by_cases e : sstep σ q = trap
  · exact Or.inl e
  · right
    rw [sstep_eq h ne e]
    exact (stepC_ev q hq ne).2

theorem sstep_trap : sstep σ trap = trap := rfl

theorem dead_iter (j : ℕ) : (sstep σ)^[j] trap = trap := Function.iterate_fixed rfl j

/-- What is known of the inner state: dead, or well formed with small numbers and on the way to its end in `τ`. -/
def Live (σ τ : Setting) (w : V) (r : ℕ) (q : State) : Prop := q = trap ∨ Good q ∧ q.Bdd (2 ^ (σ.L - 1)) ∧ (step τ)^[r] q = ret w bot

theorem Live.next (tight : Tight σ) (word : σ.word = σ.L) (h : Above σ τ) {w : V} {r : ℕ} {q : State} (l : Live σ τ w (r + 1) q) : Live σ τ w r (sstep σ q) := by
  obtain rfl | ⟨l1, l2, l3⟩ := l
  · exact Or.inl rfl
  · have ne := no_trap l3
    rcases sstep_good h l1 ne with e | g
    · exact Or.inl e
    · have ns : sstep σ q ≠ trap := fun e => by rw [e] at g; exact g
      have e := sstep_eq h ne ns
      refine Or.inr ⟨g, ?_, by rw [e]; exact l3⟩
      unfold sstep at ns ⊢
      split_ifs at ns ⊢ with hp
      · exact step_bdd tight word l2
      · trivial

theorem loopSB_ev (tight : Tight σ) (word : σ.word = σ.L) (h : Above σ τ) (w : V) : ∀ (j r : ℕ) (q : State), σ.fits j = true → Live σ τ w r q →
    Ev σ loopSB (pair (pair loopSB (int 0)) (pair (int ((2 ^ (σ.L - 1) : ℕ) : ℤ)) (pair (encD q) (int j)))) (encD ((sstep σ)^[j] q)) (turnT * min j r + 400)
  | 0, r, q, _, _ => (tst_true rfl rfl (Ev.part _ rfl rfl)).mono (by simp)
  | j + 1, r, q, small, l => by
    have small' : σ.fits (j : ℤ) = true := σ.down _ _ (by omega) small
    have j0 : ((j + 1 : ℕ) : ℤ) ≠ ((0 : ℕ) : ℤ) := by simp; omega
    obtain rfl | ⟨l1, l2, l3⟩ := id l
    · rw [dead_iter]
      exact (tst_false rfl rfl j0 (tst_true rfl rfl (Ev.part _ rfl rfl))).mono (by simp)
    have nt : q ≠ trap := fun e => by rw [e] at l1; exact l1
    rw [encD_of nt]
    have tag : ∃ i : ℤ, (enc q).has [false] = true ∧ (enc q).at [false] = int i ∧ i ≠ 2 := by
      cases q with
      | trap => exact absurd rfl nt
      | run c x s => exact ⟨0, rfl, rfl, by decide⟩
      | ret x s => exact ⟨1, rfl, rfl, by decide⟩
    obtain ⟨i, t1, t2, t3⟩ := tag
    by_cases halt : q = ret w bot
    · subst halt
      have e : (sstep σ)^[j + 1] (ret w bot) = ret w bot := Function.iterate_fixed rfl _
      rw [e]
      exact (tst_false rfl rfl j0 (tst_false (x := pair (pair loopSB (int 0)) (pair (int ((2 ^ (σ.L - 1) : ℕ) : ℤ)) (pair (enc (ret w bot)) (int ((j + 1 : ℕ) : ℤ))))) (p := [true, true, false, false]) (j := i) t1 t2 t3 (((Ev.part _ rfl rfl).both Ev.ident).seq (ifHalt_true (Ev.part _ rfl rfl))))).mono (by simp)
    · cases r with
      | zero => exact absurd l3 halt
      | succ r =>
        have h3 := loopSB_ev tight word h w j r (sstep σ q) small' (l.next tight word h)
        have h5 : op σ 4 (pair (int ((j + 1 : ℕ) : ℤ)) (int 1)) = some (int (j : ℤ)) := by
          change σ.put _ = _
          rw [show ((j + 1 : ℕ) : ℤ) - 1 = j by push_cast; ring]
          exact Setting.put_fits small'
        rw [iter_succ]
        refine (tst_false rfl rfl j0 (tst_false (x := pair (pair loopSB (int 0)) (pair (int ((2 ^ (σ.L - 1) : ℕ) : ℤ)) (pair (enc q) (int ((j + 1 : ℕ) : ℤ))))) (p := [true, true, false, false]) (j := i) t1 t2 t3 (((Ev.part _ rfl rfl).both Ev.ident).seq (ifHalt_false l1 (fun w' e => halt (halted l3 e ▸ e))
          (((Ev.part _ rfl rfl).both ((Ev.part _ rfl rfl).both ((((Ev.part _ rfl rfl).both (Ev.part _ rfl rfl)).seq (sstepC_ev h l1 l2 (no_trap l3))).both
            (Ev.arith ((Ev.part _ rfl rfl).both (Ev.quote _ _)) h5)))).seq h3.call))))).mono ?_
        simp only [List.length_cons, List.length_nil, Nat.succ_min_succ, Nat.mul_succ]
        unfold turnT
        omega

theorem loopSC_ev (tight : Tight σ) (word : σ.word = σ.L) (h : Above σ τ) {w : V} {j r : ℕ} {q : State} (small : σ.fits j = true) (l : Live σ τ w r q) :
    Ev σ loopSC (pair (int ((2 ^ (σ.L - 1) : ℕ) : ℤ)) (pair (encD q) (int j))) (encD ((sstep σ)^[j] q)) (turnT * min j r + 410) :=
  (((Ev.quote _ _).both Ev.ident).seq (loopSB_ev tight word h w j r q small l).call).mono (by omega)

end RangeLIS.Machine
