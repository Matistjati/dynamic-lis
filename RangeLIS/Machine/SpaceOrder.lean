import RangeLIS.Machine.RecWorst

/-!
# An ordered job does not keep the state in which it was ordered

On the machine a deferred computation is a stored state of the machine. It is started in the environment of the place where it is ordered. If this environment held the whole old state, with the old job in it, and the
stored state kept it, the old states would form a chain, one for each period.

The program avoids this in two ways. `assignT` orders the job by a function of its own, `orderT a log` (`RecWorst.lean`), so the environment there is only the array and the list. The proof in `SpaceAssign.lean` uses
this, and does not need this file. The theorem here is about the general case: `Later.defer (renewT a log)` in **any** environment that has `a` and `log` at two fixed places. The environment is read only to find
them, which takes at most 30 steps, and `defer` makes the first `Q L ≥ 1024` steps before anything is stored (`stored_job`). So also then what is stored is a function of `a`, `log`, `Q` and the machine only. The
present program does not even start the job in such an environment.

`args_first` is the general form: a program `seq c R` on `ρ` has forgotten `ρ` when `c` has returned.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Space

open V State

variable {σ : Setting} {c R ρ u : V} {t : ℕ}

/-- After at most `t + 2` steps only the result of `c` is left. -/
theorem args_first (h : Ev σ c ρ u t) : ∃ m ≤ t + 2, (step σ)^[m] (run (seq c R) ρ bot) = run R u bot := by
  obtain ⟨m, hm, e⟩ := h (pair (pair (int 0) R) bot)
  refine ⟨m + 1 + 1, by omega, ?_⟩
  rw [iter_succ]
  exact iter_add _ (r := ret u (pair (pair (int 0) R) bot)) e rfl

/-- **What is stored when a job is ordered in a large environment.** `ρ` is any environment with the codes `a` of the array and `log` of the list at these two paths; the code of the order is
`deferC Q (seq (both p₁ p₂) renewT.code)`. (The present `assignT` does not do this: it calls `orderT`.) The stored state is one that is reached from `a` and `log` alone. -/
theorem stored_job {a log : V} {Q : ℕ} (hQ : 1 ≤ Q) (h1 : ρ.has [false, true] = true) (h2 : ρ.at [false, true] = a) (h3 : ρ.has [true, true, false] = true)
    (h4 : ρ.at [true, true, false] = log) : ∃ m ≤ 30, (step σ)^[Q * (σ.L * 1)] (run (seq (both (path [false, true]) (path [true, true, false])) C.RangeLIS.Machine.renewT.code) ρ bot) =
      (step σ)^[Q * (σ.L * 1) - m] (run C.RangeLIS.Machine.renewT.code (pair a log) bot) := by
  subst h2 h4
  obtain ⟨m, hm, e⟩ := args_first (R := C.RangeLIS.Machine.renewT.code) ((Ev.path (σ := σ) _ _ h1).both (Ev.path _ _ h3))
  have h5 : m ≤ 30 := hm.trans (by decide)
  have h6 : 1024 ≤ Q * (σ.L * 1) := by have := σ.pos; have := Nat.le_mul_of_pos_left (σ.L * 1) hQ; omega
  refine ⟨m, h5, ?_⟩
  rw [← e, ← Function.iterate_add_apply]
  congr 1
  omega

end RangeLIS.Machine.Space
