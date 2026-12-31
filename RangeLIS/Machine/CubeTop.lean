import RangeLIS.Machine.CubePrepSafe
import RangeLIS.Machine.HeapMatch

/-!
# Preprocessing and one assignment of `cubeSpace`, as two programs of the machine

`cubeSpace` has two layers of deferred work: a job of `cubeSpace` runs `cubeSlow`, and this one has jobs of its own. A round of the outer job is a program
that works on inner jobs, so the constant for the unpaid outer work (`dlK`) is larger than that for the inner one (`clK`). The translator has one constant for
one certificate; here the certificate of `cubeSlow` with `clK` is given as an argument to the certificates of `Space.startS` and `Space.stepS` with `dlK`.

`start_machine`: for every `q` there are one program and constants `k`, `K` such that for every setting, every array `a₀` of `N` cells, every `B` and every tape the
program returns the code of `(T, R, state)`, where `T = side (N + 3)`, `R = repetitions (N + 3) q` and the state is that of `cubeSpace T (T ^ 2) R` for the table of ranks
that the tape gives. `step_machine`: the same for one assignment `(x, v)`; its program and constants do not depend on `q` either. `DataR` says how the data are stored; it is the
same in both, so the operations can follow each other.

Hypotheses: the setting (`exists_matches` in `HeapMatch.lean` gives one for every machine with long words), `Prep` (the parameters fit), and the lists
`StartSafe`, `StepSafe`: the numbers that the operation makes fit into a word, and each job that it orders costs at most `lim` steps.

NOT said here: that `StartSafe` and `StepSafe` hold (`start_ok`, `step_ok` in `CubeFinalJoin.lean`, for the runs of the theorem); that the counted steps are at most `lim`; anything about space.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine

open Steps V DirectLIS
open DynLIS.CubeOuter (cubeSlow cubeSpace startPrice side ChainOps)
open C.DynLIS.CubeOuter C.RangeLIS.Machine

instance (σ : Setting) : Free (slowTy σ) := by unfold slowTy slowTyOf; infer_instance
instance (σ : Setting) : Flat (slowTy σ) := by unfold slowTy slowTyOf; infer_instance

noncomputable abbrev slowFk : ℕ := slowFkOf (gk := cgk) (gK := cgK) (lK := clK)
noncomputable abbrev slowFK : ℕ := slowFKOf (gk := cgk) (gK := cgK) (lK := clK)

/-- The constant for the unpaid work of the job of `cubeSpace`. -/
abbrev dlK : ℕ := 10 ^ 60

variable {σ : Setting}

/-- `cubeSlow` as a record of two programs, ready for every number of steps up to `lim`. -/
theorem slow_cert (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room (C.DynLIS.CubeOuter.cubeSlow.room (lK := clK))) {T M R : ℕ} {n K : ℕ} {ρ c₀ c₁ c₂ : V}
    {κ₀ κ₁ κ₂ : ℕ} (hT : ∀ N K, Cert σ N K ρ T c₀ (Ty.nat σ) κ₀) (hM : ∀ N K, Cert σ N K ρ M c₁ (Ty.nat σ) κ₁) (hR : ∀ N K, Cert σ N K ρ R c₂ (Ty.nat σ) κ₂) :
    Cert σ n K ρ (cubeSlow T M R) (seq (both c₀ (both c₁ c₂)) (C.DynLIS.CubeOuter.cubeSlow.code (lK := clK)))
      ((C.DynLIS.CubeOuter.ChainOps.ty σ (slowTy σ) cgk cgK slowFk slowFK (fun _ _ => True) (slowStart σ T M R) (fun _ _ => True) (slowStep σ T M R)).at σ.lim)
      (κ₀ + (κ₁ + κ₂ + 3) + 3 + C.DynLIS.CubeOuter.cubeSlow.k + 2) :=
  Rule.freeze fun _ _ => (C.DynLIS.CubeOuter.cubeSlow.cert whole slow T M R (gk := cgk) (gK := cgK) (lK := clK) room (hT _ _) (hM _ _) (hR _ _) (Nat.zero_le _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-! ### The data and the two operations -/

abbrev CubeState : Type := DynLIS.CubeOuter.Space.State SlowState

/-- What is kept between the operations: `T`, `R`, and the state. -/
abbrev CubeData : Type := ℕ × ℕ × CubeState

noncomputable def dataTy (σ : Setting) : Ty CubeData := (Ty.nat σ).prod ((Ty.nat σ).prod (C.DynLIS.CubeOuter.Space.State.ty σ (slowTy σ) dlK))

instance : Free (dataTy σ) := by unfold dataTy; infer_instance
instance : Flat (dataTy σ) := by unfold dataTy; infer_instance

/-- `v` is the code of `d`. All numbers in it fit into a word. -/
def DataR (σ : Setting) (d : CubeData) (v : V) : Prop := (dataTy σ).R 0 d v

/-- Preprocessing: the parameters, then `(cubeSpace T (T ^ 2) R).start`. -/
def startTop (q : ℕ) (words : ℕ → ℕ) (a : DynLIS.Arr) (B : ℕ) : Steps CubeData := do
  let p ← prepS q a
  let s ← (cubeSpace p.1 (p.1 ^ 2) p.2).start B (ofWords words p.1 (p.1 ^ 2) p.2) a
  return (p.1, p.2, s)

/-- One assignment. -/
def stepTop (words : ℕ → ℕ) (d : CubeData) (op : Op) : Steps (CubeData × ℕ) := do
  let r ← (cubeSpace d.1 (d.1 ^ 2) d.2.1).step (ofWords words d.1 (d.1 ^ 2) d.2.1) d.2.2 op
  return ((d.1, d.2.1, r.1), r.2)

/-- **The conditions of preprocessing**, besides `Prep`. -/
def StartSafe (σ : Setting) (T R B : ℕ) (ω : Tape (Shared.Scale (T ^ 2)) R) (a : DynLIS.Arr) : Prop :=
  C.DynLIS.CubeOuter.Space.startS.Safe σ SlowState (T ^ 2) R (cubeSlow T (T ^ 2) R) startPrice 1 B ω a (fun _ _ => True) (slowStart σ T (T ^ 2) R) (fun _ _ => True)
    (slowStep σ T (T ^ 2) R) fun _ _ => True

/-- **The conditions of an assignment.** -/
def StepSafe (σ : Setting) (T R : ℕ) (ω : Tape (Shared.Scale (T ^ 2)) R) (W : CubeState) (op : Op) : Prop :=
  C.DynLIS.CubeOuter.Space.stepS.Safe σ SlowState (T ^ 2) R (cubeSlow T (T ^ 2) R) ω W op (fun _ _ => True) (slowStart σ T (T ^ 2) R) (fun _ _ => True)
    (slowStep σ T (T ^ 2) R) fun _ _ => True

/-- The tape has the numbers `words 0, …, words (R - 1)`, and they fit into a word. -/
structure OnTape (σ : Setting) (R : ℕ) (words : ℕ → ℕ) : Prop where
  read : ∀ r < R, σ.tape r = Option.some (words r : ℤ)
  fit : ∀ r < R, σ.fits (words r)

theorem square_cert {T n K k : ℕ} {ρ c : V} (h : Cert σ n K ρ T c (Ty.nat σ) k) (f : σ.fits ((T ^ 2 : ℕ) : ℤ)) :
    Cert σ n K ρ (T ^ 2) (Rule.bin 5 c c) (Ty.nat σ) (k + k + 6) := by
  rw [sq] at f ⊢; exact Rule.natMul h h f

end RangeLIS.Machine
