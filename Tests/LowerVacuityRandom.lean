module

public import RangeLIS.LowerRand.Vacuity
public import RangeLIS.LowerWhole.RMain
public import Tests.LowerVacuity
public meta import RangeLIS.LowerRand.Vacuity
public meta import RangeLIS.LowerWhole.RMain
public meta import Tests.LowerVacuity

/-!
# Vacuity checks for the whole-array lower bound (randomised part)

* `faulty`: three coin outcomes; with coin `0` every answer is too large by one. Declared costs `N`
  for the build and 1 for an operation. `faulty_hyps`: it satisfies `RCorrectW` and `RCostW 1 1`
  with one step for each operation, so the hypotheses of `rwhole_reduction` are satisfiable, also
  by a structure that errs with probability `1/3`. The `example` applies the theorem to it.
* `faulty_not_correct`: with coin `0` it is not a correct deterministic structure.
* `not_rconj_all`: `ROMvConj` for the class of all randomised algorithms is false.
* The `#guard`s run a tile with 5 copies, 2 of them faulty: the output is the product. With 3 of 5
  faulty it is not. So the votes matter.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Rand Finset

/-- With coin `0` every answer is too large by one. -/
def faulty : RWLStruct where
  State := Fin 3 × List ℤ
  Coin _ := Fin 3
  coinFin _ := inferInstance
  coinNe _ := inferInstance
  build _ ω a := ((ω, a), a.length)
  assign s p y := ((s.1, s.2.set p y), 1)
  report s := ((if s.1 = 0 then fast s.2 + 1 else fast s.2, s), 1)

theorem faulty_exec (h : ℕ) (ω c : Fin 3) : ∀ (ops : List WOp) (s : List ℤ),
    ((faulty.inst h ω).exec (c, s) ops).2.1 =
        (lengths s ops).map (fun x => if c = 0 then x + 1 else x) ∧
      ((faulty.inst h ω).exec (c, s) ops).2.2 = nAssign ops + nReport ops
  | [], _ => ⟨rfl, rfl⟩
  | WOp.assign p y :: ops, s => by
    obtain ⟨h1, h2⟩ := faulty_exec h ω c ops (s.set p y)
    refine ⟨h1, ?_⟩
    change 1 + ((faulty.inst h ω).exec (c, s.set p y) ops).2.2 = _
    rw [h2, nAssign, nReport]; omega
  | WOp.report :: ops, s => by
    obtain ⟨h1, h2⟩ := faulty_exec h ω c ops s
    refine ⟨?_, ?_⟩
    · change (if c = 0 then fast s + 1 else fast s) ::
        ((faulty.inst h ω).exec (c, s) ops).2.1 = _
      rw [h1, fast_eq]; rfl
    · change 1 + ((faulty.inst h ω).exec (c, s) ops).2.2 = _
      rw [h2, nAssign, nReport]; omega

theorem faulty_hyps : faulty.RCorrectW ∧ faulty.RCostW 1 1 (fun _ => 1) (fun _ => 1) := by
  refine ⟨?_, ?_⟩
  · intro h a ops _ _ _ _ _ j _
    classical
    rw [pr_eq]
    have hgood : ∀ c : Fin 3, c ≠ 0 →
        ((faulty.inst h c).exec ((faulty.inst h c).build a).1 ops).2.1[j]? =
          (lengths a ops)[j]? := by
      intro c hc
      change ((faulty.inst h c).exec (c, a) ops).2.1[j]? = _
      rw [(faulty_exec h c c ops a).1]
      simp [hc]
    have hsub : ((({1, 2} : Finset (Fin 3))) : Finset (faulty.Coin h)) ⊆
        univ.filter (fun ω : faulty.Coin h =>
        ((faulty.inst h ω).exec ((faulty.inst h ω).build a).1 ops).2.1[j]? =
          (lengths a ops)[j]?) := by
      intro ω hω
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hgood ω ?_⟩
      have hω' : @Membership.mem (Fin 3) (Finset (Fin 3)) _ ({1, 2} : Finset (Fin 3)) ω := hω
      intro e
      have e' : @Eq (Fin 3) ω 0 := e
      rw [e'] at hω'
      exact absurd hω' (by decide)
    have hc := card_le_card hsub
    have h2 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
    have hcard : Fintype.card (faulty.Coin h) = 3 := Fintype.card_fin 3
    rw [hcard]
    have : (2 : ℝ) ≤ ((univ.filter (fun ω : faulty.Coin h =>
        ((faulty.inst h ω).exec ((faulty.inst h ω).build a).1 ops).2.1[j]? =
          (lengths a ops)[j]?)).card : ℝ) := by exact_mod_cast h2 ▸ hc
    push_cast
    linarith
  · intro h a ops _ _ _ _ _
    have e : (fun ω : faulty.Coin h => ((faulty.build h ω a).2 : ℝ) +
        (((faulty.inst h ω).exec ((faulty.inst h ω).build a).1 ops).2.2 : ℝ)) =
        fun _ => (a.length : ℝ) + ((nAssign ops + nReport ops : ℕ) : ℝ) := by
      funext ω
      exact congrArg (fun k : ℕ => (a.length : ℝ) + (k : ℝ)) (faulty_exec h ω ω ops a).2
    rw [e, ex_const, Real.rpow_one]
    push_cast
    linarith

theorem faulty_not_correct : ¬ (faulty.inst 1 (0 : Fin 3)).CorrectW := by
  intro h
  have := h [1] [WOp.report] (by simp)
    (by intro y hy; rw [List.mem_singleton.mp hy]; exact ⟨le_refl _, by norm_num⟩)
    (by intro p y hp; simp at hp)
  revert this
  decide

/-- The hypotheses of `rwhole_reduction` hold for `faulty`. -/
example (kb : ℕ) := rwhole_reduction kb faulty faulty_hyps.1 1 1 0 0 _ _
  faulty_hyps.2 rate_one rate_one le_rfl le_rfl (by norm_num) (by norm_num)

/-- The OMv conjecture for the class of all randomised algorithms is false (declared costs). -/
theorem not_rconj_all : ¬ ROMvConj (fun _ => True) := by
  intro hC
  have := rwhole_lower (fun _ => True) 0 faulty (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hC
    faulty_hyps.1 1 1 0 _ faulty_hyps.2 rate_one le_rfl
  norm_num at this

/-- One tile with 5 copies of `faulty` with the coins `ω` and large budgets. The size bound is the
length of the array plus the number of operations. -/
def votesOk (P : Prog) (c a₀ b k : ℕ) (vs : List ℕ) (ω : Fin 5 → Fin 3)
    (hB : 1 ≤ c ∧ 1 ≤ a₀ ∧ 1 ≤ b) : Bool :=
  let B := blockOf c a₀ b k hB
  let h := (P.init B).length + (vs.map (fun v => (P.ops B (vecOf b v)).length)).sum
  let T := randTile 1 P faulty h 5 ω (fun N => N) (fun N A R => 10 * (N + A + R))
  (T.runFrom (T.pre B).1 (vs.map (vecOf b))).1 == vs.map (fun v => direct B (vecOf b v))

set_option linter.hashCommand false

-- copies 0 and 3 are faulty
#guard [1, 2, 3].all (fun k => votesOk lenProg 1 1 2 k [0, 1, 2, 3] ![0, 1, 2, 0, 1] (by decide))
-- copies 0, 3 and 4 are faulty
#guard !votesOk lenProg 1 1 2 3 [0, 1, 2, 3] ![0, 1, 2, 0, 0] (by decide)

-- `rwholeAlg` can be computed; at `n = 1` it has 432 copies, too many for a test here
/-- A computable instance of the randomised algorithm. -/
def rwholeIn : ROMvAlg := rwholeAlg 1 1 3 7 faulty 1 1 1 0 0

end RangeLIS.Lower.Whole
