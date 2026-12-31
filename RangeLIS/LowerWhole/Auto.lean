module

public import RangeLIS.LowerWhole.Parity

/-!
# Whole-array lower bound: the theorem of the paper

Structures that report after every assignment, before the next one, and only the parity of the
length has to be right. Trusted: `AutoStruct`, `lengthsA`, `SmallWrites`, `CorrectUpTo`, `CostA` and
the randomised versions `RAutoStruct`, `RCorrectUpTo`, `RCostA`.

* `AutoStruct.toW`, `RAutoStruct.toRW`: such a structure as a `WLStruct`, `RWLStruct`. It keeps the
  last answer; a report returns it and costs nothing. To have an answer at the start, the build also
  assigns `A[0] := A[0]`. The structure pays for it as for every assignment, so the sequence is one
  longer, and the size bound for the coins is `h + 1`.
* `rauto_lower` gives Theorem 11.1 of paper 1 in the model of declared costs with a uniform seed
  from a finite set for each size bound.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand

/-! ### Definitions -/

/-- A structure that returns a number after every assignment. -/
structure AutoStruct where
  /-- the states -/
  State : Type
  /-- preprocessing: initial state and cost -/
  build : List ℤ → State × ℕ
  /-- `A[p] := y`: (answer for the new array, next state) and cost -/
  assign : State → ℕ → ℤ → (ℕ × State) × ℕ

/-- Run a list of assignments `(position, value)`: the answers and the total cost. -/
def AutoStruct.exec (D : AutoStruct) : D.State → Writes → List ℕ × ℕ
  | _, [] => ([], 0)
  | s, (p, y) :: ws =>
    let r := D.assign s p y
    let t := D.exec r.1.2 ws
    (r.1.1 :: t.1, r.2 + t.2)

/-- The right lengths: `lis` of the whole array after each assignment. -/
def lengthsA : List ℤ → Writes → List ℕ
  | _, [] => []
  | a, (p, y) :: ws => lis (a.set p y) :: lengthsA (a.set p y) ws

/-- Every assignment is inside an array of length `N` and has a value in `{1, …, 2N}`. -/
def SmallWrites (N : ℕ) (ws : Writes) : Prop := ∀ p y, (p, y) ∈ ws → p < N ∧ SmallVal N y

/-- All answers are right up to `f` (non-empty arrays, values in `{1, …, 2N}`). -/
def AutoStruct.CorrectUpTo (D : AutoStruct) (f : ℕ → ℕ) : Prop :=
  ∀ (a : List ℤ) (ws : Writes), a ≠ [] → SmallArr a → SmallWrites a.length ws →
    (D.exec (D.build a).1 ws).1.map f = (lengthsA a ws).map f

/-- Preprocessing and `t` assignments with their answers cost at most `KP·N^cP + t·U(N)`. -/
def AutoStruct.CostA (D : AutoStruct) (cP KP : ℝ) (U : ℕ → ℝ) : Prop :=
  ∀ (a : List ℤ) (ws : Writes), a ≠ [] → SmallArr a → SmallWrites a.length ws →
    ((D.build a).2 : ℝ) + ((D.exec (D.build a).1 ws).2 : ℝ) ≤
      KP * (a.length : ℝ) ^ cP + ws.length * U a.length

/-- As a structure with separate reports. -/
def AutoStruct.toW (D : AutoStruct) : WLStruct where
  State := ℕ × D.State
  build a :=
    let b := D.build a
    let r := D.assign b.1 0 (a.headD 1)
    (r.1, b.2 + r.2)
  assign s p y := D.assign s.2 p y
  report s := ((s.1, s), 0)

/-- The randomised version; `Coin h` as in `RWLStruct`. -/
structure RAutoStruct where
  /-- the states -/
  State : Type
  /-- the coin outcomes for size bound `h` -/
  Coin : ℕ → Type
  /-- finitely many -/
  coinFin : ∀ h, Fintype (Coin h)
  /-- at least one -/
  coinNe : ∀ h, Nonempty (Coin h)
  /-- preprocessing with size bound `h` and coins `ω`: initial state and cost -/
  build : (h : ℕ) → Coin h → List ℤ → State × ℕ
  /-- `A[p] := y`: (answer for the new array, next state) and cost -/
  assign : State → ℕ → ℤ → (ℕ × State) × ℕ

attribute [instance] RAutoStruct.coinFin RAutoStruct.coinNe

/-- The deterministic structure for the coins `ω`. -/
def RAutoStruct.inst (D : RAutoStruct) (h : ℕ) (ω : D.Coin h) : AutoStruct :=
  ⟨D.State, D.build h ω, D.assign⟩

/-- Each answer in a fixed sequence of assignments is right up to `f` with probability at least
`2/3`. -/
def RAutoStruct.RCorrectUpTo (D : RAutoStruct) (f : ℕ → ℕ) : Prop :=
  ∀ (h : ℕ) (a : List ℤ) (ws : Writes), a ≠ [] → SmallArr a → a.length ≤ h → ws.length ≤ h →
    SmallWrites a.length ws → ∀ j < ws.length,
    2 / 3 ≤ pr (fun ω : D.Coin h =>
      (((D.inst h ω).exec (D.build h ω a).1 ws).1[j]?).map f = ((lengthsA a ws)[j]?).map f)

/-- Preprocessing and `t` fixed assignments with their answers cost at most `KP·N^cP + t·U(N)` in
expectation. -/
def RAutoStruct.RCostA (D : RAutoStruct) (cP KP : ℝ) (U : ℕ → ℝ) : Prop :=
  ∀ (h : ℕ) (a : List ℤ) (ws : Writes), a ≠ [] → SmallArr a → a.length ≤ h → ws.length ≤ h →
    SmallWrites a.length ws →
    ex (fun ω : D.Coin h => ((D.build h ω a).2 : ℝ) +
        (((D.inst h ω).exec (D.build h ω a).1 ws).2 : ℝ)) ≤
      KP * (a.length : ℝ) ^ cP + ws.length * U a.length

/-- The randomised structure with separate reports. The size bound is one larger, for the
assignment in the build. -/
def RAutoStruct.toRW (D : RAutoStruct) : RWLStruct where
  State := ℕ × D.State
  Coin h := D.Coin (h + 1)
  coinFin h := D.coinFin (h + 1)
  coinNe h := D.coinNe (h + 1)
  build h ω := (D.inst (h + 1) ω).toW.build
  assign s p y := D.assign s.2 p y
  report s := ((s.1, s), 0)

/-! ### Proofs -/

/-- The assignments of a sequence. -/
def asg : List WOp → Writes
  | [] => []
  | WOp.assign p y :: ops => (p, y) :: asg ops
  | WOp.report :: ops => asg ops

/-- The answers to the reports, from the list of the lengths at the start and after each
assignment. -/
def pick : List WOp → List ℕ → List ℕ
  | [], _ => []
  | WOp.assign _ _ :: ops, xs => pick ops xs.tail
  | WOp.report :: ops, xs => xs.headD 0 :: pick ops xs

/-- The number of assignments before report `j`. -/
def before : List WOp → ℕ → ℕ
  | [], _ => 0
  | WOp.assign _ _ :: ops, j => before ops j + 1
  | WOp.report :: _, 0 => 0
  | WOp.report :: ops, j + 1 => before ops j

theorem asg_length : ∀ ops : List WOp, (asg ops).length = nAssign ops
  | [] => rfl
  | WOp.assign _ _ :: ops => congrArg (· + 1) (asg_length ops)
  | WOp.report :: ops => asg_length ops

theorem mem_asg {p : ℕ} {y : ℤ} : ∀ {ops : List WOp}, (p, y) ∈ asg ops → WOp.assign p y ∈ ops
  | WOp.assign q z :: ops, h => by
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_asg h)
  | WOp.report :: ops, h => List.mem_cons_of_mem _ (mem_asg (ops := ops) h)

theorem lengths_pick : ∀ (ops : List WOp) (a : List ℤ),
    lengths a ops = pick ops (lis a :: lengthsA a (asg ops))
  | [], _ => rfl
  | WOp.assign p y :: ops, a => lengths_pick ops (a.set p y)
  | WOp.report :: ops, a => congrArg (lis a :: ·) (lengths_pick ops a)

theorem exec_pick (D : AutoStruct) : ∀ (ops : List WOp) (s : ℕ × D.State),
    (D.toW.exec s ops).2.1 = pick ops (s.1 :: (D.exec s.2 (asg ops)).1) ∧
      (D.toW.exec s ops).2.2 = (D.exec s.2 (asg ops)).2
  | [], _ => ⟨rfl, rfl⟩
  | WOp.assign p y :: ops, s => by
    obtain ⟨h1, h2⟩ := exec_pick D ops (D.assign s.2 p y).1
    exact ⟨h1, congrArg ((D.assign s.2 p y).2 + ·) h2⟩
  | WOp.report :: ops, s => by
    obtain ⟨h1, h2⟩ := exec_pick D ops s
    exact ⟨congrArg (s.1 :: ·) h1, (Nat.zero_add _).trans h2⟩

theorem before_le : ∀ (ops : List WOp) (j : ℕ), before ops j ≤ nAssign ops
  | [], _ => le_rfl
  | WOp.assign _ _ :: ops, j => Nat.succ_le_succ (before_le ops j)
  | WOp.report :: _, 0 => Nat.zero_le _
  | WOp.report :: ops, j + 1 => before_le ops j

theorem pick_get : ∀ (ops : List WOp) (xs : List ℕ) (j : ℕ), nAssign ops < xs.length →
    j < nReport ops → (pick ops xs)[j]? = xs[before ops j]?
  | [], _, _, _, h => absurd h (by simp [nReport])
  | WOp.assign _ _ :: ops, xs, j, hx, h => by
    cases xs with
    | nil => simp at hx
    | cons x xs => exact pick_get ops xs j (by simpa [nAssign] using hx) h
  | WOp.report :: ops, xs, 0, hx, _ => by
    cases xs with
    | nil => simp at hx
    | cons x xs => rfl
  | WOp.report :: ops, xs, j + 1, hx, h => pick_get ops xs j hx (Nat.lt_of_succ_lt_succ h)

theorem lengthsA_length : ∀ (ws : Writes) (a : List ℤ), (lengthsA a ws).length = ws.length
  | [], _ => rfl
  | (_, _) :: ws, _ => congrArg (· + 1) (lengthsA_length ws _)

theorem auto_length (D : AutoStruct) : ∀ (ws : Writes) (s : D.State),
    (D.exec s ws).1.length = ws.length
  | [], _ => rfl
  | (_, _) :: ws, _ => congrArg (· + 1) (auto_length D ws _)

/-- The assignments, with `A[0] := A[0]` before them. -/
def asg₀ (a : List ℤ) (ops : List WOp) : Writes := (0, a.headD 1) :: asg ops

theorem set_head {a : List ℤ} (h : a ≠ []) : a.set 0 (a.headD 1) = a := by
  cases a with
  | nil => exact absurd rfl h
  | cons x a => rfl

theorem small_asg {a : List ℤ} (h : a ≠ []) (hs : SmallArr a) {ops : List WOp}
    (ho : WholeOps a.length ops) : SmallWrites a.length (asg₀ a ops) := by
  intro p y hp
  rcases List.mem_cons.mp hp with hp | hp
  · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hp
    refine ⟨List.length_pos_iff.mpr h, hs _ ?_⟩
    cases a with
    | nil => exact absurd rfl h
    | cons x a => exact List.mem_cons_self
  · exact ho p y (mem_asg hp)

theorem lengths_auto {a : List ℤ} (h : a ≠ []) (ops : List WOp) :
    lengths a ops = pick ops (lengthsA a (asg₀ a ops)) := by
  rw [lengths_pick, asg₀, lengthsA, set_head h]

/-- The answers and costs of `toW` are those of the assignments. -/
theorem toW_exec (D : AutoStruct) (a : List ℤ) (ops : List WOp) :
    (D.toW.exec (D.toW.build a).1 ops).2.1 = pick ops (D.exec (D.build a).1 (asg₀ a ops)).1 ∧
      (D.toW.build a).2 + (D.toW.exec (D.toW.build a).1 ops).2.2 =
        (D.build a).2 + (D.exec (D.build a).1 (asg₀ a ops)).2 := by
  obtain ⟨h1, h2⟩ := exec_pick D ops (D.assign (D.build a).1 0 (a.headD 1)).1
  exact ⟨h1, (congrArg ((D.toW.build a).2 + ·) h2).trans (Nat.add_assoc _ _ _)⟩

theorem pick_map (f : ℕ → ℕ) (ops : List WOp) (xs ys : List ℕ) (h : xs.map f = ys.map f)
    (hx : nAssign ops < xs.length) : (pick ops xs).map f = (pick ops ys).map f := by
  have hl : xs.length = ys.length := by simpa using congrArg List.length h
  induction ops generalizing xs ys with
  | nil => rfl
  | cons o ops ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases ys with
      | nil => simp at hl
      | cons y ys =>
        cases o with
        | assign p z =>
          exact ih xs ys (List.cons_eq_cons.mp h).2 (by simpa [nAssign] using hx)
            (by simpa using hl)
        | report =>
          exact congrArg₂ List.cons (List.cons_eq_cons.mp h).1 (ih _ _ h hx hl)

theorem AutoStruct.toW_correct {D : AutoStruct} {f : ℕ → ℕ} (h : D.CorrectUpTo f) :
    D.toW.CorrectUpTo f := by
  intro a ops h1 h2 h3
  rw [(toW_exec D a ops).1, lengths_auto h1]
  refine pick_map f ops _ _ (h a _ h1 h2 (small_asg h1 h2 h3)) ?_
  rw [auto_length, asg₀, List.length_cons, asg_length]; omega

theorem RAutoStruct.toRW_correct {D : RAutoStruct} {f : ℕ → ℕ} (h : D.RCorrectUpTo f) :
    D.toRW.RCorrectUpTo f := by
  intro hh a ops h1 h2 h3 h4 h5 j hj
  have hn := length_eq_nums ops
  have hl : (asg₀ a ops).length = nAssign ops + 1 := by rw [asg₀, List.length_cons, asg_length]
  have h6 := h (hh + 1) a (asg₀ a ops) h1 h2 (by omega) (by omega) (small_asg h1 h2 h5)
    (before ops j) (by have := before_le ops j; omega)
  refine h6.trans (le_of_eq (congrArg pr (funext fun ω => propext ?_)))
  have e1 : ((D.toRW.inst hh ω).exec ((D.toRW.inst hh ω).build a).1 ops).2.1 =
      pick ops ((D.inst (hh + 1) ω).exec (D.build (hh + 1) ω a).1 (asg₀ a ops)).1 :=
    (toW_exec (D.inst (hh + 1) ω) a ops).1
  rw [e1, lengths_auto h1, pick_get _ _ _ _ hj, pick_get _ _ _ _ hj]
  · rw [lengthsA_length, hl]; omega
  · have := (auto_length (D.inst (hh + 1) ω) (asg₀ a ops) (D.build (hh + 1) ω a).1).trans hl
    exact Nat.lt_of_succ_le this.ge

/-- The bound with one more assignment, for a rate below 1. -/
theorem extra_le {cP KP : ℝ} {U : ℕ → ℝ} {c : ℝ} (hc : ∀ N : ℕ, 1 ≤ N → U N ≤ c * (N : ℝ) ^ (1 : ℝ))
    {N t s : ℕ} (hN : 1 ≤ N) :
    KP * (N : ℝ) ^ cP + ((t + 1 : ℕ) : ℝ) * U N ≤
      (|KP| + |c|) * (N : ℝ) ^ max cP 1 + t * U N + s * 0 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : KP * (N : ℝ) ^ cP ≤ |KP| * (N : ℝ) ^ max cP 1 := mul_le_mul (le_abs_self _)
    (Real.rpow_le_rpow_of_exponent_le hN1 (le_max_left _ _)) (by positivity) (abs_nonneg _)
  have h2 : c * (N : ℝ) ^ (1 : ℝ) ≤ |c| * (N : ℝ) ^ max cP 1 := mul_le_mul (le_abs_self _)
    (Real.rpow_le_rpow_of_exponent_le hN1 (le_max_right _ _)) (by positivity) (abs_nonneg _)
  have h3 := hc N hN
  push_cast
  linarith

theorem AutoStruct.toW_cost {D : AutoStruct} {cP KP : ℝ} {U : ℕ → ℝ} (h : D.CostA cP KP U) {c : ℝ}
    (hc : ∀ N : ℕ, 1 ≤ N → U N ≤ c * (N : ℝ) ^ (1 : ℝ)) :
    D.toW.CostW (max cP 1) (|KP| + |c|) U (fun _ => 0) := by
  intro a ops h1 h2 h3
  have h4 := h a _ h1 h2 (small_asg h1 h2 h3)
  have h5 := (toW_exec D a ops).2
  rw [asg₀, List.length_cons, asg_length] at h4
  have h6 : ((D.toW.build a).2 : ℝ) + ((D.toW.exec (D.toW.build a).1 ops).2.2 : ℝ) =
      ((D.build a).2 : ℝ) + ((D.exec (D.build a).1 (asg₀ a ops)).2 : ℝ) := by exact_mod_cast h5
  rw [h6]
  exact h4.trans (extra_le hc (List.length_pos_iff.mpr h1))

theorem RAutoStruct.toRW_cost {D : RAutoStruct} {cP KP : ℝ} {U : ℕ → ℝ} (h : D.RCostA cP KP U)
    {c : ℝ} (hc : ∀ N : ℕ, 1 ≤ N → U N ≤ c * (N : ℝ) ^ (1 : ℝ)) :
    D.toRW.RCostW (max cP 1) (|KP| + |c|) U (fun _ => 0) := by
  intro hh a ops h1 h2 h3 h4 h5
  have hn := length_eq_nums ops
  have hl : (asg₀ a ops).length = nAssign ops + 1 := by rw [asg₀, List.length_cons, asg_length]
  have h6 := h (hh + 1) a (asg₀ a ops) h1 h2 (by omega) (by omega) (small_asg h1 h2 h5)
  rw [hl] at h6
  have e : (fun ω : D.toRW.Coin hh => ((D.toRW.build hh ω a).2 : ℝ) +
      (((D.toRW.inst hh ω).exec ((D.toRW.inst hh ω).build a).1 ops).2.2 : ℝ)) =
      fun ω => ((D.build (hh + 1) ω a).2 : ℝ) +
        (((D.inst (hh + 1) ω).exec (D.build (hh + 1) ω a).1 (asg₀ a ops)).2 : ℝ) :=
    funext fun ω => by exact_mod_cast (toW_exec (D.inst (hh + 1) ω) a ops).2
  exact (le_of_eq (congrArg ex e)).trans
    (h6.trans (extra_le hc (List.length_pos_iff.mpr h1)))

theorem rate_zero {a : ℝ} : Rate (fun _ => 0) a :=
  fun _ _ => ⟨0, fun _ _ => by rw [zero_mul]⟩

/-! ### The theorems -/

/-- **Automatic parity reports** (Theorem 11.1 of paper 1) with finite uniform seeds and expected declared
cost. Each answer has error at most `1/3`. -/
theorem rauto_lower (𝒜' : ROMvAlg → Prop) (kb : ℕ) (D : RAutoStruct)
    (hclass : ∀ (x y H cP' : ℕ) (KP' cU' a' : ℚ), TileExps x y H → 0 ≤ KP' → 0 ≤ cU' → 0 ≤ a' →
      𝒜' (rparityAlg kb x y H D.toRW cP' KP' cU' a'))
    (hOMv : ROMvConj 𝒜') (hD : D.RCorrectUpTo (· % 2)) (cP KP a : ℝ) (U : ℕ → ℝ)
    (hcost : D.RCostA cP KP U) (hU : Rate U a) (ha : 0 ≤ a) : 1 / 5 ≤ a := by
  by_contra h
  obtain ⟨c, hc⟩ := hU 1 (by linarith)
  exact h (rparity_lower 𝒜' kb D.toRW hclass hOMv (RAutoStruct.toRW_correct hD) _ _ a U _
    (RAutoStruct.toRW_cost hcost hc) hU rate_zero ha)

end RangeLIS.Lower.Whole
