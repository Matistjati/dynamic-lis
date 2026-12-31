module

public import RangeLIS.Spec
public import RangeLIS.CostModel

/-!
# Range LIS with both operations below `√n`, part 1: requests, runs, specification (definitions only)

The statements about these definitions are in `BelowHalf/Transcript.lean`. Nothing here is about an algorithm; the bounds are
**not** claimed.

**The problem.** An array `A` of `n` integers, indices from 0, repetitions allowed. `assign p v` sets `A[p] := v` and is acknowledged.
`ask l r` asks for the length of a longest strictly increasing subsequence of `A[l..r]`, both ends included, `0` for `l > r`
(`rangeLis` in `RangeLIS/Spec.lean`, by brute force). Requests in range: `p < n`, and `l ≤ n`, `r < n`.

**Who asks.** A `Policy` chooses the next request, or stops, from the replies so far. It does not see running times, memory or random
words. It is a function, so its coins and what it knows of the first array are fixed before the run; statements hold for every policy.

**What is measured.** Every event of a run has its own steps. There are two accounts: the assignments of a prefix together (`updSteps`),
and every query for itself (`askSteps`). Steps for preprocessing are those of `start`. A query gives no new state: it may not
change what later requests find.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf

open Steps

/-! ### Requests and the specification -/

inductive Req where
  | assign (p : ℕ) (v : ℤ)
  | ask (l r : ℕ)
deriving DecidableEq, Repr

inductive Reply where
  | ack
  | len (k : ℕ)
deriving DecidableEq, Repr

def Req.isAsk : Req → Bool
  | .assign _ _ => false
  | .ask _ _ => true

/-- In range, for an array of `n` cells. -/
def Req.Valid (n : ℕ) : Req → Prop
  | .assign p _ => p < n
  | .ask l r => l ≤ n ∧ r < n

/-- The array after a request. -/
def Req.after (A : List ℤ) : Req → List ℤ
  | .assign p v => A.set p v
  | .ask _ _ => A

/-- The right reply. -/
def Req.truth (A : List ℤ) : Req → Reply
  | .assign _ _ => .ack
  | .ask l r => .len (rangeLis (A.map some) l r)

/-- The next request from the replies so far, the newest first; `none` stops. -/
abbrev Policy := List Reply → Option Req

/-- Every request that the policy can make is in range. -/
def Policy.Valid (n : ℕ) (π : Policy) : Prop := ∀ seen, ∀ q ∈ π seen, q.Valid n

/-- **The specification of a run**: at most `s` requests to an interpreter that knows the array `A`, with its replies. -/
def ideal (π : Policy) : ℕ → List ℤ → List Reply → List (Req × Reply)
  | 0, _, _ => []
  | s + 1, A, seen =>
    match π seen with
    | none => []
    | some q => (q, q.truth A) :: ideal π s (q.after A) (q.truth A :: seen)

/-- The same for a list of requests that is fixed in advance. -/
def idealOn : List ℤ → List Req → List (Req × Reply)
  | _, [] => []
  | A, q :: qs => (q, q.truth A) :: idealOn (q.after A) qs

/-! ### Services -/

/-- A counted data structure; `τ` is the type of private tapes, read by `start` only (it may be stored in the state). -/
structure Service (τ : Type) where
  State : Type
  start : τ → List ℤ → Steps State
  assign : State → ℕ → ℤ → Steps State
  ask : State → ℕ → ℕ → Steps ℕ

variable {τ : Type}

/-- One request: the next state and the reply. -/
def Service.serve (S : Service τ) (σ : S.State) : Req → Steps (S.State × Reply)
  | .assign p v => do
    let σ' ← S.assign σ p v
    return (σ', .ack)
  | .ask l r => do
    let k ← S.ask σ l r
    return (σ, .len k)

/-- What happened at one request. -/
structure Event where
  req : Req
  reply : Reply
  steps : ℕ
deriving DecidableEq, Repr

/-- What can be seen from outside. -/
def Event.said (e : Event) : Req × Reply := (e.req, e.reply)

/-- **A run** of at most `s` requests against a policy, from the state `σ`. -/
def Service.run (S : Service τ) (π : Policy) : ℕ → S.State → List Reply → List Event
  | 0, _, _ => []
  | s + 1, σ, seen =>
    match π seen with
    | none => []
    | some q =>
      let R := S.serve σ q
      ⟨q, R.val.2, R.cost⟩ :: S.run π s R.val.1 (R.val.2 :: seen)

/-- A run on requests that are fixed in advance. -/
def Service.runOn (S : Service τ) : S.State → List Req → List Event
  | _, [] => []
  | σ, q :: qs =>
    let R := S.serve σ q
    ⟨q, R.val.2, R.cost⟩ :: S.runOn R.val.1 qs

/-- The run from the start, on the tape `ω`. -/
def Service.play (S : Service τ) (ω : τ) (A : List ℤ) (π : Policy) (s : ℕ) : List Event := S.run π s (S.start ω A).val []

/-! ### The two accounts -/

/-- The number of assignments. -/
def numUpd (L : List Event) : ℕ := (L.filter fun e => !e.req.isAsk).length

/-- The steps of all assignments together. -/
def updSteps (L : List Event) : ℕ := ((L.filter fun e => !e.req.isAsk).map Event.steps).sum

/-- The steps of each query. -/
def askSteps (L : List Event) : List ℕ := (L.filter fun e => e.req.isAsk).map Event.steps

/-- **The form of the time bounds**: in every prefix the assignments cost at most `U` on average, and every query costs at most `Q`. -/
def Within (U Q : ℕ) (L : List Event) : Prop :=
  (∀ s, updSteps (L.take s) ≤ numUpd (L.take s) * U) ∧ ∀ c ∈ askSteps L, c ≤ Q

/-- **All replies are right** (and so the policy asked and stopped as against the ideal interpreter). -/
def Exact (A : List ℤ) (π : Policy) (s : ℕ) (L : List Event) : Prop := L.map Event.said = ideal π s A []

instance (A : List ℤ) (π : Policy) (s : ℕ) (L : List Event) : Decidable (Exact A π s L) := inferInstanceAs (Decidable (_ = _))

end RangeLIS.BelowHalf
