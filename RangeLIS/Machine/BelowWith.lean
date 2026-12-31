import RangeLIS.BelowHalf.FrameReach

/-!
# The frame with its stopped jobs as arguments, for the other kernels

`pushWith p r`, `askWith q`, `startWith r`: the bodies of `pushF`, `askF`, `startF` in which the stopped jobs are arguments. For every `O` they are `pushF O`, `askF O`, `startF O` (`pushF_with`, …).
`BelowTop.lean` and `BelowRoomFold.lean` use this to compare two frames by their jobs only: a proof that compares the two programs as they stand is accepted by Lean's kernel and by nanoda, but con-leche and
con-ron (`scripts/kernels.sh`) did not finish it with 100 GB. For the same reason what follows from an equation between two services, and one more phase of `goF`, are lemmas about arbitrary ones.

These definitions occur in proofs only. No program calls them, and nothing is said here about steps or memory.
-/

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame.Layers

open scoped Scale
open Steps Guard
open WaveLIS (Point)
open SqrtIndel (digitsS)
open Odds (drawS)
open Scale (sideS)

section
variable {ε : Type} (p : ℕ → Env → ε → Point → Bool → Steps (Option (ε × ℕ))) (r : ℕ → Env → Array (Option ℕ) → Steps (Option ε)) (q : ℕ → Env → ε → ℤ → ℤ → Steps (Option ℤ))

/-- The body of `pushF`. -/
def pushWith (F : Frame ε) (z : Phase) : Steps (Frame ε) := do
  tick
  let M ← mirS F.mirror z
  match F.live with
  | none => return F.off M
  | some e =>
    let r₁ ← p (F.credit + F.U) F.env e z.head z.fill
    match r₁ with
    | none => return F.off M
    | some (e', u) =>
      if F.age + 1 < F.env.E then return ⟨F.env, F.U, F.Q, M, F.age + 1, F.credit + F.U - u, some e'⟩
      else
        let r' ← r (F.credit + F.U - u) F.env M
        return ⟨F.env, F.U, F.Q, M, 0, 0, r'⟩

/-- The body of `askF`. -/
def askWith (F : Frame ε) (i j : ℕ) : Steps ℕ := do
  tick
  match F.live with
  | none => return 0
  | some e =>
    let r ← q F.Q F.env e i j
    match r with
    | none => return 0
    | some v => return v.toNat

/-- The body of `startF`. -/
def startWith (K e a c : ℕ) (bits : List Bool) (n : ℕ) (own : Array (Option ℕ)) : Steps (Frame ε) := do
  tick
  let ws ← drawS a c n bits
  let L ← digitsS (n + 2)
  let R ← sideS L n
  let p ← powS L e
  let l ← cellsS own own.size []
  let M ← toArrayL l
  let t ← powS R eT
  let w ← powS R eW
  let d ← powS R eE
  let env : Env := ⟨n, R, 2 * own.size, ws, 256, w, t * t, d⟩
  let r' ← r (K * p * (t * d)) env M
  return ⟨env, K * p * t, K * p * t, M, 0, 0, r'⟩
end

theorem pushF_with (O : EpochOps) : pushF O = pushWith (fun k e s z up => meterS k (O.push e s z up)) (fun k e M => stopS k (renewS O e M)) := by
  funext F z
  delta pushF pushWith
  refine congrArg _ (funext fun _ => congrArg _ (funext fun M => ?_))
  cases F.live with
  | none => rfl
  | some e =>
    dsimp only
    refine congrArg _ (funext fun r => ?_)
    rcases r with _ | ⟨_, _⟩ <;> rfl

theorem askF_with (O : EpochOps) : askF O = askWith (fun k e s i j => stopS k (O.ask e s i j)) := by
  funext F i j
  delta askF askWith
  refine congrArg _ (funext fun _ => ?_)
  cases F.live with
  | none => rfl
  | some e =>
    dsimp only
    refine congrArg _ (funext fun r => ?_)
    cases r <;> rfl

theorem startF_with (O : EpochOps) : startF O = startWith (fun k e M => stopS k (renewS O e M)) := rfl

/-! ### Two services that are equal -/

variable {τ : Type} {S S' : Service τ}

theorem start_heq (h : S = S') (w : τ) (A : List ℤ) : HEq (S.start w A) (S'.start w A) := by subst h; rfl
theorem assign_heq (h : S = S') {s : S.State} {s' : S'.State} (hs : HEq s s') (p : ℕ) (v : ℤ) : HEq (S.assign s p v) (S'.assign s' p v) := by subst h; cases hs; rfl
theorem ask_heq (h : S = S') {s : S.State} {s' : S'.State} (hs : HEq s s') (l r : ℕ) : S.ask s l r = S'.ask s' l r := by subst h; cases hs; rfl

/-! ### One more phase -/

/-- A phase, with the ledger. -/
def stepWith {ε : Type} (f : Frame ε → Phase → Steps (Frame ε)) (z : Phase) (s : Frame ε × Ledger) : Frame ε × Ledger := ((f s.1 z).val, s.2.add (f s.1 z).cost (f s.1 z).val)

theorem goF_last (O : EpochOps) (zs : List Phase) (z : Phase) (F : Frame O.State) (m : Ledger) : goF O (zs ++ [z]) F m = stepWith (pushF O) z (goF O zs F m) := goF_append O zs [z] F m

/-- What `During.phase` says about the steps of the epoch and of the next phase. The file `φ`, the frame `f`, and the state `(g, l)` before the phase are named on their own, so that a use can give them with
the types it has. -/
theorem during_phase {O : EpochOps} {K e a c n M : ℕ} {σ : File × Frame O.State} {m : Ledger} (d : During O K e a c n σ m M) {φ : File} {f : Frame O.State} (hφ : φ = σ.1) (hf : f = σ.2) {x : ℕ}
    (hx : x < n) (v : ℤ) {zs : List Phase} {z : Phase} (h : zs ++ [z] <+: (assignS φ x v).val.2) {g : Frame O.State} {l : Ledger} (hg : g = (goF O zs f m).1) (hl : l = (goF O zs f m).2) :
    l.now + (pushF O g z).cost ≤ M := by
  subst hφ hf hg hl
  have := d.phase x v hx zs z h
  dsimp only at this
  omega

/-- The state after a list of phases, as the index of an equal structure has it. -/
theorem goF_heq {O O' : EpochOps} (h : O = O') (K e a c : ℕ) (bits : List Bool) (n : ℕ) (own : Array (Option ℕ)) (zs : List Phase) (m : Ledger) :
    HEq (goF O zs (startF O K e a c bits n own).val m).1 ((index O' K e a c).pushS (startF O' K e a c bits n own).val zs).val := by
  subst h; exact heq_of_eq (goF_index O K e a c zs _ m)

/-- What a phase leaves: the new mirror, and an epoch only from one of the two jobs. -/
theorem pushWith_out {ε : Type} (p : ℕ → Env → ε → Point → Bool → Steps (Option (ε × ℕ))) (r : ℕ → Env → Array (Option ℕ) → Steps (Option ε)) (F : Frame ε) (z : Phase) {G : Frame ε}
    (hG : G = (pushWith p r F z).val) : G.mirror = (mirS F.mirror z).val ∧ ∀ y, G.live = some y → ∃ x, F.live = some x ∧
      ((G.age = F.age + 1 ∧ ∃ k u, (p k F.env x z.head z.fill).val = some (y, u)) ∨ (G.age = 0 ∧ ∃ k, (r k F.env (mirS F.mirror z).val).val = some y)) := by
  subst hG
  cases hx : F.live with
  | none => simp [pushWith, hx, Frame.off]
  | some x =>
    simp only [pushWith, hx, val_bind]
    cases h : (p (F.credit + F.U) F.env x z.head z.fill).val with
    | none => simp [Frame.off]
    | some a =>
      obtain ⟨y, u⟩ := a
      by_cases c : F.age + 1 < F.env.E
      · simp only [c, ite_true, val_pure, true_and]
        intro y' e
        cases Option.some.inj e
        exact ⟨x, rfl, Or.inl ⟨_, _, h⟩⟩
      · simp only [c, ite_false, val_bind, val_pure, true_and]
        intro y' e
        exact ⟨x, rfl, Or.inr ⟨_, e⟩⟩

end RangeLIS.BelowHalf.Frame.Layers
