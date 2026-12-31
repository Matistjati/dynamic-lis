module

public import RangeLIS.CubeSpace.SizeWords
public import RangeLIS.CubeSpace.Memory
public import RangeLIS.CubeOuter.SizeCube

/-!
# The numbers in the state of a program that is built again in the background

For any implementation `O` of the chain, with an invariant `P a g` (the state `g` is fine for the array `a`) that holds after `O.start` and stays with
every assignment. `SpaceFine`: all that the wrapper stores is made from arrays with values of `-b … b` and from positions up to `X`; the clock `age`
stays below `2M`. **On every tape, for every budget, and after any number of assignments** (`reached_fine`).

The period ends only if `M` is not 0: for `M = 0` the clock would never be `2M` and would grow for ever.

**The positions are not bounded by the program**: it logs an assignment to a position outside the array as it is. So the bound `X` is a
hypothesis about the policy; `X = N` for one that stays in the array.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Words

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps
open Space (Next stepS nextS renewS renewS_val reached)
open RangeLIS.Corridor (Later)

variable {γ : Type} {M R N b X : ℕ} {O : ChainOps γ M R} {P : Arr → γ → Prop} {ω : Tape (Shared.Scale M) R}

/-- An assignment with a value of `-b … b` and a position up to `X`. -/
def OpFine (b X : ℕ) (o : Op) : Prop := o.1 ≤ X ∧ |o.2| ≤ b

theorem Okay.apply {a : Arr} (h : Okay N b a) {o : Op} (ho : OpFine b X o) : Okay N b (DirectLIS.apply a o) := h.set o.1 (by simpa using ho.2)

theorem Okay.applyOps : ∀ (ops : List Op) {a : Arr}, Okay N b a → (∀ o ∈ ops, OpFine b X o) → Okay N b (applyOps a ops)
  | [], _, h, _ => h
  | o :: ops, _, h, ho => (Okay.applyOps ops (h.apply (ho o List.mem_cons_self)) fun o' h' => ho o' (List.mem_cons_of_mem _ h'))

/-- What the wrapper uses of `O`. -/
structure Kept (O : ChainOps γ M R) (N b : ℕ) (ω : Tape (Shared.Scale M) R) (P : Arr → γ → Prop) : Prop where
  start : ∀ {a}, Okay N b a → P a (O.start b ω a).val
  step : ∀ {a g} (o : Op), Okay N b a → |o.2| ≤ b → P a g → P (DirectLIS.apply a o) (O.step ω g o).val.1

/-- The state is fine for some array. -/
def ForSome (N b : ℕ) (P : Arr → γ → Prop) (g : γ) : Prop := ∃ a, Okay N b a ∧ P a g

theorem Kept.next (K : Kept O N b ω P) {g : γ} (h : ForSome N b P g) {o : Op} (ho : OpFine b X o) : ForSome N b P (O.step ω g o).val.1 :=
  let ⟨_, h1, h2⟩ := h; ⟨_, h1.apply ho, K.step o h1 ho.2 h2⟩

/-- The next structure, at the clock `age`. -/
def NextFine (M N b X : ℕ) (P : Arr → γ → Prop) (age : ℕ) : Next γ → Prop
  | .making job a log => age < M ∧ (Okay N b job.result.2 ∧ P job.result.2 job.result.1) ∧ Okay N b a ∧ ∀ o ∈ log, OpFine b X o
  | .running g a => M ≤ age ∧ ForSome N b P g ∧ Okay N b a

structure SpaceFine (M N b X J : ℕ) (P : Arr → γ → Prop) (W : Space.State γ) : Prop where
  bound : W.B = b
  budget : W.budget = J
  serve : ForSome N b P W.serve
  next : NextFine M N b X P W.age W.next
  log : ∀ o ∈ W.log, OpFine b X o
  ring : ∀ o ∈ W.ring, OpFine b X o
  age : W.age < 2 * M

theorem Kept.renew (K : Kept O N b ω P) {a : Arr} (ha : Okay N b a) {log : List Op} (hl : ∀ o ∈ log, OpFine b X o) :
    Okay N b (renewS O ω b a log).val.2 ∧ P (renewS O ω b a log).val.2 (renewS O ω b a log).val.1 := by
  rw [renewS_val]
  have h : Okay N b (applyOps a log.reverse) := Okay.applyOps (X := X) _ ha fun o ho => hl o (List.mem_reverse.1 ho)
  exact ⟨h, K.start h⟩

variable {J : ℕ} {W : Space.State γ}

theorem read_fine {ring : Array Op} (h : ∀ o ∈ ring, OpFine b X o) (i : ℕ) : OpFine b X (ring.getD i (0, 0)) := by
  rw [Array.getD_eq_getD_getElem?]
  cases e : ring[i]? with
  | none => exact ⟨Nat.zero_le _, by simp⟩
  | some o => exact h o (Array.mem_of_getElem? e)

theorem write_fine {ring : Array Op} (h : ∀ o ∈ ring, OpFine b X o) (i : ℕ) {o : Op} (ho : OpFine b X o) : ∀ o' ∈ ring.setIfInBounds i o, OpFine b X o' :=
  fun o' h' => (Array.mem_or_eq_of_mem_setIfInBounds h').elim (h o') fun e => e ▸ ho

/-- The next structure after one assignment. In the middle of a period it is finished, by the job or at once. -/
theorem Kept.advance (K : Kept O N b ω P) {age : ℕ} {ring : Array Op} (hr : ∀ o ∈ ring, OpFine b X o) {nx : Next γ} (h : NextFine M N b X P age nx) :
    NextFine M N b X P (age + 1) (nextS O ω b J age ring nx).val := by
  cases nx with
  | making job a log =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have keep : (job.work J).val.result = job.result := rfl
    simp only [nextS, val_bind]
    split_ifs with q
    · split
      · rename_i g a' e
        have e' : (job.work J).val.result = (g, a') := by
          unfold Later.take? at e
          split_ifs at e
          exact Option.some.inj e
        rw [keep] at e'
        rw [e'] at h2
        exact ⟨q.ge, ⟨a', h2⟩, h2.1⟩
      · have := K.renew h3 h4
        exact ⟨q.ge, ⟨_, this⟩, this.1⟩
    · exact ⟨by omega, h2, h3, h4⟩
  | running g a =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨by omega, K.next (K.next h2 (read_fine hr _)) (read_fine hr _), h3⟩

/-- **One assignment.** -/
theorem Kept.space (K : Kept O N b ω P) (hM : 1 ≤ M) (h : SpaceFine M N b X J P W) {o : Op} (ho : OpFine b X o) :
    SpaceFine M N b X J P (stepS O ω W o).val.1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have s := K.next h3 ho
  have r := write_fine h6 W.age ho
  have n := K.advance (J := J) r h4
  have l : ∀ o' ∈ o :: W.log, OpFine b X o' := fun o' h' => (List.mem_cons.1 h').elim (fun e => e ▸ ho) (h5 o')
  simp only [stepS, val_bind, val_writeA, h1, h2]
  split_ifs with q
  · split
    · rename_i g a e
      rw [e] at n
      obtain ⟨_, n2, n3⟩ := n
      exact ⟨rfl, rfl, n2, ⟨hM, K.renew n3 l, n3, l⟩, fun _ h => absurd h List.not_mem_nil, r, show 0 < 2 * M by omega⟩
    · rename_i job a log e
      rw [e] at n
      have := n.1
      omega
  · exact ⟨rfl, rfl, s, n, l, r, show W.age + 1 < 2 * M by omega⟩

/-- **Preprocessing.** -/
theorem Kept.begin (K : Kept O N b ω P) (hM : 1 ≤ M) (Q : Price) (c : ℕ) {a : Arr} (ha : Okay N b a) :
    SpaceFine M N b X (Space.budgetS Q N M b R c).val P (Space.startS O Q c b ω a).val := by
  simp only [Space.startS, val_bind, val_lenL, val_toArrayL, val_pure, ha.len]
  refine ⟨rfl, rfl, ⟨a, ha, K.start ha⟩, ⟨hM, K.renew (X := X) ha (log := []) (by simp), ha, by simp⟩, by simp, fun o ho => ?_, show 0 < 2 * M by omega⟩
  have : o = (0, 0) := (List.mem_replicate.1 (by simpa only [List.mem_toArray, val_replicateL] using ho)).2
  exact this ▸ ⟨Nat.zero_le _, by simp⟩

/-- **After any number of assignments**, against an adversary who sees the answers, on every tape. -/
theorem Kept.reached (K : Kept O N b ω P) (hM : 1 ≤ M) (Q : Price) (c : ℕ) {adv : Adversary} (hadv : ∀ h, OpFine b X (adv h)) :
    ∀ (s : ℕ) {W : Space.State γ} (h : List ℕ), SpaceFine M N b X J P W → SpaceFine M N b X J P (reached (spaceOps O Q c) adv ω s W h).1
  | 0, _, _, w => w
  | s + 1, _, h, w => Kept.reached K hM Q c hadv s _ (K.space hM w (hadv h))

end DynLIS.CubeOuter.Words
