module

public import RangeLIS.CubeSpace.Defs
public import RangeLIS.CubeOuter.SlowGood

/-!
# The contract of a chain, for a list of assignments, from any date on

`ChainWorst` speaks of a run against an adversary. Here an `O` is started at some date of a long run and given the assignments since, some of them
later than they came. `fixed ops` is the adversary that plays the list `ops`, whatever it sees; `after O ω g ops` is the state after them.

**The random words.** `Base` has one tape that supports a set `A` of arrays. `Along A a ops`: starting from `a`, the assignments `ops` meet only
arrays of `A` (with those where the cell is empty for a moment). If `A` is the history of the whole run, this holds for the array of every date and
the assignments since (`Along.drop`). So one event serves for all structures, whenever they are started: `Base.start_ok`, `Base.step_ok`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Space

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps

variable {γ : Type} {M R : ℕ}

/-- The adversary that plays the list `ops`. -/
def fixed (ops : List Op) : Adversary := fun h => ops.getD h.length (0, 0)

/-- The state after the assignments `ops`. -/
def after (O : ChainOps γ M R) (ω : Tape (Shared.Scale M) R) (g : γ) (ops : List Op) : γ := ops.foldl (fun g o => (O.step ω g o).val.1) g

/-- From `a` on, the assignments `ops` meet only arrays of `A`. -/
def Along (A : Finset Arr) : Arr → List Op → Prop
  | a, [] => a ∈ A
  | a, o :: ops => a ∈ A ∧ clear a o.1 ∈ A ∧ Along A (DirectLIS.apply a o) ops

variable {O : ChainOps γ M R} {ω : Tape (Shared.Scale M) R} {A : Finset Arr} {a : Arr} {xs ys : List Op} {o : Op}

theorem after_append (g : γ) (xs ys : List Op) : after O ω g (xs ++ ys) = after O ω (after O ω g xs) ys := List.foldl_append

theorem after_snoc (g : γ) (xs : List Op) (o : Op) : after O ω g (xs ++ [o]) = (O.step ω (after O ω g xs) o).val.1 := after_append g xs [o]

theorem ops_append (a : Arr) (xs ys : List Op) : applyOps a (xs ++ ys) = applyOps (applyOps a xs) ys := List.foldl_append

theorem ops_snoc (a : Arr) (xs : List Op) (o : Op) : applyOps a (xs ++ [o]) = DirectLIS.apply (applyOps a xs) o := ops_append a xs [o]

theorem length_ops (xs : List Op) : ∀ a : Arr, (applyOps a xs).length = a.length := by
  induction xs with
  | nil => exact fun a => rfl
  | cons o xs ih => exact fun a => (ih _).trans (by simp [assign])

/-! ### Arrays that are met -/

theorem Along.head : ∀ {xs : List Op} {a : Arr}, Along A a xs → a ∈ A
  | [], _, h => h
  | _ :: _, _, h => h.1

theorem Along.drop : ∀ {xs : List Op} {a : Arr}, Along A a (xs ++ ys) → Along A (applyOps a xs) ys
  | [], _, h => h
  | _ :: xs, _, h => Along.drop (xs := xs) h.2.2

theorem Along.take : ∀ {xs : List Op} {a : Arr}, Along A a (xs ++ ys) → Along A a xs
  | [], _, h => h.head
  | _ :: xs, _, h => ⟨h.1, h.2.1, Along.take (xs := xs) h.2.2⟩

theorem Along.snoc : ∀ {xs : List Op} {a : Arr}, Along A a xs → clear (applyOps a xs) o.1 ∈ A → DirectLIS.apply (applyOps a xs) o ∈ A →
    Along A a (xs ++ [o])
  | [], _, h, h1, h2 => ⟨h, h1, h2⟩
  | _ :: xs, _, h, h1, h2 => ⟨h.1, h.2.1, Along.snoc (xs := xs) h.2.2 h1 h2⟩

/-- The next assignment of an adversary is the next one of the list. -/
theorem fixed_next (pre : List Op) (o : Op) (rest : List Op) {h : List ℕ} (hl : h.length = pre.length) : fixed (pre ++ o :: rest) h = o := by
  simp [fixed, hl, List.getD_eq_getElem?_getD]

theorem history_along : ∀ (rest pre : List Op) (a : Arr) (h : List ℕ), h.length = pre.length → Along A a rest →
    Fixed.history (fixed (pre ++ rest)) a h rest.length ⊆ A
  | [], _, _, _, _, ha => Finset.singleton_subset_iff.2 ha
  | o :: rest, pre, a, h, hl, ha => by
    have ih := history_along rest (pre ++ [o]) (DirectLIS.apply a o) (lis (vals (DirectLIS.apply a o)) :: h) (by simp [hl]) ha.2.2
    rw [List.append_assoc, List.singleton_append] at ih
    simp only [List.length_cons, Fixed.history, fixed_next pre o rest hl]
    exact Finset.insert_subset ha.1 (Finset.insert_subset ha.2.1 ih)

/-! ### One assignment of a run -/

theorem fixed_step {S : ℕ} : ∀ (xs ys pre : List Op) (g : γ) (a : Arr) (h : List ℕ), h.length = pre.length →
    (play O (fixed (pre ++ (xs ++ o :: ys))) ω (xs ++ o :: ys).length g h).1 = truth (fixed (pre ++ (xs ++ o :: ys))) a h (xs ++ o :: ys).length →
    (∀ t ∈ costs O (fixed (pre ++ (xs ++ o :: ys))) ω (xs ++ o :: ys).length g h, t ≤ S) →
    (O.step ω (after O ω g xs) o).val.2 = lis (vals (applyOps a (xs ++ [o]))) ∧ (O.step ω (after O ω g xs) o).cost ≤ S
  | [], ys, pre, g, a, h, hl, h1, h2 => by
    simp only [List.nil_append, List.length_cons, play, truth, costs, fixed_next pre o ys hl, List.cons.injEq, List.mem_cons,
      forall_eq_or_imp] at h1 h2
    exact ⟨h1.1, h2.1⟩
  | x :: xs, ys, pre, g, a, h, hl, h1, h2 => by
    simp only [List.cons_append, List.length_cons, play, truth, costs, fixed_next pre x (xs ++ o :: ys) hl, List.cons.injEq, List.mem_cons,
      forall_eq_or_imp] at h1 h2
    have e : pre ++ x :: (xs ++ o :: ys) = (pre ++ [x]) ++ (xs ++ o :: ys) := by simp
    obtain ⟨h0, h1⟩ := h1
    rw [h0, e] at h1 h2
    exact fixed_step xs ys (pre ++ [x]) (O.step ω g x).val.1 (DirectLIS.apply a x) (lis (vals (DirectLIS.apply a x)) :: h) (by simp [hl]) h1 h2.2

/-! ### The contract -/

/-- A bound for `O.start` alone. `ChainWorst` has one for it too, with the same price as for the assignments; this one may be smaller. -/
def ChainStart (O : ChainOps γ M R) (F : Price) (T c : ℕ) : Prop :=
  ∀ (a : Arr) (B : ℕ) (ω : Tape (Shared.Scale M) R), 5 ≤ T → T ≤ M → 1 ≤ c → (∀ v ∈ vals a, |v| ≤ B) → Fixed.Supports T c a.length {a} ω →
    (O.start B ω a).cost ≤ F.unit (a.length + M + B + 3) 0 * (R + 1) * (c + 1) * (a.length + M)

/-- What is assumed once and for all. -/
structure Base (O : ChainOps γ M R) (P F : Price) (T c N B : ℕ) (ω : Tape (Shared.Scale M) R) (A : Finset Arr) : Prop where
  good : ChainWorst O P T c
  first : ChainStart O F T c
  ht : 5 ≤ T
  tm : T ≤ M
  hc : 1 ≤ c
  tape : Fixed.Supports T c N A ω

/-- An array of `N` cells with values up to `B`. -/
structure Fits (N B : ℕ) (a : Arr) : Prop where
  len : a.length = N
  val : ∀ v ∈ vals a, |v| ≤ B

/-- The bounds of the two contracts. -/
def startE (F : Price) (N M B R c : ℕ) : ℕ := F.unit (N + M + B + 3) 0 * (R + 1) * (c + 1) * (N + M)
def stepE (P : Price) (T N M B R c : ℕ) : ℕ := P.unit (N + M + B + 3) 0 * (R + 1) ^ 2 * (c + 1) * (T + N / M + M / T + 1)

variable {P F : Price} {T c N B : ℕ}

theorem Fits.apply (h : Fits N B a) (ho : |o.2| ≤ B) : Fits N B (DirectLIS.apply a o) := by
  refine ⟨by simp [DirectLIS.apply, assign, h.len], fun v hv => ?_⟩
  have m : some v ∈ a.set o.1 (some o.2) := by simpa [vals, DirectLIS.apply, assign] using hv
  rcases List.mem_or_eq_of_mem_set m with m | m
  · exact h.val v (by simpa [vals] using m)
  · rw [Option.some.inj m]; exact ho

theorem Fits.ops : ∀ {xs : List Op} {a : Arr}, Fits N B a → (∀ o ∈ xs, |o.2| ≤ B) → Fits N B (applyOps a xs)
  | [], _, h, _ => h
  | o :: _, _, h, hB => (h.apply (hB o List.mem_cons_self)).ops fun o' m => hB o' (List.mem_cons_of_mem _ m)

theorem within_fixed (h : Fits N B a) (hB : ∀ o ∈ xs, |o.2| ≤ B) : Within B (fixed xs) a := by
  refine ⟨h.val, fun g => ?_⟩
  unfold fixed
  rw [List.getD_eq_getElem?_getD]
  cases e : xs[g.length]? with
  | none => simp
  | some o => exact hB o (List.mem_of_getElem? e)

namespace Base

variable (S : Base O P F T c N B ω A)
include S

/-- What the contract says about the assignments `xs` after a start from `a`. -/
theorem run (h : Fits N B a) (hB : ∀ o ∈ xs, |o.2| ≤ B) (hA : Along A a xs) :
    (play O (fixed xs) ω xs.length (O.start B ω a).val []).1 = truth (fixed xs) a [] xs.length ∧
    ∀ t ∈ costs O (fixed xs) ω xs.length (O.start B ω a).val [], t ≤ stepE P T N M B R c := by
  have sub := history_along xs [] a [] rfl hA
  have := S.good (fixed xs) a xs.length B ω S.ht S.tm S.hc (within_fixed h hB)
    (by rw [h.len]; exact fun x hx y hy => S.tape x (sub hx) y (sub hy))
  simpa only [h.len, stepE] using this.2

/-- **A start at any date.** -/
theorem start_ok (h : Fits N B a) (ha : a ∈ A) : (O.start B ω a).cost ≤ startE F N M B R c := by
  have := S.first a B ω S.ht S.tm S.hc h.val (by
    rw [h.len]; exact fun x hx y hy => S.tape x (Finset.mem_singleton.1 hx ▸ ha) y (Finset.mem_singleton.1 hy ▸ ha))
  simpa only [h.len, startE] using this

/-- **One assignment**, on a structure that was started at any date, from `a`. -/
theorem step_ok (h : Fits N B a) (hB : ∀ o' ∈ xs ++ [o], |o'.2| ≤ B) (hA : Along A a (xs ++ [o])) :
    let r := O.step ω (after O ω (O.start B ω a).val xs) o
    r.val.2 = lis (vals (applyOps a (xs ++ [o]))) ∧ r.cost ≤ stepE P T N M B R c := by
  obtain ⟨h1, h2⟩ := S.run h hB hA
  exact fixed_step xs [] [] _ a [] rfl h1 h2

end Base

end DynLIS.CubeOuter.Space
