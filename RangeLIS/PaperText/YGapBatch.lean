import RangeLIS.PaperText.YGapRun

/-!
# Operations that change several positions and report once: programs, and the assignments they mean

An operation is a list of pairs `(h, y)`: the positions `h`, in this order, get the contents `y`, an integer or `none` (empty). After the last one the length is reported, and nothing before. An operation with an empty list has a report, too.

**The program** (`opS`) makes the list of the assignments for the new array of `YGapDefs.lean` (`inner`), and does them one after the other; the last length minus 1 is the report. If the list is empty, it writes the `⊥` at position 1 once more, because only an
assignment gives a length.

**The adversary.** The old program is right against an adversary that sees all lengths. An adversary for operations sees only those at the end of an operation. `advB` is this adversary in the form of the old one: from the list of all lengths it finds the
reports, and by them the operation that is in work and its next assignment (`next`).

`B` is the program for one assignment to the new array, `σ` its states; the two programs of the text come in `YGapOps.lean`.
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

/-! ## Arrays and adversaries -/

/-- The array after one operation. -/
def applyB (A : Arr) (ms : List (ℕ × Option ℤ)) : Arr := ms.foldl (fun A a => Function.update A a.1 a.2) A

/-- An adversary: a function from the reports so far (the oldest first) to the next operation, a list of at most `n` pairs. -/
def IsAdvB (n U : ℕ) (adv : List ℕ → List (ℕ × Option ℤ)) : Prop := ∀ r, (adv r).length ≤ n ∧ ∀ a ∈ adv r, 1 ≤ a.1 ∧ a.1 ≤ n ∧ ∀ v, a.2 = some v → |v| ≤ U

/-- The array after `i` operations, if the reports are `r`. -/
def arrAtB (A : Arr) (adv : List ℕ → List (ℕ × Option ℤ)) (r : List ℕ) : ℕ → Arr
  | 0 => A
  | i+1 => applyB (arrAtB A adv r i) (adv (r.take i))

namespace Gap

variable {σ : Type} (U : ℕ) (B : ℕ × ℤ → σ → Steps (σ × ℕ))

/-! ## The programs -/

/-- The assignments to the new array for one operation: at least one. -/
def inner (ms : List (ℕ × Option ℤ)) : List (ℕ × ℤ) := if ms.isEmpty then [(1, bot U)] else ms.map (move U)

/-- `inner`, counted. -/
def innerS (ms : List (ℕ × Option ℤ)) : Steps (List (ℕ × ℤ)) := if ms.isEmpty then (do tick; return [(1, bot U)]) else mapL (move U) ms

/-- Assignments one after the other: the state and the last length. -/
def seqS : List (ℕ × ℤ) → σ → ℕ → Steps (σ × ℕ)
  | [], T, l => do
    tick
    return (T, l)
  | a :: as, T, _ => do
    tick
    let s ← B a T
    seqS as s.1 s.2

/-- **One operation with its report.** -/
def opS (ms : List (ℕ × Option ℤ)) (T : σ) : Steps (σ × ℕ) := do
  tick
  let as ← innerS U ms
  let s ← seqS B as T 0
  return (s.1, s.2 - 1)

/-- **The run**: the state and the list of the reports after `i` operations. -/
def runO (T0 : σ) (adv : List ℕ → List (ℕ × Option ℤ)) : ℕ → Steps (σ × List ℕ)
  | 0 => return (T0, [])
  | i+1 => do
    let r ← runO T0 adv i
    let s ← opS U B (adv r.2) r.1
    return (s.1, r.2 ++ [s.2])

/-- The run of the old program. -/
def runL (T0 : σ) (adv : List ℕ → ℕ × ℤ) : ℕ → Steps (σ × List ℕ)
  | 0 => return (T0, [])
  | i+1 => do
    let r ← runL T0 adv i
    let s ← B (adv r.2) r.1
    return (s.1, r.2 ++ [s.2])

/-! ## The adversary of the old program -/

/-- The next assignment, if `R` are the reports so far, and `r` all lengths since then. (`f` bounds the number of the operations that are looked at.) -/
def next (adv : List ℕ → List (ℕ × Option ℤ)) : ℕ → List ℕ → List ℕ → ℕ × ℤ
  | 0, _, _ => (1, bot U)
  | f+1, R, r =>
    if h : r.length < (inner U (adv R)).length then (inner U (adv R))[r.length]
    else next adv f (R ++ [r.getD ((inner U (adv R)).length - 1) 0 - 1]) (r.drop (inner U (adv R)).length)

/-- The adversary of the old program, for the adversary `adv` of the operations. -/
def advB (adv : List ℕ → List (ℕ × Option ℤ)) (r : List ℕ) : ℕ × ℤ := next U adv (r.length + 1) [] r

variable {U}

theorem inner_pos (ms : List (ℕ × Option ℤ)) : 1 ≤ (inner U ms).length ∧ (inner U ms).length ≤ ms.length + 1 := by
  cases ms with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons a ms => simp [inner]

theorem innerS_spec (ms : List (ℕ × Option ℤ)) : (innerS U ms).val = inner U ms ∧ (innerS U ms).cost ≤ ms.length + 1 := by
  cases ms with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons a ms => exact ⟨rfl, le_rfl⟩

theorem next_fuel (adv : List ℕ → List (ℕ × Option ℤ)) : ∀ (f g : ℕ) (R r : List ℕ), r.length < f → r.length < g → next U adv f R r = next U adv g R r
  | 0, _, _, _, h, _ => by omega
  | _, 0, _, _, _, h => by omega
  | f+1, g+1, R, r, h1, h2 => by
    rw [next, next]
    split_ifs with h
    · rfl
    · have := (inner_pos (U := U) (adv R)).1
      exact next_fuel adv f g _ _ (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)

/-- In work: the assignment number `u.length` of the operation. -/
theorem next_in {adv : List ℕ → List (ℕ × Option ℤ)} {R u : List ℕ} (h : u.length < (inner U (adv R)).length) (f : ℕ) : next U adv (f+1) R u = (inner U (adv R))[u.length] := by
  rw [next, dif_pos h]

/-- One operation is finished: `s` are its lengths. -/
theorem next_skip {adv : List ℕ → List (ℕ × Option ℤ)} {R s : List ℕ} (h : s.length = (inner U (adv R)).length) (u : List ℕ) :
    next U adv ((s ++ u).length + 1) R (s ++ u) = next U adv (u.length + 1) (R ++ [s.getLastD 0 - 1]) u := by
  have h1 := (inner_pos (U := U) (adv R)).1
  rw [next, dif_neg (by rw [List.length_append]; omega), ← h, List.drop_left]
  have e : (s ++ u).getD (s.length - 1) 0 = s.getLastD 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  rw [e]
  exact next_fuel adv _ _ _ _ (by rw [List.length_append]; omega) (by omega)

theorem inner_ok {n : ℕ} {ms : List (ℕ × Option ℤ)} (h : ∀ a ∈ ms, 1 ≤ a.1 ∧ a.1 ≤ n ∧ ∀ v, a.2 = some v → |v| ≤ U) {a : ℕ × ℤ} (ha : a ∈ inner U ms) :
    1 ≤ a.1 ∧ a.1 ≤ n + 1 ∧ |a.2| ≤ ((U + 1 : ℕ) : ℤ) := by
  unfold inner at ha
  split_ifs at ha
  · rw [List.mem_singleton.1 ha]; exact ⟨le_rfl, by change 1 ≤ n + 1; omega, fill_small (o := none) fun _ h => nomatch h⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    obtain ⟨h1, h2, h3⟩ := h b hb
    exact ⟨by change 1 ≤ b.1 + 1; omega, by change b.1 + 1 ≤ _; omega, fill_small h3⟩

theorem next_ok {n : ℕ} {adv : List ℕ → List (ℕ × Option ℤ)} (h : IsAdvB n U adv) : ∀ (f : ℕ) (R r : List ℕ),
    1 ≤ (next U adv f R r).1 ∧ (next U adv f R r).1 ≤ n + 1 ∧ |(next U adv f R r).2| ≤ ((U + 1 : ℕ) : ℤ)
  | 0, _, _ => ⟨le_rfl, by change 1 ≤ n + 1; omega, fill_small (o := none) fun _ h => nomatch h⟩
  | f+1, R, r => by
    rw [next]
    split_ifs with g
    · exact inner_ok (h R).2 (List.getElem_mem g)
    · exact next_ok h f _ _

theorem advB_ok {n : ℕ} {adv : List ℕ → List (ℕ × Option ℤ)} (h : IsAdvB n U adv) : IsAdv (n + 1) (U + 1) (advB U adv) := fun r => next_ok h _ _ _

/-! ## The new array after an operation -/

theorem front_inner {n : ℕ} : ∀ {ms : List (ℕ × Option ℤ)} (_ : ∀ a ∈ ms, 1 ≤ a.1 ∧ a.1 ≤ n ∧ ∀ v, a.2 = some v → |v| ≤ U) (A : Arr),
    (inner U ms).foldl (fun (A : Arr) (a : ℕ × ℤ) => Function.update A a.1 (some a.2)) (front U A) = front U (applyB A ms)
  | [], _, A => by
    change Function.update (front U A) 1 (some (bot U)) = front U A
    rw [← front_one U A, Function.update_eq_self]
  | [a], h, A => (front_update (h a List.mem_cons_self).1 a.2).symm
  | a :: b :: ms, h, A => by
    have := front_inner (ms := b :: ms) (fun x hx => h x (List.mem_cons_of_mem _ hx)) (Function.update A a.1 a.2)
    rw [front_update (h a List.mem_cons_self).1 a.2] at this
    exact this

theorem applyB_small {n : ℕ} : ∀ {ms : List (ℕ × Option ℤ)} (_ : ∀ a ∈ ms, 1 ≤ a.1 ∧ a.1 ≤ n ∧ ∀ v, a.2 = some v → |v| ≤ U) {A : Arr}, Small n U A → Small n U (applyB A ms)
  | [], _, _, hA => hA
  | a :: ms, h, A, hA => applyB_small (ms := ms) (fun x hx => h x (List.mem_cons_of_mem _ hx)) (A := Function.update A a.1 a.2) fun x v h1 h2 e => by
    rcases eq_or_ne x a.1 with g | g
    · rw [g, Function.update_self] at e; exact (h a List.mem_cons_self).2.2 v e
    · rw [Function.update_of_ne g] at e; exact hA x v h1 h2 e

theorem arrAtB_small {n : ℕ} {A : Arr} (hA : Small n U A) {adv : List ℕ → List (ℕ × Option ℤ)} (h : IsAdvB n U adv) (r : List ℕ) : ∀ i, Small n U (arrAtB A adv r i)
  | 0 => hA
  | i+1 => applyB_small (h _).2 (arrAtB_small hA h r i)

theorem arrAtB_congr {A : Arr} {adv : List ℕ → List (ℕ × Option ℤ)} {r r' : List ℕ} : ∀ i, r.take i = r'.take i → arrAtB A adv r i = arrAtB A adv r' i
  | 0, _ => rfl
  | i+1, h => by
    have h1 : r.take i = r'.take i := by
      have := congrArg (List.take i) h; rwa [List.take_take, List.take_take, min_eq_left (Nat.le_succ i)] at this
    rw [arrAtB, arrAtB, arrAtB_congr i h1, h1]

end Gap

end RangeLIS.PaperText.Cube
