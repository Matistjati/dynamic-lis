module

public import RangeLIS.CubeOuter.SizeTails
public import RangeLIS.CubeOuter.SizeMade
public import RangeLIS.CubeOuter.SlowPass

/-!
# The lifetime of an index, and the numbers in one block of the chain with its job

**The lifetime** (`Clocked`, `SlotFine`): `F X j s` stands for "the copy `s` of the block is right in its numbers, its points are `X`, and at most `j`
points were changed since it was built". The copy that answers has at most `T / 4 + seen` changes, where `seen < T / 4` is what the slot stores; the copy
that the job will make has at most `seen`. So **no index ever gets more than `2 (T / 4) ≤ T / 2` changes**, for every sequence of events, every
budget and every tape. A change of the profile that enters does not touch an index.

A job (`Later`) that is not finished has three things: the copy that its present piece of work will give, the events that it still has to do (`rest`,
`back`), and the steps that are not paid. `JobFine` covers the copy and the events, and every copy that later pieces will give, because the events lead
from the copy to the present array (`Path`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Words

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps
open O7 (bd readS findS moveS Blocks blockOf strip)
open Slow (Row Item Stage Job Slot applyS turnS itemS flipS makeS roundS roundsS orderS outerS innerS share cellsOf)
open RangeLIS.Corridor (Later)

variable {β : Type} {M R T N b : ℕ}

/-- **What the chain uses of the blocks**: `F k X j s` holds for a new copy of block `k` with `j = 0`, stays when the profile before the block changes, and
`j` goes up by one with every changed point. -/
structure Clocked (O : Blocks β M R) (T N b : ℕ) (F : ℕ → Grid → ℕ → β → Prop) : Prop where
  build : ∀ k (a : Arr) ω d, a.length = N → (∀ v ∈ vals a, |v| ≤ b) → F k (strip a (bd N M k) (bd N M (k + 1))) 0
    ((blockOf O N b k).build ω d (strip a (bd N M k) (bd N M (k + 1)))).val
  external : ∀ {k X j s} d d' I, F k X j s → F k X j ((blockOf O N b k).external s (findS b) d d' I).val.1 ∧
    ∀ J, ((blockOf O N b k).external s (findS b) d d' I).val.2 = some J → jump b J
  event : ∀ {k X X' j s} d (z : Point) add, F k X j s → j < T → |z.2| ≤ b → Edit add X X' z (bd N M k) (bd N M (k + 1)) →
    F k X' (j + 1) ((blockOf O N b k).event s (findS b) d z add).val.1 ∧
      ∀ J, ((blockOf O N b k).event s (findS b) d z add).val.2 = some J → jump b J
  mono : ∀ {k X j j' s}, F k X j s → j ≤ j' → F k X j' s

/-! ### Logged events -/

/-- The numbers of a logged event. -/
def ItemFine (N b : ℕ) : Item → Prop
  | .inner t x v _ => Tails b t ∧ x < N ∧ |v| ≤ b
  | .outer t t' I _ => Tails b t ∧ Tails b t' ∧ jump b I

/-- The events lead from the points `X` and the clock `j` to `X'` and `j'`. -/
def Path (b : ℕ) (l r : ℤ) : List Item → Grid → ℕ → Grid → ℕ → Prop
  | [], X, j, X', j' => X = X' ∧ j = j'
  | .inner _ x v add :: es, X, j, X', j' => |v| ≤ b ∧ ∃ X₁, Edit add X X₁ ((x : ℤ), v) l r ∧ Path b l r es X₁ (j + 1) X' j'
  | .outer _ _ _ _ :: es, X, j, X', j' => Path b l r es X j X' j'

variable {l r : ℤ} {X X₁ X' : Grid} {j j₁ j' k : ℕ}

theorem Path.le : ∀ {es : List Item} {X : Grid} {j : ℕ}, Path b l r es X j X' j' → j ≤ j'
  | [], _, _, h => h.2.le
  | .inner .. :: _, _, _, ⟨_, _, _, h⟩ => (Nat.le_succ _).trans h.le
  | .outer .. :: es, _, _, h => Path.le (es := es) h

theorem Path.outer {t t' : Ordnode ℤ} {I : Jump} {add : Bool} : ∀ {es : List Item} {X : Grid} {j : ℕ}, Path b l r es X j X' j' →
    Path b l r (es ++ [.outer t t' I add]) X j X' j'
  | [], _, _, h => h
  | .inner .. :: _, _, _, ⟨a, X₁, c, h⟩ => ⟨a, X₁, c, h.outer⟩
  | .outer .. :: es, _, _, h => Path.outer (es := es) h

theorem Path.inner {t : Ordnode ℤ} {x : ℕ} {v : ℤ} {add : Bool} (hv : |v| ≤ b) (st : Edit add X₁ X' ((x : ℤ), v) l r) :
    ∀ {es : List Item} {X : Grid} {j : ℕ}, Path b l r es X j X₁ j₁ → Path b l r (es ++ [.inner t x v add]) X j X' (j₁ + 1)
  | [], _, _, ⟨h1, h2⟩ => by subst h1 h2; exact ⟨hv, X', st, rfl, rfl⟩
  | .inner .. :: _, _, _, ⟨a, X₂, c, h⟩ => ⟨a, X₂, c, h.inner hv st⟩
  | .outer .. :: es, _, _, h => Path.inner (es := es) hv st h

/-! ### Jobs -/

/-- The job `J` will end with a copy for the points `X` that has seen `j` changes. -/
structure JobFine (F : Grid → ℕ → β → Prop) (N b : ℕ) (l r : ℤ) (X : Grid) (j : ℕ) (J : Job β) : Prop where
  path : ∃ X₀ j₀, F X₀ j₀ J.now.result.st ∧ Path b l r (J.now.result.rest ++ J.back.reverse) X₀ j₀ X j
  items : ∀ e, e ∈ J.now.result.rest ∨ e ∈ J.back → ItemFine N b e

variable {O : Blocks β M R} {F : ℕ → Grid → ℕ → β → Prop} (C : Clocked O T N b F) {J : Job β} {E : ℕ} {ω : Tape (Shared.Scale M) R}

/-- A copy that is ready is the copy for the present points. -/
theorem JobFine.done {F : Grid → ℕ → β → Prop} (h : JobFine F N b l r X j J) {st : β} (hr : J.ready = some st) : F X j st := by
  obtain ⟨⟨X₀, j₀, h1, h2⟩, _⟩ := h
  obtain ⟨h3, h4⟩ := Slow.ready_iff.1 hr
  have e : J.now.result = ⟨st, []⟩ := by
    unfold Later.take? at h3
    split_ifs at h3
    exact Option.some.inj h3
  rw [e] at h1 h2
  rw [h4] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact h1

include C in
/-- One round: the present piece goes on, or the next one starts. -/
theorem round_fine (hj : j ≤ T) (h : JobFine (F k) N b (bd N M k) (bd N M (k + 1)) X j J) :
    JobFine (F k) N b (bd N M k) (bd N M (k + 1)) X j (roundS O N b k E J).val := by
  obtain ⟨⟨⟨st, rest⟩, u⟩, back⟩ := J
  obtain ⟨⟨X₀, j₀, h1, h2⟩, h3⟩ := h
  simp only at h1 h2 h3
  have stay : JobFine (F k) N b (bd N M k) (bd N M (k + 1)) X j ⟨⟨⟨st, rest⟩, u - E⟩, back⟩ := ⟨⟨X₀, j₀, h1, h2⟩, h3⟩
  by_cases hu : u = 0
  · subst hu
    cases rest with
    | cons e rest =>
      have next : (roundS O N b k E ⟨⟨⟨st, e :: rest⟩, 0⟩, back⟩).val.now.result = ⟨(applyS O N b k e st).val.1, rest⟩ := rfl
      have same : (roundS O N b k E ⟨⟨⟨st, e :: rest⟩, 0⟩, back⟩).val.back = back := rfl
      refine ⟨?_, fun e' h' => h3 e' ?_⟩
      · rw [next, same]
        cases e with
        | inner t x v add =>
          obtain ⟨hv, X₁, st1, p⟩ := h2
          have := p.le
          exact ⟨X₁, j₀ + 1, (C.event _ _ _ h1 (by omega) hv st1).1, p⟩
        | outer t t' I add => exact ⟨X₀, j₀, (C.external _ _ _ h1).1, h2⟩
      · rw [next, same] at h'
        exact h'.imp_left (List.mem_cons_of_mem _)
    | nil =>
      cases back with
      | nil => exact stay
      | cons e back =>
        have next : (roundS O N b k E ⟨⟨⟨st, []⟩, 0⟩, e :: back⟩).val.now.result = ⟨st, (e :: back).reverse⟩ := by
          change (⟨st, (turnS (e :: back) []).val⟩ : Stage β) = _
          rw [(Slow.turnS_ok _ _).1, List.append_nil]
        have same : (roundS O N b k E ⟨⟨⟨st, []⟩, 0⟩, e :: back⟩).val.back = [] := rfl
        refine ⟨?_, fun e' h' => h3 e' ?_⟩
        · rw [next, same]
          exact ⟨X₀, j₀, h1, by simpa using h2⟩
        · rw [next, same] at h'
          exact Or.inr (h'.elim List.mem_reverse.1 fun h => absurd h List.not_mem_nil)
  · have e : (roundS O N b k E ⟨⟨⟨st, rest⟩, u⟩, back⟩).val = ⟨⟨⟨st, rest⟩, u - E⟩, back⟩ := by
      simp only [roundS, Later.take?, hu, ite_false, val_bind, val_pure]
      rfl
    rw [e]
    exact stay

include C in
theorem rounds_fine (hj : j ≤ T) : ∀ (m : ℕ) {J : Job β}, JobFine (F k) N b (bd N M k) (bd N M (k + 1)) X j J →
    JobFine (F k) N b (bd N M k) (bd N M (k + 1)) X j (roundsS O N b k E m J).val
  | 0, _, h => h
  | m + 1, _, h => rounds_fine hj m (round_fine C hj h)

theorem JobFine.outer {F : Grid → ℕ → β → Prop} (h : JobFine F N b l r X j J) {t t' : Ordnode ℤ} {I : Jump} {add : Bool} (ht : Tails b t)
    (ht' : Tails b t') (hI : jump b I) : JobFine F N b l r X j ⟨J.now, .outer t t' I add :: J.back⟩ := by
  obtain ⟨⟨X₀, j₀, h1, h2⟩, h3⟩ := h
  refine ⟨⟨X₀, j₀, h1, ?_⟩, fun e he => ?_⟩
  · simp only [List.reverse_cons, ← List.append_assoc]; exact h2.outer
  · rcases he with he | he
    · exact h3 e (Or.inl he)
    · rcases List.mem_cons.1 he with rfl | he
      · exact ⟨ht, ht', hI⟩
      · exact h3 e (Or.inr he)

theorem JobFine.inner {F : Grid → ℕ → β → Prop} (h : JobFine F N b l r X j J) {t : Ordnode ℤ} {x : ℕ} {v : ℤ} {add : Bool} (ht : Tails b t)
    (hx : x < N) (hv : |v| ≤ b) (st : Edit add X X' ((x : ℤ), v) l r) : JobFine F N b l r X' (j + 1) ⟨J.now, .inner t x v add :: J.back⟩ := by
  obtain ⟨⟨X₀, j₀, h1, h2⟩, h3⟩ := h
  refine ⟨⟨X₀, j₀, h1, ?_⟩, fun e he => ?_⟩
  · simp only [List.reverse_cons, ← List.append_assoc]; exact h2.inner hv st
  · rcases he with he | he
    · exact h3 e (Or.inl he)
    · rcases List.mem_cons.1 he with rfl | he
      · exact ⟨ht, hx, hv⟩
      · exact h3 e (Or.inr he)

end DynLIS.CubeOuter.Words
