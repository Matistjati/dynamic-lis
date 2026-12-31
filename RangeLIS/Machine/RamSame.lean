import RangeLIS.Machine.RamIO
import RangeLIS.Machine.RamCode

/-!
# The RAM is deterministic

`Play.same`: two runs with the same input (so with the same random words) and the same policy have the same operations and answers. If one of them is shorter, it is the beginning of the other one. So "there is a run `es`
with …" in the theorems speaks about **the** run.

The times: `Halts R P t` says "after **at most** `t` instructions" (`Ram.lean`). So the time in an event is an upper bound of the number of instructions, and two lists of events for the same run may have different times.
`Halts.same`: the state at the end does not depend on the bound.
-/

set_option autoImplicit false

namespace RangeLIS.Ram

open RangeLIS.Final (Op Event)

variable {R : Size} {P : Program} {policy : List ℤ → Op} {s s₁ s₂ : State}

/-- A machine that has halted stays as it is. -/
theorem steps_halt (h : P[s.pc]? = some .halt) : ∀ k, steps R P k s = some s
  | 0 => rfl
  | k + 1 => by
    have one : step R P s = some s := by unfold step; rw [h]
    change (step R P s).bind (steps R P k) = some s
    rw [one]
    exact steps_halt h k

/-- **The state at the end is determined.** -/
theorem Halts.same {t₁ t₂ : ℕ} (h₁ : Halts R P t₁ s s₁) (h₂ : Halts R P t₂ s s₂) : s₁ = s₂ := by
  obtain ⟨j, -, a₁, b₁⟩ := h₁
  obtain ⟨k, -, a₂, b₂⟩ := h₂
  have e₁ : steps R P (j + k) s = some s₁ := by rw [steps_add, a₁]; exact steps_halt b₁ k
  have e₂ : steps R P (j + k) s = some s₂ := by rw [Nat.add_comm, steps_add, a₂]; exact steps_halt b₂ j
  exact Option.some.inj (e₁.symm.trans e₂)

theorem sign_same {y z : ℤ} (h₁ : sign y = sign z) (h₂ : y.natAbs = z.natAbs) : y = z := by
  unfold sign at h₁
  split_ifs at h₁ <;> omega

/-- What one sees of an event. -/
def shown (e : Event) : Op × ℤ := (e.op, e.out)

/-- **The operations and answers are determined**; a shorter run is the beginning of a longer one. -/
theorem Run.same : ∀ {m n : ℕ} {c : State} {zs : List ℤ} {es es' : List Event}, m ≤ n → Run R P policy m c zs es → Run R P policy n c zs es' → es.map shown = (es'.map shown).take m
  | 0, _, _, _, _, _, _, h, _ => by cases h; rfl
  | m + 1, 0, _, _, _, _, le, _, _ => absurd le (by omega)
  | m + 1, n + 1, _, _, _, _, le, ⟨_, c₁, z₁, _, _, h₁, a₁, b₁, e₁, r₁⟩, ⟨_, c₂, z₂, _, _, h₂, a₂, b₂, e₂, r₂⟩ => by
    obtain rfl := h₁.same h₂
    obtain rfl : z₁ = z₂ := sign_same (a₁.symm.trans a₂) (b₁.symm.trans b₂)
    subst e₁ e₂
    rw [List.map_cons, List.map_cons, List.take_succ_cons, Run.same (Nat.le_of_succ_le_succ le) r₁ r₂]
    rfl

theorem Run.length : ∀ {n : ℕ} {c : State} {zs : List ℤ} {es : List Event}, Run R P policy n c zs es → es.length = n
  | 0, _, _, _, h => by cases h; rfl
  | n + 1, _, _, _, ⟨_, _, _, _, _, _, _, _, e, r⟩ => by subst e; rw [List.length_cons, Run.length r]

variable {L x y t₁ t₂ : ℕ} {tape : List ℕ} {A : List (Option ℤ)} {es es' : List Event}

/-- **Two runs with the same input and the same policy** have the same operations and answers, as far as the shorter one goes. The bounds for preprocessing may be different. -/
theorem Play.same_take {m n : ℕ} (le : m ≤ n) (h : Play R P L tape A x y policy t₁ m es) (h' : Play R P L tape A x y policy t₂ n es') : es.map shown = (es'.map shown).take m := by
  obtain ⟨c, -, h₁, r₁⟩ := h
  obtain ⟨c', -, h₂, r₂⟩ := h'
  obtain rfl := h₁.same h₂
  exact r₁.same le r₂

theorem Play.same {n : ℕ} (h : Play R P L tape A x y policy t₁ n es) (h' : Play R P L tape A x y policy t₂ n es') : es.map shown = es'.map shown := by
  rw [h.same_take le_rfl h']
  obtain ⟨_, -, -, r⟩ := h'
  exact List.take_of_length_le (by rw [List.length_map, r.length])

end RangeLIS.Ram
