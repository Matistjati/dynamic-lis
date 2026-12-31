import RangeLIS.Machine.RamIO

/-!
# Two facts about the RAM: words stay words, and more memory does no harm

`steps_words`: in a run all registers and all cells hold words, if they do at the start.

A run in `c` cells is a run in `c' ≥ c` cells, with the same words and the same number of instructions (`Play.cells`). So a bound for the space that does not depend on `ε` can be used for the
size of the words, and the bound of the theorem for the size of the memory.
-/

set_option autoImplicit false

namespace RangeLIS.Ram

open RangeLIS.Final (Op Event)

/-- Words stay words. -/
theorem step_words {R : Size} {P : Program} {s s' : State} (h : s.Words R) (e : step R P s = some s') : s'.Words R := by
  have put : ∀ {d : Reg} {v : ℕ}, v < 2 ^ R.w → (s.put d v).Words R := fun hv =>
    ⟨fun i => by simp only [State.put, set]; split_ifs; exacts [hv, h.1 i], h.2⟩
  unfold step at e
  split at e
  · cases e
  · split at e
    case h_2 => cases e; exact put (h.1 _)
    case h_4 => split_ifs at e; cases e; exact put (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (h.1 _))
    case h_6 => split_ifs at e; cases e; exact put (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (h.1 _))
    case h_7 => split_ifs at e; cases e; exact put (h.2 _)
    case h_8 => split_ifs at e; cases e; exact ⟨h.1, fun i => by simp only [set]; split_ifs; exacts [h.1 _, h.2 i]⟩
    all_goals first
      | (split_ifs at e with hv; cases e; exact put hv)
      | (cases e; exact h)

theorem steps_words {R : Size} {P : Program} : ∀ (t : ℕ) {s s' : State}, s.Words R → steps R P t s = some s' → s'.Words R
  | 0, _, _, h, e => by cases e; exact h
  | t + 1, _, _, h, e => by
    obtain ⟨s₁, h1, h2⟩ := Option.bind_eq_some_iff.1 (show (step R P _).bind _ = some _ from e)
    exact steps_words t (step_words h h1) h2

variable {w c c' : ℕ} {P : Program} {s s' : State}

theorem step_cells (h : c ≤ c') (e : step ⟨w, c⟩ P s = some s') : step ⟨w, c'⟩ P s = some s' := by
  unfold step at e ⊢
  split at e
  · cases e
  · rename_i i _
    cases i <;> dsimp only at e ⊢ <;> first
      | exact e
      | (split_ifs at e with h1
         rw [if_pos (by omega)]
         exact e)

theorem steps_cells (h : c ≤ c') : ∀ (t : ℕ) {s s' : State}, steps ⟨w, c⟩ P t s = some s' → steps ⟨w, c'⟩ P t s = some s'
  | 0, _, _, e => e
  | t + 1, _, _, e => by
    obtain ⟨s₁, h1, h2⟩ := Option.bind_eq_some_iff.1 (show (step _ P _).bind _ = some _ from e)
    exact Option.bind_eq_some_iff.2 ⟨s₁, step_cells h h1, steps_cells h t h2⟩

theorem Halts.cells {t t' : ℕ} (h : c ≤ c') (ht : t ≤ t') : Halts ⟨w, c⟩ P t s s' → Halts ⟨w, c'⟩ P t' s s' := fun ⟨k, h1, h2, h3⟩ => ⟨k, h1.trans ht, steps_cells h k h2, h3⟩

theorem Run.cells (h : c ≤ c') {policy : List ℤ → Op} : ∀ (k : ℕ) {s : State} {seen : List ℤ} {es : List Event}, Run ⟨w, c⟩ P policy k s seen es → Run ⟨w, c'⟩ P policy k s seen es
  | 0, _, _, _, r => r
  | k + 1, _, _, _, ⟨t, s', z, es', h1, h2, h3, h4, h5, h6⟩ => ⟨t, s', z, es', h1, h2.cells h le_rfl, h3, h4, h5, Run.cells h k h6⟩

/-- **More cells, and more time for preprocessing.** -/
theorem Play.cells {L x y t t' k : ℕ} {tape : List ℕ} {A : List (Option ℤ)} {policy : List ℤ → Op} {es : List Event} (h : c ≤ c') (ht : t ≤ t') :
    Play ⟨w, c⟩ P L tape A x y policy t k es → Play ⟨w, c'⟩ P L tape A x y policy t' k es := fun ⟨s, h1, h2, h3⟩ => ⟨s, h1, h2.cells h ht, h3.cells h k⟩

end RangeLIS.Ram
