module

public import RangeLIS.Corridor.AlgSpec
public import RangeLIS.Corridor.PathsBisect
public import RangeLIS.Corridor.TransferJoin

/-!
# The opposite direction, runs, and passes over lists

A lane is asked in the opposite direction, in the coordinates `y = n - s`. `isGreatest_refl`, `opt_refl`: a least maximiser there is a
greatest one here. `covers_mem`: what a list of runs says on its interval. `F₂` lemmas: relations between a list of midpoints and the lists
that the program makes from it.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V4

open Steps

/-! ### Reflection -/

theorem isGreatest_refl {f g : ℕ → ℤ} {n lo hi y : ℕ} (hl : lo ≤ hi) (hn : hi ≤ n) (h : IsLeast f (n - hi) (n - lo) y)
    (e : ∀ s, lo ≤ s → s ≤ hi → f (n - s) = g s) : IsGreatest g lo hi (n - y) := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h
  have ey : f y = g (n - y) := by rw [← e (n - y) (by omega) (by omega)]; congr 1; omega
  refine ⟨⟨by omega, by omega⟩, fun t t1 t2 => ?_, fun t t1 t2 => ?_⟩
  · rw [← ey, ← e t t1 t2]; exact a3 _ (by omega) (by omega)
  · rw [← ey, ← e t (by omega) t2]; exact a4 _ (by omega) (by omega)

theorem opt_refl {f g : ℕ → ℤ} {n lo hi : ℕ} (hl : lo ≤ hi) (hn : hi ≤ n)
    (e : ∀ s, lo ≤ s → s ≤ hi → f (n - s) = g s) : opt f (n - hi) (n - lo) = opt g lo hi := by
  obtain ⟨y, hy⟩ := exists_isLeast f (show n - hi ≤ n - lo by omega)
  have h := isGreatest_refl hl hn hy e
  rw [hy.opt_eq, h.opt_eq, ← e _ h.1.1 h.1.2]
  congr 1
  have := hy.1
  omega

/-! ### Runs -/

theorem covers_le : ∀ {rs : List Run} {lo hi : ℕ}, Covers rs lo hi → lo ≤ hi
  | [_], _, _, h => h.2.2
  | _ :: _ :: _, _, _, h => by have := covers_le h.2.2; have := h.2.1; omega

/-- Every run lies in the interval and shows its value; the runs reach every place. -/
theorem covers_mem : ∀ {rs : List Run} {lo hi : ℕ}, Covers rs lo hi →
    (∀ r ∈ rs, lo ≤ r.lo ∧ r.lo ≤ r.hi ∧ r.hi ≤ hi ∧ ∀ z, r.lo ≤ z → z ≤ r.hi → runAt rs z = r.val) ∧
      ∀ z, lo ≤ z → z ≤ hi → ∃ r ∈ rs, r.lo ≤ z ∧ z ≤ r.hi
  | [r], lo, hi, h => by
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨fun q hq => ?_, fun z z1 z2 => ⟨r, by simp, by omega, by omega⟩⟩
    rw [List.mem_singleton] at hq
    subst hq
    exact ⟨by omega, by omega, by omega, fun z _ z2 => by simp [runAt, z2]⟩
  | r :: s :: l, lo, hi, h => by
    obtain ⟨h1, h2, h3⟩ := h
    have h4 := covers_le h3
    obtain ⟨i1, i2⟩ := covers_mem h3
    refine ⟨fun q hq => ?_, fun z z1 z2 => ?_⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨by omega, by omega, by omega, fun z _ z2 => by rw [runAt, ite_eq_left z2]⟩
      · obtain ⟨j1, j2, j3, j4⟩ := i1 q hq
        exact ⟨by omega, j2, j3, fun z z1 z2 => by rw [runAt, ite_eq_right (by omega), j4 z z1 z2]⟩
    · rcases Nat.lt_or_ge r.hi z with h5 | h5
      · obtain ⟨q, q1, q2⟩ := i2 z h5 z2
        exact ⟨q, List.mem_cons_of_mem _ q1, q2⟩
      · exact ⟨r, by simp, by omega, h5⟩

theorem Shows.congr {rs : List Run} {f g : ℕ → ℤ} {lo hi : ℕ} (h : Shows rs f lo hi) (e : ∀ x, lo ≤ x → x ≤ hi → f x = g x) :
    Shows rs g lo hi := ⟨h.1, fun x h1 h2 => (h.2 x h1 h2).trans (e x h1 h2)⟩

/-! ### Passes over lists (`revL`: `V0.val_revL`) -/

section
variable {α β γ δ : Type}

theorem zipL_val (l : List α) (l' : List β) : (zipL l l').val = l.zip l' := by
  induction l generalizing l' with
  | nil => rfl
  | cons x l ih => cases l' with
    | nil => rfl
    | cons y l' => simp [zipL, ih]

theorem F₂.mem {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') : ∀ y ∈ l', ∃ x ∈ l, R x y := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, by simp, h⟩
    · obtain ⟨x, h1, h2⟩ := ih y hy
      exact ⟨x, List.mem_cons_of_mem _ h1, h2⟩

theorem F₂.map {R : α → β → Prop} {Q : α → γ → Prop} {f : β → γ} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    (e : ∀ x y, R x y → Q x (f y)) : List.Forall₂ Q l (l'.map f) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (e _ _ h) ih

/-- An order of the first list passes to the second. -/
theorem F₂.pairwise {R : α → β → Prop} {S : α → α → Prop} {S' : β → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    (hl : l.Pairwise S) (e : ∀ a b a' b', R a a' → R b b' → S a b → S' a' b') : l'.Pairwise S' := by
  induction h with
  | nil => exact .nil
  | cons h h' ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
    refine List.pairwise_cons.2 ⟨fun y hy => ?_, ih h2⟩
    obtain ⟨x, h3, h4⟩ := F₂.mem h' y hy
    exact e _ _ _ _ h h4 (h1 x h3)

/-- The answers `l''` to the questions that the list `l'` makes, put next to `l'`. -/
theorem F₂.zip {R : α → β → Prop} {S : γ → δ → Prop} {f : β → γ} {l : List α} {l' : List β} {l'' : List δ}
    (h : List.Forall₂ R l l') (h' : List.Forall₂ S (l'.map f) l'') :
    List.Forall₂ (fun x t => R x t.1 ∧ S (f t.1) t.2) l (l'.zip l'') := by
  induction h generalizing l'' with
  | nil => simp at h' ⊢
  | cons h _ ih =>
    cases h' with
    | cons h1 h2 => exact .cons ⟨h, h1⟩ (ih h2)

theorem F₂.both {R : α → β → Prop} {Q : α → γ → Prop} {l : List α} {l' : List β} {l'' : List γ}
    (h : List.Forall₂ R l l') (h' : List.Forall₂ Q l l'') : List.Forall₂ (fun x t => R x t.1 ∧ Q x t.2) l (l'.zip l'') := by
  induction h generalizing l'' with
  | nil => cases h'; exact .nil
  | cons h _ ih =>
    cases h' with
    | cons h1 h2 => exact .cons ⟨h, h1⟩ (ih h2)

/-- The questions are made from two lists; their answers `bk` are put next to the second one. -/
theorem F₂.back {ε ζ : Type} {R : α → β → Prop} {Q : α → γ → Prop} {S : δ → ε → Prop} {g : β × γ → δ} {l : List α} {qs : List β}
    {ps : List γ} {bk : List ε} {Z : α → ζ → Prop} {w : γ × ε → ζ} (h1 : List.Forall₂ R l qs) (h2 : List.Forall₂ Q l ps)
    (h3 : List.Forall₂ S ((qs.zip ps).map g) bk) (e : ∀ x q p r, R x q → Q x p → S (g (q, p)) r → Z x (w (p, r))) :
    List.Forall₂ Z l ((ps.zip bk).map w) := by
  induction h1 generalizing ps bk with
  | nil => cases h2; exact .nil
  | cons h _ ih =>
    cases h2 with
    | cons h4 h5 =>
      cases h3 with
      | cons h6 h7 => exact .cons (e _ _ _ _ h h4 h6) (ih h5 h7)

end

end RangeLIS.Corridor.Alg.V4
