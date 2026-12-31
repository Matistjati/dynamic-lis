module

public import RangeLIS.Corridor.AlgSpec

/-!
# Certificates: list passes and pairs of paths

Pure descriptions of `zipL`, `pair4`, `boxOf` and `tail2`, and the lemmas that carry a relation through a zip.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V5

open Steps

variable {α β γ δ : Type}

theorem zipL_val : ∀ (l : List α) (l' : List β), (zipL l l').val = l.zip l'
  | [], _ => by simp [zipL]
  | _ :: _, [] => by simp [zipL]
  | a :: l, b :: l' => by simp [zipL, zipL_val l l']

/-- A relation between a list and what is computed from it zipped with a first answer. -/
theorem forall₂_zip {R : α → β → Prop} {Q : γ → δ → Prop} {W : α → δ → Prop} (f : α × β → γ)
    (h : ∀ a b c, R a b → Q (f (a, b)) c → W a c) :
    ∀ {l : List α} {l' : List β} {o : List δ}, List.Forall₂ R l l' → List.Forall₂ Q ((l.zip l').map f) o → List.Forall₂ W l o
  | [], [], _, _, h2 => by
    rw [List.zip_nil_left, List.map_nil, List.forall₂_nil_left_iff] at h2
    subst h2; exact .nil
  | a :: l, b :: l', o, .cons h1 h2, h3 => by
    rw [List.zip_cons_cons, List.map_cons, List.forall₂_cons_left_iff] at h3
    obtain ⟨c, o', h4, h5, rfl⟩ := h3
    exact .cons (h a b c h1 h4) (forall₂_zip f h h2 h5)

/-- The same for the last pass, which maps. -/
theorem forall₂_zip_map {R : α → β → Prop} {W : α → γ → Prop} (f : α × β → γ) (h : ∀ a b, R a b → W a (f (a, b)))
    {l : List α} {l' : List β} (h1 : List.Forall₂ R l l') : List.Forall₂ W l ((l.zip l').map f) := by
  refine forall₂_zip (Q := Eq) f (fun a b c hR hc => hc ▸ h a b hR) h1 ?_
  rw [List.forall₂_eq_eq_eq]

/-- Two answers for one list. -/
theorem forall₂_and {R : α → β → Prop} {Q : α → γ → Prop} :
    ∀ {l : List α} {u : List β} {v : List γ}, List.Forall₂ R l u → List.Forall₂ Q l v →
      List.Forall₂ (fun a p => R a p.1 ∧ Q a p.2) l (u.zip v)
  | [], _, _, .nil, .nil => .nil
  | _ :: _, _, _, .cons h1 h2, .cons h3 h4 => .cons ⟨h1, h3⟩ (forall₂_and h2 h4)

/-! ### Pairs of asks -/

/-- The two entries of every pair, one behind the other. -/
def flat2 (as : List (α × α)) : List α := as.flatMap fun a => [a.1, a.2]

@[simp] theorem flat2_nil : flat2 ([] : List (α × α)) = [] := rfl
@[simp] theorem flat2_cons (a : α × α) (as : List (α × α)) : flat2 (a :: as) = a.1 :: a.2 :: flat2 as := rfl

theorem mem_flat2 {x : α} {as : List (α × α)} : x ∈ flat2 as ↔ ∃ a ∈ as, x = a.1 ∨ x = a.2 := by simp [flat2]

/-- `pair4` puts the answers of two neighbours into one pane. -/
theorem pair4_forall₂ {R Q : α → Path → Prop} : ∀ {as : List (α × α)} {now old : List Path},
    List.Forall₂ R (flat2 as) now → List.Forall₂ Q (flat2 as) old →
    List.Forall₂ (fun a p => R a.1 p.now0 ∧ R a.2 p.now1 ∧ Q a.1 p.old0 ∧ Q a.2 p.old1) as (pair4 now old).val
  | [], _, _, .nil, .nil => by simp [pair4]
  | a :: as, _, _, .cons h1 (.cons h2 h3), .cons h4 (.cons h5 h6) => by
    simp only [pair4, val_bind, val_pure]
    exact .cons ⟨h1, h2, h4, h5⟩ (pair4_forall₂ h3 h6)

/-- Ordered asks: inside every pair, and from the end of one pair to the start of a later one. -/
theorem pairwise_flat2 {r : α → α → Prop} : ∀ {as : List (α × α)}, (flat2 as).Pairwise r →
    (∀ a ∈ as, r a.1 a.2) ∧ as.Pairwise fun a a' => r a.2 a'.1
  | [], _ => ⟨by simp, .nil⟩
  | a :: as, h => by
    rw [flat2_cons, List.pairwise_cons, List.pairwise_cons] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨h4, h5⟩ := pairwise_flat2 h3
    refine ⟨fun a' ha' => ?_, List.pairwise_cons.mpr ⟨fun a' ha' => h2 _ (mem_flat2.mpr ⟨a', ha', .inl rfl⟩), h5⟩⟩
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact h1 _ (List.mem_cons_self ..)
    · exact h4 a' ha'

/-- Order passes from the asks to their answers. -/
theorem pairwise_of_forall₂ {R : α → β → Prop} {r : α → α → Prop} {q : β → β → Prop} {P : α → Prop}
    (h : ∀ a a' b b', P a → P a' → r a a' → R a b → R a' b' → q b b') :
    ∀ {l : List α} {l' : List β}, (∀ a ∈ l, P a) → List.Forall₂ R l l' → l.Pairwise r → l'.Pairwise q
  | [], _, _, .nil, _ => .nil
  | a :: l, b :: l', hP, .cons h1 h2, h3 => by
    rw [List.pairwise_cons] at h3
    refine List.pairwise_cons.mpr ⟨fun b' hb' => ?_, pairwise_of_forall₂ h (fun a ha => hP a (List.mem_cons_of_mem _ ha)) h2 h3.2⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb'
    have hl := h2.length_eq
    exact h _ _ _ _ (hP a (List.mem_cons_self ..)) (hP _ (List.mem_cons_of_mem _ (List.getElem_mem (hl ▸ hi))))
      (h3.1 _ (List.getElem_mem (hl ▸ hi))) h1 (List.Forall₂.get h2 (hl ▸ hi) hi)

theorem mem_right_of_forall₂ {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') {b : β} (hb : b ∈ l') :
    ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp at hb
  | cons h1 _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., h1⟩
    · obtain ⟨a, ha, h2⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h2⟩

/-! ### Counting -/

/-- A conjunction of flags fails at most as often as its two parts. -/
theorem count_and_le (f : α → Bool) (g : β → Bool) : ∀ (l : List α) (l' : List β),
    ((l.zip l').map fun t => f t.1 && g t.2).count false ≤ (l.map f).count false + (l'.map g).count false
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l, b :: l' => by
    have := count_and_le f g l l'
    simp only [List.zip_cons_cons, List.map_cons, List.count_cons]
    cases f a <;> cases g b <;> simp <;> omega

theorem count_isSome (l : List (Option ℤ)) : (l.map Option.isSome).count false = l.count none := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [ih]

end RangeLIS.Corridor.Alg.V5
