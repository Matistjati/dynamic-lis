module

public import RangeLIS.Corridor.AlgSpec

/-!
# The list passes of `points` and `profiles`, and runs

* pure descriptions of the passes (`val_zipL`, `val_hardAsks`, `val_hardParts`, `val_partAsks`, `val_partHalves`, `lastL_eq`);
* `fill_spec`, `fill2_spec`: solved items and open items together answer every item;
* `shows_one`, `Shows.append`: one run, and two lists of runs over neighbouring intervals.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V6

open Steps

variable {α β γ δ : Type}

/-! ### Passes -/

theorem val_zipL (l : List α) (l' : List β) : (zipL l l').val = l.zip l' := by
  induction l generalizing l' with
  | nil => cases l' <;> rfl
  | cons x l ih =>
    cases l' with
    | nil => rfl
    | cons y l' => simp [zipL, ih]

theorem val_hardAsks (l : List (Ask × Option ℤ)) :
    (hardAsks l).val = (l.filter fun t => t.2.isNone).map Prod.fst := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨a, v⟩ := t
    cases v <;> simp [hardAsks, ih]

theorem val_hardParts (l : List (Job × Option ℤ)) :
    (hardParts l).val = (l.filter fun t => t.2.isNone).map fun t => ⟨t.1, t.1.box.x0, t.1.box.x1⟩ := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨a, v⟩ := t
    cases v <;> simp [hardParts, ih]

/-- The two asks of an interval. -/
def ends (q : Part) : Ask × Ask := (⟨q.job, q.lo⟩, ⟨q.job, q.hi⟩)

theorem val_partAsks (qs : List Part) : (partAsks qs).val = (qs.map ends).flatMap fun a => [a.1, a.2] := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [partAsks, ih, ends]

/-- The two halves of an interval. -/
def halfL (q : Part) : Part := ⟨q.job, q.lo, (q.lo + q.hi) / 2⟩
@[inherit_doc halfL] def halfR (q : Part) : Part := ⟨q.job, (q.lo + q.hi) / 2 + 1, q.hi⟩

theorem val_partHalves (l : List (Part × Option (List Run))) :
    (partHalves l).val = (l.filter fun t => t.2.isNone).flatMap fun t => [halfL t.1, halfR t.1] := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨a, v⟩ := t
    cases v <;> simp [partHalves, ih, halfL, halfR]

theorem lastL_eq (l : List ℕ) (x k : ℕ) (h : l.length = k + 1) : (lastL x l).val = bdF l k := by
  induction l generalizing x k with
  | nil => simp at h
  | cons y l ih =>
    cases k with
    | zero =>
      have : l = [] := List.length_eq_zero_iff.1 (by simpa using h)
      subst this; rfl
    | succ k =>
      have := ih y k (by simpa using h)
      simpa [lastL, bdF] using this

/-! ### Zips -/

theorem zip_zip_map (l : List α) (l' : List β) (f : α × β → γ) :
    l.zip ((l.zip l').map f) = (l.zip l').map fun t => (t.1, f t) := by
  induction l generalizing l' with
  | nil => rfl
  | cons x l ih =>
    cases l' with
    | nil => rfl
    | cons y l' => simp [ih]

/-- What holds for the cells of two lists holds for the cells of their zip. -/
theorem of_mem_zip {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') {t : α × β} (ht : t ∈ l.zip l') :
    R t.1 t.2 := (List.forall₂_iff_zip.1 h).2 ht

/-- Drop the second list of a zip. -/
theorem forall₂_unzip {R : α → γ → Prop} {l : List α} {l' : List β} {r : List γ} (h : l.length = l'.length)
    (hr : List.Forall₂ (fun t c => R t.1 c) (l.zip l') r) : List.Forall₂ R l r := by
  have h1 : (l.zip l').map Prod.fst = l := List.map_fst_zip h.le
  rw [← h1]
  exact List.forall₂_map_left_iff.2 hr

/-- Answer every item from an intermediate answer. -/
theorem forall₂_zip_map {R : α → β → Prop} {R' : α → δ → Prop} (J : α → γ) (F : γ × β → δ) {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') (hF : ∀ a ∈ l, ∀ b, R a b → R' a (F (J a, b))) :
    List.Forall₂ R' l (((l.map J).zip l').map F) := by
  induction h with
  | nil => exact .nil
  | cons h0 _ ih =>
    exact .cons (hF _ (by simp) _ h0) (ih fun a ha => hF a (by simp [ha]))

/-! ### Solved and open items together -/

theorem fill_spec {R : α → β → Prop} (x : β) (o : α → Option β) (l : List α) (s : List β)
    (h1 : ∀ a ∈ l, ∀ c, o a = some c → R a c) (h2 : List.Forall₂ R (l.filter fun a => (o a).isNone) s) :
    List.Forall₂ R l (fill x (l.map o) s).val := by
  induction l generalizing s with
  | nil => exact .nil
  | cons a l ih =>
    have h1' : ∀ a ∈ l, ∀ c, o a = some c → R a c := fun a ha => h1 a (by simp [ha])
    cases e : o a with
    | some c =>
      rw [List.filter_cons_of_neg (by simp [e])] at h2
      simp only [List.map_cons, e, fill, val_bind, val_pure]
      exact .cons (h1 a (by simp) c e) (ih s h1' h2)
    | none =>
      rw [List.filter_cons_of_pos (by simp [e])] at h2
      cases h2 with
      | cons h0 h2 =>
        simp only [List.map_cons, e, fill, val_bind, val_pure]
        exact .cons h0 (ih _ h1' h2)

theorem fill2_spec {R : α → List β → Prop} {R' : γ → List β → Prop} (o : α → Option (List β)) (f g : α → γ) (l : List α)
    (s : List (List β)) (h1 : ∀ a ∈ l, ∀ c, o a = some c → R a c)
    (h2 : List.Forall₂ R' ((l.filter fun a => (o a).isNone).flatMap fun a => [f a, g a]) s)
    (h3 : ∀ a ∈ l, o a = none → ∀ c c', R' (f a) c → R' (g a) c' → R a (c ++ c')) :
    List.Forall₂ R l (fill2 (l.map o) s).val := by
  induction l generalizing s with
  | nil => exact .nil
  | cons a l ih =>
    have h1' : ∀ a ∈ l, ∀ c, o a = some c → R a c := fun a ha => h1 a (by simp [ha])
    have h3' : ∀ a ∈ l, o a = none → ∀ c c', R' (f a) c → R' (g a) c' → R a (c ++ c') := fun a ha => h3 a (by simp [ha])
    cases e : o a with
    | some c =>
      rw [List.filter_cons_of_neg (by simp [e])] at h2
      simp only [List.map_cons, e, fill2, val_bind, val_pure]
      exact .cons (h1 a (by simp) c e) (ih s h1' h2 h3')
    | none =>
      rw [List.filter_cons_of_pos (by simp [e]), List.flatMap_cons] at h2
      cases h2 with
      | cons h0 h2 =>
        cases h2 with
        | cons h0' h2 =>
          simp only [List.map_cons, e, fill2, val_bind, val_pure, val_appendL]
          exact .cons (h3 a (by simp) e _ _ h0 h0') (ih _ h1' h2 h3')

/-! ### Runs -/

theorem Covers.le {rs : List Run} {lo hi : ℕ} (h : Covers rs lo hi) : lo ≤ hi := by
  induction rs generalizing lo with
  | nil => exact h.elim
  | cons r rs ih =>
    cases rs with
    | nil => exact h.2.2
    | cons s l =>
      have := ih h.2.2
      have := h.2.1
      omega

theorem Covers.append {rs rs' : List Run} {lo m hi : ℕ} (h : Covers rs lo m) (h' : Covers rs' (m + 1) hi) :
    Covers (rs ++ rs') lo hi := by
  induction rs generalizing lo with
  | nil => exact h.elim
  | cons r rs ih =>
    cases rs with
    | nil =>
      cases rs' with
      | nil => exact h'.elim
      | cons s l =>
        obtain ⟨h1, h2, h3⟩ := h
        refine ⟨h1, by omega, ?_⟩
        rw [h2]; exact h'
    | cons s l => exact ⟨h.1, h.2.1, ih h.2.2⟩

theorem runAt_append {rs rs' : List Run} {lo m : ℕ} (h : Covers rs lo m) (x : ℕ) :
    runAt (rs ++ rs') x = if x ≤ m then runAt rs x else runAt rs' x := by
  induction rs generalizing lo with
  | nil => exact h.elim
  | cons r rs ih =>
    cases rs with
    | nil =>
      obtain ⟨_, h2, _⟩ := h
      simp only [List.cons_append, List.nil_append, runAt, h2]
      split_ifs <;> rfl
    | cons s l =>
      have h1 := ih h.2.2
      have h2 := Covers.le h.2.2
      have h3 : runAt (r :: s :: l) x = if x ≤ r.hi then r.val else runAt (s :: l) x := rfl
      rw [List.cons_append, runAt, h1, h3]
      by_cases hx : x ≤ r.hi
      · have : x ≤ m := by omega
        simp only [hx, this, ite_true]
      · simp only [hx, ite_false]

theorem shows_one {f : ℕ → ℤ} {lo hi : ℕ} {c : ℤ} (h : lo ≤ hi) (hf : ∀ x, lo ≤ x → x ≤ hi → f x = c) :
    Shows [⟨lo, hi, c⟩] f lo hi :=
  ⟨⟨rfl, rfl, h⟩, fun x h1 h2 => by rw [hf x h1 h2]; exact ite_eq_left h2⟩

theorem Shows.append {rs rs' : List Run} {f : ℕ → ℤ} {lo m hi : ℕ} (h : Shows rs f lo m) (h' : Shows rs' f (m + 1) hi) :
    Shows (rs ++ rs') f lo hi := by
  refine ⟨Covers.append h.1 h'.1, fun x h1 h2 => ?_⟩
  rw [runAt_append h.1]
  split_ifs with hx
  · exact h.2 x h1 hx
  · exact h'.2 x (by omega) h2

theorem Shows.congr {rs : List Run} {f g : ℕ → ℤ} {lo hi : ℕ} (h : Shows rs f lo hi) (e : ∀ x, lo ≤ x → x ≤ hi → f x = g x) :
    Shows rs g lo hi := ⟨h.1, fun x h1 h2 => (h.2 x h1 h2).trans (e x h1 h2)⟩

end RangeLIS.Corridor.Alg.V6
