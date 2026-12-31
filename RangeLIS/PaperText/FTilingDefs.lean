import RangeLIS.PaperText.FRouteDefs

/-!
# The cheap division of the slots (a section of an earlier version of the text, "A cheap division"): definitions, and that the paths are paths

`T` is the set of the slots of the sources.
-/

namespace RangeLIS.PaperText.Below
open Finset

/-- Counted from the left, the source in slot `t` has this number. -/
def rk (T : Finset ℤ) (t : ℤ) : ℕ := (T.filter (· ≤ t)).card

/-- "The *main cuts* are `0`, `X`, the multiples of `S²` between them, and the slots of every `R²`-th source, counted from
the left." -/
def mainCuts (R S : ℕ) (X : ℤ) (T : Finset ℤ) : Finset ℤ :=
  {0, X} ∪ ((Icc 0 X).filter fun x => (S : ℤ) ^ 2 ∣ x) ∪ T.filter fun t => R ^ 2 ∣ rk T t

/-- "The slabs between neighbouring" cuts. -/
def slabs (A : Finset ℤ) : Finset (ℤ × ℤ) := (A ×ˢ A).filter fun p => p.1 < p.2 ∧ ∀ c ∈ A, c ≤ p.1 ∨ p.2 ≤ c

/-- "If sources lie strictly inside a main piece, we cut it at all of them into *fine pieces*, and leave out the first
one, to the left of these sources."  So a fine piece begins at a source that is on no main cut. -/
def finePieces (R S : ℕ) (X : ℤ) (T : Finset ℤ) : Finset (ℤ × ℤ) :=
  (slabs (mainCuts R S X T ∪ T)).filter fun p => p.1 ∉ mainCuts R S X T

/-- The cuts of the path of the source in slot `s`: "The path of a source first goes through fine pieces up to the next
main cut, unless the source lies on a main cut itself.  From there on it goes through main pieces." -/
def cutsFrom (R S : ℕ) (X : ℤ) (T : Finset ℤ) (s : ℤ) : Finset ℤ :=
  (mainCuts R S X T ∪ T).filter fun c => s ≤ c ∧ (c ∈ mainCuts R S X T ∨ ∀ c' ∈ mainCuts R S X T, s ≤ c' → c ≤ c')

/-- The slabs between neighbouring elements of a set of cuts, from left to right. -/
def pathOf (K : Finset ℤ) : List (ℤ × ℤ) := (K.sort (· ≤ ·)).zip (K.sort (· ≤ ·)).tail

/-- The path of the source in slot `s`. -/
def divide (R S : ℕ) (X : ℤ) (T : Finset ℤ) (s : ℤ) : List (ℤ × ℤ) := pathOf (cutsFrom R S X T s)

/-! Example: `S² = 16`, `R² = 4`, `X = 32`, sources in the slots `3, 5, 20`. -/
example : slabs (mainCuts 2 4 32 {3, 5, 20}) = {(0, 16), (16, 32)} := by decide +kernel
example : finePieces 2 4 32 {3, 5, 20} = {(3, 5), (5, 16), (20, 32)} := by decide +kernel

variable {R S : ℕ} {X s c : ℤ} {T A K : Finset ℤ} {p q : ℤ × ℤ}

theorem mem_slabs : p ∈ slabs A ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ ∀ c ∈ A, c ≤ p.1 ∨ p.2 ≤ c := by
  simp only [slabs, mem_filter, mem_product]; tauto

/-- A slab is given by its left end, also by its right end, also by a slot in it. -/
theorem slab_left (hp : p ∈ slabs A) (hq : q ∈ slabs A) (h : p.1 = q.1) : p = q := by
  rw [mem_slabs] at hp hq
  have h1 := hp.2.2.2 q.2 hq.2.1
  have h2 := hq.2.2.2 p.2 hp.2.1
  have := hp.2.2.1; have := hq.2.2.1
  exact Prod.ext h (by omega)

theorem slab_right (hp : p ∈ slabs A) (hq : q ∈ slabs A) (h : p.2 = q.2) : p = q := by
  rw [mem_slabs] at hp hq
  have h1 := hp.2.2.2 q.1 hq.1
  have h2 := hq.2.2.2 p.1 hp.1
  have := hp.2.2.1; have := hq.2.2.1
  exact Prod.ext (by omega) h

theorem slab_slot (hp : p ∈ slabs A) (hq : q ∈ slabs A) (h1 : p.1 < c ∧ c ≤ p.2) (h2 : q.1 < c ∧ c ≤ q.2) : p = q := by
  have hp' := mem_slabs.1 hp
  have hq' := mem_slabs.1 hq
  have k1 := hp'.2.2.2 q.1 hq'.1
  have k2 := hq'.2.2.2 p.1 hp'.1
  exact slab_left hp hq (by omega)

/-! ### Lists of neighbours -/

theorem zip_tail_spec : ∀ {l : List ℤ}, l.Pairwise (· < ·) → ∀ p ∈ l.zip l.tail,
    p.1 ∈ l ∧ p.2 ∈ l ∧ p.1 < p.2 ∧ ∀ c ∈ l, c ≤ p.1 ∨ p.2 ≤ c
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | a :: b :: l, hs, p, h => by
    rw [List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
    rw [List.pairwise_cons] at hs
    rcases h with rfl | h
    · refine ⟨by simp, by simp, hs.1 b (by simp), fun c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact .inl le_rfl
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact .inr le_rfl
        · exact .inr ((List.pairwise_cons.1 hs.2).1 c hc).le
    · obtain ⟨h1, h2, h3, h4⟩ := zip_tail_spec hs.2 p h
      refine ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, h3, fun c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact .inl (hs.1 _ h1).le
      · exact h4 c hc

theorem zip_tail_nodup : ∀ {l : List ℤ}, l.Pairwise (· < ·) → (l.zip l.tail).Nodup
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: l, hs => by
    rw [List.tail_cons, List.zip_cons_cons, List.nodup_cons]
    rw [List.pairwise_cons] at hs
    refine ⟨fun h => ?_, zip_tail_nodup hs.2⟩
    have := (zip_tail_spec hs.2 _ h).1
    exact lt_irrefl _ (hs.1 a this)

theorem zip_tail_path : ∀ {l : List ℤ} {a : ℤ}, (a :: l).Pairwise (· < ·) → (∀ c ∈ a :: l, c ≤ X) → X ∈ a :: l →
    (∀ p ∈ (a :: l).zip l, p.2 - p.1 ≤ (S : ℤ) ^ 2) → PathOk S X a ((a :: l).zip l)
  | [], a, _, _, h, _ => by simpa [PathOk, eq_comm] using h
  | b :: l, a, hs, hX, h, hd => by
    rw [List.pairwise_cons] at hs
    rw [List.zip_cons_cons]
    have hab := hs.1 b (by simp)
    refine ⟨rfl, hab, hd (a, b) (by simp), zip_tail_path hs.2 (fun c hc => hX c (List.mem_cons_of_mem _ hc)) ?_
      fun p hp => hd p (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp)⟩
    rcases List.mem_cons.1 h with rfl | h
    · have := hX b (by simp); omega
    · exact h

theorem sort_lt (K : Finset ℤ) : (K.sort (· ≤ ·)).Pairwise (· < ·) := (K.sortedLT_sort).pairwise

theorem pathOf_slab (h : p ∈ pathOf K) : p ∈ slabs K := by
  have := zip_tail_spec (sort_lt K) p h
  simp only [mem_sort] at this
  exact mem_slabs.2 this

theorem pathOf_nodup (K : Finset ℤ) : (pathOf K).Nodup := zip_tail_nodup (sort_lt K)

theorem pathOf_path (hs : s ∈ K) (hmin : ∀ c ∈ K, s ≤ c) (hX : X ∈ K) (hmax : ∀ c ∈ K, c ≤ X)
    (hd : ∀ p ∈ slabs K, p.2 - p.1 ≤ (S : ℤ) ^ 2) : PathOk S X s (pathOf K) := by
  have h1 := sort_lt K
  have h2 : ∀ p ∈ pathOf K, p.2 - p.1 ≤ (S : ℤ) ^ 2 := fun p hp => hd p (pathOf_slab hp)
  have h3 : ∀ c, c ∈ K.sort (· ≤ ·) ↔ c ∈ K := fun c => mem_sort _
  unfold pathOf at h2 ⊢
  generalize K.sort (· ≤ ·) = l at h1 h2 h3 ⊢
  rcases l with _ | ⟨a, l⟩
  · exact absurd ((h3 s).2 hs) List.not_mem_nil
  · have e : a = s := by
      have k1 := hmin a ((h3 a).1 (by simp))
      rcases List.mem_cons.1 ((h3 s).2 hs) with h | h
      · exact h.symm
      · have := (List.pairwise_cons.1 h1).1 s h; omega
    subst e
    exact zip_tail_path h1 (fun c hc => hmax c ((h3 c).1 hc)) ((h3 X).2 hX) h2

end RangeLIS.PaperText.Below
