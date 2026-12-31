import RangeLIS.PaperText.EBelowRun
import RangeLIS.PaperText.EScores

/-!
# `E*.lean`, part 33: the paragraphs "The grid" and "Turning" (a section of an earlier version of the text)
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

/-- "We draw the position `h` in slot `j` as the point `(j,h)`." -/
def gridPts (n X : ℕ) (c : Cont) : Finset Pt := ((Finset.Icc 1 X ×ˢ Finset.Icc 1 n).filter fun q => c q.1 = some q.2).image fun q => ((q.1 : ℤ), (q.2 : ℤ))

variable {n X : ℕ} {A : ℕ → ℤ} {c : Cont}

theorem mem_gridPts (hs : SortedFile n X A c) {d : Pt} : d ∈ gridPts n X c ↔ ∃ j h : ℕ, c j = some h ∧ d = ((j : ℤ), (h : ℤ)) := by
  unfold gridPts
  constructor
  · intro m
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 m
    exact ⟨q.1, q.2, (Finset.mem_filter.1 hq).2, rfl⟩
  · rintro ⟨j, h, e, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hs.1 j h e
    exact Finset.mem_image.2 ⟨(j, h), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_Icc.2 h1, Finset.mem_Icc.2 ⟨h2, h3⟩⟩, e⟩, rfl⟩

/-- "At any time there is at most one point in a slot and at a height." -/
theorem grid_onePer (hs : SortedFile n X A c) : OnePer (gridPts n X c) := by
  intro d hd e he h
  obtain ⟨j, q, a1, rfl⟩ := (mem_gridPts hs).1 hd
  obtain ⟨j', q', b1, rfl⟩ := (mem_gridPts hs).1 he
  simp only [Nat.cast_inj] at h
  have same : j = j' := by
    rcases h with h | h
    · exact h
    · subst h
      rcases lt_trichotomy j j' with k | k | k
      · exact absurd rfl (hs.2 _ _ _ _ k a1 b1).1
      · exact k
      · exact absurd rfl (hs.2 _ _ _ _ k b1 a1).1
  subst same
  rw [a1] at b1
  rw [Option.some.inj b1]

/-- **`eq:below-answer`**: `LIS(A[l..r]) = ch((0,l-1),(X,r))`, when all positions are in the file. "A chain is a sequence of elements in which the key and the position increase, so … it is an increasing subsequence." Difference: none. -/
theorem eq_below_answer (hs : SortedFile n X A c) (hall : All n c) {l r : ℕ} (hl : 1 ≤ l) (hr : r ≤ n) : lisT A l r = ch (gridPts n X c) (0, (l : ℤ) - 1) (X, r) := by
  classical
  apply le_antisymm
  · refine Finset.sup_le fun s h => ?_
    obtain ⟨s1, s2⟩ := Finset.mem_filter.1 h
    have s1 : ∀ i ∈ s, l ≤ i ∧ i ≤ r := fun i hi => Finset.mem_Icc.1 (Finset.mem_powerset.1 s1 hi)
    have ex : ∀ i, i ∈ s → ∃ j, c j = some i := fun i hi => hall i (by have := s1 i hi; omega) (by have := s1 i hi; omega)
    choose! f hf using ex
    have order : ∀ i ∈ s, ∀ j ∈ s, i < j → f i < f j := fun i hi j hj ij => by
      rcases lt_trichotomy (f i) (f j) with k | k | k
      · exact k
      · have a := hf i hi
        rw [k, hf j hj, Option.some.injEq] at a; omega
      · have a := (hs.2 _ _ _ _ k (hf j hj) (hf i hi)).2
        have b := s2 i hi j hj ij
        unfold KeyLess at a; omega
    have inj : Set.InjOn (fun i => ((f i : ℤ), (i : ℤ))) (s : Set ℕ) := fun i _ j _ e => by simpa using congrArg Prod.snd e
    rw [← Finset.card_image_of_injOn inj]
    refine card_le_ch (fun d hd => ?_) (fun d hd e he ne => ?_) fun d hd => ?_
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
      exact (mem_gridPts hs).2 ⟨_, _, hf i hi, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 he
      rcases lt_trichotomy i j with k | k | k
      · exact Or.inl ⟨Int.ofNat_lt.2 (order i hi j hj k), Int.ofNat_lt.2 k⟩
      · exact absurd (by rw [k]) ne
      · exact Or.inr ⟨Int.ofNat_lt.2 (order j hj i hi k), Int.ofNat_lt.2 k⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
      have a := s1 i hi
      have b := hs.1 _ _ (hf i hi)
      exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, Prod.mk_le_mk.2 ⟨by omega, by omega⟩⟩
  · obtain ⟨C, h1, h2, h3, e⟩ := exists_chain (gridPts n X c) (0, (l : ℤ) - 1) (X, r)
    rw [← e]
    have pt : ∀ d ∈ C, ∃ j h : ℕ, c j = some h ∧ d = ((j : ℤ), (h : ℤ)) := fun d hd => (mem_gridPts hs).1 (h1 hd)
    have inj : Set.InjOn (fun d : Pt => d.2.toNat) (C : Set Pt) := fun d hd e he q => by
      obtain ⟨j, h, -, rfl⟩ := pt d hd
      obtain ⟨j', h', -, rfl⟩ := pt e he
      by_contra ne
      have q : h = h' := q
      rcases h2 _ hd _ he ne with k | k
      · have := k.2; dsimp only at this; omega
      · have := k.2; dsimp only at this; omega
    rw [← Finset.card_image_of_injOn inj]
    refine Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun i hi => ?_, fun i hi j hj ij => ?_⟩)
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨a, b⟩ := h3 d hd
      have a := a.2
      have b := b.2
      dsimp only at a b
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hj
      obtain ⟨j, h, a1, rfl⟩ := pt d hd
      obtain ⟨j', h', b1, rfl⟩ := pt e he
      simp only [Int.toNat_natCast] at ij ⊢
      rcases h2 _ hd _ he (fun q => by have := congrArg Prod.snd q; dsimp only at this; omega) with k | k
      · have := (hs.2 _ _ _ _ (Int.ofNat_lt.1 k.1) a1 b1).2
        unfold KeyLess at this; omega
      · have := k.2; dsimp only at this; omega

/-- the *turned* grid "has the point `(X+1-c₁, n+1-c₂)` for each point `c`" -/
def turned (X n : ℤ) (P : Finset Pt) : Finset Pt := P.image fun c => (X + 1 - c.1, n + 1 - c.2)
/-- "A vertex `u` becomes `ū = (X-u₁, n-u₂)`" -/
def bar (X n : ℤ) (u : Pt) : Pt := (X - u.1, n - u.2)

theorem turn_le (X n : ℤ) (P : Finset Pt) (u v : Pt) : ch P u v ≤ ch (turned X n P) (bar X n v) (bar X n u) := by
  classical
  obtain ⟨C, h1, h2, h3, e⟩ := exists_chain P u v
  have inj : Function.Injective fun c : Pt => ((X + 1 - c.1, n + 1 - c.2) : Pt) := fun c d e => by
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    dsimp only at e1 e2
    exact Prod.ext (by omega) (by omega)
  rw [← e, ← Finset.card_image_of_injective C inj]
  refine card_le_ch (Finset.image_subset_image h1) (fun c mc d md ne => ?_) fun c mc => ?_
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 mc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 md
    rcases h2 c hc d hd (fun q => ne (by rw [q])) with k | k
    · exact Or.inr ⟨by have := k.1; dsimp only; omega, by have := k.2; dsimp only; omega⟩
    · exact Or.inl ⟨by have := k.1; dsimp only; omega, by have := k.2; dsimp only; omega⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 mc
    obtain ⟨⟨a1, a2⟩, b⟩ := h3 c hc
    have b1 := b.1
    have b2 := b.2
    exact ⟨⟨by simp only [bar]; omega, by simp only [bar]; omega⟩, Prod.mk_le_mk.2 ⟨by omega, by omega⟩⟩

/-- **"`ch(u,v)` is the turned score from `v̄` to `ū`."** -/
theorem turning (X n : ℤ) (P : Finset Pt) (u v : Pt) : ch P u v = ch (turned X n P) (bar X n v) (bar X n u) := by
  classical
  refine le_antisymm (turn_le X n P u v) ?_
  have h := turn_le X n (turned X n P) (bar X n v) (bar X n u)
  have b : ∀ u, bar X n (bar X n u) = u := fun u => Prod.ext (by simp [bar]) (by simp [bar])
  have t : turned X n (turned X n P) = P := by
    unfold turned
    rw [Finset.image_image]
    refine (Finset.image_congr fun c _ => ?_).trans Finset.image_id
    exact Prod.ext (by simp only [Function.comp, id]; omega) (by simp only [Function.comp, id]; omega)
  rwa [b, b, t] at h

/-- "An antichain that is listed from south-east to north-west, that is, by increasing heights, is listed in the turned grid in the reversed order." -/
theorem turn_anti (X n : ℤ) {r : ℤ} {p : ℤ → Pt} (h : Anti r p) : Anti r fun i => bar X n (p (r + 1 - i)) where
  up i j h1 h2 h3 := by have := h.up (r + 1 - j) (r + 1 - i) (by omega) (by omega) (by omega); simp only [bar]; omega
  anti i j h1 h2 h3 h4 k := h.anti (r + 1 - j) (r + 1 - i) (by omega) (by omega) (by omega) (by omega) ⟨by have := k.1; simp only [bar] at this; omega, by have := k.2; simp only [bar] at this; omega⟩

end E
end RangeLIS.PaperText
