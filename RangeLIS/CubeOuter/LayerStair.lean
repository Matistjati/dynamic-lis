module

public import RangeLIS.CubeOuter.ColumnBase

/-!
# One layer of pivots: the two matrices of the row trees are staircases

Pure mathematics, no hypotheses from other parts. The first matrix (`firstM`) has the row values as rows and the pivots as columns, the second one
(`secondM`) has the pivots as rows and the values as columns.

`firstStairStmt`, `secondStairStmt`: both are staircases as a row tree needs them. The inequality is `grid_monge` for the points `(l, v - 1)`, the
pivots, and the targets `(r, j)`; a column between two keys looks like the key before it because no point and no pivot has a value in between.
`nums n` are the numbers of `n` pivots; `nums_spec` turns the list of the contracts into it.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS

namespace O3

variable {D : ℤ → ℤ} {X : Grid} {V : Finset ℤ} {l r j j' v v' : ℤ} {ps : List Point} {w : Win} {p q : Point} {W : ℕ → ℤ}

/-! ### Reading the matrices -/

theorem firstM_neg (h : j < 0) : firstM D X l ps v j = none := by simp [firstM, not_le.2 h]

/-- The pivot of a column. -/
theorem firstM_eq (h : 0 ≤ j) (e : ps[min j.toNat (ps.length - 1)]? = some p) :
    firstM D X l ps v j = if v ≤ p.2 then some (entry D X l (v - 1) p) else none := by simp [firstM, h, e]

theorem firstM_ne (h : firstM D X l ps v j ≠ none) : 0 ≤ j ∧ ∃ p, ps[min j.toNat (ps.length - 1)]? = some p ∧ v ≤ p.2 := by
  unfold firstM at h
  split_ifs at h with h0
  · cases e : ps[min j.toNat (ps.length - 1)]? with
    | none => simp [e] at h
    | some p =>
      refine ⟨h0, p, rfl, ?_⟩
      by_contra hv
      simp [e, hv] at h
  · exact absurd rfl h

theorem firstM_at {t : ℕ} (e : ps[t]? = some p) : firstM D X l ps v t = if v ≤ p.2 then some (entry D X l (v - 1) p) else none := by
  have ht := (List.getElem?_eq_some_iff.1 e).1
  apply firstM_eq (Int.natCast_nonneg _)
  rw [Int.toNat_natCast, min_eq_left (by omega), e]

theorem secondM_at {t : ℕ} (e : ps[t]? = some p) :
    secondM W X r w ps t j = if p.2 ≤ w.clamp j then some (W t + score X p (r, w.clamp j)) else none := by simp [secondM, e]

theorem clamp_mono (h : j ≤ j') : w.clamp j ≤ w.clamp j' := by
  unfold Win.clamp
  cases w.b with
  | none => simpa using h
  | some b => simpa using by omega

theorem clamp_eq (h : ∀ b ∈ w.b, j ≤ b) : w.clamp j = j := by
  unfold Win.clamp
  cases e : w.b with
  | none => rfl
  | some b => simpa using h b (by simp [e])

theorem clamp_le (h : ∀ b ∈ w.b, v ≤ b) : v ≤ w.clamp j ↔ v ≤ j := by
  unfold Win.clamp
  cases e : w.b with
  | none => rfl
  | some b => have := h b (by simp [e]); simp; omega

/-- The numbers of `n` pivots. -/
abbrev nums (n : ℕ) : List ℤ := (List.range n).map fun t : ℕ => (t : ℤ)

/-- The contracts write the same list with a coercion of lists. -/
theorem nums_spec (n : ℕ) : ((List.range n).map fun t => (t : ℤ)) = nums n := by
  have e : ∀ l : List ℕ, List.flatMap (fun a : ℕ => [(a : ℤ)]) l = l.map fun t : ℕ => (t : ℤ) := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  simpa [nums] using e (List.range n)

theorem mem_nums {n : ℕ} : v ∈ nums n ↔ ∃ t : ℕ, t < n ∧ v = t := by simp [nums, eq_comm]

theorem stairs_nw (h : Stairs ps) {i k : ℕ} (ik : i ≤ k) (hi : ps[i]? = some p) (hk : ps[k]? = some q) : NW p q := by
  rcases ik.eq_or_lt with rfl | ik
  · rw [hi] at hk; cases hk; exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨a, rfl⟩ := List.getElem?_eq_some_iff.1 hi
    obtain ⟨b, rfl⟩ := List.getElem?_eq_some_iff.1 hk
    have := List.pairwise_iff_getElem.1 h i k a b ik
    exact ⟨this.2.le, this.1⟩

end O3

open O3

/-! ### Both matrices are staircases -/

theorem firstStairStmt : FirstStairStmt := by
  intro rows D X l ps hX hs hr hl
  have pick : ∀ {j j' : ℤ} {v : ℤ}, 0 ≤ j → j ≤ j' → ∀ p, ps[min j.toNat (ps.length - 1)]? = some p →
      ∃ q, ps[min j'.toNat (ps.length - 1)]? = some q ∧ NW p q := by
    intro j j' v h0 jj p hp
    have h1 := (List.getElem?_eq_some_iff.1 hp).1
    have h2 : min j'.toNat (ps.length - 1) < ps.length := by omega
    exact ⟨_, List.getElem?_eq_getElem h2, stairs_nw hs (by omega) hp (List.getElem?_eq_getElem h2)⟩
  refine ⟨hr, ?_, ?_, ?_, ?_⟩
  · intro v _ j hj
    by_contra h
    obtain ⟨h0, p, hp, -⟩ := firstM_ne h
    have := (List.getElem?_eq_some_iff.1 hp).1
    have := hj 0 ⟨le_rfl, by omega⟩
    omega
  · intro v _ j j' jj hc
    rcases lt_or_ge j 0 with h | h
    · rw [firstM_neg h]
      by_contra h'
      obtain ⟨h0, p, hp, -⟩ := firstM_ne (Ne.symm h')
      have := (List.getElem?_eq_some_iff.1 hp).1
      exact hc 0 ⟨le_rfl, by omega⟩ ⟨h, h0⟩
    · have e : min j.toNat (ps.length - 1) = min j'.toNat (ps.length - 1) := by
        by_contra hne
        exact hc (j + 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      simp only [firstM, h, h.trans jj, e]
  · intro v _ v' _ j j' vv jj h
    obtain ⟨h0, p, hp, hv⟩ := firstM_ne h
    obtain ⟨q, hq, -, h2⟩ := pick (v := v) h0 jj p hp
    rw [firstM_eq h0 hp, firstM_eq (h0.trans jj) hq, firstM_eq (h0.trans jj) hq]
    simp [vv.trans hv, (vv.trans hv).trans h2, hv.trans h2]
  · intro v _ v' _ j j' vv jj x y z u h1 h2 h3 h4
    obtain ⟨h0, p, hp, hv⟩ := firstM_ne (by rw [h2]; simp : firstM D X l ps v' j ≠ none)
    obtain ⟨q, hq, nw⟩ := pick (v := v) h0 jj p hp
    rw [firstM_eq h0 hp, ite_eq_left (vv.trans hv)] at h1
    rw [firstM_eq h0 hp, ite_eq_left hv] at h2
    rw [firstM_eq (h0.trans jj) hq, ite_eq_left ((vv.trans hv).trans nw.2)] at h3
    rw [firstM_eq (h0.trans jj) hq, ite_eq_left (hv.trans nw.2)] at h4
    cases h1; cases h2; cases h3; cases h4
    exact S5.cross hX (by omega) nw (by omega)

theorem secondStairStmt : SecondStairStmt := by
  intro V W X l r w ps hX hs hp hr
  rw [nums_spec]
  have row : ∀ v ∈ nums ps.length, ∃ (t : ℕ) (p : Point), v = t ∧ ps[t]? = some p := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := mem_nums.1 hv
    exact ⟨t, _, rfl, List.getElem?_eq_getElem ht⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => by exact_mod_cast h
  · intro v hv j hj
    obtain ⟨t, p, rfl, e⟩ := row v hv
    obtain ⟨a, b, -, -⟩ := hp p (List.mem_of_getElem? e)
    have := hj p.2 ⟨a, b⟩
    rw [secondM_at e, ite_eq_right]
    rw [clamp_le b.2]; omega
  · intro v hv j j' jj hc
    obtain ⟨t, p, rfl, e⟩ := row v hv
    obtain ⟨a, b, lp, -⟩ := hp p (List.mem_of_getElem? e)
    rw [secondM_at e, secondM_at e]
    by_cases h : p.2 ≤ j
    · have h1 : p.2 ≤ w.clamp j := (clamp_le b.2).2 h
      have h2 := h1.trans (clamp_mono (w := w) jj)
      rw [ite_eq_left h1, ite_eq_left h2]
      congr 2
      apply S5.score_congr
      intro z hz
      simp only [Dom, Prod.le_def]
      constructor
      · rintro ⟨h3, h4, h5⟩
        exact ⟨h3, h4, h5.trans (clamp_mono jj)⟩
      · rintro ⟨h3, h4, h5⟩
        refine ⟨h3, h4, ?_⟩
        by_contra h6
        have hb : ∀ b ∈ w.b, z.2 ≤ b := fun b hb => h5.trans (by
          have hb : w.b = some b := hb
          simp [Win.clamp, hb])
        exact hc z.2 ⟨hr z hz (by omega) h4, fun a ha => (b.1 a ha).trans h3.2, hb⟩
          ⟨by rw [clamp_le hb] at h6; omega, (clamp_le hb).1 h5⟩
    · have h1 : ¬ p.2 ≤ j' := fun h' => hc p.2 ⟨a, b⟩ ⟨by omega, h'⟩
      rw [ite_eq_right (by rwa [clamp_le b.2]), ite_eq_right (by rwa [clamp_le b.2])]
  · intro v hv v' hv' j j' vv jj h
    obtain ⟨t, p, rfl, e⟩ := row v hv
    obtain ⟨t', p', rfl, e'⟩ := row v' hv'
    have nw := stairs_nw hs (by exact_mod_cast vv) e e'
    have h1 : p'.2 ≤ w.clamp j := by
      by_contra h1; rw [secondM_at e', ite_eq_right h1] at h; exact h rfl
    have h2 := clamp_mono (w := w) jj
    rw [secondM_at e, secondM_at e, secondM_at e', ite_eq_left (nw.2.trans h1), ite_eq_left ((nw.2.trans h1).trans h2), ite_eq_left (h1.trans h2)]
    simp
  · intro v hv v' hv' j j' vv jj x y z u h1 h2 h3 h4
    obtain ⟨t, p, rfl, e⟩ := row v hv
    obtain ⟨t', p', rfl, e'⟩ := row v' hv'
    have nw := stairs_nw hs (by exact_mod_cast vv) e e'
    obtain ⟨-, -, -, a⟩ := hp p (List.mem_of_getElem? e)
    obtain ⟨-, -, -, a'⟩ := hp p' (List.mem_of_getElem? e')
    have h5 := clamp_mono (w := w) jj
    rw [secondM_at e] at h1 h3
    rw [secondM_at e'] at h2 h4
    split_ifs at h1 h2 h3 h4 with h6 h7 h8 h9
    cases h1; cases h2; cases h3; cases h4
    have := (grid_monge hX nw (⟨le_rfl, h5⟩ : NW (r, w.clamp j) (r, w.clamp j')) (⟨a, h8⟩ : p ≤ (r, w.clamp j')) (⟨a', h7⟩ : p' ≤ (r, w.clamp j))).2.2
    omega

end DynLIS.CubeOuter
