module

public import RangeLIS.CubeOuter.ShortScene

/-!
# One short window: the probe

`Best en S f`: among the thresholds in `S` the value `f.value` is the best one of `en`, and `f.lo`, `f.hi` are the least and the greatest
threshold that have it. It holds for the threshold `j` alone, and `merge` adds the rows of one tree (`merge_best`). In the end `S` has `j` and all
`v - 1` for row values `v ≤ j`. Every other threshold of the window can be raised to one of them without loss and without passing a row value, so
`f` satisfies `Ends` (`ends_of_best`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps CubeBlock

namespace O4

structure Best (en : ℤ → ℤ) (S : ℤ → Prop) (f : Found) : Prop where
  lo : S f.lo
  hi : S f.hi
  vlo : en f.lo = f.value
  vhi : en f.hi = f.value
  top : ∀ i, S i → en i ≤ f.value ∧ (en i = f.value → f.lo ≤ i ∧ i ≤ f.hi)

variable {en : ℤ → ℤ} {S : ℤ → Prop} {f : Found} {m : ℤ → ℤ → Option ℤ} {rows : List ℤ} {j : ℤ} {a b : Option (ℤ × ℤ)}

theorem merge_best (h : Best en S f) (ha : Extreme m rows false j a) (hb : Extreme m rows true j b)
    (hm : ∀ v ∈ rows, m v j = if v ≤ j then some (en (v - 1)) else none) :
    Best en (fun i => S i ∨ ∃ v ∈ rows, v ≤ j ∧ i = v - 1) (merge f a b) := by
  have no : (∀ v ∈ rows, m v j = none) → ∀ v ∈ rows, ¬ v ≤ j := fun h0 v hv hvj => by
    have := h0 v hv; rw [hm v hv, ite_eq_left hvj] at this; simp at this
  have yes : ∀ {v x}, v ∈ rows → m v j = some x → v ≤ j ∧ en (v - 1) = x := fun {v x} hv hx => by
    rw [hm v hv] at hx; split_ifs at hx with h0; exact ⟨h0, by simpa using hx⟩
  rcases a with _ | ⟨x, v⟩
  · have e : merge f none b = f := rfl
    rw [e]
    refine ⟨Or.inl h.lo, Or.inl h.hi, h.vlo, h.vhi, ?_⟩
    rintro i (hi | ⟨v, hv, hvj, -⟩)
    · exact h.top i hi
    · exact absurd hvj (no ha v hv)
  · obtain ⟨hv, hvx, hva⟩ := ha
    rcases b with _ | ⟨y, u⟩
    · exact absurd (yes hv hvx).1 (no hb v hv)
    · obtain ⟨hu, huy, hub⟩ := hb
      obtain ⟨v1, v2⟩ := yes hv hvx
      obtain ⟨u1, u2⟩ := yes hu huy
      have a1 := hva u hu y huy
      have b1 := hub v hv x hvx
      simp only [Bool.false_eq_true, ↓reduceIte] at a1 b1
      obtain rfl : x = y := by omega
      have all : ∀ v' ∈ rows, v' ≤ j → en (v' - 1) ≤ x ∧ (en (v' - 1) = x → v ≤ v' ∧ v' ≤ u) := fun v' hv' hj' => by
        have a2 := hva v' hv' (en (v' - 1)) (by rw [hm v' hv', ite_eq_left hj'])
        have b2 := hub v' hv' (en (v' - 1)) (by rw [hm v' hv', ite_eq_left hj'])
        simp only [Bool.false_eq_true, ↓reduceIte] at a2 b2
        omega
      simp only [merge]
      split_ifs with h1 h2
      · refine ⟨Or.inr ⟨v, hv, v1, rfl⟩, Or.inr ⟨u, hu, u1, rfl⟩, v2, u2, ?_⟩
        rintro i (hi | ⟨v', hv', hj', rfl⟩)
        · have := (h.top i hi).1
          simp only; omega
        · have := all v' hv' hj'
          simp only; omega
      · have hlo : S (min f.lo (v - 1)) ∨ ∃ v' ∈ rows, v' ≤ j ∧ min f.lo (v - 1) = v' - 1 := by
          rcases min_choice f.lo (v - 1) with e | e <;> rw [e]
          · exact Or.inl h.lo
          · exact Or.inr ⟨v, hv, v1, rfl⟩
        have hhi : S (max f.hi (u - 1)) ∨ ∃ v' ∈ rows, v' ≤ j ∧ max f.hi (u - 1) = v' - 1 := by
          rcases max_choice f.hi (u - 1) with e | e <;> rw [e]
          · exact Or.inl h.hi
          · exact Or.inr ⟨u, hu, u1, rfl⟩
        refine ⟨hlo, hhi, ?_, ?_, ?_⟩
        · rcases min_choice f.lo (v - 1) with e | e <;> simp only [e]
          · exact h.vlo
          · rw [v2, h2]
        · rcases max_choice f.hi (u - 1) with e | e <;> simp only [e]
          · exact h.vhi
          · rw [u2, h2]
        · rintro i (hi | ⟨v', hv', hj', rfl⟩)
          · have := h.top i hi
            simp only; omega
          · have := all v' hv' hj'
            simp only; omega
      · refine ⟨Or.inl h.lo, Or.inl h.hi, h.vlo, h.vhi, ?_⟩
        rintro i (hi | ⟨v', hv', hj', rfl⟩)
        · exact h.top i hi
        · have := all v' hv' hj'
          omega

variable {σ τ : Type} {l r : ℤ} {w : Win} {X Z : Grid} {V : Finset ℤ} {D : ℤ → ℤ}

/-- The candidates `j` and `v - 1` are enough. -/
theorem ends_of_best (hD : IsProfile D) (hr : HasRows V Z l r) (hw : ∀ v ∈ V, w.Holds v) (hj : w.Covers j j)
    (h : Best (fun i => entry D Z l i (r, j)) (fun i => i = j ∨ ∃ v ∈ V, v ≤ j ∧ i = v - 1) f) : Ends w.a V D Z l (r, j) f := by
  have dom : ∀ i, (i = j ∨ ∃ v ∈ V, v ≤ j ∧ i = v - 1) → (∀ x ∈ w.a, x ≤ i) ∧ i ≤ j := by
    rintro i (rfl | ⟨v, hv, hvj, rfl⟩)
    · exact ⟨hj.1, le_rfl⟩
    · exact ⟨fun x hx => by have := (hw v hv).1 x hx; omega, by omega⟩
  -- every threshold can be raised to a candidate
  have up : ∀ i ≤ j, ∃ k, (k = j ∨ ∃ v ∈ V, v ≤ j ∧ k = v - 1) ∧ i ≤ k ∧ (∀ v ∈ V, i < v → k < v) ∧ entry D Z l i (r, j) ≤ entry D Z l k (r, j) := by
    intro i hi
    have key : ∀ k, i ≤ k → (∀ v ∈ V, i < v → k < v) → entry D Z l i (r, j) ≤ entry D Z l k (r, j) := fun k ik hk =>
      S5.entry_low (q := (r, j)) hD hr ik hk
    by_cases hne : (V.filter fun v => i < v ∧ v ≤ j).Nonempty
    · have h1 := Finset.min'_mem _ hne
      have hmin : ∀ v ∈ V, i < v → v ≤ j → (V.filter fun v => i < v ∧ v ≤ j).min' hne ≤ v := fun v hv a b =>
        Finset.min'_le _ _ (by simp [hv, a, b])
      generalize (V.filter fun v => i < v ∧ v ≤ j).min' hne = v0 at *
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 h1
      have hk : ∀ v ∈ V, i < v → v0 - 1 < v := fun v hv a => by
        by_cases b : v ≤ j
        · have := hmin v hv a b; omega
        · omega
      exact ⟨v0 - 1, Or.inr ⟨v0, h1, h3, rfl⟩, by omega, hk, key _ (by omega) hk⟩
    · have hk : ∀ v ∈ V, i < v → j < v := fun v hv a => by
        by_contra b
        exact hne ⟨v, by simp only [Finset.mem_filter]; exact ⟨hv, a, by omega⟩⟩
      exact ⟨j, Or.inl rfl, hi, hk, key j hi hk⟩
  have top : ∀ i ≤ j, entry D Z l i (r, j) ≤ f.value := fun i hi => by
    obtain ⟨k, hk, -, -, h4⟩ := up i hi
    exact h4.trans (h.top k hk).1
  refine ⟨⟨dom _ h.lo, fun i _ hi => ?_⟩, ⟨dom _ h.hi, fun i _ hi => ?_⟩, h.vlo, fun i hi => ?_⟩
  · exact (top i hi).trans h.vlo.ge
  · exact (top i hi).trans h.vhi.ge
  · obtain ⟨k, hk, h2, h3, h4⟩ := up i hi.1.2
    have e : entry D Z l i (r, j) = f.value := le_antisymm (top i hi.1.2) (h.vlo.ge.trans (hi.2 f.lo (dom _ h.lo).1 (dom _ h.lo).2))
    have h5 := (h.top k hk).2 (le_antisymm (h.top k hk).1 (e ▸ h4))
    exact ⟨h2.trans h5.2, fun v hv iv => h5.1.trans_lt (h3 v hv iv)⟩

/-- The answer is the same for all points of the strip. -/
theorem ends_pts (hj : w.Covers j j) (h : Ends w.a V D (w.pts X l r) l (r, j) f) : Ends w.a V D X l (r, j) f := by
  have e : ∀ i, (∀ x ∈ w.a, x ≤ i) → i ≤ j → entry D (w.pts X l r) l i (r, j) = entry D X l i (r, j) := fun i h1 _ => entry_pts ⟨h1, hj.2⟩
  have win : ∀ i, Winner w.a D (w.pts X l r) l (r, j) i ↔ Winner w.a D X l (r, j) i := fun i => by
    refine and_congr_right fun hi => forall_congr' fun i' => ?_
    refine forall_congr' fun h1 => forall_congr' fun h2 => ?_
    rw [e i hi.1 hi.2, e i' h1 h2]
  refine ⟨(win _).1 h.1, (win _).1 h.2.1, ?_, fun i hi => h.2.2.2 i ((win i).2 hi)⟩
  rw [← e _ h.1.1.1 h.1.1.2]; exact h.2.2.1

variable {O : ShortOps σ} {E : TreeOps τ} {einv : (ℤ → ℤ → Option ℤ) → List ℤ → τ → Prop} {PT : Price} {c n κ : ℕ} {d : ℤ → Run ℤ}

theorem probe_ok (hT : TreeGood E einv PT) {s : ShortPart σ τ} (h : Scene O c n l r w V D Z s.s s.base s.newA) (hv : s.vals = s.base.toList)
    (hnew : s.news = s.newA.toList) (h1 : einv (shortM D Z l r w) s.vals s.t) (h2 : einv (shortM D Z l r w) s.news s.n) (hd : Reads D d κ)
    (hj : w.Covers j j) : Ends w.a V D Z l (r, j) (probe O E d s j).val ∧ (probe O E d s j).cost ≤ κ + 4 * treeUnit PT n κ c := by
  have t1 := (scene_tree hT h hd (rows := s.vals) (fun v hx => (h.vals v).2 (Or.inl (hv ▸ hx))) (hv ▸ h.baseS)
    (by rw [hv]; simpa using h.sizeB)).2.2 s.t j
  have t2 := (scene_tree hT h hd (rows := s.news) (fun v hx => (h.vals v).2 (Or.inr (hnew ▸ hx))) (hnew ▸ h.newS)
    (by rw [hnew]; simpa using h.sizeN)).2.2 s.n j
  have hm : ∀ v ∈ s.vals ++ s.news, shortM D Z l r w v j = if v ≤ j then some (entry D Z l (v - 1) (r, j)) else none := fun v _ => by
    unfold shortM; rw [clamp_eq hj.2]
  constructor
  · have b0 : Best (fun i => entry D Z l i (r, j)) (fun i => i = j) ⟨(d j).val, j, j⟩ := by
      have e : entry D Z l j (r, j) = (d j).val := by
        unfold entry; rw [S5.score_zero (q := (r, j)) (Or.inl le_rfl), (hd j).1, add_zero]
      exact ⟨rfl, rfl, e, e, by rintro i rfl; exact ⟨e.le, fun _ => ⟨le_rfl, le_rfl⟩⟩⟩
    have b1 := merge_best b0 (t1 false h1 hj).1 (t1 true h1 hj).1 fun v hx => hm v (List.mem_append_left _ hx)
    have b2 := merge_best b1 (t2 false h2 hj).1 (t2 true h2 hj).1 fun v hx => hm v (List.mem_append_right _ hx)
    refine ends_of_best h.prof h.rows h.holds hj ?_
    have es : (fun i => (i = j ∨ ∃ v ∈ s.vals, v ≤ j ∧ i = v - 1) ∨ ∃ v ∈ s.news, v ≤ j ∧ i = v - 1) =
        fun i => i = j ∨ ∃ v ∈ V, v ≤ j ∧ i = v - 1 := by
      funext i
      rw [or_assoc, ← exists_or]
      refine congrArg _ (congrArg _ (funext fun v => ?_))
      rw [h.vals v, hv, hnew, or_and_right]
    rw [← es]
    exact b2
  · have c1 := (t1 false h1 hj).2
    have c2 := (t1 true h1 hj).2
    have c3 := (t2 false h2 hj).2
    have c4 := (t2 true h2 hj).2
    have c0 := (hd j).2
    simp only [probe, cost_bind, cost_pure]
    omega

end O4

end DynLIS.CubeOuter
