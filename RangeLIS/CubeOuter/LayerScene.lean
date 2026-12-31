module

public import RangeLIS.CubeOuter.LayerDefs
public import RangeLIS.CubeOuter.LayerMarks

/-!
# One layer of pivots: the invariant, and the weight of a pivot

* `Scene`: what does not depend on the stored legs and trees. `Z` are the points of the window now; every value of `Z` and of a pivot is a row value,
  the row values are those of the build (`base`) and those since (`news`), and none is ever taken away. So the columns of `t2` are all columns the
  window has ever had, and switches at values that no longer occur are harmless.
* `Sees`: the legs and the first two trees are right for the profile `D` and the points `Z`.
* `extreme_ends`: a threshold matters only just below a row value or at the value of the pivot (`RowsStmt`), so the best rows of `t1` and `n1`
  together with that last threshold give the greatest winner and a least winner up to row values (`Ends`).
* `weight_ok`: value and steps of `weight`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O3

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps CubeBlock

variable {σ τ : Type} {n κ : ℕ} {l r : ℤ} {w : Win} {V : Finset ℤ} {D : ℤ → ℤ} {Z : Grid} {ps : List Point} {base news : List ℤ}
  {d : ℤ → Steps ℤ} {p : Point} {t : ℕ}

/-! ### The invariant -/

structure Scene (n : ℕ) (l r : ℤ) (w : Win) (V : Finset ℤ) (D : ℤ → ℤ) (Z : Grid) (ps : List Point) (base news : List ℤ) : Prop where
  sorted : Sorted Z
  prof : IsProfile D
  rows : HasRows V Z l r
  stairs : Stairs ps
  piv : ∀ p ∈ ps, p.2 ∈ V ∧ w.Holds p.2 ∧ l ≤ p.1 ∧ p.1 ≤ r
  size : ps.length ≤ n
  held : ∀ v ∈ V, w.Holds v ∧ Fit n v
  mem : ∀ v, v ∈ V ↔ v ∈ base ∨ v ∈ news
  incB : base.Pairwise (· < ·)
  incN : news.Pairwise (· < ·)

/-- Legs and first trees are right. -/
structure Sees (O : LegOps σ) (einv : (ℤ → ℤ → Option ℤ) → List ℤ → τ → Prop) (PL : Price) (n : ℕ) (l r : ℤ) (w : Win) (D : ℤ → ℤ) (Z : Grid)
    (ps : List Point) (base news : List ℤ) (f : Front σ τ) : Prop where
  legs : LegReads O PL n l r f.legs w Z ps
  arr : f.ps = ps.toArray
  old : einv (firstM D Z l ps) base f.t1
  new : einv (firstM D Z l ps) news f.n1

theorem at_arr {A : Array Point} (h : A = ps.toArray) (t : ℕ) : A[t]? = ps[t]? := by subst h; simp

/-- Integers between `-n` and `n`. -/
theorem fit_length {s : List ℤ} (h : s.Pairwise (· < ·)) (hs : ∀ v ∈ s, Fit n v) : s.length ≤ 2 * n + 1 := by
  have h1 : s.toFinset ⊆ Finset.Icc (-(n : ℤ)) n := fun v hv => Finset.mem_Icc.2 (hs v (List.mem_toFinset.1 hv))
  have h2 := Finset.card_le_card h1
  rw [List.toFinset_card_of_nodup (h.imp fun h => h.ne), Int.card_Icc] at h2
  omega

theorem Scene.baseLen (h : Scene n l r w V D Z ps base news) : base.length ≤ 2 * n + 1 :=
  fit_length h.incB fun v hv => (h.held v ((h.mem v).2 (Or.inl hv))).2

theorem Scene.newsLen (h : Scene n l r w V D Z ps base news) : news.length ≤ 2 * n + 1 :=
  fit_length h.incN fun v hv => (h.held v ((h.mem v).2 (Or.inr hv))).2

theorem Scene.rowsAt (h : Scene n l r w V D Z ps base news) (hp : p ∈ ps) : HasRows V Z l p.1 :=
  fun z hz a b => h.rows z hz a (b.trans (h.piv p hp).2.2.2)

/-- A row value of the window gives a threshold of the window. -/
theorem held_low {v : ℤ} (h : w.Holds v) : ∀ x ∈ w.a, x ≤ v - 1 := fun x hx => by have := h.1 x hx; omega

/-! ### Entries of the first matrix -/

/-- Price of an entry of `t1` or `n1`. -/
def cF (PL : Price) (n κ : ℕ) : ℕ := κ + PL.unit n 0 + 1

variable {O : LegOps σ} {E : TreeOps τ} {einv : (ℤ → ℤ → Option ℤ) → List ℤ → τ → Prop} {PL PT : Price} {f : Front σ τ}

theorem firstE_ok {g : σ} {A : Array Point} (hg : LegReads O PL n l r g w Z ps) (hA : A = ps.toArray) (hw : ∀ p ∈ ps, w.Holds p.2)
    (hd : Reads D d κ) {v : ℤ} (hv : w.Holds v) {j : ℤ} (h0 : 0 ≤ j) (hj : j < ps.length) :
    (firstE O d g A v j).val = firstM D Z l ps v j ∧ (firstE O d g A v j).cost ≤ cF PL n κ := by
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have ht : t < ps.length := by exact_mod_cast hj
  have e := List.getElem?_eq_getElem ht
  rw [firstM_at e]
  simp only [firstE, Int.toNat_natCast, at_arr hA, e, val_bind, cost_bind, cost_tick, cF]
  split_ifs with h
  · obtain ⟨a, b⟩ := (hg t _ e).1 (v - 1) (by omega) ⟨held_low hv, (hw _ (List.getElem_mem ht)).2⟩
    have c := hd (v - 1)
    simp only [val_bind, cost_bind, val_pure, cost_pure, a, c.1, entry]
    exact ⟨trivial, by omega⟩
  · simp only [val_pure, cost_pure]; exact ⟨trivial, by omega⟩

/-! ### Extreme rows give the ends -/

/-- Three terms: the threshold `p.2`, and the best rows of two lists that together have all row values. -/
theorem extreme_ends (hR : RowsStmt) (h : Scene n l r w V D Z ps base news) (e : ps[t]? = some p) {a b a' b' : Option (ℤ × ℤ)}
    (ha : Extreme (firstM D Z l ps) base false t a) (hb : Extreme (firstM D Z l ps) base true t b)
    (ha' : Extreme (firstM D Z l ps) news false t a') (hb' : Extreme (firstM D Z l ps) news true t b') :
    Ends w.a V D Z l p (merge (merge ⟨D p.2, p.2, p.2⟩ a b) a' b') := by
  have hp := List.mem_of_getElem? e
  obtain ⟨pV, pw, lp, pr⟩ := h.piv p hp
  have top : entry D Z l p.2 p = D p.2 := by simp [entry, S5.score_zero (q := p) (X := Z) (l := l) (Or.inl le_rfl)]
  -- one tree: from "best among `R`" to "best among `R` and the rows of the tree"
  have step : ∀ (rows : List ℤ) (R : Set ℤ) (g : Found) (a b : Option (ℤ × ℤ)), (∀ v ∈ rows, w.Holds v) →
      (g.lo ∈ R ∧ g.hi ∈ R ∧ entry D Z l g.lo p = g.value ∧ entry D Z l g.hi p = g.value ∧
        ∀ i ∈ R, entry D Z l i p ≤ g.value ∧ (entry D Z l i p = g.value → g.lo ≤ i ∧ i ≤ g.hi)) →
      Extreme (firstM D Z l ps) rows false t a → Extreme (firstM D Z l ps) rows true t b →
      let g' := merge g a b
      let R' := R ∪ {i | (i + 1) ∈ rows ∧ i + 1 ≤ p.2}
      g'.lo ∈ R' ∧ g'.hi ∈ R' ∧ entry D Z l g'.lo p = g'.value ∧ entry D Z l g'.hi p = g'.value ∧
        ∀ i ∈ R', entry D Z l i p ≤ g'.value ∧ (entry D Z l i p = g'.value → g'.lo ≤ i ∧ i ≤ g'.hi) := by
    intro rows R g a b _ ⟨g1, g2, g3, g4, g5⟩ ha hb
    have val : ∀ i, i + 1 ∈ rows → i + 1 ≤ p.2 → firstM D Z l ps (i + 1) t = some (entry D Z l i p) := fun i _ h2 => by
      rw [firstM_at e, ite_eq_left h2, add_sub_cancel_right]
    match a, b, ha, hb with
    | none, b, ha, hb =>
      have no : ∀ i, i + 1 ∈ rows → ¬ i + 1 ≤ p.2 := fun i h1 h2 => by have := ha _ h1; rw [val i h1 h2] at this; cases this
      have eg : merge g none b = g := rfl
      simp only [eg]
      refine ⟨Or.inl g1, Or.inl g2, g3, g4, ?_⟩
      rintro i (hi | ⟨h1, h2⟩)
      · exact g5 i hi
      · exact absurd h2 (no i h1)
    | some (x, v), none, ⟨h1, h2, _⟩, hb => exact absurd (hb v h1) (by rw [h2]; simp)
    | some (x, v), some (x', v'), ⟨h1, h2, h3⟩, ⟨h1', h2', h3'⟩ =>
      have xx : x' = x := by
        rcases h3 v' h1' x' h2' with a | a
        · rcases h3' v h1 x h2 with b | b
          · omega
          · exact b.1.symm
        · exact a.1
      subst xx
      rw [firstM_at e] at h2 h2'
      split_ifs at h2 h2' with k k'
      have h2 : entry D Z l (v - 1) p = x' := Option.some.inj h2
      have h2' : entry D Z l (v' - 1) p = x' := Option.some.inj h2'
      have m : v - 1 ∈ {i | (i + 1) ∈ rows ∧ i + 1 ≤ p.2} := ⟨by simpa using h1, by simpa using k⟩
      have m' : v' - 1 ∈ {i | (i + 1) ∈ rows ∧ i + 1 ≤ p.2} := ⟨by simpa using h1', by simpa using k'⟩
      have all : ∀ i ∈ {i | (i + 1) ∈ rows ∧ i + 1 ≤ p.2}, entry D Z l i p ≤ x' ∧ (entry D Z l i p = x' → v - 1 ≤ i ∧ i ≤ v' - 1) := by
        rintro i ⟨i1, i2⟩
        have q := h3 _ i1 _ (val i i1 i2)
        have q' := h3' _ i1 _ (val i i1 i2)
        simp only [Bool.false_eq_true, ↓reduceIte] at q q'
        omega
      simp only [merge]
      split_ifs with c1 c2
      · refine ⟨Or.inr m, Or.inr m', h2, h2', ?_⟩
        rintro i (hi | hi)
        · have := (g5 i hi).1
          have c1 : g.value < x' := c1
          show entry D Z l i p ≤ x' ∧ (entry D Z l i p = x' → v - 1 ≤ i ∧ i ≤ v' - 1)
          exact ⟨by omega, fun _ => by omega⟩
        · exact all i hi
      · have c2 : x' = g.value := c2
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rcases min_choice g.lo (v - 1) with q | q <;> simp only [q]
          exacts [Or.inl g1, Or.inr m]
        · rcases max_choice g.hi (v' - 1) with q | q <;> simp only [q]
          exacts [Or.inl g2, Or.inr m']
        · rcases min_choice g.lo (v - 1) with q | q <;> simp only [q] <;> omega
        · rcases max_choice g.hi (v' - 1) with q | q <;> simp only [q] <;> omega
        · rintro i (hi | hi)
          · have := g5 i hi; exact ⟨this.1, fun h => by have := this.2 h; simp only; omega⟩
          · have := all i hi; simp only; exact ⟨by omega, fun h => by have := this.2 (by omega); omega⟩
      · have c1 : ¬ g.value < x' := c1
        have c2 : ¬ x' = g.value := c2
        refine ⟨Or.inl g1, Or.inl g2, g3, g4, ?_⟩
        rintro i (hi | hi)
        · exact g5 i hi
        · have := all i hi; exact ⟨by omega, fun h => by omega⟩
  have base0 := step base {p.2} ⟨D p.2, p.2, p.2⟩ a b (fun v hv => (h.held v ((h.mem v).2 (Or.inl hv))).1)
    ⟨rfl, rfl, top, top, fun i hi => by cases hi; exact ⟨top.le, fun _ => ⟨le_rfl, le_rfl⟩⟩⟩ ha hb
  obtain ⟨g1, g2, g3, g4, g5⟩ := step news _ _ a' b' (fun v hv => (h.held v ((h.mem v).2 (Or.inr hv))).1) base0 ha' hb'
  clear step base0
  generalize merge (merge ⟨D p.2, p.2, p.2⟩ a b) a' b' = g at *
  have low : ∀ i ∈ ({p.2} ∪ {i | (i + 1) ∈ base ∧ i + 1 ≤ p.2} ∪ {i | (i + 1) ∈ news ∧ i + 1 ≤ p.2} : Set ℤ), (∀ x ∈ w.a, x ≤ i) ∧ i ≤ p.2 := by
    have aux : ∀ i, i + 1 ∈ V → i + 1 ≤ p.2 → (∀ x ∈ w.a, x ≤ i) ∧ i ≤ p.2 := fun i hi hp =>
      ⟨fun x hx => by have := (h.held _ hi).1.1 x hx; omega, by omega⟩
    rintro i ((hi | hi) | hi)
    · cases hi; exact ⟨fun x hx => (pw.1 x hx).le, le_rfl⟩
    · exact aux i ((h.mem _).2 (Or.inl hi.1)) hi.2
    · exact aux i ((h.mem _).2 (Or.inr hi.1)) hi.2
  -- every threshold is covered by one that is just below a row value, or by `p.2`
  have cover : ∀ i, i ≤ p.2 → ∃ i' ∈ ({p.2} ∪ {i | (i + 1) ∈ base ∧ i + 1 ≤ p.2} ∪ {i | (i + 1) ∈ news ∧ i + 1 ≤ p.2} : Set ℤ),
      i ≤ i' ∧ entry D Z l i p ≤ entry D Z l i' p ∧ ∀ v ∈ V, i < v → i' < v := by
    intro i hi
    rcases hi.eq_or_lt with rfl | hi
    · exact ⟨_, Or.inl (Or.inl rfl), le_rfl, le_rfl, fun _ _ h => h⟩
    · have ne : (V.filter fun v => i < v).Nonempty := ⟨p.2, Finset.mem_filter.2 ⟨pV, hi⟩⟩
      obtain ⟨m1, m2⟩ := Finset.mem_filter.1 (Finset.min'_mem _ ne)
      have m3 : ∀ v ∈ V, i < v → (V.filter fun v => i < v).min' ne ≤ v := fun v hv iv => Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hv, iv⟩)
      generalize (V.filter fun v => i < v).min' ne = v at *
      refine ⟨v - 1, ?_, by omega, hR V D Z l i v p h.prof (h.rowsAt hp) m2 (m3 _ pV hi) m3, fun u hu iu => by have := m3 u hu iu; omega⟩
      rcases (h.mem v).1 m1 with q | q
      · exact Or.inl (Or.inr ⟨by simpa using q, by simpa using m3 _ pV hi⟩)
      · exact Or.inr ⟨by simpa using q, by simpa using m3 _ pV hi⟩
  have best : ∀ i, i ≤ p.2 → entry D Z l i p ≤ g.value := fun i hi => by
    obtain ⟨i', m, -, a, -⟩ := cover i hi
    exact a.trans (g5 i' m).1
  refine ⟨⟨low _ g1, fun i' _ hi => by rw [g3]; exact best i' hi⟩, ⟨low _ g2, fun i' _ hi => by rw [g4]; exact best i' hi⟩, g3, ?_⟩
  rintro i ⟨⟨-, hi⟩, hw⟩
  obtain ⟨i', m, ii, a, b⟩ := cover i hi
  have h1 := (g5 i' m).1
  have h2 := hw g.lo (low _ g1).1 (low _ g1).2
  have h3 := (g5 i' m).2 (by omega)
  exact ⟨by omega, fun v hv iv => by have := b v hv iv; omega⟩

/-! ### The weight -/

/-- Price of a weight. -/
def cW (PL PT : Price) (n κ : ℕ) : ℕ := 4 * PT.unit (2 * n + 1) (cF PL n κ) + κ + 1

theorem weight_ok (hT : TreeGood E einv PT) (hR : RowsStmt) (h : Scene n l r w V D Z ps base news)
    (hf : Sees O einv PL n l r w D Z ps base news f) (hd : Reads D d κ) (e : ps[t]? = some p) :
    Ends w.a V D Z l p (weight O E d f t).val ∧ (weight O E d f t).cost ≤ cW PL PT n κ := by
  have ht := (List.getElem?_eq_some_iff.1 e).1
  have rd : ∀ rows : List ℤ, (∀ v ∈ rows, v ∈ V) → ReadsM (firstM D Z l ps) (firstE O d f.legs f.ps) rows {(t : ℤ)} (cF PL n κ) := by
    rintro rows hr v hv j rfl
    exact firstE_ok hf.legs hf.arr (fun p hp => (h.piv p hp).2.1) hd (h.held v (hr v hv)).1 (Int.natCast_nonneg _) (by exact_mod_cast ht)
  have old := (hT.2 (2 * n + 1) (cF PL n κ) (firstM D Z l ps) base h.baseLen).2 (firstE O d f.legs f.ps) f.t1 t
  have new := (hT.2 (2 * n + 1) (cF PL n κ) (firstM D Z l ps) news h.newsLen).2 (firstE O d f.legs f.ps) f.n1 t
  have rb := rd base fun v hv => (h.mem v).2 (Or.inl hv)
  have rn := rd news fun v hv => (h.mem v).2 (Or.inr hv)
  have a := old false hf.old rb
  have b := old true hf.old rb
  have a' := new false hf.new rn
  have b' := new true hf.new rn
  have c := hd p.2
  simp only [weight, at_arr hf.arr, e, val_bind, cost_bind, cost_tick, val_pure, cost_pure, cW, c.1]
  exact ⟨extreme_ends hR h e a.1 b.1 a'.1 b'.1, by omega⟩

end DynLIS.CubeOuter.O3
