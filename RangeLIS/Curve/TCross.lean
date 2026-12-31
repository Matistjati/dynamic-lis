import RangeLIS.Curve.TTriangle

/-!
# T1: `k` events are `k` masks; a crossing with a direct oracle

**Paper:** `lem:static-index`.

* **`lossMasks`**: "the zero extension beyond feasibility is still a sum of `k` signed masks".
* **`transferCrossing`**: the transfer of a slab on `X × Z`, `max X ≤ min Z`, is a `Crossing`.
* `runs_chain`, `starts_iff`: `runs` finds exactly the places where a monotone function steps.
* `Crossing.row`, `Crossing.same`: "A pair of adjacent rows tied there stays tied on `Z`, by increasing differences and inclusion"; the other rows drop by at most one.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps WaveLIS
open RangeLIS.BelowHalf.Meet (Mat Shape Rising Edit)
open RangeLIS.BelowHalf.Ord (gridMat gridMask gridMat_raised gridMat_box gridMask_ok column_nw)
open RangeLIS.BelowHalf.Store (Splits runs Mono)
open DynLIS.CubeBlock.K3 (last last_iff last_range Down)

/-! ### Events -/

theorem trans_edit {Z : List Point} (hZ : Sorted Z) {a b : ℤ} (hab : a ≤ b) (z : Point) (d e : ℤ) :
    Edit (full d e d e) (trans (Z.erase z) a b) (trans Z a b) (gridMask Z z (fun x => d ≤ x ∧ x ≤ e) (fun j => d ≤ j ∧ j ≤ e) (fun x => (a, x)) fun j => (b, j)) := by
  have r := gridMat_raised (I := fun x => d ≤ x ∧ x ≤ e) (J := fun j => d ≤ j ∧ j ≤ e) (s := fun x => (a, x)) (t := fun j => (b, j)) hZ z
  refine ⟨fun x p h => feas_full.2 h.1, fun s t j k x p h1 h2 h3 h4 h5 h6 => gridMat_box hZ z (between _ _) (between _ _) (column_nw a _) (column_nw b _) h1 h2 h3 h4 h5 h6, fun x j h => ?_, fun x j f h => ?_⟩
  · have o := gridMask_ok hZ h
    have q : x ≤ j := o.2.2
    unfold trans; rw [if_pos q, if_pos q]
    exact ((r x j).2 o).1 h
  · unfold trans
    by_cases q : x ≤ j
    · rw [if_pos q, if_pos q]
      exact ((r x j).2 ⟨feas_full.1 f, hab, q⟩).2 h
    · rw [if_neg q, if_neg q]

/-- **The change after `c` events, with the zeros, is a sum of `c` signed masks.** -/
theorem lossMasks : LossMasks := by
  intro c Z Z' a b d e hab h
  induction h with
  | refl h1 h2 => exact .zero fun p j _ => sub_self _
  | gone z h ih => exact .step ih (OneStep.sub ⟨_, .inr (trans_edit h.good.1 hab z d e)⟩)
  | came z h h1 h2 e' ih => subst e'; exact .step ih (OneStep.sub ⟨_, .inl (trans_edit h1 hab z d e)⟩)

/-! ### The transfer on a crossing -/

theorem transferCrossing : TransferCrossing := by
  intro Z a b x₀ x₁ z₀ z₁ V hZ hd hab h0 h1 h2 hV
  have val : ∀ x z, x ≤ x₁ → z₀ ≤ z → trans Z a b x z = score Z (a, x) (b, z) := fun x z h h' => if_pos (by omega)
  refine ⟨⟨h0, h2⟩, fun s t j k hs hst f hjk hk => ?_, fun x z _ g2 g3 _ => ?_, fun x z _ g2 g3 _ => ?_, ?_, ?_⟩
  · have f := feas_full.1 f
    simp only [full] at hk
    rw [val s k (by omega) (by omega), val t j (by omega) (by omega), val s j (by omega) (by omega), val t k (by omega) (by omega)]
    exact (grid_monge hZ (⟨le_rfl, hst⟩ : NW (a, s) (a, t)) (⟨le_rfl, hjk⟩ : NW (b, j) (b, k)) (⟨hab, by dsimp only; omega⟩ : ((a, s) : Point) ≤ (b, k)) (⟨hab, by dsimp only; omega⟩ : ((a, t) : Point) ≤ (b, j))).2.2
  · have := trans_near (a := a) (b := b) hZ hd (x := x + 1) (z := z) (by omega)
    rwa [add_sub_cancel_right] at this
  · rw [val x z g2 g3, val x (z + 1) g2 (by omega)]
    exact ⟨score_up hZ ⟨hab, by dsimp only; omega⟩ ⟨le_rfl, by dsimp only; omega⟩, by have := up_near hZ hd b (show z ≤ z + 1 by omega) (a, x); linarith⟩
  · rw [val x₁ z₀ le_rfl le_rfl]; exact score_pos _ _ _
  · rw [val x₀ z₁ h0 h2]; exact hV

/-! ### The steps of a monotone function -/

theorem runs_chain {g : ℤ → Steps ℤ} {hi : ℤ} : ∀ (k : ℕ) (l : ℤ), (hi + 1 - l).toNat ≤ k → Mono (fun i => (g i).val) l hi →
    (runs g hi l).val.IsChain (fun a b => a.2.2 ≠ b.2.2) ∧ ∀ r ∈ (runs g hi l).val.head?, r.2.2 = (g l).val ∧ l ≤ hi := by
  intro k
  induction k with
  | zero =>
    intro l hk _
    rw [runs]
    have h : ¬ l ≤ hi := by omega
    simp [h]
  | succ k ih =>
    intro l hk hg
    by_cases h : l ≤ hi
    swap
    · rw [runs]; simp [h]
    have down : Down l hi fun i => do let w ← g i; return decide (w = (g l).val) := fun i j a b c d => by
      simp only [val_bind, val_pure, decide_eq_true_eq] at d ⊢
      rcases hg with hg | hg
      · exact le_antisymm ((hg i j a b c).trans d.le) (hg l i le_rfl a (b.trans c))
      · exact le_antisymm (hg l i le_rfl a (b.trans c)) (d.ge.trans (hg i j a b c))
    have key := fun i a b => last_iff down (i := i) a b
    have rng := last_range (fun i => do let w ← g i; return decide (w = (g l).val)) (show l ≤ hi + 1 by omega)
    simp only [val_bind, val_pure, decide_eq_true_eq] at key
    rw [runs]
    simp only [h, ↓reduceDIte, val_bind, val_pure]
    generalize (last l hi fun i => do let w ← g i; return decide (w = (g l).val)) = e at key rng
    have he : l ≤ e.val := (key l le_rfl h).1 rfl
    rw [max_eq_right he]
    obtain ⟨s1, s2⟩ := ih (e.val + 1) (by omega) (by
      rcases hg with hg | hg
      · exact Or.inl fun i j a b c => hg i j (by omega) b c
      · exact Or.inr fun i j a b c => hg i j (by omega) b c)
    refine ⟨List.isChain_cons.2 ⟨fun r hr => ?_, s1⟩, fun r hr => ?_⟩
    · obtain ⟨r1, r2⟩ := s2 r hr
      rw [r1]
      intro hc
      have := (key (e.val + 1) (by omega) r2).1 hc.symm
      omega
    · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr
      subst hr; exact ⟨rfl, trivial⟩

/-- The pieces begin where the function steps, and at the first place. -/
theorem starts_iff {g : ℤ → ℤ} {hi : ℤ} : ∀ {R : List Piece} {l : ℤ}, Splits g hi l R → R.IsChain (fun a b => a.2.2 ≠ b.2.2) →
    ((R.map Prod.fst).Pairwise (· < ·) ∧ (∀ x ∈ R.map Prod.fst, l ≤ x ∧ x ≤ hi)) ∧ ∀ x, x ∈ R.map Prod.fst ↔ (l ≤ x ∧ x ≤ hi) ∧ (x = l ∨ g x ≠ g (x - 1))
  | [], l, H, _ => by simp only [Splits] at H; simp; omega
  | r :: R, l, ⟨h1, h2, h3⟩, hc => by
    obtain ⟨c1, c2⟩ := List.isChain_cons.1 hc
    obtain ⟨⟨a1, a2⟩, a3⟩ := starts_iff h3 c2
    refine ⟨⟨?_, ?_⟩, fun x => ?_⟩
    · rw [List.map_cons, List.pairwise_cons]
      exact ⟨fun y hy => by have := (a2 y hy).1; omega, a1⟩
    · rw [List.map_cons]
      refine List.forall_mem_cons.2 ⟨by omega, fun y hy => by have := a2 y hy; omega⟩
    · rw [List.map_cons, List.mem_cons, a3 x]
      by_cases hx : l ≤ x ∧ x ≤ r.2.1
      · constructor
        · rintro (h | h)
          · exact ⟨by omega, Or.inl (by omega)⟩
          · omega
        · rintro ⟨_, h | h⟩
          · exact Or.inl (by omega)
          · by_cases e : x = l
            · exact Or.inl (by omega)
            · exact absurd ((h2 x hx.1 hx.2).trans (h2 (x - 1) (by omega) (by omega)).symm) h
      · by_cases e : x = r.2.1 + 1
        · constructor
          · rintro (h | ⟨h, _⟩)
            · omega
            · refine ⟨by omega, Or.inr ?_⟩
              cases R with
              | nil => simp only [Splits] at h3; omega
              | cons q R =>
                have := c1 q (by simp)
                have e1 := h2 (x - 1) (by omega) (by omega)
                have e2 := h3.2.1 x (by omega) (by have := h3.1; omega)
                rw [e1, e2]; exact fun h => this h.symm
          · rintro ⟨h, _⟩; exact Or.inr ⟨by omega, Or.inl e⟩
        · constructor
          · rintro (h | ⟨h, h' | h'⟩)
            · omega
            · omega
            · exact ⟨by omega, Or.inr h'⟩
          · rintro ⟨h, h' | h'⟩
            · omega
            · exact Or.inr ⟨by omega, Or.inr h'⟩

/-! ### The rows of a crossing -/

variable {T : Mat} {x₀ x₁ z₀ z₁ : ℤ} {V : ℕ}

theorem Crossing.anti (h : Crossing T x₀ x₁ z₀ z₁ V) {x z : ℤ} (h1 : x₀ ≤ x) (hz : z₀ ≤ z ∧ z ≤ z₁) {x' : ℤ} (h2 : x ≤ x') : x' ≤ x₁ → T x' z ≤ T x z := by
  induction x', h2 using Int.leInduction with
  | base => exact fun _ => le_rfl
  | succ y hy ih => exact fun h3 => (h.down y z (by omega) (by omega) hz.1 hz.2).1.trans (ih (by omega))

theorem Crossing.mono (h : Crossing T x₀ x₁ z₀ z₁ V) {x z : ℤ} (hx : x₀ ≤ x ∧ x ≤ x₁) (h1 : z₀ ≤ z) {z' : ℤ} (h2 : z ≤ z') : z' ≤ z₁ → T x z ≤ T x z' := by
  induction z', h2 using Int.leInduction with
  | base => exact fun _ => le_rfl
  | succ y hy ih => exact fun h3 => (ih (by omega)).trans (h.up x y hx.1 hx.2 (by omega) (by omega)).1

/-- All values are in `0 … V`. -/
theorem Crossing.range (h : Crossing T x₀ x₁ z₀ z₁ V) {x z : ℤ} (hx : x₀ ≤ x ∧ x ≤ x₁) (hz : z₀ ≤ z ∧ z ≤ z₁) : T x z ∈ Finset.Icc 0 (V : ℤ) := by
  have h1 := h.anti hx.1 ⟨le_rfl, h.some.2⟩ hx.2 le_rfl
  have h2 := h.mono hx le_rfl hz.1 hz.2
  have h3 := h.anti le_rfl hz hx.1 hx.2
  have h4 := h.mono (x := x₀) ⟨le_rfl, h.some.1⟩ hz.1 hz.2 le_rfl
  have := h.pos; have := h.top
  exact Finset.mem_Icc.2 ⟨by omega, by omega⟩

theorem Crossing.monge (h : Crossing T x₀ x₁ z₀ z₁ V) {x z z' : ℤ} (h1 : x₀ < x) (h2 : x ≤ x₁) (h3 : z₀ ≤ z) (h4 : z ≤ z') (h5 : z' ≤ z₁) : T (x - 1) z' + T x z ≤ T (x - 1) z + T x z' :=
  h.rises (x - 1) x z z' ⟨by show x₀ ≤ x - 1; omega, by show x - 1 < x₁ + 1; omega⟩ (by omega) (feas_full.2 ⟨by omega, by omega⟩) h4 (by show z' < z₁ + 1; omega)

theorem Crossing.near (h : Crossing T x₀ x₁ z₀ z₁ V) {x z : ℤ} (h1 : x₀ < x) (h2 : x ≤ x₁) (h3 : z₀ ≤ z ∧ z ≤ z₁) : T x z ≤ T (x - 1) z ∧ T (x - 1) z ≤ T x z + 1 := by
  have := h.down (x - 1) z (by omega) (by omega) h3.1 h3.2
  rwa [sub_add_cancel] at this

/-- "A pair of adjacent rows tied there stays tied on `Z`." -/
theorem Crossing.same (h : Crossing T x₀ x₁ z₀ z₁ V) {x : ℤ} (h1 : x₀ < x) (h2 : x ≤ x₁) (e : T x z₀ = T (x - 1) z₀) {z : ℤ} (h3 : z₀ ≤ z) (h4 : z ≤ z₁) : T x z = T (x - 1) z := by
  have := h.monge h1 h2 le_rfl h3 h4; have := (h.near h1 h2 ⟨h3, h4⟩).1; omega

theorem Crossing.row (h : Crossing T x₀ x₁ z₀ z₁ V) {read : Entry} {κ : ℕ} (hr : read.Reads (full x₀ x₁ z₀ z₁) T κ) {x : ℤ} (h1 : x₀ < x) (h2 : x ≤ x₁) (e : T x z₀ ≠ T (x - 1) z₀) :
    DropRow T read z₀ z₁ κ z₀ x where
  rng := ⟨le_rfl, h.some.2⟩
  before z a c := by omega
  one z a c := h.near h1 h2 ⟨a, c⟩
  down z z' a c c' l := by have := h.monge h1 h2 a c c'; omega
  first := lt_of_le_of_ne (h.near h1 h2 ⟨le_rfl, h.some.2⟩).1 e
  read z a c := ⟨hr _ _ (feas_full.2 ⟨by omega, a, c⟩), hr _ _ (feas_full.2 ⟨by omega, a, c⟩)⟩

end RangeLIS.Curve
