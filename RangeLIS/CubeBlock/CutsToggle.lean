module

public import RangeLIS.CubeBlock.CutsBasic

/-!
# One new point in a strip: `ToggleStmt`

**Proved here:** `toggleStmt : UnitStmt → ToggleStmt`.

* *Values.* Removing a point from the grid removes it from the strip; `score_erase_unit` and `changed_dom` do the rest (`toggle_value`).
* *Rows and columns.* The vertices of `Q` that see `z` are those with numbers `α … β`, for some `−X < α ≤ β < Y` (`stretch`, `col_box`). So the column
  edges at the box are `α − 1 … β`. The sum of the density over them, in one row, telescopes to entries in the columns `α − 1` and `β + 1`,
  where the point changes nothing. The density is 0 or 1 (`UnitStmt`), so there is a cell before if and only if there is one after. Rows alike.
* *Count.* The sum over the whole box telescopes to its four corners. The cut `P` enters the box going west and leaves it going up, and `Q`
  the other way round. So two corners are scores, at most the height of the strip, and two are incomparable with excess 1: `2h + 2` in all.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS CubeOuter
open DirectLIS (Grid)

namespace K2

variable {X Y : ℤ} {P Q : ℤ → ℤ} {Z Z' : Grid} {z : Point}

/-! ### Values -/

theorem between_erase (P Q : ℤ → ℤ) (Z : Grid) (z : Point) : between P Q (Z.erase z) = (between P Q Z).erase z :=
  List.erase_filter.symm

theorem toggle_value (h : Sorted Z) (P Q : ℤ → ℤ) (z : Point) (s t : ℤ) :
    (mat P Q Z s t = mat P Q (Z.erase z) s t ∨ mat P Q Z s t = mat P Q (Z.erase z) s t + 1) ∧
      (mat P Q Z s t ≠ mat P Q (Z.erase z) s t → Dom (vertex P s) z ∧ z ≤ vertex Q t) := by
  have hB := between_sorted h P Q
  unfold mat ext
  rw [between_erase]
  split
  · have a := score_erase_le hB z (vertex P s) (vertex Q t)
    have b := score_erase_unit hB z (vertex P s) (vertex Q t)
    exact ⟨by omega, fun ne => changed_dom hB (lt_of_le_of_ne a ne.symm)⟩
  · exact ⟨Or.inl rfl, fun ne => absurd rfl ne⟩

/-! ### The box -/

/-- A convex set of integers strictly inside `[L, U]` is an interval. -/
theorem stretch {p : ℤ → Prop} {L U m : ℤ} (hL : ¬ p L) (hU : ¬ p U) (hm : p m) (lm : L ≤ m) (mu : m ≤ U)
    (conv : ∀ s k t, L ≤ s → s ≤ k → k ≤ t → t ≤ U → p s → p t → p k) :
    ∃ α β, L < α ∧ α ≤ β ∧ β < U ∧ ∀ t, L ≤ t → t ≤ U → (p t ↔ α ≤ t ∧ t ≤ β) := by
  classical
  let S := (Finset.Icc L U).filter p
  have mem : ∀ t, t ∈ S ↔ (L ≤ t ∧ t ≤ U) ∧ p t := fun t => by simp [S]
  have ne : S.Nonempty := ⟨m, (mem m).mpr ⟨⟨lm, mu⟩, hm⟩⟩
  have a := (mem _).mp (S.min'_mem ne)
  have b := (mem _).mp (S.max'_mem ne)
  refine ⟨S.min' ne, S.max' ne, lt_of_le_of_ne a.1.1 fun e => hL (e ▸ a.2), S.min'_le _ (S.max'_mem ne),
    lt_of_le_of_ne b.1.2 fun e => hU (e ▸ b.2), fun t lt tu => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := (mem t).mpr ⟨⟨lt, tu⟩, h⟩
    exact ⟨S.min'_le _ this, S.le_max' _ this⟩
  · exact conv _ t _ a.1.1 h.1 h.2 b.1.2 a.2 b.2

/-- The rows that see `z`: `P` comes in by a step west at the position of `z`, and leaves by a step up to its key. -/
theorem row_box (hP : IsCut X Y P) (hz : 1 ≤ z.1 ∧ z.1 ≤ X ∧ 1 ≤ z.2 ∧ z.2 ≤ Y) (past : Past P z) :
    ∃ α β, -X < α ∧ α ≤ β ∧ β < Y ∧ (∀ s, IsV X Y s → (Dom (vertex P s) z ↔ α ≤ s ∧ s ≤ β)) ∧
      P (α - 1) = z.1 ∧ P (α - 1) + (α - 1) < z.2 ∧ P (β + 1) < z.1 ∧ P (β + 1) + (β + 1) = z.2 := by
  have h₁ := hP.first
  have h₂ := hP.last
  unfold Past at past
  obtain ⟨α, β, a, ab, b, iff⟩ := stretch (p := fun s => P s < z.1 ∧ P s + s < z.2) (L := -X) (U := Y) (m := z.2 - z.1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (fun s k t ls sk kt tu hs ht => by
      have := cut_mono hP ls sk (by omega)
      have := cut_mono hP (s := k) (t := t) (by omega) kt tu
      omega)
  refine ⟨α, β, a, ab, b, fun s hs => iff s hs.1 hs.2, ?_⟩
  have i₁ := (iff α (by omega) (by omega)).mpr ⟨le_rfl, ab⟩
  have i₂ := (iff β (by omega) (by omega)).mpr ⟨ab, le_rfl⟩
  have o₁ := (iff (α - 1) (by omega) (by omega)).not.mpr (by omega)
  have o₂ := (iff (β + 1) (by omega) (by omega)).not.mpr (by omega)
  have s₁ := hP.step (α - 1) (by omega) (by omega)
  have s₂ := hP.step β (by omega) (by omega)
  rw [sub_add_cancel] at s₁
  omega

/-- The columns that see `z`: `Q` comes in by a step up to the key of `z`, and leaves by a step west at its position. -/
theorem col_box (hQ : IsCut X Y Q) (hz : 1 ≤ z.1 ∧ z.1 ≤ X ∧ 1 ≤ z.2 ∧ z.2 ≤ Y) (past : ¬ Past Q z) :
    ∃ α β, -X < α ∧ α ≤ β ∧ β < Y ∧ (∀ t, IsV X Y t → (z ≤ vertex Q t ↔ α ≤ t ∧ t ≤ β)) ∧
      z.1 ≤ Q (α - 1) ∧ Q (α - 1) + (α - 1) = z.2 - 1 ∧ Q (β + 1) = z.1 - 1 ∧ z.2 ≤ Q (β + 1) + (β + 1) := by
  have h₁ := hQ.first
  have h₂ := hQ.last
  unfold Past at past
  obtain ⟨α, β, a, ab, b, iff⟩ := stretch (p := fun s => z.1 ≤ Q s ∧ z.2 ≤ Q s + s) (L := -X) (U := Y) (m := z.2 - z.1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (fun s k t ls sk kt tu hs ht => by
      have := cut_mono hQ ls sk (by omega)
      have := cut_mono hQ (s := k) (t := t) (by omega) kt tu
      omega)
  refine ⟨α, β, a, ab, b, fun s hs => iff s hs.1 hs.2, ?_⟩
  have i₁ := (iff α (by omega) (by omega)).mpr ⟨le_rfl, ab⟩
  have i₂ := (iff β (by omega) (by omega)).mpr ⟨ab, le_rfl⟩
  have o₁ := (iff (α - 1) (by omega) (by omega)).not.mpr (by omega)
  have o₂ := (iff (β + 1) (by omega) (by omega)).not.mpr (by omega)
  have s₁ := hQ.step (α - 1) (by omega) (by omega)
  have s₂ := hQ.step β (by omega) (by omega)
  rw [sub_add_cancel] at s₁
  omega

/-! ### Sums of the density -/

theorem sum_step (f F : ℤ → ℤ) (h : ∀ c, f c = F (c + 1) - F c) {a b : ℤ} (ab : a ≤ b) : ∑ c ∈ Finset.Ico a b, f c = F b - F a := by
  induction b, ab using Int.leInduction with
  | base => simp
  | succ b ab ih =>
    have e : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by ext c; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [e, Finset.sum_insert (by simp), ih, h]
    omega

theorem row_sum (m : ℤ → ℤ → ℤ) (e : ℤ) {a b : ℤ} (ab : a ≤ b) :
    ∑ c ∈ Finset.Ico a b, raw m e c = (m (e + 1) b - m e b) - (m (e + 1) a - m e a) :=
  sum_step _ (fun c => m (e + 1) c - m e c) (fun c => by unfold raw; omega) ab

theorem col_sum (m : ℤ → ℤ → ℤ) (c : ℤ) {a b : ℤ} (ab : a ≤ b) :
    ∑ e ∈ Finset.Ico a b, raw m e c = (m b (c + 1) - m b c) - (m a (c + 1) - m a c) :=
  sum_step _ (fun e => m e (c + 1) - m e c) (fun e => by unfold raw; omega) ab

theorem box_sum (m : ℤ → ℤ → ℤ) {a b c d : ℤ} (ab : a ≤ b) (cd : c ≤ d) :
    ∑ e ∈ Finset.Ico a b, ∑ k ∈ Finset.Ico c d, raw m e k = (m b d - m b c) - (m a d - m a c) := by
  rw [Finset.sum_congr rfl fun e _ => row_sum m e cd]
  exact sum_step _ (fun e => m e d - m e c) (fun e => by omega) ab

/-- Among zeros and ones, the sum tells whether there is a one. -/
theorem one_iff {S : Finset ℤ} {f : ℤ → ℤ} (h : ∀ i ∈ S, f i = 0 ∨ f i = 1) : (∃ i ∈ S, f i = 1) ↔ 0 < ∑ i ∈ S, f i := by
  rw [Finset.sum_pos_iff_of_nonneg fun i hi => by have := h i hi; omega]
  exact exists_congr fun i => and_congr_right fun hi => by have := h i hi; omega

theorem same_ones {S : Finset ℤ} {f g : ℤ → ℤ} (hf : ∀ i ∈ S, f i = 0 ∨ f i = 1) (hg : ∀ i ∈ S, g i = 0 ∨ g i = 1)
    (e : ∑ i ∈ S, f i = ∑ i ∈ S, g i) : (∃ i ∈ S, f i = 1) ↔ ∃ i ∈ S, g i = 1 := by
  rw [one_iff hf, one_iff hg, e]

/-- At most as many rows have a one as the ones sum up to. -/
theorem card_le_sum {E R S : Finset ℤ} {f : ℤ → ℤ → ℤ} (h : ∀ e ∈ R, ∀ c ∈ S, f e c = 0 ∨ f e c = 1) (sub : E ⊆ R)
    (one : ∀ e ∈ E, ∃ c ∈ S, f e c = 1) : (E.card : ℤ) ≤ ∑ e ∈ R, ∑ c ∈ S, f e c := by
  have nn : ∀ e ∈ R, 0 ≤ ∑ c ∈ S, f e c := fun e he => Finset.sum_nonneg fun c hc => by have := h e he c hc; omega
  calc (E.card : ℤ) = ∑ _e ∈ E, 1 := by simp
    _ ≤ ∑ e ∈ E, ∑ c ∈ S, f e c := Finset.sum_le_sum fun e he => (one_iff (h e (sub he))).mp (one e he)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub fun e he _ => nn e he

/-! ### The corners -/

/-- An entry is at most the height of the strip. -/
theorem mat_le_height (P Q : ℤ → ℤ) (Z : Grid) {s t : ℤ} (h : vertex P s ≤ vertex Q t) :
    mat P Q Z s t ≤ lis ((between P Q Z).map Prod.snd) := by
  rw [mat_of_le h]
  exact Int.ofNat_le.mpr (lis_mono (List.filter_sublist.map Prod.snd))

end K2

open K2

theorem toggleStmt (unit : UnitStmt) : ToggleStmt := by
  intro X Y P Q Z Z' z hZ' mem eq hP hQ hPQ past npast m m'
  subst eq
  have hZ : InGrid X Y (Z'.erase z) := ⟨sorted_erase hZ'.sorted z, hZ'.keys.sublist (List.erase_sublist.map _),
    fun y hy => hZ'.box y (List.erase_subset hy)⟩
  have val := toggle_value hZ'.sorted P Q z
  have u := (unit X Y P Q _ hZ hP hQ hPQ).1
  have u' := (unit X Y P Q _ hZ' hP hQ hPQ).1
  obtain ⟨α, β, a₁, a₂, a₃, rows, a₄, a₅, a₆, a₇⟩ := row_box hP (hZ'.box z mem) past
  obtain ⟨γ, δ, b₁, b₂, b₃, cols, b₄, b₅, b₆, b₇⟩ := col_box hQ (hZ'.box z mem) npast
  have row : ∀ e, IsE X Y e ∧ RowAt P z e ↔ e ∈ Finset.Ico (α - 1) (β + 1) := by
    intro e
    rw [Finset.mem_Ico]
    unfold IsE RowAt
    constructor
    · rintro ⟨he, h⟩
      rw [rows e ⟨by omega, by omega⟩, rows (e + 1) ⟨by omega, by omega⟩] at h
      omega
    · intro he
      rw [rows e ⟨by omega, by omega⟩, rows (e + 1) ⟨by omega, by omega⟩]
      omega
  have col : ∀ c, IsE X Y c ∧ ColAt Q z c ↔ c ∈ Finset.Ico (γ - 1) (δ + 1) := by
    intro c
    rw [Finset.mem_Ico]
    unfold IsE ColAt
    constructor
    · rintro ⟨hc, h⟩
      rw [cols c ⟨by omega, by omega⟩, cols (c + 1) ⟨by omega, by omega⟩] at h
      omega
    · intro hc
      rw [cols c ⟨by omega, by omega⟩, cols (c + 1) ⟨by omega, by omega⟩]
      omega
  -- outside the box nothing changes
  have offRow : ∀ s t, IsV X Y s → ¬ (α ≤ s ∧ s ≤ β) → m' s t = m s t := fun s t hs no =>
    by_contra fun ne => no ((rows s hs).mp ((val s t).2 ne).1)
  have offCol : ∀ s t, IsV X Y t → ¬ (γ ≤ t ∧ t ≤ δ) → m' s t = m s t := fun s t ht no =>
    by_contra fun ne => no ((cols t ht).mp ((val s t).2 ne).2)
  refine ⟨fun s t _ _ => val s t, fun e he _ => ?_, fun c hc _ => ?_, fun E hE => ?_⟩
  · simp only [← and_assoc, col]
    refine same_ones (fun c hc => u e c he ((col c).mpr hc).1) (fun c hc => u' e c he ((col c).mpr hc).1) ?_
    rw [row_sum _ _ (by omega), row_sum _ _ (by omega)]
    change _ = (m' _ _ - m' _ _) - (m' _ _ - m' _ _)
    rw [offCol _ (δ + 1) ⟨by omega, by omega⟩ (by omega), offCol _ (δ + 1) ⟨by omega, by omega⟩ (by omega),
      offCol _ (γ - 1) ⟨by omega, by omega⟩ (by omega), offCol _ (γ - 1) ⟨by omega, by omega⟩ (by omega)]
  · simp only [← and_assoc, row]
    refine same_ones (fun e he => u e c ((row e).mpr he).1 hc) (fun e he => u' e c ((row e).mpr he).1 hc) ?_
    rw [col_sum _ _ (by omega), col_sum _ _ (by omega)]
    change _ = (m' _ _ - m' _ _) - (m' _ _ - m' _ _)
    rw [offRow (β + 1) _ ⟨by omega, by omega⟩ (by omega), offRow (β + 1) _ ⟨by omega, by omega⟩ (by omega),
      offRow (α - 1) _ ⟨by omega, by omega⟩ (by omega), offRow (α - 1) _ ⟨by omega, by omega⟩ (by omega)]
  · have count := card_le_sum (E := E) (f := raw m') (fun e he c hc => u' e c ((row e).mpr he).1 ((col c).mpr hc).1)
      (fun e he => (row e).mp ⟨(hE e he).1, (hE e he).2.1⟩)
      (fun e he => by
        obtain ⟨c, hc, at', one⟩ := (hE e he).2.2
        exact ⟨c, (col c).mp ⟨hc, at'⟩, one⟩)
    rw [box_sum _ (by omega) (by omega)] at count
    have c₁ : m' (β + 1) (δ + 1) ≤ _ := mat_le_height P Q Z' (by rw [Prod.le_def]; simp only [vertex]; omega)
    have c₂ : m' (α - 1) (γ - 1) ≤ _ := mat_le_height P Q Z' (by rw [Prod.le_def]; simp only [vertex]; omega)
    have c₃ : m' (β + 1) (γ - 1) = -1 := by
      change ext _ _ _ = _
      unfold ext
      rw [ite_eq_right (by rw [Prod.le_def]; simp only [vertex]; omega)]
      simp only [vertex]
      omega
    have c₄ : m' (α - 1) (δ + 1) = -1 := by
      change ext _ _ _ = _
      unfold ext
      rw [ite_eq_right (by rw [Prod.le_def]; simp only [vertex]; omega)]
      simp only [vertex]
      omega
    omega

end DynLIS.CubeBlock
