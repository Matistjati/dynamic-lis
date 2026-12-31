import RangeLIS.Curve.OPhys

/-!
# O1, first part: the divider `q` and the artificial inputs `Q`

**Paper:** `lem:artificial`, `lem:family`.

`art q i x = min(0, q(i) - q(x))` (paper 2, `FArt.lean`), for any `q` that does not increase.

| text | here |
|---|---|
| "`Q_s` has increasing differences" | `art_rising` |
| "When `q(i) = q(i-1) - 1`, the input loses one exactly at `x ≤ i-1`" | `art_drop` |
| (18): a change `σ` of `q` on `[l,r] ⊆ [a,μ-1]` gives `σ 1{l ≤ i ≤ r, x < l} - σ 1{i > r, l ≤ x ≤ r}` | `art_change`, for `σ = 1`; `σ = -1` is the same with the two dividers exchanged |
| "after the positive rectangle the intermediate input is the pointwise maximum of the two inputs. Through name `r` it uses `Q⁺`. From `r+1` on it uses `Q⁻`" | `blend`, `blend_max` |
| "`q⁺(r) = q⁻(r)+1 = q⁻(r+1)+1`, `Q⁻(r+1,x) - Q⁺(r,x) = -1{x<l}`. Thus increasing differences hold even across that boundary" | `blend_rising` |
| "The two rectangles in (18) … Use the positive one first" | `art_path`: two steps from `Q⁻` to `Q⁺`, and backwards by `Path.symm`: **in both directions the state in the middle is the pointwise maximum** |
| "By paper 2, event-mask, these are the only one-event changes of `q`" | `divider_erase` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open RangeLIS.BelowHalf.Meet (Shape Mat Rising Boxed Edit)
open RangeLIS.PaperText.Below

variable {a μ b l r : ℤ} {q q' : ℤ → ℤ}

theorem row_full {a b c d i : ℤ} : (full a b c d).Row i ↔ a ≤ i ∧ i ≤ b := by unfold Shape.Row full; simp only; omega

theorem feas_full' {a b c d i x : ℤ} : (full a b c d).Feas i x ↔ (a ≤ i ∧ i ≤ b) ∧ c ≤ x ∧ x ≤ d := by unfold Shape.Feas; rw [row_full]; unfold full; simp only; omega

/-- A divider: it does not increase, and falls by at most one in a step. -/
structure Divider (q : ℤ → ℤ) : Prop where
  anti : ∀ x y, x ≤ y → q y ≤ q x
  unit : ∀ x, q x ≤ q (x + 1) + 1

theorem art_rising (hq : ∀ x y, x ≤ y → q y ≤ q x) (a μ c b : ℤ) : Rising (full a μ c b) (art q) := fun s t j k _ st _ jk _ => by
  have := hq s t st
  have := hq j k jk
  unfold art; omega

/-- "there is no change if `q` is unchanged there"; "the input loses one exactly at `x ≤ i-1`". -/
theorem art_drop (hq : Divider q) (i : ℤ) : (q i = q (i - 1) → art q i = art q (i - 1)) ∧
    (q i ≠ q (i - 1) → q i = q (i - 1) - 1 ∧ ∀ x, art q i x = art q (i - 1) x - if x ≤ i - 1 then 1 else 0) := by
  have u := hq.unit (i - 1)
  have m := hq.anti (i - 1) i (by omega)
  rw [sub_add_cancel] at u
  refine ⟨fun h => funext fun x => by unfold art; rw [h], fun h => ⟨by omega, fun x => ?_⟩⟩
  unfold art
  split_ifs with c
  · have := hq.anti x (i - 1) c; omega
  · have := hq.anti i x (by omega); omega

/-- `q'` is `q` plus one on `[l, r]`, and `[l,r] ⊆ [a, μ-1]`. -/
structure Bumped (a μ l r : ℤ) (q q' : ℤ → ℤ) : Prop where
  old : Divider q
  new : Divider q'
  rel : ∀ x, a ≤ x → q' x = q x + if l ≤ x ∧ x ≤ r then 1 else 0
  inside : a ≤ l ∧ l ≤ r ∧ r < μ

/-- **(18).** -/
theorem art_change (h : Bumped a μ l r q q') {i x : ℤ} (hi : a ≤ i) (hx : a ≤ x) :
    art q' i x = art q i x + (if (l ≤ i ∧ i ≤ r) ∧ x < l then 1 else 0) - if r < i ∧ l ≤ x ∧ x ≤ r then 1 else 0 := by
  have e1 := h.rel i hi
  have e2 := h.rel x hx
  rcases le_total i x with c | c
  · have := h.old.anti i x c
    have := h.new.anti i x c
    unfold art
    split_ifs at * <;> omega
  · have := h.old.anti x i c
    have := h.new.anti x i c
    unfold art
    split_ifs at * <;> omega

/-- The state in the middle: `Q⁺` through the name `r`, then `Q⁻`. -/
def blend (r : ℤ) (q q' : ℤ → ℤ) : Mat := fun i x => if i ≤ r then art q' i x else art q i x

/-- It is the pointwise maximum of the two inputs. -/
theorem blend_max (h : Bumped a μ l r q q') {i x : ℤ} (hi : a ≤ i) (hx : a ≤ x) : blend r q q' i x = max (art q i x) (art q' i x) := by
  have := art_change h hi hx
  have := h.inside
  unfold blend
  split_ifs at * <;> omega

theorem blend_rising (h : Bumped a μ l r q q') (b : ℤ) : Rising (full a μ a b) (blend r q q') := fun s t j k rs st ft jk hk => by
  have o := art_rising h.old.anti a μ a b s t j k rs st ft jk hk
  have n := art_rising h.new.anti a μ a b s t j k rs st ft jk hk
  unfold blend
  by_cases c1 : t ≤ r
  · rw [ite_eq_left c1, ite_eq_left (st.trans c1), ite_eq_left c1, ite_eq_left (st.trans c1)]; exact n
  · by_cases c2 : s ≤ r
    · rw [ite_eq_right c1, ite_eq_right c1, ite_eq_left c2, ite_eq_left c2]
      obtain ⟨i1, i2, i3⟩ := h.inside
      have aj : a ≤ j := ft.2.1
      have e1 := h.rel r (by omega)
      have e2 := h.rel (r + 1) (by omega)
      have e3 := h.rel j aj
      have e4 := h.rel k (aj.trans jk)
      have u1 := h.new.unit r
      have m1 := h.old.anti r (r + 1) (by omega)
      have m2 := h.old.anti (r + 1) t (by omega)
      have m3 := h.new.anti s r c2
      have m4 := h.old.anti j k jk
      have m5 := h.new.anti j k jk
      have m6 := h.new.anti l r i2
      have e5 := h.rel l i1
      rw [ite_eq_left ⟨i2, le_rfl⟩] at e1
      rw [ite_eq_right (by omega)] at e2
      rw [ite_eq_left ⟨le_rfl, i2⟩] at e5
      have f1 : r < j → q j ≤ q (r + 1) := fun z => h.old.anti (r + 1) j (by omega)
      have f2 : r < k → q k ≤ q (r + 1) := fun z => h.old.anti (r + 1) k (by omega)
      have f3 : j ≤ r → q' r ≤ q' j := fun z => h.new.anti j r z
      have f4 : k ≤ r → q' r ≤ q' k := fun z => h.new.anti k r z
      have f5 : j < l → q' l ≤ q' j := fun z => h.new.anti j l z.le
      have f6 : k < l → q' l ≤ q' k := fun z => h.new.anti k l z.le
      unfold art
      split_ifs at e3 e4 <;> omega
    · rw [ite_eq_right c1, ite_eq_right c1, ite_eq_right c2, ite_eq_right c2]; exact o

/-- The first rectangle, with the sign plus. -/
theorem blend_up (h : Bumped a μ l r q q') (b : ℤ) : Edit (full a μ a b) (art q) (blend r q q') fun i x => (full a μ a b).Feas i x ∧ (l ≤ i ∧ i ≤ r) ∧ x < l where
  sub _ _ z := z.1
  box s t j k z x h1 h2 a1 a2 a3 a4 := by
    simp only [feas_full'] at h1 h2 ⊢; omega
  gain i x z := by
    have := art_change h (feas_full'.1 z.1).1.1 (feas_full'.1 z.1).2.1
    unfold blend
    rw [ite_eq_left z.2.1.2]
    split_ifs at this <;> omega
  same i x f z := by
    have := art_change h (feas_full'.1 f).1.1 (feas_full'.1 f).2.1
    have z : ¬ ((l ≤ i ∧ i ≤ r) ∧ x < l) := fun w => z ⟨f, w⟩
    unfold blend
    split_ifs at * <;> omega

/-- The second one, with the sign minus. -/
theorem blend_down (h : Bumped a μ l r q q') (b : ℤ) : Edit (full a μ a b) (art q') (blend r q q') fun i x => (full a μ a b).Feas i x ∧ r < i ∧ l ≤ x ∧ x ≤ r where
  sub _ _ z := z.1
  box s t j k z x h1 h2 a1 a2 a3 a4 := by
    simp only [feas_full'] at h1 h2 ⊢; omega
  gain i x z := by
    have := art_change h (feas_full'.1 z.1).1.1 (feas_full'.1 z.1).2.1
    unfold blend
    rw [ite_eq_right (by omega)]
    split_ifs at this <;> omega
  same i x f z := by
    have := art_change h (feas_full'.1 f).1.1 (feas_full'.1 f).2.1
    have z : ¬ (r < i ∧ l ≤ x ∧ x ≤ r) := fun w => z ⟨f, w⟩
    unfold blend
    split_ifs at * <;> omega

/-- **Two masks for one change of the divider.** -/
theorem art_path (h : Bumped a μ l r q q') (b : ℤ) : Path (full a μ a b) 2 (art q) (art q') :=
  .step (.step (.refl (art_rising h.old.anti _ _ _ _)) ⟨_, Or.inl (blend_up h b)⟩ (blend_rising h _)) ⟨_, Or.inr (blend_down h b)⟩ (art_rising h.new.anti _ _ _ _)

/-! ### The divider of an array -/

/-- `q_s(x) = T_s(min(x,μ), μ)` in the slab `(x₀, x₁]`. -/
def divider (P : Finset Pt) (x₀ x₁ μ x : ℤ) : ℤ := (tr P x₀ x₁ (min x μ) μ : ℤ)

variable {P : Finset Pt} {x₀ x₁ : ℤ}

theorem divider_end (P : Finset Pt) (x₀ x₁ : ℤ) {x : ℤ} (h : μ ≤ x) : divider P x₀ x₁ μ x = 0 := by
  unfold divider; rw [min_eq_right h, tr_self]; rfl

theorem divider_ok (P : Finset Pt) (x₀ x₁ μ : ℤ) : Divider (divider P x₀ x₁ μ) where
  anti x y h := by unfold divider; exact_mod_cast tr_mono_start (min_le_min_right μ h)
  unit x := by
    rcases lt_or_ge x μ with c | c
    · have := tr_unit_start (P := P) (a := x₀) (b := x₁) (x := x) (z := μ)
      unfold divider; rw [min_eq_left c.le, min_eq_left (by omega : x + 1 ≤ μ)]; exact_mod_cast this
    · rw [divider_end P x₀ x₁ c, divider_end P x₀ x₁ (by omega : μ ≤ x + 1)]; omega

/-- **One event changes the divider by one on one interval of `[a, μ-1]`**, or not at all there: the interval is the column `μ` of the event mask. -/
theorem divider_erase (hP : OneEach P) (c : Pt) (a : ℤ) : (∀ x, a ≤ x → divider P x₀ x₁ μ x = divider (P.erase c) x₀ x₁ μ x) ∨
    ∃ l r, (a ≤ l ∧ l ≤ r ∧ r < μ) ∧ ∀ x, a ≤ x → divider P x₀ x₁ μ x = divider (P.erase c) x₀ x₁ μ x + if l ≤ x ∧ x ≤ r then 1 else 0 := by
  classical
  have key : ∀ x, divider P x₀ x₁ μ x = divider (P.erase c) x₀ x₁ μ x ∨ (x < μ ∧ divider P x₀ x₁ μ x = divider (P.erase c) x₀ x₁ μ x + 1) := fun x => by
    rcases lt_or_ge x μ with q | q
    · have h1 := ch_le_erase (P := P) c (x₀, x) (x₁, μ)
      have h2 := ch_erase_le (P := P) c (x₀, x) (x₁, μ)
      unfold divider tr; rw [min_eq_left q.le]; omega
    · exact Or.inl (by rw [divider_end _ _ _ q, divider_end _ _ _ q])
  set J := (Finset.Ico a μ).filter fun x => divider P x₀ x₁ μ x = divider (P.erase c) x₀ x₁ μ x + 1 with hJ
  have mem : ∀ {x}, x ∈ J ↔ (a ≤ x ∧ x < μ) ∧ divider P x₀ x₁ μ x = divider (P.erase c) x₀ x₁ μ x + 1 := fun {x} => by rw [hJ, Finset.mem_filter, Finset.mem_Ico]
  by_cases ne : J.Nonempty
  · refine Or.inr ⟨J.min' ne, J.max' ne, ?_, fun x hx => ?_⟩
    · have m1 := mem.1 (J.min'_mem ne)
      have m2 := mem.1 (J.max'_mem ne)
      exact ⟨m1.1.1, J.min'_le _ (J.max'_mem ne), m2.1.2⟩
    · by_cases i : J.min' ne ≤ x ∧ x ≤ J.max' ne
      · rw [ite_eq_left i]
        have m1 := mem.1 (J.min'_mem ne)
        have m2 := mem.1 (J.max'_mem ne)
        rcases key x with k | k
        · exfalso
          have t : ∀ y, y < μ → divider P x₀ x₁ μ y = divider (P.erase c) x₀ x₁ μ y + 1 → tr (P.erase c) x₀ x₁ y μ < tr P x₀ x₁ y μ := fun y hy e => by
            unfold divider at e; rw [min_eq_left hy.le] at e; omega
          have := tr_patch hP.slotInj (i.1.trans i.2) le_rfl (t _ m1.1.2 m1.2) (t _ m2.1.2 m2.2) i.1 i.2 le_rfl le_rfl
          unfold divider at k
          rw [min_eq_left (i.2.trans m2.1.2.le)] at k
          omega
        · exact k.2
      · rw [ite_eq_right i, add_zero]
        rcases key x with k | k
        · exact k
        · exact (i ⟨J.min'_le _ (mem.2 ⟨⟨hx, k.1⟩, k.2⟩), J.le_max' _ (mem.2 ⟨⟨hx, k.1⟩, k.2⟩)⟩).elim
  · refine Or.inl fun x hx => ?_
    rcases key x with k | k
    · exact k
    · exact (ne ⟨x, mem.2 ⟨⟨hx, k.1⟩, k.2⟩⟩).elim

end RangeLIS.Curve.Low
