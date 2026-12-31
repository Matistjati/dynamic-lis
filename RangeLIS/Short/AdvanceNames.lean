import RangeLIS.Short.AdvancePass

/-!
# Short proof: all names

**Paper:** `lem:advance`, "for each source", and "At the last cut the changes of all `p` sources are `≲ p(1+k)` signed rectangles".

`names_spec`: one name after the other; at the end all profiles and all terms are at the date `D`, and the rectangles `rs` (each in one row) sum up to the change of the last profiles.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.BelowHalf.Store (Vec Splits)
open DynLIS.CubeOuter (Price lg)

/-! ### Rectangles of one row -/

/-- The boxes of `rs` are not empty. -/
def Proper (rs : List Rect) : Prop := ∀ x ∈ rs, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂

theorem rectSum_cons (x : Rect) (rs : List Rect) (p j : ℤ) : rectSum (x :: rs) p j = (if (x.1.r₁ ≤ p ∧ p ≤ x.1.r₂) ∧ x.1.c₁ ≤ j ∧ j ≤ x.1.c₂ then x.2 else 0) + rectSum rs p j := by
  simp [rectSum]

/-- **The pieces of the row `i` as rectangles.** -/
theorem rectsOf_spec {g : ℤ → ℤ} {i e : ℤ} (acc : List Rect) (ha : Proper acc) : ∀ (A : List Piece) (lo : ℤ), Splits g e lo A →
    let r := rectsOfT i A acc
    Proper r.val ∧ (∀ p j, rectSum r.val p j = rectSum acc p j + if p = i ∧ lo ≤ j ∧ j ≤ e then g j else 0) ∧ r.val.length ≤ acc.length + A.length ∧ r.cost ≤ A.length + 1
  | [], lo, h => by
    simp only [Splits] at h
    simp only [rectsOfT, val_bind, cost_bind, val_tick, cost_tick, val_pure, cost_pure]
    exact ⟨ha, fun p j => by rw [if_neg (by omega), add_zero], by simp, by simp⟩
  | r :: A, lo, h => by
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h
    have ih := rectsOf_spec (i := i) acc ha A (r.2.1 + 1) h5
    dsimp only at ih ⊢
    simp only [rectsOfT, val_bind, cost_bind, val_tick, cost_tick]
    generalize rectsOfT i A acc = R at ih
    obtain ⟨i1, i2, i3, i4⟩ := ih
    have key : ∀ p j, (if p = i ∧ lo ≤ j ∧ j ≤ e then g j else 0) = (if (i ≤ p ∧ p ≤ i) ∧ r.1 ≤ j ∧ j ≤ r.2.1 then r.2.2 else 0) + if p = i ∧ r.2.1 + 1 ≤ j ∧ j ≤ e then g j else 0 := fun p j => by
      by_cases q : p = i ∧ lo ≤ j ∧ j ≤ e
      · by_cases w : j ≤ r.2.1
        · rw [if_pos q, if_pos (by omega), if_neg (by omega), h4 j q.2.1 w, add_zero]
        · rw [if_pos q, if_neg (by omega), if_pos (by omega), zero_add]
      · rw [if_neg q, if_neg (by omega), if_neg (by omega), zero_add]
    split_ifs with z
    · simp only [val_pure, cost_pure, List.length_cons]
      exact ⟨i1, fun p j => by rw [i2, key, z]; simp, by omega, by omega⟩
    · simp only [val_pure, cost_pure, List.length_cons]
      refine ⟨fun x hx => ?_, fun p j => by rw [rectSum_cons, i2, key]; ring, by omega, by omega⟩
      obtain rfl | hx := List.mem_cons.1 hx
      · exact ⟨le_rfl, by dsimp only; omega⟩
      · exact i1 x hx

/-! ### All names -/

theorem names_spec : ∃ P : Price, ∀ (gi : Intervals) (Λ n ω κ : ℕ) (s : ASt) (C : Calc) (W : Truth) (u D : ℕ) (X : Parts) (src : ℕ → List PaperText.Below.Pt) (dc : ℕ → ℕ),
    Moves n ω κ s C W u D X src → GiOk gi Λ n s C W u D X →
    ∀ (m a : ℕ) (i : ℤ) (V : Dic Vec) (T : Dic TRec) (rs : List Rect), i + m = C.i₁ + 1 → C.fst C.t ≤ i → GainsAt s a V C (dat u D i 1) → Terms n κ a s T C W X.group (fun _ _ => True) dc (dat u D i 1) → Proper rs →
    let r := s.namesT gi n (C.I.own W u D).length X m i V T rs
    GainsAt s (a + m * (C.t * (60 * ((n + 1) * (C.I.own W u D).length)))) r.val.1 C (fun _ _ => D) ∧ Terms n κ (a + m * (C.t * (60 * ((n + 1) * (C.I.own W u D).length)))) s r.val.2.1 C W X.group (fun _ _ => True) dc (fun _ _ => D) ∧ Proper r.val.2.2 ∧
      (∀ p j, C.I.d ≤ j → j ≤ C.I.e → rectSum r.val.2.2 p j = rectSum rs p j + if i ≤ p ∧ p ≤ C.i₁ then C.gap u D C.t p j else 0) ∧
      (r.val.2.2.length ≤ rs.length + m * (n + 1) ∧ r.val.2.2.length ≤ rs.length + m * (13 * κ * (C.I.own W u D).length)) ∧
      r.cost ≤ m * (C.t * ((14 * (κ + 1) * Λ + 301 * (κ + 1) ^ 5 * (P.unit n κ + 1)) * (C.I.own W u D).length) + 14 * (κ + 1) * (C.I.own W u D).length) + 1 := by
  obtain ⟨P, h⟩ := groups_spec
  refine ⟨P, fun gi Λ n ω κ s C W u D X src dc mv hgi m => ?_⟩
  have k1 := mv.some_
  set k := (C.I.own W u D).length with ek
  set B := C.t * ((14 * (κ + 1) * Λ + 301 * (κ + 1) ^ 5 * (P.unit n κ + 1)) * k) with eB
  have de : C.I.d ≤ C.I.e := mv.calc_.place.1.labels.2.1
  induction m with
  | zero =>
    intro cl i V T rs hi i1 hV hT hr
    simp only [ASt.namesT, val_bind, cost_bind, val_pure, cost_pure, cost_tick]
    have e : ∀ f j, j ≤ C.i₁ → D = dat u D i 1 f j := fun f j hj => by unfold dat; exact (if_pos (by omega)).symm
    exact ⟨(hV.congr fun f _ j _ hj => e f j hj).later (Nat.le_add_right _ _), (hT.congr fun f _ _ j _ hj => e f j hj).later (Nat.le_add_right _ _), hr, fun p j _ _ => by rw [if_neg (by omega), add_zero], ⟨by omega, by omega⟩, by omega⟩
  | succ m ih =>
    intro cl i V T rs hi i1 hV hT hr
    have i2 : i ≤ C.i₁ := by omega
    have a := h gi Λ n ω κ s C W u D X src i dc mv hgi i1 i2 C.t cl 1 none V T (by omega) le_rfl (by simp only [Known, Nat.sub_self, mv.first]; omega) hV hT
    dsimp only at a
    simp only [ASt.namesT, mv.size.same.1, val_bind, cost_bind, cost_tick]
    rw [← ek] at a
    generalize s.groupsT gi n k X i C.t 1 none V T = R at a
    obtain ⟨⟨A, a1, a2, a3⟩, a4, a5, a6⟩ := a
    simp only [a1, Option.getD_some]
    have b := rectsOf_spec (i := i) rs hr A C.I.d a2
    dsimp only at b
    generalize rectsOfT i A rs = Q at b
    obtain ⟨b1, b2, b3, b4⟩ := b
    have e : ∀ f ≤ C.t, ∀ j, C.fst f ≤ j → j ≤ C.i₁ → dat u D (i + 1) 1 f j = dat u D i (C.t + 1) f j := fun f hf j j1 j2 => by
      have f0 : f ≠ 0 := fun q => by rw [q, mv.first] at j1; omega
      unfold dat
      split_ifs <;> first | rfl | (exfalso; omega)
    have e' : ∀ f, 1 ≤ f → f ≤ C.t → ∀ j, C.fst (f - 1) ≤ j → j ≤ C.i₁ → dat u D (i + 1) 1 f j = dat u D i (C.t + 1) f j := fun f _ hf j _ j2 => by
      unfold dat
      split_ifs <;> first | rfl | (exfalso; omega)
    have c := ih _ (i + 1) R.val.2.1 R.val.2.2 Q.val (by push_cast at hi; omega) (by omega) (a4.congr e) (a5.congr e') b1
    dsimp only at c
    generalize s.namesT gi n k X m (i + 1) R.val.2.1 R.val.2.2 Q.val = S at c
    obtain ⟨c1, c2, c3, c4, ⟨c5, c5'⟩, c6⟩ := c
    have few := splits_few A _ a2 (by omega)
    have rg := mv.range
    have few' : A.length ≤ n + 1 := by omega
    have cl2 : cl + C.t * (60 * ((n + 1) * k)) + m * (C.t * (60 * ((n + 1) * k))) = cl + (m + 1) * (C.t * (60 * ((n + 1) * k))) := by ring
    rw [cl2] at c1 c2
    clear cl2
    have x1 : (m + 1) * (n + 1) = m * (n + 1) + (n + 1) := by ring
    have x2 : (m + 1) * (13 * κ * k) = m * (13 * κ * k) + 13 * κ * k := by ring
    have x3 : (m + 1) * (B + 14 * (κ + 1) * k) = m * (B + 14 * (κ + 1) * k) + B + 13 * κ * k + κ * k + 14 * k := by ring
    have a3 : A.length ≤ 13 * κ * k := a3
    refine ⟨c1, c2, c3, fun p j j1 j2 => ?_, ⟨by omega, by omega⟩, by omega⟩
    rw [c4 p j j1 j2, b2 p j, add_assoc]
    congr 1
    by_cases q : p = i
    · subst q
      rw [if_pos ⟨rfl, j1, j2⟩, if_neg (by omega), if_pos ⟨le_rfl, i2⟩, add_zero]
    · rw [if_neg (by omega), zero_add]
      by_cases w : i ≤ p ∧ p ≤ C.i₁
      · rw [if_pos w, if_pos (by omega)]
      · rw [if_neg w, if_neg (by omega)]

end RangeLIS.Short
