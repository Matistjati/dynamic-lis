import RangeLIS.Curve.OAcross

/-!
# `FlatTerm.across` and `FlatTerm.values` of a low cell

**Paper:** `lem:low-step`.

At the price `P_C` + the events between the two dates; the flags are at most a constant for each of these events.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.Curve.Ind
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.PaperText.Below (bits)

variable {A : Maker} {Y : Spec A} {W : Truth} {I : Ind.Place} {N : Ind.Num} {C : Box} {p u now : ℕ} {Z : List PaperText.Below.Pt} {M' : Ind.Num} {κ₀ K κ nn : ℕ} {D : ℕ} {x : Cross A} {O : List Begin} {kl : Bool → List (Kid A)} {rs : Bool → ℕ → Script A}

/-- The constant of the readings. -/
noncomputable def readU (nn K κ : ℕ) : ℕ := 100 * (partV nn K κ + lifeGood.1.unit nn (lowScreenGood.1.unit nn 0 + periodGood.1.unit nn 0) + lowScreenGood.1.unit nn 0 + ap nn + tp nn + (K + 6 + κ) * (K + 1) + κ + 1)

/-- The last opening until `t` and the end of its period. -/
theorem Stand.at (h : Stand Y W I N C p u now Z M' κ₀ K κ nn D x O kl rs) {t : ℕ} (h1 : u ≤ t) (h2 : t ≤ D) : ∃ j, ∃ hj : j < O.length, (x.atT t).val = j ∧ (x.atT t).cost ≤ ap nn ∧ O[j].date ≤ t ∧ (∀ i (hi : i < O.length), j < i → t < O[i].date) ∧ t ≤ stop O D j := by
  obtain ⟨j, hj, a1, a2, a3, a4, -, -⟩ := last_spec h.live h.big.2.2.1 h1
  refine ⟨j, hj, a1, a2, a3, a4, ?_⟩
  unfold stop
  rcases Nat.lt_or_ge (j + 1) O.length with l | l
  · rw [List.getElem?_map, List.getElem?_eq_getElem l]; exact (a4 _ l (Nat.lt_succ_self j)).le
  · rw [List.getElem?_eq_none (by rw [List.length_map]; exact l)]; exact h2

theorem Stand.widths (h : Stand Y W I N C p u now Z M' κ₀ K κ nn D x O kl rs) : (C.r₁ ≤ C.c₁ ∧ C.c₁ - C.r₁ ≤ nn) ∧ C.c₁ ≤ C.c₂ ∧ C.c₂ - C.c₁ ≤ nn := by
  have od := h.env.order; have la := h.env.labels; have b := h.big.2.1
  have : (W.n : ℤ) ≤ nn := by exact_mod_cast (show W.n ≤ nn by omega)
  exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩

theorem diffs_length (T : BelowHalf.Store.Table Begin) : ∀ c k : ℕ, (diffsT T k c).val.length ≤ c
  | 0, _ => le_rfl
  | c + 1, k => by
    have := diffs_length T c (k + 1)
    simp only [diffsT, val_bind, val_pure]
    cases (T.get k).val with
    | none => exact this.trans (Nat.le_succ c)
    | some o => rw [List.length_cons]; exact Nat.succ_le_succ this

/-- **O4 for any two dates.** -/
theorem Stand.across_full (h : Stand Y W I N C p u now Z M' κ₀ K κ nn D x O kl rs) {s t : ℕ} (h1 : u ≤ s) (h2 : s ≤ t) (h3 : t ≤ D) : let c := ((span I C u).own W s t).length
    (x.across s t).Good (full C.r₁ C.c₁ C.c₁ C.c₂) (fun i k => I.score W t i k - I.score W s i k) (readU nn K κ) (readU nn K κ * c) (readU nn K κ * (pc N p + c)) := by
  intro c
  obtain ⟨i, hi, i1, i2, i3, i4, i5⟩ := h.at h1 (h2.trans h3)
  obtain ⟨j, hj, j1, j2, j3, j4, j5⟩ := h.at (h1.trans h2) h3
  have pp := h.pc_pos
  set Q := readU nn K κ with eQ
  set v₀ := partV nn K κ with e0
  set v₁ := lowScreenGood.1.unit nn 0 with e1
  set v₂ := periodGood.1.unit nn 0 with e2
  set v₃ := lifeGood.1.unit nn (v₁ + v₂) with e3
  set X := (K + 6 + κ) * (K + 1) with eX
  have hQ : Q = 100 * (v₀ + v₃ + v₁ + ap nn + tp nn + X + κ + 1) := rfl
  have q1 : v₀ * pc N p + 2 * ap nn ≤ Q * (pc N p + c) := by
    calc _ ≤ v₀ * pc N p + 2 * ap nn * pc N p := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pp) _
      _ = (v₀ + 2 * ap nn) * pc N p := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)
  have ex : (x.acrossT s t).cost = (x.atT s).cost + ((x.atT t).cost + (if (x.atT s).val = (x.atT t).val then x.partT (x.atT s).val s t else do
      let v ← x.dateT ((x.atT s).val + 1)
      let w ← x.dateT (x.atT t).val
      let Q ← x.partT (x.atT s).val s v
      let M ← diffsT x.opens ((x.atT s).val + 2) ((x.atT t).val - ((x.atT s).val + 1))
      let Q' ← x.partT (x.atT t).val w t
      let R ← mapL RectIndex.testT M
      return addScreen (addScreen Q (sumScreen R)) Q').cost) := rfl
  have ev : (x.acrossT s t).val = (if (x.atT s).val = (x.atT t).val then x.partT (x.atT s).val s t else do
      let v ← x.dateT ((x.atT s).val + 1)
      let w ← x.dateT (x.atT t).val
      let Q ← x.partT (x.atT s).val s v
      let M ← diffsT x.opens ((x.atT s).val + 2) ((x.atT t).val - ((x.atT s).val + 1))
      let Q' ← x.partT (x.atT t).val w t
      let R ← mapL RectIndex.testT M
      return addScreen (addScreen Q (sumScreen R)) Q').val := rfl
  rw [i1, j1] at ex ev
  by_cases ij : i = j
  · subst ij
    rw [if_pos rfl] at ex ev
    obtain ⟨ρ, a, b⟩ := h.part hi i3 h2 j5 h3
    rw [← ev] at a
    refine a.late.up (by omega) ?_ ?_
    · calc _ = 19 * X * c := rfl
        _ ≤ Q * c := Nat.mul_le_mul_right _ (by omega)
    · rw [ex]; have b' : ρ + (x.partT i s t).cost ≤ v₀ * pc N p := b; omega
  · have lt : i < j := by
      rcases Nat.lt_or_ge j i with l | l
      · have := j4 i hi l; omega
      · omega
    have hi' : i + 1 < O.length := by omega
    rw [if_neg ij] at ex ev
    obtain ⟨d1, d2⟩ := h.date hi'
    obtain ⟨d3, d4⟩ := h.date hj
    have sv : s ≤ O[i + 1].date := (i4 _ hi' (Nat.lt_succ_self i)).le
    have vw : O[i + 1].date ≤ O[j].date := by
      rcases Nat.lt_or_ge (i + 1) j with l | l
      · exact (h.live.inv.book.lt _ _ l).le
      · have : i + 1 = j := by omega
        subst this; exact le_rfl
    obtain ⟨Ds, m1, m2, m3, m4, m5⟩ := h.diffs (j - (i + 1)) (i + 1) (by omega)
    have ix : ∀ {a b : ℕ} (e : a = b) (ha : a < O.length), O[a] = O[b]'(e ▸ ha) := fun e _ => by subst e; rfl
    have ej : O[i + 1 + (j - (i + 1))]'(by omega) = O[j] := ix (by omega) (by omega)
    rw [ej] at m2 m3 m5
    obtain ⟨ρ₀, a0, b0⟩ := h.part (j := i) (t := O[i + 1].date) hi i3 sv (by unfold stop; rw [List.getElem?_map, List.getElem?_eq_getElem hi']; exact le_rfl) (vw.trans (j3.trans h3))
    obtain ⟨ρ₁, a1, b1⟩ := h.part (j := j) (s := O[j].date) hj le_rfl j3 j5 h3
    have ev' : (x.acrossT s t).val = lifeScreen (x.partT i s O[i + 1].date).val (diffsT x.opens (i + 1 + 1) (j - (i + 1))).val (x.partT j O[j].date t).val := by
      rw [ev]; simp only [val_bind, val_pure, val_mapL, d1, d3]; rfl
    have ex' : (x.acrossT s t).cost = (x.atT s).cost + ((x.atT t).cost + ((x.dateT (i + 1)).cost + ((x.dateT j).cost + ((x.partT i s O[i + 1].date).cost + ((diffsT x.opens (i + 1 + 1) (j - (i + 1))).cost + ((x.partT j O[j].date t).cost + ((diffsT x.opens (i + 1 + 1) (j - (i + 1))).val.length + 1 + 0))))))) := by
      rw [ex]; simp only [cost_bind, cost_pure, cost_mapL, d1, d3]
    obtain ⟨w1, w2, w3⟩ := h.widths
    have big := lifeGood.2 nn (v₁ + v₂) _ _ ρ₀ ρ₁ C.r₁ C.c₁ C.c₁ C.c₂ _ _ _ _ _ Ds w1.1 w1.2 w2 w3 (a0.up (Nat.le_add_right v₁ v₂) le_rfl le_rfl) (a1.up (Nat.le_add_right v₁ v₂) le_rfl le_rfl)
      (m1.imp fun _ _ q => ⟨exact_congr q.1 (fun _ _ _ => rfl) (Nat.le_add_left v₂ v₁), q.2⟩)
    rw [← ev'] at big
    have sp : c = ((span I C u).own W s O[i + 1].date).length + ((span I C u).own W O[i + 1].date O[j].date).length + ((span I C u).own W O[j].date t).length := by
      rw [← List.length_append, ← List.length_append, ← Ind.Place.own_split sv vw, ← Ind.Place.own_split (sv.trans vw) j3]
    set c₀ := ((span I C u).own W s O[i + 1].date).length
    set c₁ := ((span I C u).own W O[i + 1].date O[j].date).length
    set c₂ := ((span I C u).own W O[j].date t).length
    rw [m3] at big
    refine ((big.late).congr fun a b f => ?_).up (by omega) ?_ ?_
    · rw [m2 a b]; ring
    · calc _ = 19 * X * c₀ + 2 * (3 * c₁) + 19 * X * c₂ := rfl
        _ ≤ 100 * (X + 1) * c₀ + 100 * (X + 1) * c₁ + 100 * (X + 1) * c₂ := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega))) (Nat.mul_le_mul_right _ (by omega))
        _ = 100 * (X + 1) * c := by rw [sp]; ring
        _ ≤ Q * c := Nat.mul_le_mul_right _ (by omega)
    · rw [ex']
      have b0' : ρ₀ + (x.partT i s O[i + 1].date).cost ≤ v₀ * pc N p := b0
      have b1' : ρ₁ + (x.partT j O[j].date t).cost ≤ v₀ * pc N p := b1
      have t1 : (tp nn + 1) * (j - (i + 1)) ≤ (tp nn + 1) * c := Nat.mul_le_mul_left _ (by omega)
      have t6 := diffs_length x.opens (j - (i + 1)) (i + 1 + 1)
      have t2 : v₃ * (3 * c₁) ≤ v₃ * (3 * c) := Nat.mul_le_mul_left _ (by omega)
      have t3 : 2 * ap nn + 2 * tp nn + 2 ≤ (2 * ap nn + 2 * tp nn + 2) * pc N p := Nat.le_mul_of_pos_right _ pp
      have t4 : (2 * v₀ + (2 * ap nn + 2 * tp nn + 2)) * pc N p ≤ Q * pc N p := Nat.mul_le_mul_right _ (by omega)
      have t5 : (3 * v₃ + (tp nn + 2)) * c ≤ Q * c := Nat.mul_le_mul_right _ (by omega)
      have r1 : (2 * v₀ + (2 * ap nn + 2 * tp nn + 2)) * pc N p = 2 * (v₀ * pc N p) + (2 * ap nn + 2 * tp nn + 2) * pc N p := by ring
      have r2 : (3 * v₃ + (tp nn + 2)) * c = v₃ * (3 * c) + (tp nn + 1) * c + c := by ring
      rw [Nat.mul_add]
      show ρ₀ + v₃ * (3 * c₁) + ρ₁ + _ ≤ _
      omega

end RangeLIS.Curve.Low
