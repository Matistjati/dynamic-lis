import RangeLIS.Short.OldRowProg
import RangeLIS.Short.OldRowMath
import RangeLIS.Curve.RShift

/-!
# Old rows (lem:old-row), part 5: changing the weights of a version

**Paper (short proof):** `lem:old-row`, "A shift by a number `ξ` is made as `ξ` changes by one".

`addD_spec`: "a trial makes `λ` plus the variation of `D_j` on `I_j` changes".  `addE_spec`: "the second one falls by at most `λ` in total".
-/

set_option autoImplicit false

namespace RangeLIS.Short.OldRow

open RangeLIS.Steps
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Curve (Solver Piece repeatT repeatT_spec jumpsT jumpsT_spec headV full vary cutLow cutHigh cutLowT cutHighT cutLowT_spec cutHighT_spec cutLow_splits cutHigh_splits)
open RangeLIS.Curve.High (osc First Best mx Mono slide_spec ask_spec)

variable {τ : Type} {r0 r1 c0 c1 : ℤ} {O : Solver τ} {M : Mat} {κ : ℕ} {I : τ → (ℤ → ℤ) → Prop}

/-- A shift of the rows `u … v` by `-n`. -/
theorem lower_spec (hO : O.Good (full r0 r1 c0 c1) M κ I) (u v : ℤ) (n : ℕ) {s : τ} {w : ℤ → ℤ} (hs : I s w) :
    ∃ w', I (repeatT O false u v n s).val w' ∧ (∀ p, w' p = w p - if u ≤ p ∧ p ≤ v then (n : ℤ) else 0) ∧ (repeatT O false u v n s).cost ≤ n * (κ + 1) + 1 := by
  obtain ⟨a, b⟩ := repeatT_spec (fun s w hs up v v' => hO.shift s w hs up v v') false u v n s w hs
  refine ⟨_, a, fun p => ?_, b⟩
  split_ifs
  · simp [BelowHalf.Dual.sign]; ring
  · simp

/-- The solver, asked at a column. -/
theorem ask_first (hO : O.Good (full r0 r1 c0 c1) M κ I) (hr : r0 ≤ r1) {s : τ} {w : ℤ → ℤ} (hs : I s w) {z : ℤ} (h1 : c0 ≤ z) (h2 : z ≤ c1) :
    First r0 r1 (fun p => w p + M p z) (O.ask s z).val.2.1 ∧ (O.ask s z).cost ≤ κ := by
  have := ask_spec (E := lone O s) (bx := oneBox r0 r1 c0 c1) (c := ()) (pr := κ) (J := I) hO hs hr h1 h2
  exact ⟨this.2.1, this.2.2.2⟩

/-- **Adding `D_j` with `λ`.** -/
theorem addD_spec (hO : O.Good (full r0 r1 c0 c1) M κ I) {lo hi : ℤ} (hl : lo ≤ hi) {g : ℤ → ℤ} {P : List Piece} (hP : Splits g hi lo P) (lam : ℕ) {s : τ} {w : ℤ → ℤ} (hs : I s w) :
    ∃ w', I (addD r0 r1 O lo hi P lam s).val w' ∧ (∀ p, r0 ≤ p → p ≤ r1 → w' p = w p + (g (pin lo hi p) - out lo hi lam p) - g lo) ∧
      (addD r0 r1 O lo hi P lam s).cost ≤ (2 * lam + vary g lo hi) * (κ + 1) + 2 * P.length + 3 := by
  obtain ⟨w1, a1, a2, a3⟩ := lower_spec hO r0 (lo - 1) lam hs
  obtain ⟨w2, b1, b2, b3⟩ := lower_spec hO (hi + 1) r1 lam a1
  obtain ⟨⟨w3, d1, d2⟩, d3⟩ := jumpsT_spec (fun s w hs up v v' => hO.shift s w hs up v v') r1 false hl hP b1
  refine ⟨w3, d1, fun p p0 p1 => ?_, ?_⟩
  · rw [d2 p p1, b2, a2]
    unfold pin out
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    split_ifs <;> omega
  · simp only [addD, val_bind, cost_bind]
    have e : (2 * lam + vary g lo hi) * (κ + 1) = lam * (κ + 1) + lam * (κ + 1) + vary g lo hi * (κ + 1) := by ring
    omega

/-- **Adding a function that is monotone on `P`, in the form `max{E, e - λ}`.** -/
theorem addE_spec (E : Old τ) {L : ℕ} {i z k y e : ℤ} {lam : ℕ} {p0 p1 : ℤ} {s : τ} {w : ℤ → ℤ} (hO : (E.live k).Good (full r0 r1 c0 c1) M κ I) (hp : p0 ≤ p1) (hL : p1 - p0 ≤ 2 ^ L) {f : ℤ → ℤ} (mono : Mono f p0 p1)
    (hf : ∀ p, p0 ≤ p → p ≤ p1 → (cap E i z k y e lam p).val = f p ∧ (cap E i z k y e lam p).cost ≤ 4 * κ) (hs : I s w) :
    ∃ w', I (addE E r0 r1 c0 c1 L i z k y e lam p0 p1 s).val w' ∧ (∀ p, r0 ≤ p → p ≤ r1 → w' p = w p + f (pin p0 p1 p) - f p0) ∧
      (addE E r0 r1 c0 c1 L i z k y e lam p0 p1 s).cost ≤ 8 * κ + 1 + (f p1 - f p0).natAbs * (L * (4 * κ + 2) + κ + 2) := by
  obtain ⟨a1, a2⟩ := hf p0 le_rfl hp
  obtain ⟨b1, b2⟩ := hf p1 hp le_rfl
  obtain ⟨w', g1, g2, g3⟩ := slide_spec (E := lone (E.live k) s) (bx := oneBox r0 r1 c0 c1) (c := ()) (pr := κ) (J := I) hO (r := cap E i z k y e lam) (f := f) (κ := 4 * κ) L hp hL mono hf hs
  refine ⟨w', ?_, fun p q0 q1 => ?_, ?_⟩
  · simp only [addE, val_bind, a1, b1]; exact g1
  · rw [g2 p q1]
    unfold pin
    split_ifs with k1 k2
    · rw [show max p0 (min p p1) = p0 by omega]; ring
    · rw [show max p0 (min p p1) = p by omega]; ring
    · rw [show max p0 (min p p1) = p1 by omega]; ring
  · simp only [addE, val_bind, cost_bind, a1, b1]
    omega

/-- The runs of `D_j` on a smaller interval. -/
theorem cut_spec {g : ℤ → ℤ} {l h lo hi : ℤ} {P : List Piece} (hP : Splits g h l P) (h1 : l ≤ lo) (h2 : hi ≤ h) :
    let A := cutLowT hi P
    let B := cutHighT lo A.val
    Splits g hi lo B.val ∧ B.val.length ≤ P.length ∧ A.cost + B.cost ≤ 4 * P.length + 4 := by
  obtain ⟨a1, a2⟩ := cutLowT_spec hi P
  obtain ⟨b1, b2⟩ := cutHighT_spec lo (cutLowT hi P).val
  have l1 : (cutLow hi P).length ≤ P.length := by simp only [cutLow, List.length_map]; exact List.length_filter_le _ _
  have l2 : (cutHigh lo (cutLow hi P)).length ≤ (cutLow hi P).length := by simp only [cutHigh, List.length_map]; exact List.length_filter_le _ _
  dsimp only
  rw [b1]
  rw [a1] at b2 ⊢
  have := cutHigh_splits (q := lo) (cutLow_splits h2 hP)
  rw [max_eq_right h1] at this
  exact ⟨this, l2.trans l1, by omega⟩

end RangeLIS.Short.OldRow
