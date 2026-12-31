import RangeLIS.Curve.TRects
import RangeLIS.BelowHalf.SelGrid

/-!
# T1, the triangle: `triangleGood`, `changeGood`, `triangleSelGood`

**Paper:** `lem:static-index`.

* `trans_row`: "For adjacent rows `x-1,x` … is zero unless `x` is occupied.  Then it is zero up to `z<x`, starts at `-1` at `z=x`, and is nondecreasing up to at most zero on `z≥x`".
* **`triangleGood`**: the description of `T`, zero for `x>z`, for `≲ 1+m`.
* **`changeGood`**: "One can subtract two such descriptions even with distinct occupied heights."
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps WaveLIS
open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.BelowHalf.Store (Splits runs findGood)
open RangeLIS.BelowHalf.Sel (column_near column_same shortSel MatReads)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap unit_mono)

variable {Z : List Point} {a b d e : ℤ}

/-! ### The rows -/

theorem score_le_length (Z : List Point) (u v : Point) : score Z u v ≤ Z.length := by
  have := DynLIS.lis_le_length ((Z.filter (WaveLIS.interior u v)).map Prod.snd)
  have h := List.length_filter_le (WaveLIS.interior u v) Z
  rw [List.length_map] at this
  unfold score; omega

theorem score_up (hZ : Sorted Z) {u v w : Point} (h1 : u ≤ v) (h2 : v ≤ w) : score Z u v ≤ score Z u w := by
  have := score_join hZ h1 h2; have := score_pos Z v w; omega

/-- A row below its first column. -/
theorem trans_before {x z : ℤ} (h : z < x) : trans Z a b x z = trans Z a b (x - 1) z := by
  unfold trans
  rw [if_neg (by omega)]
  split_ifs with h'
  · exact (score_flat (by dsimp only; omega)).symm
  · rfl

/-- "zero unless `x` is occupied" -/
theorem trans_same (hZ : Sorted Z) {x : ℤ} (h : ∀ c ∈ Z, c.2 ≠ x) (z : ℤ) : trans Z a b x z = trans Z a b (x - 1) z := by
  by_cases hz : z < x
  · exact trans_before hz
  · have := column_same hZ a (z := x - 1) (fun c hc => by have := h c hc; omega) (b, z)
    rw [sub_add_cancel] at this
    unfold trans
    rw [if_pos (by omega), if_pos (by omega), this]

theorem trans_near (hZ : Sorted Z) (hd : (Z.map Prod.snd).Nodup) {x z : ℤ} (h : x ≤ z) : trans Z a b x z ≤ trans Z a b (x - 1) z ∧ trans Z a b (x - 1) z ≤ trans Z a b x z + 1 := by
  unfold trans
  rw [if_pos h, if_pos (by omega)]
  have h1 := (column_near hZ a (x - 1) (b, z)).1
  have h2 := down_near hZ hd a (show x - 1 ≤ x by omega) (b, z)
  rw [sub_add_cancel] at h1
  exact ⟨h1, by linarith⟩

theorem trans_down (hZ : Sorted Z) (hab : a ≤ b) {x z z' : ℤ} (h : x ≤ z) (h' : z ≤ z') : trans Z a b (x - 1) z' + trans Z a b x z ≤ trans Z a b (x - 1) z + trans Z a b x z' := by
  unfold trans
  rw [if_pos h, if_pos (h.trans h'), if_pos (by omega), if_pos (by omega)]
  exact (grid_monge hZ (⟨le_rfl, by dsimp only; omega⟩ : NW (a, x - 1) (a, x)) (⟨le_rfl, h'⟩ : NW (b, z) (b, z')) (⟨hab, by dsimp only; omega⟩ : ((a, x - 1) : Point) ≤ (b, z')) (⟨hab, h⟩ : ((a, x) : Point) ≤ (b, z))).2.2

theorem trans_row (hZ : Pts Z a b d e) (hab : a ≤ b) {x : ℤ} (hx : x ∈ Z.map Prod.snd) {read : Entry} {κ : ℕ}
    (hr : ∀ x z, x ≤ z → (read x z).val = trans Z a b x z ∧ (read x z).cost ≤ κ) : DropRow (trans Z a b) read d e κ (id x) x := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  have hi := hZ.inside c hc
  refine ⟨⟨by simp only [id]; omega, hi.2.2⟩, fun z _ h => trans_before h, fun z h _ => trans_near hZ.sorted hZ.keys h, fun z z' h h' _ l => ?_, ?_, fun z h _ => ⟨hr _ _ (by simp only [id] at h; omega), hr _ _ h⟩⟩
  · have := trans_down (x := c.2) hZ.sorted hab h h'; simp only [id] at *; omega
  · simp only [trans, id, le_refl, if_true]
    rw [if_pos (by omega), score_flat (Z := Z) (u := (a, c.2)) (v := (b, c.2)) le_rfl]
    have := fits_le (C := [c]) (p := (a, c.2 - 1)) (q := (b, c.2)) hZ.sorted ⟨List.pairwise_singleton _ _, fun y hy => by
      obtain rfl := List.mem_singleton.1 hy
      exact ⟨hc, ⟨hi.1.1, by dsimp only; omega⟩, hi.1.2, le_rfl⟩⟩
    simp only [List.length_singleton, Nat.cast_one] at this
    omega

/-! ### The description -/

theorem triangleT_eq (Z : List Point) (b d e : ℤ) : let A := (transferT Z).val; let R := runs (A.readT d b) e d; let D := dropsT (fun x z => A.readT x b z) e e id (Z.map Prod.snd)
    (triangleT Z b d e).val = (A, (stripsT d e R.val).val ++ D.val) ∧ (triangleT Z b d e).cost = (transferT Z).cost + R.cost + 2 * (R.val.length + 1) + (Z.length + 1) + D.cost := by
  refine ⟨rfl, ?_⟩
  simp only [triangleT, stripsT, cost_bind, val_bind, val_mapL, cost_mapL, cost_appendL, List.length_map, cost_pure]
  ring

/-- **The transfer with its description.** -/
def triangleGood : {P // TriangleGood P} := by
  obtain ⟨P₀, h₀⟩ := staticGood
  obtain ⟨P₁, h₁⟩ := findGood
  obtain ⟨P, hP⟩ : Cheap fun n _ => P₀.unit n 0 + 2 * P₁.unit n (P₀.unit n 0) + (lg n * (2 * P₀.unit n 0 + 1) + 2) + 10 := by cheap
  refine ⟨P, fun n Z a b d e hZ hab hde hn hm => ?_⟩
  have hP := hP n 0
  beta_reduce at hP
  obtain ⟨g1, g2⟩ := h₀ n Z a b d e hZ hm
  obtain ⟨e1, e2⟩ := triangleT_eq Z b d e
  have hr : ∀ x z, x ≤ z → ((transferT Z).val.readT x b z).val = trans Z a b x z ∧ ((transferT Z).val.readT x b z).cost ≤ P₀.unit n 0 := fun x z h => by
    unfold trans; rw [if_pos h]; exact g2 x b z h hab
  have hf := (h₁ n (P₀.unit n 0) d e hn).2.2 (fun z => (transferT Z).val.readT d b z) (Finset.Icc 0 (Z.length : ℤ)) (Or.inl fun i j h1 h2 _ => by
      dsimp only; rw [(hr d i h1).1, (hr d j (h1.trans h2)).1]
      unfold trans; rw [if_pos h1, if_pos (h1.trans h2)]
      exact score_up hZ.sorted ⟨hab, h1⟩ ⟨le_rfl, h2⟩)
    fun i h1 _ => ⟨by rw [(hr d i h1).1]; unfold trans; rw [if_pos h1]; exact Finset.mem_Icc.2 ⟨score_pos _ _ _, score_le_length _ _ _⟩, (hr d i h1).2⟩
  have cV : (Finset.Icc 0 (Z.length : ℤ)).card = Z.length + 1 := by rw [Int.card_Icc]; omega
  obtain ⟨f1, f2, f3⟩ := hf
  rw [cV] at f2 f3
  change (runs ((transferT Z).val.readT d b) e d).cost ≤ _ at f3
  change (runs ((transferT Z).val.readT d b) e d).val.length ≤ _ at f2
  change Splits _ e d (runs ((transferT Z).val.readT d b) e d).val at f1
  have f1' : Splits (trans Z a b d) e d (runs ((transferT Z).val.readT d b) e d).val := splits_congr (fun i h1 _ => (hr d i h1).1.symm) f1
  have rows : ∀ x ∈ Z.map Prod.snd, DropRow (trans Z a b) (fun x z => (transferT Z).val.readT x b z) d e (P₀.unit n 0) (id x) x := fun x hx => trans_row hZ hab hx hr
  have hin : ∀ x ∈ Z.map Prod.snd, d < x ∧ x ≤ e := fun x hx => by obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (hZ.inside c hc).2
  obtain ⟨p1, p2⟩ := rects_proper f1' hde (fun x hx => (hin x hx).2) rows hn
  have c1 := (drops_spec (x₁ := e) (fun x hx => ⟨(hin x hx).2, rows x hx⟩) hn).2
  dsimp only at e1 e2 ⊢
  rw [e1]
  rw [List.length_map] at p2 c1
  refine ⟨rfl, p1, by dsimp only; omega, fun x z f => ?_, ?_⟩
  · have f := feas_full.1 f
    exact rects_sum f1' hZ.keys hin rows (fun x _ _ hx z _ _ => trans_same hZ.sorted (fun c hc h => hx (List.mem_map.2 ⟨c, hc, h⟩)) z) hn f.1 f.2.1 f.2.2
  · have k : (P₀.unit n 0 + 2 * P₁.unit n (P₀.unit n 0) + (lg n * (2 * P₀.unit n 0 + 1) + 2) + 10) * (Z.length + 1) ≤ P.unit n 0 * (Z.length + 1) := Nat.mul_le_mul_right _ hP
    have k' : P₁.unit n (P₀.unit n 0) * (Z.length + 1 + 1) ≤ 2 * P₁.unit n (P₀.unit n 0) * (Z.length + 1) := by nlinarith
    have k'' : (P₀.unit n 0 + 2 * P₁.unit n (P₀.unit n 0) + (lg n * (2 * P₀.unit n 0 + 1) + 2) + 10) * (Z.length + 1) =
      P₀.unit n 0 * (Z.length + 1) + 2 * P₁.unit n (P₀.unit n 0) * (Z.length + 1) + ((lg n * (2 * P₀.unit n 0 + 1) + 2) * Z.length + (lg n * (2 * P₀.unit n 0 + 1) + 2)) + 10 * (Z.length + 1) := by ring
    omega

/-- **The difference of two dates.** -/
def changeGood : {P // ChangeGood P} := by
  obtain ⟨P₀, h₀⟩ := triangleGood
  obtain ⟨P₁, h₁⟩ := rectGood
  obtain ⟨P, hP⟩ : Cheap fun n _ => 4 * P₁.unit (5 * n + 2) 0 + 6 := by cheap
  refine ⟨P, fun n Z Z' a b d e hZ hZ' hab hde hn hm hm' => ?_⟩
  have hP := hP n 0
  beta_reduce at hP
  obtain ⟨-, a1, a2, a3, -⟩ := h₀ n Z a b d e hZ hab hde hn hm
  obtain ⟨-, b1, b2, b3, -⟩ := h₀ n Z' a b d e hZ' hab hde hn hm'
  generalize (triangleT Z b d e).val.2 = L at *
  generalize (triangleT Z' b d e).val.2 = L' at *
  have proper : ∀ x ∈ L' ++ L.map (fun x : Rect => ((x.1, -x.2) : Rect)), x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂ := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact b1 x hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact a1 y hy
  obtain ⟨g1, -, g3⟩ := h₁ n d e d e _ hde hn hde hn proper
  have ev : (changeT d e L' L).val = (rectsT d e d e (L' ++ L.map (fun x : Rect => ((x.1, -x.2) : Rect)))).val := rfl
  have ec : (changeT d e L' L).cost = L.length + 1 + (L'.length + 1 + (rectsT d e d e (L' ++ L.map (fun x : Rect => ((x.1, -x.2) : Rect)))).cost) := by
    simp only [changeT, cost_bind, val_bind, val_mapL, cost_mapL, val_appendL, cost_appendL]
  have len : (L' ++ L.map (fun x : Rect => ((x.1, -x.2) : Rect))).length = L'.length + L.length := by rw [List.length_append, List.length_map]
  rw [len] at g1 g3
  have mono : P₁.unit (n + (L'.length + L.length)) 0 ≤ P₁.unit (5 * n + 2) 0 := unit_mono P₁ (by omega) le_rfl
  refine ⟨fun b' hb => ⟨fun c => ?_, ?_⟩, ?_⟩
  · rw [ev, (g3 b' hb).1 c]
    have val : ∀ p j, b'.Has p j → rectSum (L' ++ L.map (fun x : Rect => ((x.1, -x.2) : Rect))) p j = trans Z' a b p j - trans Z a b p j := fun p j h => by
      rw [rectSum_append, rectSum_neg, a3 p j (hb.2 p j h), b3 p j (hb.2 p j h)]; ring
    exact ⟨fun h p j k => (val p j k).symm.trans (h p j k), fun h p j k => (val p j k).trans (h p j k)⟩
  · rw [ev]; exact (g3 b' hb).2.trans (mono.trans (by omega))
  · rw [ec]
    have k : (4 * P₁.unit (5 * n + 2) 0 + 6) * (Z.length + Z'.length + 1) ≤ P.unit n 0 * (Z.length + Z'.length + 1) := Nat.mul_le_mul_right _ hP
    have k' : P₁.unit (n + (L'.length + L.length)) 0 * (L'.length + L.length + 1) ≤ P₁.unit (5 * n + 2) 0 * (4 * (Z.length + Z'.length + 1)) := Nat.mul_le_mul mono (by omega)
    have k'' : (4 * P₁.unit (5 * n + 2) 0 + 6) * (Z.length + Z'.length + 1) = P₁.unit (5 * n + 2) 0 * (4 * (Z.length + Z'.length + 1)) + 6 * (Z.length + Z'.length + 1) := by ring
    omega

/-- **The shared solver of a small triangle.** -/
def triangleSelGood : {P // TriangleSelGood P} := by
  obtain ⟨P₀, h₀⟩ := staticGood
  obtain ⟨P₁, h₁⟩ := shortSel
  obtain ⟨P, hP⟩ : Cheap fun n κ => P₁.unit n (κ + P₀.unit n 0) := by cheap
  refine ⟨P, fun n κ Z a b d e v B F lo f low hZ hab hm hB hF hr => ?_⟩
  obtain ⟨-, g2⟩ := h₀ n Z a b d e hZ hm
  have hr' : RangeLIS.BelowHalf.Sel.NameReads f low (κ + P₀.unit n 0) B.n0 B.n1 F lo := ⟨fun i z h => ⟨(hr.1 i z h).1, (hr.1 i z h).2.trans (Nat.le_add_right _ _)⟩, fun i h1 h2 => ⟨(hr.2 i h1 h2).1, (hr.2 i h1 h2).2.trans (Nat.le_add_right _ _)⟩⟩
  obtain ⟨q1, q2⟩ := h₁ n (κ + P₀.unit n 0) Z a b v B F lo f low (fun x z => (transferT Z).val.readT x b z) hZ.sorted hZ.keys hab hm hB hF hr' (fun x z h => by
    have h' : x ≤ z := h.2.2
    exact ⟨(g2 x b z h' hab).1, (g2 x b z h' hab).2.trans (Nat.le_add_left _ _)⟩)
  have le : P₁.unit n (κ + P₀.unit n 0) ≤ P.unit n κ := hP n κ
  refine ⟨q1.trans (Nat.mul_le_mul_right _ le), fun i x l h i1 i2 hx => ?_⟩
  obtain ⟨⟨w1, w2⟩, w3, w4⟩ := q2 i x l h i1 i2 hx
  exact ⟨⟨w1, w2.trans le⟩, w3, w4.trans le⟩

end RangeLIS.Curve
