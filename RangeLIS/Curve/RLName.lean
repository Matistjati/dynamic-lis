import RangeLIS.Curve.RJLine
import RangeLIS.Curve.RLayerStatements
import RangeLIS.Curve.RSwapGood

/-!
# R5, one name

**Paper:** `lem:layer-solvers`.

"For each name keep the weights frozen while first calculating the change in `W_i`. Use R3 with the implicit switch tree from R2 on the old restricted oracle … it supplies `O(c)` unit weight changes in R4 on the second product. Use R4 with the second screen for `C'`."

* `unitsT_spec`: the unit intervals of a function given by runs; their number is the first value and the variation (`climb`).
* `path_close`, `units_few`: a maximum changes by at most `k` in `k` steps, and its change has at most `3 k` unit intervals.
* **`nameGood`**: the program `nameT`, for any change of the first product (weights or leg) and of the second leg.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf (Dual.sign Dual.Base Dual.Roots Dual.Is Dual.ReadsMat)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins)
open RangeLIS.BelowHalf.Store (Cold Vec Table VecGood TableGood vecGood tableGood Splits)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

/-! ### Unit intervals -/

theorem copiesT_spec (w : Bool × ℤ × ℤ) (r : List (Bool × ℤ × ℤ)) : ∀ k, (unitsT.copiesT w k r).val = List.replicate k w ++ r ∧ (unitsT.copiesT w k r).cost = k + 1
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
    have := copiesT_spec w r k
    refine ⟨by simp only [unitsT.copiesT, val_bind, val_pure, this.1, List.replicate_succ, List.cons_append], ?_⟩
    simp only [unitsT.copiesT, cost_bind, cost_tick, cost_pure]; omega

theorem total_append (p : ℤ) : ∀ a b : List (Bool × ℤ × ℤ), total (a ++ b) p = total a p + total b p
  | [], b => by simp [total]
  | w :: a, b => by rw [List.cons_append, total_cons, total_cons, total_append p a b]; ring

theorem total_replicate (p : ℤ) (w : Bool × ℤ × ℤ) : ∀ k : ℕ, total (List.replicate k w) p = if w.2.1 ≤ p ∧ p ≤ w.2.2 then k * Dual.sign w.1 else 0
  | 0 => by simp [total]
  | k + 1 => by
    rw [List.replicate_succ, total_cons, total_replicate p w k]
    split_ifs <;> push_cast <;> ring

/-- The unit intervals of `g - u` on `l … h`. -/
theorem unitsT_spec {g : ℤ → ℤ} {h : ℤ} : ∀ (P : List Piece) (l u : ℤ), Splits g h l P →
    (∀ p, l ≤ p → p ≤ h → total (unitsT h u P).val p = g p - u) ∧ (∀ p, p < l → total (unitsT h u P).val p = 0) ∧ (unitsT h u P).val.length = climb P u ∧ (unitsT h u P).cost = 2 * P.length + climb P u + 1
  | [], l, u, H => ⟨fun p h1 h2 => by simp only [Splits] at H; omega, fun _ _ => rfl, rfl, rfl⟩
  | r :: P, l, u, ⟨h1, h2, h3⟩ => by
    obtain ⟨a1, a2, a3, a4⟩ := unitsT_spec P (r.2.1 + 1) r.2.2 h3
    have c := copiesT_spec (decide (u < r.2.2), r.1, h) (unitsT h r.2.2 P).val (r.2.2 - u).natAbs
    have e : (((r.2.2 - u).natAbs : ℤ)) * Dual.sign (decide (u < r.2.2)) = r.2.2 - u := by
      by_cases d : u < r.2.2
      · rw [decide_eq_true d]; simp only [Dual.sign, if_true]; omega
      · rw [decide_eq_false d]; simp only [Dual.sign, Bool.false_eq_true, if_false]; omega
    have v : (unitsT h u (r :: P)).val = List.replicate (r.2.2 - u).natAbs (decide (u < r.2.2), r.1, h) ++ (unitsT h r.2.2 P).val := by
      simp only [unitsT, val_bind]; exact c.1
    refine ⟨fun p p1 p2 => ?_, fun p p1 => ?_, ?_, ?_⟩
    · rw [v, total_append, total_replicate]
      simp only [e]
      rw [if_pos ⟨by omega, p2⟩]
      by_cases d : p ≤ r.2.1
      · rw [a2 p (by omega), h2 p p1 d]; ring
      · rw [a1 p (by omega) p2]; ring
    · rw [v, total_append, total_replicate]
      simp only []
      rw [if_neg (by omega), a2 p (by omega)]; rfl
    · rw [v, List.length_append, List.length_replicate, a3]; rfl
    · simp only [unitsT, cost_bind, cost_tick, c.2, a4, List.length_cons, climb]; omega

/-! ### The change of a maximum -/

theorem path_close {S : Shape} {k : ℕ} {M M' : Mat} (h : Path S k M M') {p j : ℤ} (f : S.Feas p j) : |M' p j - M p j| ≤ k := by
  induction h with
  | refl _ => simp
  | @step k M M' M'' _ h _ ih =>
    have : |M'' p j - M' p j| ≤ 1 := by
      obtain ⟨A, h | h⟩ := h
      · by_cases a : A p j
        · rw [h.gain p j a]; simp
        · rw [h.same p j f a]; simp
      · by_cases a : A p j
        · rw [h.gain p j a]; simp
        · rw [h.same p j f a]; simp
    rw [abs_le] at *; push_cast; omega

theorem top_close {r₀ r₁ c₀ c₁ : ℤ} {k : ℕ} {M M' : Mat} {b b' G G' : ℤ → ℤ} (h : Path (full r₀ r₁ c₀ c₁) k (weighted b M) (weighted b' M')) (hG : Top (full r₀ r₁ c₀ c₁) b M G)
    (hG' : Top (full r₀ r₁ c₀ c₁) b' M' G') {j : ℤ} (hj : c₀ ≤ j ∧ j ≤ c₁) : (G' j - G j).natAbs ≤ k := by
  obtain ⟨p, f, e⟩ := hG.hit j (col_full.2 hj)
  obtain ⟨p', f', e'⟩ := hG'.hit j (col_full.2 hj)
  have a := path_close h f; have a' := path_close h f'
  have c := hG'.le p j f; have c' := hG.le p' j f'
  simp only [weighted, abs_le] at a a'
  omega

/-! ### The program -/

/-- What one name needs: the first product changes from `f_i + A` to `f'_i + A'`, the second leg from `C` to `C'`. -/
def NameGood (P : Price) : Prop := ∀ (n κ k₁ φ₁ ρ₁ k₂ φ₂ ρ₂ : ℕ) (K : Birth) (O : Origin) (s : LayerSolver) (f A C f' A' C' : Mat) (rf ra rc : Entry) (Q₁ Q₂ : Screen) (i : ℤ), K.Good O n κ → s.Is K O f A C →
  rf.Reads K.X.left f κ → ra.Reads K.X.right A κ → rc.Reads K.right C κ → K.X.i₀ ≤ i → i ≤ K.X.i₁ →
  Q₁.Good K.X.right (change (f i) (f' i) A A') κ φ₁ ρ₁ → Path K.X.right k₁ (weighted (f i) A) (weighted (f' i) A') →
  Q₂.Good K.right (fun p j => C' p j - C p j) κ φ₂ ρ₂ → Path K.right k₂ C C' →
  ∃ R' W' G', Top K.X.right (f' i) A' W' ∧ Dual.Is (K.base i) K.right (O.b i) (O.G i) (O.g i) (O.u i) R' C' W' G' ∧
    ∀ L F, Table.Is K.X.i₀ K.X.i₁ L F → Table.Is K.X.i₀ K.X.i₁ (nameT K s rf ra rc Q₁ Q₂ L i).val (fun j => if j = i then some R' else F j) ∧
      (nameT K s rf ra rc Q₁ Q₂ L i).cost ≤ P.unit n κ * (k₁ + φ₁ + ρ₁ + k₂ + φ₂ + ρ₂ + 1)

/-- **One name.** -/
def nameGood : {P // NameGood P} := by
  obtain ⟨P₁, h₁⟩ := tableGood
  obtain ⟨P₂, h₂⟩ := lineGood
  obtain ⟨P₃, h₃⟩ := runsGood
  obtain ⟨P₄, h₄⟩ := swapGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => 2 * P₁.unit n 0 + P₂.unit n κ + P₃.unit n (P₂.unit n κ + κ) + 10 + 3 * P₄.unit n κ := by cheap
  refine ⟨P, fun n κ k₁ φ₁ ρ₁ k₂ φ₂ ρ₂ K O s f A C f' A' C' rf ra rc Q₁ Q₂ i hK hs h1 h2 h3 i1 i2 q₁ p₁ q₂ p₂ => ?_⟩
  have hn := hP n κ
  beta_reduce at hn
  have hX := hK.slab
  obtain ⟨F₀, t0, live⟩ := hs.live
  obtain ⟨R, W, G, eR, tW, lR⟩ := live i i1 i2
  obtain ⟨I, g1, g2, g3⟩ := h₂ n κ K.X K.pick O.f O.A f A rf ra s.J hX hK.pick hK.names hK.legs hs.joint hs.names hs.legs h1 h2 i K.X.x₀ K.X.x₁ K.X.p₀ K.X.p₁
    ⟨⟨i1, i2⟩, ⟨le_rfl, hX.pivots.1⟩, le_rfl, hX.sites.1, le_rfl⟩ le_rfl hX.pivots.1 le_rfl
  obtain ⟨W₁, tW₁, -⟩ := exists_top_off hX.sites.1 hX.pivots.1 (f' i) A' (fun _ => 0)
  have r := h₃ (Vec × Sw) n (P₂.unit n κ + κ) φ₁ ρ₁ k₁ K.axes (lineSolver K.pick K.X rf ra s.J i K.X.x₀ K.X.x₁ K.X.p₀ K.X.p₁) Q₁ I A A' (f i) (f' i) W W₁ _
    ⟨hX.sites, ⟨hX.pivots.1, hX.pivots.2, hK.pivots⟩, hX.depth⟩ (g1.mono (by omega)) g2 tW tW₁ (q₁.mono (by omega) le_rfl) p₁
  set g := runsT (lineSolver K.pick K.X rf ra s.J i K.X.x₀ K.X.x₁ K.X.p₀ K.X.p₁) Q₁ K.axes (lineStart K.X.x₀ K.X.x₁).val
  obtain ⟨⟨r0, -⟩, r2, r3⟩ := r
  have r1 : Splits (fun j => W₁ j - W j) K.X.p₁ K.X.p₀ g.val := r0
  obtain ⟨u1, -, u3, u4⟩ := unitsT_spec g.val K.X.p₀ 0 r1
  have few : climb g.val 0 ≤ 3 * k₁ := by
    rw [climb_eq r1 hX.pivots.1]
    have a := top_vary hX.sites.1 hX.pivots.1 p₁ tW tW₁
    have b := top_close p₁ tW tW₁ (j := K.X.p₀) ⟨le_rfl, hX.pivots.1⟩
    simp only [sub_zero]; exact Nat.le_trans (Nat.add_le_add b a) (by omega)
  set ws := unitsT K.X.p₁ 0 g.val
  obtain ⟨b1, b2, b3, b4⟩ := hK.axes i
  have eS : full (K.base i).lo (K.base i).hi (K.base i).x0 (K.base i).x1 = K.right := by rw [b1, b2, b3, b4]; rfl
  have sw := h₄ n κ φ₂ ρ₂ k₂ (K.base i) O.C (O.b i) (O.G i) (O.g i) (O.u i) (by rw [eS]; exact hK.base i i1 i2) (by rw [b1, b2]; exact hX.pivots.2) (by rw [b3, b4]; exact hK.ends.2) R C C' W G rc Q₂ ws.val
    (by rw [eS]; exact lR) (by rw [eS]; exact h3) (by rw [eS]; exact p₂) (by rw [eS]; exact q₂)
  rw [eS] at sw
  obtain ⟨G', s1, -, -, s4⟩ := sw
  refine ⟨(swapT (K.base i) rc Q₂ R ws.val).val.1, fun p => W p + total ws.val p, G', ⟨fun x p k => ?_, fun p k => ?_⟩, s1, fun L F hL => ?_⟩
  · have e := u1 p (feas_full.1 k).2.1 (feas_full.1 k).2.2
    have := tW₁.le x p k
    rw [e]; omega
  · have e := u1 p (col_full.1 k).1 (col_full.1 k).2
    obtain ⟨x, x1, x2⟩ := tW₁.hit p k
    exact ⟨x, x1, by rw [e]; omega⟩
  · have t := fun T F (h : Table.Is K.X.i₀ K.X.i₁ T F) => (h₁ Dual.Roots n K.X.i₀ K.X.i₁ hX.names.1 hX.names.2).2 T F h i i1 i2
    have e0 : (s.L.get i).val = some R := (t _ _ t0).1.1.trans eR
    have ev : (nameT K s rf ra rc Q₁ Q₂ L i).val = (L.put i (swapT (K.base i) rc Q₂ R ws.val).val.1).val := by
      unfold nameT
      rw [val_bind, e0]; rfl
    have ec : (nameT K s rf ra rc Q₁ Q₂ L i).cost =
        (s.L.get i).cost + ((lineStart K.X.x₀ K.X.x₁).cost + (g.cost + (ws.cost + ((swapT (K.base i) rc Q₂ R ws.val).cost + (L.put i (swapT (K.base i) rc Q₂ R ws.val).val.1).cost)))) := by
      unfold nameT
      rw [cost_bind, e0]; rfl
    rw [ev, ec]
    refine ⟨((t _ _ hL).2 _).1, ?_⟩
    have c1 := (t _ _ t0).1.2; have c2 := ((t _ _ hL).2 (swapT (K.base i) rc Q₂ R ws.val).val.1).2
    rw [u3] at s4
    set T := k₁ + φ₁ + ρ₁ + k₂ + φ₂ + ρ₂ + 1 with hT
    have d1 : P₃.unit n (P₂.unit n κ + κ) * (k₁ + φ₁ + ρ₁ + 1) ≤ P₃.unit n (P₂.unit n κ + κ) * T := Nat.mul_le_mul_left _ (by omega)
    have d2 : P₄.unit n κ * (k₂ + climb g.val 0 + φ₂ + ρ₂ + 1) ≤ P₄.unit n κ * (3 * T) := Nat.mul_le_mul_left _ (by omega)
    have d3 : 2 * P₁.unit n 0 + P₂.unit n κ ≤ (2 * P₁.unit n 0 + P₂.unit n κ) * T := Nat.le_mul_of_pos_right _ (by omega)
    have d4 : (2 * P₁.unit n 0 + P₂.unit n κ + P₃.unit n (P₂.unit n κ + κ) + 10 + 3 * P₄.unit n κ) * T ≤ P.unit n κ * T := Nat.mul_le_mul_right _ hn
    have d5 : (2 * P₁.unit n 0 + P₂.unit n κ + P₃.unit n (P₂.unit n κ + κ) + 10 + 3 * P₄.unit n κ) * T = (2 * P₁.unit n 0 + P₂.unit n κ) * T + P₃.unit n (P₂.unit n κ + κ) * T + 10 * T + P₄.unit n κ * (3 * T) := by ring
    omega

end RangeLIS.Curve
