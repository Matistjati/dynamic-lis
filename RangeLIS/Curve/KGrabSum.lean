import RangeLIS.Curve.KPickEvent

/-!
# D4, the birth of a high cell: the sum (34) over the layers

**Paper:** `lem:high-step`.

| text | here |
|---|---|
| the birth of one layer, a statement | `LayerOk` |
| (23), `r ≲ S / V`, with the explicit factor `M` | `pick_thin` |
| (28), (34): `r (1 + G + F) ≲ S`, and the points `≤ p` | `layer_price` |
| all layers | `lays_bill` |
| all factors are powers of the logarithm | `birth_mild` |
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Tall

open RangeLIS.PaperText.Below (bits)
open RangeLIS.BelowHalf.Piece (Turns)
open RangeLIS.Curve.Little (Log)
open RangeLIS.Curve.Sample (bins)
open DynLIS.CubeOuter (Price lg)

/-- **The birth of one layer**: the state at the birth of the cell, and its price without the groups, `r (1 + G + F) + points` up to powers of the logarithm. -/
def LayerOk (B : ℕ) : Prop := Always B fun p st k κ₀ κ _ A Z W I q _ => ∀ P ∈ picks q, let r := layerT (A := A) q.fx q.dom q.p q.D q.pts P
  r.val.Good Z W p k κ₀ B κ I q (tms W I q) q.D ∧ (r.val.lay.ps.toList = P ∧ r.val.two.log.size = 0) ∧
    ∃ X, r.val.Bill Z W p k κ₀ (tms W I q) q.D X ∧ r.cost ≤ X + κ * (P.length * (1 + st.N.G + st.N.F) + q.pts.length + 1)

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B : ℕ} {I : Place} {q : Plot} {N : Num} {v : ℕ}

/-- **(23)** with its factor: `r V ≤ M S`. -/
theorem pick_thin (hW : W.Ok B) (hs : Site W I N q v) (hV : bins W.n ≤ N.V) {P : List WaveLIS.Point} (hP : P ∈ picks q) : P.length * N.V ≤ bins W.n * N.S := by
  obtain ⟨t1, -, -⟩ := top_facts hs hV
  obtain ⟨-, w, rfl⟩ := (picks_spec hW hs hV).2 P hP
  have size := BelowHalf.layer_size (bins W.n) (top W I q) q.pts (1 + w % top W I q)
  set P := BelowHalf.layer (bins W.n) (top W I q) q.pts (1 + w % top W I q)
  have p0 : 0 < q.p := (Nat.zero_le _).trans_lt hs.large.1
  have size' : P.length * top W I q ≤ bins W.n * q.p := size.trans (Nat.mul_le_mul_left _ hs.list.2.2)
  refine Nat.le_of_mul_le_mul_right ?_ p0
  calc P.length * N.V * q.p = P.length * (N.V * q.p) := by ring
    _ ≤ P.length * (N.S * top W I q) := Nat.mul_le_mul_left _ t1
    _ = N.S * (P.length * top W I q) := by ring
    _ ≤ N.S * (bins W.n * q.p) := Nat.mul_le_mul_left _ size'
    _ = _ := by ring

/-- **(34) for one layer**: "`r (1 + G + F) ≲ S`", and each point once. -/
theorem layer_price {r V G F M S m x κ : ℕ} (hV : 1 ≤ V) (hS : 1 ≤ S) (hM : 1 ≤ M) (h1 : G + F ≤ 2 * V) (h2 : r * V ≤ M * S) (h3 : m ≤ x) :
    κ * (r * (1 + G + F) + m + 1) ≤ 4 * κ * M * (S + x) := by
  have a : r * (1 + G + F) ≤ 3 * (M * S) := (Nat.mul_le_mul_left r (show 1 + G + F ≤ 3 * V by omega)).trans (by linarith)
  have b : S ≤ M * S := Nat.le_mul_of_pos_left _ hM
  have c : x ≤ M * x := Nat.le_mul_of_pos_left _ hM
  calc _ ≤ κ * (4 * (M * S) + 4 * (M * x)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- **All layers**: the groups with the factor 1, the programs with one bound for each layer. -/
theorem lays_bill {f : List WaveLIS.Point → Layer A} {g : List WaveLIS.Point → ℕ} {T : ℕ → ℕ} {D C : ℕ} : ∀ {Ps : List (List WaveLIS.Point)},
    (∀ P ∈ Ps, ∃ X, (f P).Bill Z W p k κ₀ T D X ∧ g P ≤ X + C) → ∃ x, List.Forall₂ (fun L x => L.Bill Z W p k κ₀ T D x) (Ps.map f) x ∧ (Ps.map g).sum ≤ x.sum + C * Ps.length
  | [], _ => ⟨[], .nil, by simp⟩
  | P :: Ps, h => by
    obtain ⟨X, c1, c2⟩ := h P List.mem_cons_self
    obtain ⟨x, d1, d2⟩ := lays_bill fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)
    refine ⟨X :: x, .cons c1 d1, ?_⟩
    simp only [List.sum_cons, List.map_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- What the programs of the birth cost for each unit of `S + p`: `Q` draws, `M` bins, `κ` for a layer. -/
def birthC (B n κ : ℕ) : ℕ := Sample.draws B n * (4 * κ * bins n) + (12 * Sample.draws B n + 40 * lg n + lg (12 * n) + 2 * Log.price.1.unit n 0 + 12)

theorem birth_mild (B e : ℕ) : Mild fun n _ => birthC B n ((2 * bits n) ^ e) := by
  have m1 : Mild fun n _ => (2 * bits n) ^ e := ⟨e, fun n K hK => Nat.le_mul_of_pos_right _ (Nat.pow_pos hK)⟩
  have m2 : Mild fun n _ => bins n := by
    unfold Sample.bins
    exact (Mild.const _).mul (Mild.pow ⟨1, fun n K hK => by rw [pow_one, pow_one]; nlinarith [Nat.zero_le (bits n), Nat.mul_le_mul_left (bits n) hK]⟩ 6)
  unfold birthC
  exact ((draws_mild B).mul (((Mild.const 4).mul m1).mul m2)).add (((((Mild.const 12).mul (draws_mild B)).add ((Mild.const 40).mul Mild.log)).add lg_twelve).add ((Mild.const 2).mul (Mild.unit _ (Mild.const 0))) |>.add (Mild.const 12))

/-- The sum of the birth. -/
theorem birth_sum {Q C M κ l l' U m S x k₁ k₂ k₃ k₄ k₅ k₆ k₇ X s : ℕ} (hm : m ≤ x) (hS : 1 ≤ S) (hC : C = 4 * κ * M * (S + x))
    (h1 : k₁ ≤ Q + 1) (h2 : k₂ ≤ Q + 1) (h3 : k₃ ≤ (40 * l + 5 * Q) * (m + 1)) (h4 : k₄ ≤ 2 * (Q + 1)) (h5 : k₅ ≤ s + Q + 1) (hs : s ≤ X + C * Q) (h6 : k₆ ≤ (l' + 3) * (m + 1)) (h7 : k₇ ≤ U) :
    k₁ + k₂ + k₃ + k₄ + k₅ + k₆ + k₇ ≤ (Q * (4 * κ * M) + (12 * Q + 40 * l + l' + 2 * U + 12)) * (S + x) + X := by
  obtain ⟨T, hT⟩ : ∃ T, T = S + x := ⟨_, rfl⟩
  have m1 : m + 1 ≤ T := by omega
  have pos : ∀ y : ℕ, y ≤ y * T := fun y => Nat.le_mul_of_pos_right _ (by omega)
  have a3 := h3.trans (Nat.mul_le_mul_left _ m1)
  have a6 := h6.trans (Nat.mul_le_mul_left _ m1)
  have := pos Q; have := pos U
  rw [← hT] at hC ⊢
  have e : (Q * (4 * κ * M) + (12 * Q + 40 * l + l' + 2 * U + 12)) * T = C * Q + 12 * (Q * T) + 40 * (l * T) + l' * T + 2 * (U * T) + 12 * T := by rw [hC]; ring
  have e3 : (40 * l + 5 * Q) * T = 40 * (l * T) + 5 * (Q * T) := by ring
  have e6 : (l' + 3) * T = l' * T + 3 * T := by ring
  rw [e]; omega

end RangeLIS.Curve.Ind.Tall
