import RangeLIS.Curve.KSmTermRenew
import RangeLIS.Curve.KSmTermNode
import RangeLIS.Curve.IInduct

/-!
# The small tool: the clauses of `SmallOk` that do not depend on the loops

**Paper:** `lem:small`, `lem:small-lists`.

* **`flat_clause`**: `FlatTerm` and `Renews` for one ordinary term of the tool, from `Host` and `WrapIs`, in the words of `SmallOk` (`SmallTool.one`).
* **`node_clause`**: the clause about `nodeOf`, for the list of `build`.
* `Site.flat`, `Slight.flat`: one price for both.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price)
open RangeLIS.BelowHalf.Piece (Keep)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Few (quadAt)
open Ind (Truth Meaning)
open Ind.Comp (nodeOf)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS : Price} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ v i K' : ℕ}
  {W : Truth} {I : Ind.Place} {M : Meaning} {N : Ind.Num} {g : Gen} {D : ℕ} {shut : Bool} {e : Item} {f : SmallFlat σs} {C : Curve.Term}

/-- The price of the claims for an ordinary term, and of the number of terms at a node. -/
def Site.flat (PL PS : Price) (q : Site) : ℕ := (ordPrice₂ PS (parts PL PS).PM).1.unit q.n 0 + q.pen + 2 * Log.price₂.1.unit q.n 0 + q.fan + 5

theorem Slight.flat (PL PS : Price) : Slight (Site.flat PL PS) := ((((Slight.price _).add .pen).add ((Slight.const 2).mul (.price _))).add .fan).add (.const 5)

/-- **`FlatTerm` and `Renews`** for the term `e` of a small triangle, at any last date `v`, open or shut. -/
theorem flat_clause (hK : Quick K V PL PS) (H : Host W I M g D v shut q Z act s₀) (hi : s₀ + i = v) (he : e ∈ terms q (Z s₀)) (hw : WrapIs q Z act s₀ v (quadAt K q s₀ (Z s₀) act i) e (.inr f)) (hC : C.dom = boxOf e.term)
    (h0 : M.PC C = 0 ∧ M.AC C = 0) (hS : q.S = N.S) (hu : q.flat PL PS ≤ K') : let k := (smallTool K).one (.inr f) W.n (bits W.n)
    k.high C = false ∧ Ind.FlatTerm K' W I M k D g C ∧ Ind.Renews N K' W I M k D g C := by
  unfold Site.flat at hu
  obtain ⟨date, ver, h⟩ := flat_now hK H.given hi he hw
  exact ⟨rfl, flat_term hK H h hC h0.1 h0.2 (by omega) (by omega) (by omega) (by omega), flat_renews hS H h hC (by omega)⟩

/-- **The clause `nodeOf`** in the words of `SmallOk`. -/
theorem node_clause (hK : Quick K V PL PS) (hG : Given q Z act s₀ v) {p : Ind.Plot} (hq : siteAt p = q) (hZ : Z s₀ = p.pts) (hD : p.D = s₀) (hI : I.Ok W) (h1 : I.d ≤ q.d) (h2 : q.e ≤ I.e) (hu : q.flat PL PS ≤ K') :
    let L := ((smallTool K).build p).val.2
    ∀ b₁ ∈ L, (L.filter fun b₂ => b₂.2.isLeft && decide (nodeOf b₂.1 (bits W.n) 0 I.d I.e = nodeOf b₁.1 (bits W.n) 0 I.d I.e)).length ≤ K' := by
  have w : I.e - I.d < 2 ^ bits W.n := by
    have a : 64 * (W.n + 2) ≤ 2 ^ bits W.n := RangeLIS.PaperText.Below.two_pow_bits W.n
    have b : (64 * (W.n + 2) : ℤ) ≤ 2 ^ bits W.n := by exact_mod_cast a
    have c := hI.labels
    omega
  intro L b hb
  unfold Site.flat at hu
  exact (node_few hK hG hq hZ hD h1 h2 w b hb).trans (by omega)

/-- A smaller exponent. -/
theorem big_mono {B b b' : ℕ} {p : Ind.Par} {st : Ind.Stage} {κ₀ κ K' : ℕ} (h : Ind.Big B b p st κ₀ κ K') (hb : b' ≤ b) : Ind.Big B b' p st κ₀ κ K' := by
  have b1 : 1 ≤ 2 * bits p.n := by have := seven_bits p.n; omega
  have l : (2 * bits p.n) ^ b' ≤ (2 * bits p.n) ^ b := Nat.pow_le_pow_right b1 hb
  have k1 : 1 ≤ κ := (Nat.one_le_pow b _ b1).trans (h.read.1.trans h.read.2)
  exact ⟨h.par.mono l, h.deep, h.place.mono l, ⟨l.trans h.read.1, h.read.2⟩, (Nat.mul_le_mul l (Nat.pow_le_pow_right k1 hb)).trans h.up⟩

/-- **A price of B4 is below the constant of the contract.** -/
theorem slight_big {F : Site → ℕ} (hF : Slight F) (B : ℕ) : ∃ b : ℕ, ∀ (p : Ind.Par) (st : Ind.Stage) (κ₀ κ K' : ℕ) (W : Truth) (s : Site), Ind.Big B b p st κ₀ κ K' → W.Ok B → W.n = p.n → s.Good → s.n ≤ 12 * W.n → s.M = Sample.bins W.n → s.ws.length = W.Q → F s ≤ K' := by
  obtain ⟨P, k, h⟩ := hF
  obtain ⟨b, hb⟩ := Ind.unit_mild P k B
  refine ⟨b, fun p st κ₀ κ K' W s h1 h2 h3 h4 h5 h6 h7 => ((h s h4).trans (hb W s h5 h6 (h7.trans h2.layers))).trans ?_⟩
  have b1 : 1 ≤ 2 * bits p.n := by have := seven_bits p.n; omega
  have k1 : 1 ≤ κ := (Nat.one_le_pow b _ b1).trans (h1.read.1.trans h1.read.2)
  rw [h3]
  exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos k1)).trans h1.up

/-- `node_clause` as `SmallOk` asks for it, from the premises of the contract. -/
theorem node_ok (hK : Quick K V PL PS) (B : ℕ) : ∃ b : ℕ, ∀ (p : Ind.Par) (st : Ind.Stage) (κ₀ κ K' : ℕ) (W : Truth) (I : Ind.Place) (M : Meaning) (g : Gen) (q : Ind.Plot) (D v : ℕ) (shut : Bool),
    Ind.Big B b p st κ₀ κ K' → W.Ok B → W.n = p.n → Ind.Comp.Living W I st.N M g q D v shut → g.dom.Small → g.dom = q.dom →
    let L := ((smallTool K).build q).val.2
    ∀ b₁ ∈ L, (L.filter fun b₂ => b₂.2.isLeft && decide (nodeOf b₂.1 (bits W.n) 0 I.d I.e = nodeOf b₁.1 (bits W.n) 0 I.d I.e)).length ≤ K' := by
  obtain ⟨b, h⟩ := told B
  obtain ⟨b', h'⟩ := slight_big (Slight.flat PL PS) B
  refine ⟨max b b', fun p st κ₀ κ K' W I M g q D v shut h1 h2 h3 h4 h5 h6 => ?_⟩
  have t := h p st κ₀ κ K' W I M g q D v shut (big_mono h1 (le_max_left _ _)) h2 h3 h4 h5 h6
  have e := siteAt_eq h4.fix
  obtain ⟨-, s2, s3, s4⟩ := t.size
  exact node_clause hK t.given rfl t.start rfl h4.place (by rw [e]; exact h4.box.2.1) (by rw [e]; exact h4.box.2.2) (h' p st κ₀ κ K' W _ (big_mono h1 (le_max_right _ _)) h2 h3 t.given.site s2 s3 s4)

end RangeLIS.Curve.Little
