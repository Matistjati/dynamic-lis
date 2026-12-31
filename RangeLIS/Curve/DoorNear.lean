import RangeLIS.Curve.ERightGood
import RangeLIS.Curve.CLife
import RangeLIS.Curve.TMild

/-!
# E2 at one small high cell: the program `SmallTool.near`

**Paper:** `lem:pick`.

| text | here |
|---|---|
| E2, "the exact best of the layer" at a small high cell | `nearT`: `Fast.nearT` at the state `Kept` of one term: the cell of B4 and its selectors |
| "A layer that is an empty draw" | is a copy in `cell.lays` with its own selector (`fullT`, `fastBuildT`), so the number `γ` of the draw is the number of the layer; nothing is looked up |
| both cases of `Num` | one program; it does not get `q`.  The width of a chunk comes from the points at the birth (`Fast.D`), and `Num.Ok.few` bounds the price by `q` on RIGHT, LEFT and CENTER |

* `Nears`: "the small tool uses this program".
* `Told`: the life of the triangle in the file as a story of B4; `Keeps`: the terms of the tool are those of `quadAt`.
* **`near_one`**: with them and `Few.Right`, the clause of E2 for each high term at every date of the life.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open Steps
open RangeLIS.Curve.Little (Kit Site Given Story)
open RangeLIS.Curve.Few (Quad quadAt Right Clause)
open DynLIS.CubeOuter (Price)
open RangeLIS.PaperText.Below (bits)

variable {σs σl : Type}

/-- **What a small high cell keeps for E2**: the numbers of its triangle, the cell of B4, its selectors. -/
structure Kept (σl : Type) where
  site : Site
  cell : Little.High σl
  fast : Few.Fast

/-- **E2 at the layer `γ`**, at the date `t`: the program for `SmallTool.near`. -/
def nearT (K : Kit σs σl) (h : Kept σl) (t γ : ℕ) (x j : ℤ) : Steps (Option ℤ) := h.fast.nearT K h.site h.cell t γ x j

/-- **The small tool uses the program.**  `site`: the numbers of B4 for a plot. -/
structure Nears (T : SmallTool) (K : Kit σs σl) where
  site : Plot → Site
  kept : T.High → Kept σl
  near : ∀ (fx : Fix) (h : T.High) (t γ : ℕ) (x j : ℤ), T.near fx h t γ x j = nearT K (kept h) t γ x j
  stand : ∀ h : T.High, (T.high.stand h).length = (kept h).cell.lays.length

/-- The corners of a term of paper 2 as a box. -/
def boxAt (t : BelowHalf.Term) : Box := ⟨t.l, t.h, t.v, t.w⟩

/-- **The triangle `q` until the date `v` is the story `Z`, `act`** of B4.  This says nothing about a program. -/
structure Told (W : Truth) (I : Place) (N : Num) (q : Plot) (v : ℕ) (s : Site) (Z : ℕ → List WaveLIS.Point) (act : ℕ → Little.Act) : Prop where
  given : Given s Z act q.D v
  start : Z q.D = q.pts
  size : s.S = N.S ∧ s.n ≤ 12 * W.n ∧ s.M = Sample.bins W.n ∧ s.ws.length = W.Q
  /-- the events of the story are those of the file on the span; the scores alone would not fix the slots -/
  acts : ∀ t, q.D ≤ t → t < v → act t = (((I.sub q.dom q.D).own W t (t + 1)).head?).map fun e => (e.ins, e.c)
  score : ∀ t, q.D ≤ t → t ≤ v → ∀ x j, q.dom.Owns x j → Story.T s Z t x j = I.score W t x j

/-- The high term `h`, number `i` of the tool, is a term of the triangle `D` of B4 and E2. -/
def Holds₂ (T : SmallTool) {K : Kit σs σl} (U : Nears T K) (q : Plot) (D : Quad σs σl) (i : ℕ) (h : T.High) : Prop :=
  ∃ e c E, e ∈ D.tri.part.entries ∧ e.term.kind = .high ∧ ((T.build q).val.2[i]?).map Prod.fst = some (boxAt e.term) ∧
    (D.tri.cells.get e.id).val = some (.high c) ∧ (D.fast.get e.id).val = some E ∧ U.kept h = ⟨U.site q, c, E⟩

/-- **What is owed for the state of the tool**: after every life its high terms are those of `quadBuildT`, `quadEventT`. -/
def Keeps (T : SmallTool) {K : Kit σs σl} (U : Nears T K) : Prop :=
  ∀ (W : Truth) (I : Place) (N : Num) (q : Plot) (v : ℕ) (shut : Bool) (Z : ℕ → List WaveLIS.Point) (act : ℕ → Little.Act),
    q.fx = ⟨N, W.seed, bits W.n, I⟩ → q.dom.Small → Told W I N q v (U.site q) Z act →
    ∀ (i : ℕ) (h : T.High), (T.at W I q v shut).val.2[i]? = some (.inl h) → Holds₂ T U q (quadAt K (U.site q) q.D q.pts act (v - q.D)) i h

/-- **E2 at one high term of a small triangle**, at every date `t` of its life. -/
theorem near_one {T : SmallTool} {K : Kit σs σl} {U : Nears T K} {P : Price} {k : ℕ} (hR : Right K P k) (hU : Keeps T U) {W : Truth} {I : Place} {N : Num} {q : Plot} {v : ℕ} {shut : Bool}
    {Z : ℕ → List WaveLIS.Point} {act : ℕ → Little.Act} (hf : q.fx = ⟨N, W.seed, bits W.n, I⟩) (hs : q.dom.Small) (hT : Told W I N q v (U.site q) Z act) {i : ℕ} {h : T.High} (hh : (T.at W I q v shut).val.2[i]? = some (.inl h)) {b : Box}
    (hb : ((T.build q).val.2[i]?).map Prod.fst = some b) {t : ℕ} (h1 : q.D ≤ t) (h2 : t ≤ v) {x j : ℤ} (ho : b.Owns x j) (hq : q.dom.Owns x j) {y : ℕ} (hy : q.pts.length ≤ N.S * y ^ 2) :
    ∃ ls : Steps (List ℕ), ls.val = List.range (T.high.stand h).length ∧ Clause ls (fun γ => T.near q.fx h t γ x j) x j (I.score W t x j) ((U.site q).unit P k) y := by
  obtain ⟨e, c, E, he, hk, box, hc, hE, kept⟩ := hU W I N q v shut Z act hf hs hT i h hh
  have hi : q.D + (v - q.D) ≤ v := by omega
  rw [← hT.start] at he hc hE hy
  obtain ⟨-, F⟩ := hR.few _ Z act q.D v hT.given (v - q.D) hi
  have hx : e.term.Has x j := by
    rw [hb, Option.some_inj] at box
    subst box
    obtain ⟨⟨⟨a, b⟩, c, d⟩, f⟩ := ho
    exact ⟨a, b, c, d, f⟩
  obtain ⟨c1, c2, ps, A, B, c3, c4⟩ := F e he hk t h1 (by omega) x j hx y (by rw [hT.size.1]; exact hy)
  generalize hD : quadAt K (U.site q) q.D (Z q.D) act (v - q.D) = D at *
  have lay : (D.layersT e).val = List.range (T.high.stand h).length := by
    rw [U.stand, kept, List.range_eq_range']
    simp only [Quad.layersT, val_bind, hc, val_lenL, (Few.nums_spec _ _).1]
  have near : ∀ γ, (T.near q.fx h t γ x j).val = (D.nearT K (U.site q) e t γ x j).val ∧ (T.near q.fx h t γ x j).cost ≤ (D.nearT K (U.site q) e t γ x j).cost := fun γ => by
    rw [U.near, kept]
    refine ⟨?_, ?_⟩
    · simp only [Quad.nearT, nearT, val_bind, hc, hE]
    · simp only [Quad.nearT, nearT, cost_bind, hc, hE]; omega
  refine ⟨D.layersT e, lay, c1, c2, ps, A, B, ?_, fun γ hγ => ?_⟩
  · rw [← hT.score t h1 h2 x j hq]; exact c3
  · rw [(near γ).1]; exact ⟨(c4 γ hγ).1, (near γ).2.trans (c4 γ hγ).2⟩

/-! ### The price -/

/-- The unit of B4 is a power of the logarithm, for each exponent `B` of `Truth.Ok`. -/
theorem unit_mild (P : Price) (k B : ℕ) : ∃ b : ℕ, ∀ (W : Truth) (s : Site), s.n ≤ 12 * W.n → s.M = Sample.bins W.n → s.ws.length = Sample.draws B W.n → s.unit P k ≤ (2 * bits W.n) ^ b := by
  obtain ⟨C, hC⟩ : ∃ C, C = P.c * 5 ^ P.e * (256 * (16 * (3 * B + 20) + 1)) ^ k := ⟨_, rfl⟩
  refine ⟨C + (P.e + 11 * k), fun W s h1 h2 h3 => ?_⟩
  obtain ⟨L, hL⟩ : ∃ L, L = bits W.n := ⟨_, rfl⟩
  have L1 : 1 ≤ L := hL ▸ one_le_bits W.n
  have a : DynLIS.CubeOuter.lg s.n ≤ 5 * L := by
    have e1 : DynLIS.CubeOuter.lg s.n ≤ DynLIS.CubeOuter.lg (12 * W.n) := DynLIS.CubeBlock.K3.lg_mono h1
    have e2 := Mild.lg_mul 12 W.n
    have e3 : DynLIS.CubeOuter.lg 12 = 4 := by decide
    have e4 := lg_le_bits W.n
    omega
  have b : s.M * (s.ws.length + 1) ≤ 256 * (16 * (3 * B + 20) + 1) * L ^ 11 := by
    rw [h2, h3]; unfold Sample.bins Sample.draws; rw [← hL]
    have : 16 * (3 * B + 20) * L ^ 5 + 1 ≤ (16 * (3 * B + 20) + 1) * L ^ 5 := by have := Nat.one_le_pow 5 L L1; nlinarith
    calc _ ≤ 256 * L ^ 6 * ((16 * (3 * B + 20) + 1) * L ^ 5) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  calc s.unit P k ≤ P.c * (5 * L) ^ P.e * (0 + 1) * (256 * (16 * (3 * B + 20) + 1) * L ^ 11) ^ k :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a _))) (Nat.pow_le_pow_left b _)
    _ = C * L ^ (P.e + 11 * k) := by rw [hC, mul_pow, mul_pow, ← pow_mul, pow_add]; ring
    _ ≤ (2 * L) ^ C * (2 * L) ^ (P.e + 11 * k) := by
      refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left (by omega) _)
      exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [← hL, ← pow_add]

end RangeLIS.Curve.Ind
