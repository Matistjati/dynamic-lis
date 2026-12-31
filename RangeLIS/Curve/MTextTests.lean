import RangeLIS.Curve.QRawFinal

/-!
# Paper, §11 and §13: `lem:term-tests` and `lem:dates`

**Paper:** `lem:term-tests`, `lem:dates`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.MText

open DynLIS.CubeOuter (Price lg)

variable {ι : Type} [DecidableEq ι] {R : RawS ι} {f : Factor} {lay : ι → Layer} {κ q : ℕ} {φ P : UsualS → ℕ} {ψ e P' : HighS ι → ℕ}

/-- **`lem:term-tests` (a)**: "Let a high rectangle be dense at two dates, and let `k ≥ 1` events between them concern it. Let the changes of both legs in each layer have screens with the price `P` and `≲ k` flags. Suppose that for `ℓ` boxes both corridor boxes lie in the rectangle, and that for each of the four pairs at the ends of
the corridors the first contacts are given in all but at most `Q/20` layers. Then (same) is tested for all of them in `≲ 1+ℓ+k+P` time, and `≲ k` boxes fail."
`h` is the rectangle of the list `R` of the terms that have changed (`R.Good`: dense, `cells`; the screens of the legs with `ψ h` flags and the price `P' h`, `legs`), `L` the ordered list of the pairs of boxes with the notes of the contacts (`Sound`), `ℓ = |L|`, `q ≥` number of layers. The answer is the list of the boxes that fail.
For every other box with both boxes in the rectangle and every layer with four contacts `s`, both differences of the legs are constant on `I_d × P_d` and `P_d × J_d`: this is what (same), `Test.same`, asks. -/
theorem lem_term_tests_a (hR : R.Good f lay κ q φ P ψ e P') {h : HighS ι} (hh : h ∈ R.high) {L : List (Case (Notes ι))} (ok : ∀ x ∈ L, Sound R f lay q x) (w : Whole L) (o : L.Pairwise Case.Before) :
    let r := bothT L.toArray h
    r.val.length ≤ q * (4 * ψ h) ∧
      r.cost ≤ 8 * (Nat.log 2 (L.length + 1) + 2) + 2 * L.length + 11 + q * (L.length * (4 * q + 4 * κ + 20) + 4 * κ + 4 * P' h + 14) ∧
      ∀ (i : ℕ) (hi : i < L.length), i ∉ r.val → (∀ d, within (L[i].box d) h.box = true) → ∀ l ∈ h.layers, ∀ s : Bool → Bool → ℤ, (∀ d e, List.lookup l.name (L[i].note d e) = some (s d e)) →
        ∀ d, FlatOn (lay l.name).FA (lay l.name).first.gain ⟨(L[i].box d).r₁, (L[i].box d).r₂, s d false, s d true⟩ ∧
          FlatOn (lay l.name).FC (lay l.name).last.gain ⟨s d false, s d true, (L[i].box d).c₁, (L[i].box d).c₂⟩ := by
  obtain ⟨⟨a1, -⟩, a2, a3⟩ := bothT_spec hR hh ok w o
  have c := List.countP_le_length (p := fun x : Case (Notes ι) => within (x.box false) h.box) (l := L)
  refine ⟨a1.trans (Nat.mul_le_mul_right _ (hR.few h hh)), a2.trans ?_, a3⟩
  gcongr

/-- **`lem:term-tests` (b)**: "Let the functions `eq:border` be given by runs with `≲ k` jumps. For an ordered list of `ℓ` corridor boxes of one date in the rectangle, the conditions of (border) on these functions are tested in `≲ 1+ℓ+k` time, and `≲ k` boxes fail."
The runs are `h.edge` (`R.Good`, `edges`), at most `P' h` of them; `e h ≥` number of events (`lines`). `d` is the date of the boxes. A box that does not fail and meets the rectangle lies in it, and if the box of the other date does not, the difference is constant along the box on the four border lines: `Lines`, as `Test.edge` asks. -/
theorem lem_term_tests_b (hR : R.Good f lay κ q φ P ψ e P') {h : HighS ι} (hh : h ∈ R.high) {L : List (Case (Notes ι))} (w : Whole L) (o : L.Pairwise Case.Before) (d : Bool) :
    let r := aloneT L.toArray h d
    r.val.length ≤ 4 + 8 * e h ∧ r.cost ≤ 8 * (Nat.log 2 (L.length + 1) + 2) + 15 * L.length + 8 * P' h + 43 ∧
      ∀ (i : ℕ) (hi : i < L.length), i ∉ r.val → meets (L[i].box d) h.box = true →
        within (L[i].box d) h.box = true ∧ (within (L[i].box !d) h.box = false → Lines f.gain (L[i].box d) h.box) := by
  obtain ⟨⟨a1, -⟩, a2, a3⟩ := aloneT_spec hR hh w o d
  have c := List.countP_le_length (p := fun x : Case (Notes ι) => within (x.box d) h.box) (l := L)
  exact ⟨a1, a2.trans (by omega), a3⟩

/-- **`lem:dates`**: "Let every region prepare `lem:adoptions`, `lem:edges`, `lem:endpoints` for its high rectangles, let the low rectangles of large regions have screens and values for any two dates of their life with a price `P` and `≲ k` flags, and let each region that is replaced leave the difference between its last and its first
transfer. Consider two dates `τ₁ ≤ τ₂` with `k` events of the group between them, and for each date an ordered list of `ℓ` corridor boxes of this group, with the first contacts of their paths. Then all tests of `def:certified` for the group are made in `≲ 1+ℓ+k+∑P` time with `≲ k` flags. The sum is over the terms of large regions
that exist at `τ₁` or at `τ₂` and are concerned by an event between these dates."
`G` is the history of the group, `Q` what the regions have left (`Services.Good`), `serve C` the services of a term that lives at both dates (`TermOk`: two dates of its life). `TestGood … N κ τ`: for every ordered list of `ℓ` boxes with their notes the answers are right, at most `N` flags, cost at most `κ (ℓ+1) + τ`.
`seen = (u..t) · levels · (w+1)` is `≲ k`; `used PC u t s` is the sum of the prices over the terms at the date `s` that are concerned. -/
theorem lem_dates : ∃ P : Price, ∀ (ι : Type) [DecidableEq ι] (f : ℕ → Factor) (k : ℕ) (G : History) (w κ φ q n u t : ℕ) (PC : Term → ℕ) (Q : Services) (serve : Term → Steps (TermS ι)) (lay : ι → Layer),
    G.Good w → Q.Good G n κ φ PC → u ≤ t → Between (f k) G u t → (∀ C, Lasting G u t C → (serve C).cost ≤ κ ∧ TermOk (f k) lay κ φ q C (PC C) (G.count C.dom u t) (serve C).val) →
    4 * (G.e - G.d) + 1 ≤ n → seen G w u t ≤ n →
    TestGood f (fun _ => GroupNote Q serve G.y u t (f k) lay q) k (gapT Q serve G.y u t) (40 * (q + 1) * (φ + 1) * seen G w u t) (P.unit n κ * (q + 1) ^ 2)
      (P.unit n κ * (q + 1) ^ 2 * (seen G w u t + G.used PC u t u + G.used PC u t t + 1)) :=
  ⟨groupTestGood.1, fun ι _ => groupTestGood.2 ι⟩

end RangeLIS.Curve.MText
