import RangeLIS.Curve.DAll
import RangeLIS.Curve.RBirthGood
import RangeLIS.BelowHalf.PartBuild

/-!
# Paper, §5 and §6: `lem:cold`, `lem:cells`, `lem:terms` for general `M` and `V`, `lem:dense`

**Paper:** `lem:cells`, `lem:dense`, `lem:terms`, `lem:cold`.

`δ = 1/M`. Inequalities with `δ` are multiplied by `M`. `≲` is written with its factors.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.MText

open Finset

/-! ### `lem:cells` -/

section Cells
open RangeLIS.PaperText.Below RangeLIS.BelowHalf RangeLIS.Curve.Sample

/-- **`lem:cells`** (the mathematics): "Let the node have `m` points with heights in `(h₋,h₊]` at birth, and let `V ≥ 1`. The crossing is divided into `≲ 1` rectangles `[x₁,x₂] × [z₁,z₂]`, and every pair of the crossing is in exactly one of them.
At most one is *low*, and it has `Λ < 2V`. The others are *high*, and they have `Λ ≥ V` and `T₀(x,z) ≥ (1-2δ)Λ` for all pairs `(x,z)` of the rectangle."
The low pairs are closed under smaller intervals, and they are a product: the start of one low pair and the end of another make a low pair.  So they are the pairs of one rectangle (`lem_cells_low` in PCross.lean writes it down). The number of high rectangles is at most `(M (log m + 2))²`. -/
theorem lem_cells (N : Node) (one : SlotInj N.P₀) (hab : N.a ≤ N.b) (hM : 1 ≤ N.M) (hV : 1 ≤ N.V) :
    N.highs.card ≤ (N.M * (Nat.log 2 (span N.P₀ N.a N.b N.α N.β).card + 2)) ^ 2 ∧
    (∀ x j, N.Crosses x j → (¬ N.Low x j → ∃! κ, κ ∈ N.highs ∧ (N.rect κ).Has x j) ∧ (N.Low x j → ∀ κ ∈ N.highs, ¬ (N.rect κ).Has x j)) ∧
    (∀ x j, N.Low x j → N.T x j < 2 * N.V ∧ ∀ x' j', x ≤ x' → j' ≤ j → N.Low x' j') ∧
    (∀ x j x' j', N.Low x j → N.Low x' j' → N.Low x j' ∧ N.T x j' < 2 * N.V) ∧
    ∀ κ ∈ N.highs, N.V ≤ N.len κ ∧ ∀ x j, (N.rect κ).Has x j → N.Crosses x j ∧ N.M * N.len κ ≤ N.M * N.T x j + 2 * N.len κ := by
  refine ⟨cells_card hM hV, fun x j h => cells_partition hM hV h, fun x j h => ⟨low_length h, fun x' j' h1 h2 => ⟨?_, ?_⟩⟩, fun x j x' j' h h' => ⟨⟨h.1, h'.2⟩, low_length ⟨h.1, h'.2⟩⟩, fun κ hκ => ⟨?_, fun x j h => ?_⟩⟩
  · exact (tr_mono_start h1).trans_lt h.1
  · exact (tr_mono_end h2).trans_lt h.2
  · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := corners hκ
    exact (cell_loss one hab hM hV hκ ((has_iff hM hV hκ).2 ⟨a1, a3⟩)).1
  · have := cell_loss one hab hM hV hκ h
    exact ⟨this.2.2, this.2.1⟩

/-- **`lem:dense`**: "Let `t ≤ n^B` operations be given by a deterministic adversary. With probability at least `1 - n^{-B₀}` the following holds in the true history, for the grid and for the turned grid: every high rectangle of every slab, with every birth date
and every `V ≥ 1`, is dense at all dates until more than `δΛ` events have concerned it."  `AllDense` speaks of all spans `(x₁,z₂]` with `Λ ≥ 1` (`Use`), so also of every high rectangle for every `V`. Difference: `B` is a natural number and `B₀ = B`. -/
theorem lem_dense (B n X : ℕ) (hn : 1 ≤ n) (hX : X ≤ 12 * n) {Op Ans : Type} (W : World Op Ans) (hW : W.Ok X) (adv : List Ans → Op) (t : ℕ) (ht : t ≤ n ^ B) :
    1 - (n : ℝ) ^ (-(B : ℝ)) ≤ Pr {χ : Omega (draws B n) (bits n) | AllDense (bins n) (bits n) X n (W.pts W.init) (W.events adv t) (num χ)} :=
  all_dense B n X hn hX W hW adv t ht

end Cells

section Terms
open WaveLIS RangeLIS.BelowHalf
open DynLIS.CubeOuter (lg)

variable {M S m₀ N : ℕ} {Z : List Point} {x₀ x₁ : ℤ}

/-- **`lem:cells`**, last sentence: "If the points are given by slots, all rectangles and their spans are found in `≲ 1 + m` time."  The crossing of the node `[a,b]` with the middle `c` and `V = M·S`. `Crossing` says again what the rectangles are: all pairs, each once, low `Λ < 2V`, high `Λ ≥ V` and `eq:loss`.
Here the number of the rectangles together with the low one is at most `(M (lg m + 1))² + 1`. Difference: the program takes thresholds `V` that are multiples of `M`. -/
theorem lem_cells_time (hM : 2 ≤ M) (hS : 0 < S) (hZ : Sorted Z) (hx : x₀ ≤ x₁) (inside : ∀ z ∈ Z, x₀ < z.1 ∧ z.1 ≤ x₁) {a b c : ℤ} (h1 : a < c) (h2 : c ≤ b) (hN : Z.length ≤ N) :
    let r := crossS M S a c b (band Z a c) (band Z c b)
    Crossing (strip Z x₀ x₁) M S a c b r.val ∧ r.val.length ≤ (M * (lg N + 1)) ^ 2 + 1 ∧
      r.cost ≤ 27 * lg N * ((band Z a c).length + (band Z c b).length + 2) + 2 * ((M * (lg N + 1)) ^ 2 + 1) :=
  ⟨crossS_spec hM hS hZ hx inside h1 h2, crossS_size hM hS hZ inside h1 h2 hN⟩

/-- **`lem:terms`**: "Halve a range of heights again and again until a node has at most `m₀ ≥ 1` points, or only one height; such a node is a *leaf* and keeps all its pairs `x ≤ z`. Divide the crossings of the other nodes by `lem:cells`. The leaves and rectangles are the *terms*.
If there are `m` points, every pair belongs to exactly one term, there are `≲ 1 + m/m₀` of them, every height is a start, an end or the height of a point for `≲ 1` of them, and all are found in `≲ 1 + m` time. Afterwards the terms for a given pair or height are found in `≲ 1` time."
With `C = (M (lg m + 1))² + 1` rectangles in one crossing and `k` levels; "`y` belongs to a term" is `x₁ ≤ y ≤ z₂`, which contains the starts, the ends and the heights of the points. The bound on the number is multiplied by `m₀`. -/
theorem lem_terms (hM : 2 ≤ M) (hS : 0 < S) (hm : 1 ≤ m₀) (hZ : Sorted Z) (hx : x₀ ≤ x₁) (inside : ∀ z ∈ Z, x₀ < z.1 ∧ z.1 ≤ x₁) (hN : Z.length ≤ N) {a b : ℤ} (hab : a ≤ b) {k : ℕ} (hk : b - a < 2 ^ k) (id : ℕ) :
    let r := partS M S m₀ ((b - a).toNat + 1) a b id (band Z a b)
    let C := (M * (lg N + 1)) ^ 2 + 1
    let m := (band Z a b).length
    (∀ e ∈ r.val.1.entries, TermOk (strip Z x₀ x₁) M S m₀ a b Z e) ∧
    (∀ x z, a ≤ x → x ≤ z → z ≤ b → ∃ e ∈ r.val.1.entries, r.val.1.entries.filter (fun e => decide (e.term.Has x z)) = [e]) ∧
    m₀ * r.val.1.entries.length ≤ (C + 1) * (k * m) + m₀ ∧
    (∀ y, (r.val.1.entries.filter fun e => decide (e.term.l ≤ y ∧ y ≤ e.term.w)).length ≤ C * k + 1) ∧
    r.cost ≤ RangeLIS.BelowHalf.nodeCost M N * (2 * (k * m) + 1 + (k + 1) * m) ∧
    (∀ x z, a ≤ x → x ≤ z → z ≤ b → ∃ e ∈ r.val.1.entries, e.term.Has x z ∧ (findS x z r.val.1).val = some e ∧ (findS x z r.val.1).cost ≤ 2 * (C + 1) * k + 3) ∧
    ∀ y, (incidentS y r.val.1).val = r.val.1.entries.filter (fun e => decide (e.term.Sees y)) ∧ (incidentS y r.val.1).cost ≤ 2 * (C + 1) * k + 3 := by
  intro r C m
  have h : IsPart Z x₀ x₁ M S m₀ C a b r.val.1 := partS_spec hM hS hZ hx inside hN _ a b id hab (Nat.lt_succ_self _)
  have s := h.splits_le k hk
  have s' : r.val.1.splits ≤ k * m := (Nat.le_mul_of_pos_left _ hm).trans s
  refine ⟨h.entry, h.locate, ?_, fun y => ?_, ?_, fun x z h1 h2 h3 => findS_spec h h1 h2 h3 hk, fun y => ?_⟩
  · calc _ ≤ m₀ * ((C + 1) * r.val.1.splits + 1) := Nat.mul_le_mul_left _ h.entries_le
      _ = (C + 1) * (m₀ * r.val.1.splits) + m₀ := by ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ s) _
  · rw [← h.near y (fun e => decide (e.term.l ≤ y ∧ y ≤ e.term.w)) fun e he => of_decide_eq_true he]
    exact (List.length_filter_le _ _).trans (h.near_cost y k hk).1
  · have g := partS_cost (P := m₀) hM hS hZ inside hN _ a b id k hab (Nat.lt_succ_self _) hk
    exact g.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 s') 1) _))
  · obtain ⟨h1, -, h3⟩ := incidentS_spec h y hk
    exact ⟨h1, h3⟩

end Terms

/-! ### `lem:cold` -/

section Cold
open WaveLIS
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.BelowHalf.Sel (Marks MatReads legA legB)
open DynLIS.CubeOuter (Price)

/-- **`lem:cold`**: "Let a slab, an interval of heights with `m` points, and an antichain of `W` vertices of the closed slab with heights in this interval be given, whose legs can be read directly. The *sites* are the heights of this interval, or of a smaller one. Let an ordered family of inputs be given whose weights do not decrease with
the site and can be read directly. In `≲ 1+m+W` time one can build two selectors in the sense of `lem:shared`: one for the first legs `λ` with the weights `ω_i`, and one for the second legs `ρ` with the vertices `p` of the antichain as rows, the heights `z` of the interval as columns, and the weights
`w_i(p) = max_{x ≥ ξ_i, x ≤ p₂} (ω_i(x) + λ(x,p))`. The weights `w_i` form an ordered family again."
`(a,b]` is the slab, `mk` the antichain with the names `p₀ … p₁`, `[x₀,x₁]` the sites, `f` the weights; `K.val.Good` contains both selectors and the order of the second family. The heights of the vertices are at least `x₀`: this is the new hypothesis of the text. The legs are used with their steep extension `legFirst`, `legSecond`, slope `L`. -/
theorem lem_cold : ∃ P : Price, ∀ (n κ : ℕ) (X : Slab) (z₀ z₁ a b L : ℤ) (Z : List Point) (mk : ℤ → Point) (f : Mat) (rf ra rc : Entry) (h : ℤ → Steps ℤ),
    X.Good n → X.p₁ - X.p₀ < 2 ^ X.d → z₀ ≤ z₁ → z₁ - z₀ ≤ n → Sorted Z → (Z.map Prod.snd).Nodup → Z.length ≤ n →
    Marks a b X.p₀ X.p₁ mk → (∀ p q, X.p₀ ≤ p → p < q → q ≤ X.p₁ → (mk p).2 < (mk q).2) → (∀ p, X.p₀ ≤ p → p ≤ X.p₁ → X.x₀ ≤ (mk p).2 ∧ (h p).val = (mk p).2 ∧ (h p).cost ≤ κ) →
    Rising X.left f → (∀ i x y, X.left.Feas i x → X.left.Feas i y → x ≤ y → f i x ≤ f i y ∧ f i y - f i x + Z.length < L) → rf.Reads X.left f κ →
    MatReads ra κ (legA Z a X.x₀ X.x₁ X.p₀ X.p₁ mk) → MatReads rc κ (legB Z b X.p₀ X.p₁ z₀ z₁ mk) →
    let K := legBirthT X z₀ z₁ rf ra rc h L Z
    (∃ O : Origin, O.f = f ∧ O.A = legFirst Z a mk L ∧ O.C = legSecond Z b mk L ∧ K.val.Good O n (P.unit n κ)) ∧
      K.cost ≤ P.unit n κ * (Z.length + (X.p₁ - X.p₀).toNat + 1) := by
  obtain ⟨P, hP⟩ := legBirthGood
  refine ⟨P, fun n κ X z₀ z₁ a b L Z mk f rf ra rc h h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 => ?_⟩
  obtain ⟨a1, -, -, -, -, -, a2⟩ := hP n κ X z₀ z₁ a b L Z mk f rf ra rc h h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  exact ⟨a1, a2⟩

end Cold

end RangeLIS.Curve.MText
