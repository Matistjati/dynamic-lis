import RangeLIS.Curve.TEdges
import RangeLIS.Curve.TFixed
import RangeLIS.Curve.TTriangle
import RangeLIS.Curve.TCell

/-!
# Paper, §13: `lem:adoptions`, `lem:edges`, `lem:endpoints`

**Paper:** `lem:adoptions`, `lem:edges`, `lem:endpoints`.

`Pa` is the price `P` of the text, `κ` the price of the reads that are assumed, `φ` the factor in "`≲ k` flags" of the assumption; `P.unit n κ` is polylogarithmic. `evs ev u t` is the number of events between the dates.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.MText

open WaveLIS (Point score)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open DynLIS.CubeOuter (Price lg)

/-- **`lem:adoptions`**: "Let the changes from each adoption to the next be prepared by `lem:signed`. For any two dates in the life of the rectangle with `k` events between them there are screens of the changes of both legs with the price `P+k` and `≲ k` flags."
The assumption on one leg `M` is `Adopted.Good`: the dates `at_ i` of the adoptions, the prepared changes `index i`, and the screens inside one period with the price `Pa`. One theorem for each leg. "`≲ k`" is `(φ+2) k`; the two dates may come in any order. -/
theorem lem_adoptions : ∃ P : Price, ∀ (n κ φ Pa H now : ℕ) (r₀ r₁ c₀ c₁ : ℤ) (E : Adopted) (M : ℕ → Mat) (ev at_ : ℕ → ℕ),
    r₀ ≤ r₁ → r₁ - r₀ ≤ n → c₀ ≤ c₁ → c₁ - c₀ ≤ n → E.Good (full r₀ r₁ c₀ c₁) M ev at_ now κ φ Pa H →
    ∀ v s, at_ 0 ≤ v → v ≤ now → at_ 0 ≤ s → s ≤ now → let k := evs ev (min v s) (max v s)
      (E.between v s).Good (full r₀ r₁ c₀ c₁) (fun p j => M s p j - M v p j) (P.unit n κ) ((φ + 2) * k) (P.unit n κ * (Pa + k)) :=
  ⟨acrossGood.1, acrossGood.2⟩

/-- **`lem:edges`**: "With `≲ 1+W` more time for each layer at each adoption, the changes `eq:border` between any two dates of the life are found by runs in `≲ P+k` time, if `k` events lie between them. They have `≲ k` jumps."
First part: the time at one adoption, for one line of one layer (there are four; the sites are the `W` pivots `r₀ … r₁`). Second part: the runs of the four lines `T_t - T_u` at `x = x₁, x₂` and `z = z₁, z₂`. At most `2k+1` runs, so `2k` jumps. The factor `(|E|+1)²` is `≲ 1`, since a rectangle has `Q ≲ 1` layers. -/
theorem lem_edges : ∃ P : Price,
    (∀ (n κ : ℕ) (r₀ r₁ c₀ c₁ : ℤ) (w : ℤ → Steps ℤ) (m : Entry) (b : ℤ → ℤ) (M : Mat), r₀ ≤ r₁ → r₁ - r₀ ≤ n → c₀ ≤ c₁ → c₁ - c₀ ≤ n →
      Rising (full r₀ r₁ c₀ c₁) M → (∀ p, r₀ ≤ p → p ≤ r₁ → (w p).val = b p ∧ (w p).cost ≤ κ) → m.Reads (full r₀ r₁ c₀ c₁) M κ →
        (edgeTreeT r₀ r₁ c₀ c₁ w m).cost ≤ P.unit n κ * ((r₁ - r₀).toNat + 1)) ∧
    ∀ (n κ φ Pa H η birth now : ℕ) (Λ : ℤ) (z : Box) (E : List StandLayer) (T : ℕ → Mat) (A C : StandLayer → ℕ → Mat) (ht : StandLayer → ℤ → ℤ) (ev : ℕ → ℕ) (at_ : StandLayer → ℕ → ℕ),
      Standing z E T A C ht ev at_ birth now n κ φ Pa H η Λ → ∀ u t, birth ≤ u → u ≤ t → t ≤ now → ∀ s,
        (Runs (fun x => T t x (ends z true s) - T u x (ends z true s)) z.r₁ z.r₂ (edgesT z E u t false s).val ∧
          Runs (fun j => T t (ends z false s) j - T u (ends z false s) j) z.c₁ z.c₂ (edgesT z E u t true s).val) ∧
        ∀ a, (edgesT z E u t a s).val.length ≤ 2 * evs ev u t + 1 ∧ (edgesT z E u t a s).cost ≤ P.unit n κ * (κ + 1) * (φ + 3) * (E.length + 1) ^ 2 * (Pa + evs ev u t) := by
  obtain ⟨P, hP⟩ := edgeTreeGood
  obtain ⟨R, hR⟩ := edgesGood
  obtain ⟨S, hS⟩ : DynLIS.CubeBlock.K3.Cheap fun n κ => P.unit n κ + R.unit n κ := by cheap
  beta_reduce at hS
  refine ⟨S, fun n κ r₀ r₁ c₀ c₁ w m b M h1 h2 h3 h4 h5 h6 h7 => ?_, fun n κ φ Pa H η birth now Λ z E T A C ht ev at_ h u t h1 h2 h3 s => ?_⟩
  · exact (hP n κ r₀ r₁ c₀ c₁ w m b M h1 h2 h3 h4 h5 h6 h7).2.trans (Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans (hS n κ)))
  · obtain ⟨a1, a2⟩ := hR n κ φ Pa H η birth now Λ z E T A C ht ev at_ h u t h1 h2 h3 s
    refine ⟨a1, fun a => ⟨(a2 a).1, (a2 a).2.trans ?_⟩⟩
    have := (Nat.le_add_left (R.unit n κ) (P.unit n κ)).trans (hS n κ)
    gcongr

/-- **`lem:endpoints`**, first part: "Let `τ_*` be the birth or the last date of the rectangle. With `≲ 1+m+W` time for each layer, where `m` is the number of points of the span at `τ_*`, one prepares the following."
`Z` are the points of the span at `τ_*`, `ps` the vertices of one layer; `Fixed.Good` are the selectors of this layer for the legs at `τ_*`. -/
theorem lem_endpoints_prepare : ∃ P : Price, ∀ (n : ℕ) (Z ps : List Point) (a b d e x₀ x₁ z₀ z₁ : ℤ), Pts Z a b d e → 0 < ps.length → (∀ p ∈ ps, (a ≤ p.1 ∧ p.1 ≤ b) ∧ d ≤ p.2 ∧ p.2 ≤ e) →
    ps.Pairwise (fun p q => q.1 < p.1 ∧ p.2 < q.2) → a ≤ b → d ≤ x₀ → x₀ ≤ x₁ → x₁ ≤ e → z₀ ≤ z₁ → z₁ ≤ e → b - a ≤ n → e - d ≤ n → Z.length ≤ n →
    let L := fixedT a b d e x₀ x₁ z₀ z₁ Z ps; let mk : ℤ → Point := fun p => ps.getD p.toNat (0, 0)
    L.val.p₀ = 0 ∧ L.val.p₁ = (ps.length : ℤ) - 1 ∧
      L.val.Good (fun p => (mk p).2) x₀ x₁ z₀ z₁ (fun x p => score Z (a, x) (mk p)) (fun p j => score Z (mk p) (b, j)) (P.unit n 0) n ∧
      L.cost ≤ P.unit n 0 * (Z.length + ps.length + 1) :=
  ⟨fixedGood.1, fixedGood.2⟩

/-- **`lem:endpoints`**, second part: "For any date `τ` of the life with `k` events between `τ` and `τ_*`, a list of ordered pairs is answered with `T_τ` and with the first contact in every layer that hits … Both have the price `P+k`."
`T` is `T_τ`. Every layer has its selectors for `τ_*` and the screens of the changes of its legs to `τ` (`Leg.Good`); their prices and flags together are `loads E ≲ P+k` (`lem:adoptions`). The answers: the value, and for every layer the contact. -/
theorem lem_endpoints_list {x₀ x₁ z₀ z₁ : ℤ} {T : Mat} {κ n : ℕ} {xs : List (ℤ × ℤ)} (hx : ∀ q ∈ xs, x₀ ≤ q.1 ∧ q.1 ≤ x₁ ∧ z₀ ≤ q.2 ∧ q.2 ≤ z₁) (ho : OrderedPts xs) (hn : xs.length ≤ n)
    {E : List Leg} (hE : ∀ l ∈ E, l.Good x₀ x₁ z₀ z₁ T κ n) (h0 : ∀ q ∈ xs, 0 ≤ T q.1 q.2 ∧ (T q.1 q.2 = 0 ∨ ∃ l ∈ E, ∃ p, l.Hit T q.1 q.2 p)) :
    let r := layersT (E.map Prod.fst) xs
    List.Forall₂ (fun q r => r.1 = T q.1 q.2 ∧ List.Forall₂ (fun l o => Contact l T q.1 q.2 o) E r.2) xs r.val ∧
      r.cost ≤ 334 * ((κ + 1) * lg n * lg n * ((xs.length + 1) * (E.length + 1) + 2 * loads E)) :=
  layers_good hx ho hn hE h0

/-- **`lem:endpoints`**, third part: "… and the change of `T` between `τ` and `τ_*` has a screen with `≲ k` flags" and the price `P+k`.
`T false` is the transfer at `τ_*`, `T true` at `τ`. `g` bounds the boxes on which the change is not constant (`2k`, `HighCell.few`), `redsOf E` is the sum over the layers of the flags of the screens of the legs, `≲ k` by `lem:adoptions`. -/
theorem lem_endpoints_screen {E : List Leg} {x₀ x₁ z₀ z₁ : ℤ} {T : Bool → Mat} {g κ n : ℕ} (h : HighCell E x₀ x₁ z₀ z₁ T g κ n) {BS : List Box} (hb : ∀ b ∈ BS, b.In (full x₀ x₁ z₀ z₁)) (ho : Ordered BS) (hn : BS.length ≤ n) :
    let r := cellT (E.map Prod.fst) BS
    List.Forall₂ (fun b o => ∀ c ∈ o, ∀ x j, b.Has x j → T true x j - T false x j = c) BS r.val ∧ r.val.countP Option.isNone ≤ 4 * redsOf E + g ∧
      r.cost ≤ 2800 * ((κ + 1) * lg n * lg n * ((BS.length + 1) * (E.length + 1) + loads E)) :=
  cell_good h hb ho hn

end RangeLIS.Curve.MText
