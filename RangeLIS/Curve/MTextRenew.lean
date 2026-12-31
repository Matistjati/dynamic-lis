import RangeLIS.Curve.THStand
import RangeLIS.Curve.BLittle
import RangeLIS.Curve.EQuick

/-!
# Paper, §13: `lem:renewal-cost` and `lem:small-lists` (a)

**Paper:** `lem:renewal-cost`, `lem:small-lists`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.MText

open WaveLIS (Point score)
open DynLIS.CubeOuter (Price lg)
open RangeLIS.Curve.Ind (Maker)
open RangeLIS.Curve.Ind.Tall
open RangeLIS.PaperText.Below (innerT)

/-- **`lem:renewal-cost`**: "What the end and the next birth of a region with `m` records prepare for `lem:endpoints`, `lem:dates` takes `≲ 1+m+(number of its terms and pivots)` time."
(1) The difference between the last and the first transfer (`Z`, `Z'` the points at the two dates), `≲ 1 + m`. (2) The selectors of `lem:endpoints` for one high rectangle of a large region, at its birth or its end: for each layer the points `Z` of the span and the pivots; each point is in `≲ 1` spans (`lem_terms`), so the sum over the rectangles is
`≲ m + `terms and pivots. (3) The whole end of a small triangle, `≲ 1 + m + Q_s` (`EndGood`), with `Q_s ≤` its quota of events, which are records too. -/
theorem lem_renewal_cost : ∃ (P R : Price) (k : ℕ),
    (∀ (n : ℕ) (Z Z' : List Point) (a b d e : ℤ), Pts Z a b d e → Pts Z' a b d e → a ≤ b → d ≤ e → e - d ≤ n → Z.length ≤ n → Z'.length ≤ n →
      let t := triangleT Z b d e; let t' := triangleT Z' b d e; let r := changeT d e t'.val.2 t.val.2
      Exact r.val.testT (full d e d e) (fun x z => trans Z' a b x z - trans Z a b x z) (P.unit n 0) ∧ t.cost + t'.cost + r.cost ≤ P.unit n 0 * (Z.length + Z'.length + 1)) ∧
    (∀ (A : Maker) (a b : ℤ) (z : Box) (n N : ℕ) (Z : List Point) (Λ : ℤ) (E : List (Ind.Tall.Layer A)), Sized a b z n N → Pts Z a b z.r₁ z.c₂ → Z.length ≤ N → (∀ l ∈ E, LayGood l.lay a b z n) →
      let F := Steps.traverseL (fun l : Ind.Tall.Layer A => do
        let ps ← Steps.mapL id l.lay.ps.toList
        fixedT a b z.r₁ z.c₂ z.r₁ z.r₂ z.c₁ z.c₂ Z ps) E
      List.Forall₂ (fun l F => StayGood F l.lay a b z Λ Z (P.unit N 0) n) E F.val ∧ F.cost ≤ P.unit N 0 * (E.map fun l => Z.length + l.lay.ps.size + 1).sum + 1) ∧
    Little.EndGood innerT R k := by
  obtain ⟨V, PL, PS, hK⟩ := Little.quick_text
  obtain ⟨P, r, hL⟩ := Little.little hK
  obtain ⟨PT, hT⟩ := triangleGood
  obtain ⟨PC, hC⟩ := changeGood
  obtain ⟨PF, hF⟩ := fixedGood
  obtain ⟨S, hS⟩ : DynLIS.CubeBlock.K3.Cheap fun n κ => P.unit n κ + 2 * PT.unit n κ + PC.unit n κ + PF.unit n κ + 2 := by cheap
  beta_reduce at hS
  refine ⟨S, P, r, fun n Z Z' a b d e h1 h2 h3 h4 h5 h6 h7 => ?_, fun A a b z n N Z Λ E h1 h2 h3 h4 => ?_, hL.end_⟩
  · intro t t' c
    obtain ⟨c1, c2⟩ := hC n Z Z' a b d e h1 h2 h3 h4 h5 h6 h7
    have t1 := (hT n Z a b d e h1 h3 h4 h5 h6).2.2.2.2
    have t2 := (hT n Z' a b d e h2 h3 h4 h5 h7).2.2.2.2
    have hs := hS n 0
    refine ⟨fun x hx => ⟨(c1 x hx).1, (c1 x hx).2.trans (by omega)⟩, ?_⟩
    calc _ ≤ PT.unit n 0 * (Z.length + 1) + PT.unit n 0 * (Z'.length + 1) + PC.unit n 0 * (Z.length + Z'.length + 1) := Nat.add_le_add (Nat.add_le_add t1 t2) c2
      _ ≤ (2 * PT.unit n 0 + PC.unit n 0) * (Z.length + Z'.length + 1) := by nlinarith [Nat.zero_le (PT.unit n 0 * (Z.length + Z'.length))]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · obtain ⟨c1, c2⟩ := stays_good hF h1 h2 h3 Λ E h4
    have hs := hS N 0
    exact ⟨c1.imp fun l F h => ⟨h.1, Little.Fixed.Good.mono' h.2 (by omega)⟩, c2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)⟩

/-- **`lem:small-lists` (a)**: "Let a small triangle have `m ≤ 2S²` points at birth. For any two dates of its life with `k` events between them there are screens of the change of each leaf and low rectangle and of both legs of each layer, with the price `1+k` and `≲ k` flags."
`Given`: a triangle `q` with the points `Z s` at the date `s`, the events `act`, the birth `s₀`. First the leaves and low rectangles `o`, then the high ones `c` with their layers; `k` counts the events that concern the term. Flags `2k` and `4k`. A layer without a pivot has no legs. Difference: a renewed triangle may start with `S² + Q_s` points. -/
theorem lem_small_lists_a : ∃ (P R : Price) (r : ℕ), ∀ (q : Little.Site) (Z : ℕ → List Point) (act : ℕ → Little.Act) (s₀ now : ℕ), Little.Given q Z act s₀ now → ∀ i, s₀ + i ≤ now →
    let D := Little.triAt innerT q s₀ (Z s₀) act i; let u := q.unit P r
    ∀ e ∈ D.part.entries, ∀ v s, s₀ ≤ v → v ≤ s₀ + i → s₀ ≤ s → s ≤ s₀ + i →
      (∀ o, D.cell e = some (.ord o) → let k := evs (Little.evT o.t act) (min v s) (max v s)
        (o.screen v s).Good (boxS (Little.boxOf o.t)) (onF (fun x j => x ≤ j) fun x j => Little.Story.T q Z s x j - Little.Story.T q Z v x j) u (2 * k) (u * k)) ∧
      ∀ c, D.cell e = some (.high c) → let k := evs (Little.evT c.t act) (min v s) (max v s); let U := R.unit (q.e - q.d).toNat u
        ∀ L ∈ c.stands innerT q, L.p₀ ≤ L.p₁ → ∃ (γ : ℕ) (l : Little.Lay), c.lays[γ]? = some l ∧ L = c.stand innerT q γ l ∧
          (L.A.between v s).Good (full c.t.l c.t.h L.p₀ L.p₁) (fun x p => l.one q c.t (Z s) x p - l.one q c.t (Z v) x p) U (4 * k) (U * (1 + k)) ∧
          (L.C.between v s).Good (full L.p₀ L.p₁ c.t.v c.t.w) (fun p j => l.two q c.t (Z s) p j - l.two q c.t (Z v) p j) U (4 * k) (U * (1 + k)) := by
  obtain ⟨V, PL, PS, hK⟩ := Little.quick_text
  obtain ⟨P, r, hL⟩ := Little.little hK
  obtain ⟨R, hR⟩ := acrossGood
  refine ⟨P, R, r, fun q Z act s₀ now g i hi => ?_⟩
  intro D u e he v s v0 v1 s0 s1
  refine ⟨fun o ho => (hL.ord q Z act s₀ now g i hi e he o ho).screen v s v0 v1 s0 s1, fun c hc => ?_⟩
  intro k U L hLm hp
  obtain ⟨A, C, ht, at_, st, sh⟩ := (hL.high q Z act s₀ now g i hi e he c hc).stand
  have S := st q.L le_rfl
  obtain ⟨γ, l, h1, h2, h3, -⟩ := sh L hLm
  obtain ⟨a0, a1, a2⟩ := S.legs L hLm
  obtain ⟨-, b1, b2, b3, b4⟩ := S.some
  have ax := (S.axes L hLm).1
  have A' := hR _ _ _ _ _ _ _ _ _ _ _ _ _ _ b1 b3 hp ax.2.1 a1 v s (a0 ▸ v0) v1 (a0 ▸ s0) s1
  have C' := hR _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp ax.2.1 b2 b4 a2 v s (a0 ▸ v0) v1 (a0 ▸ s0) s1
  simp only [(h3 _).1] at A'
  simp only [(h3 _).2] at C'
  exact ⟨γ, l, h1, h2, A', C'⟩

end RangeLIS.Curve.MText
