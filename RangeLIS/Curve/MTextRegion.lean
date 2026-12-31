import RangeLIS.Curve.MTextRenew

/-!
# Paper, §13: `lem:renewal-cost` for a whole large region

**Paper:** `lem:renewal-cost`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.MText

open Steps
open WaveLIS (Point Sorted)
open RangeLIS.BelowHalf (IsPart band)
open DynLIS.CubeOuter (Price)
open RangeLIS.Curve.Ind (Maker)
open RangeLIS.Curve.Ind.Tall

/-- The selectors of `lem:endpoints` for all layers `E` of one rectangle `z`, from the points `Z` of its span. -/
def staysT {A : Maker} (a b : ℤ) (z : Box) (Z : List Point) (E : List (Ind.Tall.Layer A)) : Steps (List Fixed) :=
  traverseL (fun l : Ind.Tall.Layer A => do
    let ps ← mapL id l.lay.ps.toList
    fixedT a b z.r₁ z.c₂ z.r₁ z.r₂ z.c₁ z.c₂ Z ps) E

/-- The same for all terms of a region; `F x`: the layers of the term `x`, none if it is not high. -/
def regionT {A : Maker} (a b : ℤ) (p : RangeLIS.BelowHalf.Part) (F : RangeLIS.BelowHalf.Entry → List (Ind.Tall.Layer A)) : Steps (List (List Fixed)) :=
  traverseL (fun x : RangeLIS.BelowHalf.Entry => staysT a b (Little.boxOf x.term) x.pts (F x)) p.entries

theorem pts_band {Z : List Point} {a b d e l w : ℤ} (h : Pts Z a b d e) : Pts (band Z l w) a b l w where
  sorted := h.sorted.sublist List.filter_sublist
  keys := h.keys.sublist (List.filter_sublist.map _)
  inside c hc := by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hc
    exact ⟨(h.inside c h1).1, of_decide_eq_true h2⟩

theorem sum_layers {A : Maker} (m : ℕ) : ∀ E : List (Ind.Tall.Layer A), (E.map fun l => m + l.lay.ps.size + 1).sum = E.length * (m + 1) + (E.map fun l => l.lay.ps.size).sum
  | [] => by simp
  | l :: E => by simp only [List.map_cons, List.sum_cons, List.length_cons, sum_layers m E]; ring

/-- **`lem:renewal-cost`** for a whole large region: "What the end and the next birth of a region with `m` records prepare for `lem:endpoints` … takes `≲ 1+m+(number of its terms and pivots)` time."
`Z` are the points of the region (slab `(a,b]`, heights `(d,e]`), `p` its division (`lem_terms`), `F x` at most `q` layers of the term `x`. Each point is in at most `Q (k+1)` spans, with `Q` rectangles in a crossing and `k` levels, both `≲ 1`: this is `IsPart.mass_le`. The difference of `lem:dates`, `≲ 1+m`, is part (1) of `lem_renewal_cost`. -/
theorem lem_renewal_cost_region : ∃ P : Price, ∀ (A : Maker) (a b d e Λ : ℤ) (n N M S m₀ Q q k : ℕ) (Z : List Point) (p : RangeLIS.BelowHalf.Part) (F : RangeLIS.BelowHalf.Entry → List (Ind.Tall.Layer A)),
    a ≤ b → b - a ≤ N → e - d ≤ n → n ≤ N → Z.length ≤ N → Pts Z a b d e → 1 ≤ Q → IsPart Z a b M S m₀ Q d e p → e - d < 2 ^ k →
    (∀ x ∈ p.entries, (F x).length ≤ q ∧ ∀ l ∈ F x, LayGood l.lay a b (Little.boxOf x.term) n) → let r := regionT a b p F
      List.Forall₂ (fun x G => List.Forall₂ (fun l f => StayGood f l.lay a b (Little.boxOf x.term) Λ x.pts (P.unit N 0) n) (F x) G) p.entries r.val ∧
        r.cost ≤ P.unit N 0 * (q * (Q * (k + 1) * Z.length) + (q + 1) * p.entries.length + (p.entries.map fun x => ((F x).map fun l => l.lay.ps.size).sum).sum) + 1 := by
  obtain ⟨P, R, k', -, hP, -⟩ := lem_renewal_cost
  obtain ⟨U, hU⟩ : DynLIS.CubeBlock.K3.Cheap fun n κ => P.unit n κ + 2 := by cheap
  beta_reduce at hU
  refine ⟨U, fun A a b d e Λ n N M S m₀ Q q k Z p F h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => ?_⟩
  intro r
  have hs := hU N 0
  have one : ∀ x ∈ p.entries, List.Forall₂ (fun l f => StayGood f l.lay a b (Little.boxOf x.term) Λ x.pts (U.unit N 0) n) (F x) (staysT a b (Little.boxOf x.term) x.pts (F x)).val ∧
      (staysT a b (Little.boxOf x.term) x.pts (F x)).cost + 1 ≤ U.unit N 0 * (q * x.pts.length + (q + 1) + ((F x).map fun l => l.lay.ps.size).sum) := fun x hx => by
    have t := h8.entry x hx
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := t.bounds
    have len : x.pts.length ≤ N := by rw [t.pts]; exact (List.length_filter_le _ _).trans h5
    have hp : Pts x.pts a b (Little.boxOf x.term).r₁ (Little.boxOf x.term).c₂ := by rw [t.pts]; exact pts_band h6
    obtain ⟨c1, c2⟩ := hP A a b (Little.boxOf x.term) n N x.pts Λ (F x) ⟨⟨h1, h2⟩, ⟨⟨b2, b3⟩, b5, b6⟩, by show x.term.w - x.term.l ≤ n; omega, h4⟩ hp len (h10 x hx).2
    refine ⟨c1.imp fun l f h => ⟨h.1, Little.Fixed.Good.mono' h.2 (by omega)⟩, ?_⟩
    have c3 := Nat.mul_le_mul_left (P.unit N 0) (le_of_eq (sum_layers x.pts.length (F x)))
    have c4 : (F x).length * (x.pts.length + 1) ≤ q * x.pts.length + q := (Nat.mul_le_mul_right _ (h10 x hx).1).trans (le_of_eq (by ring))
    set s := ((F x).map fun l => l.lay.ps.size).sum
    have c5 : P.unit N 0 * ((F x).length * (x.pts.length + 1) + s) ≤ P.unit N 0 * (q * x.pts.length + (q + 1) + s) := Nat.mul_le_mul_left _ (by omega)
    have c6 : (P.unit N 0 + 2) * (q * x.pts.length + (q + 1) + s) ≤ U.unit N 0 * (q * x.pts.length + (q + 1) + s) := Nat.mul_le_mul_right _ hs
    rw [Nat.add_mul] at c6
    have c7 : (staysT a b (Little.boxOf x.term) x.pts (F x)).cost ≤ P.unit N 0 * ((F x).map fun l => x.pts.length + l.lay.ps.size + 1).sum + 1 := c2
    omega
  have all : ∀ L : List RangeLIS.BelowHalf.Entry, (∀ x ∈ L, x ∈ p.entries) → List.Forall₂ (fun x G => List.Forall₂ (fun l f => StayGood f l.lay a b (Little.boxOf x.term) Λ x.pts (U.unit N 0) n) (F x) G) L (traverseL (fun x : RangeLIS.BelowHalf.Entry => staysT a b (Little.boxOf x.term) x.pts (F x)) L).val ∧
      (traverseL (fun x : RangeLIS.BelowHalf.Entry => staysT a b (Little.boxOf x.term) x.pts (F x)) L).cost ≤ U.unit N 0 * (q * (L.map fun x => x.pts.length).sum + (q + 1) * L.length + (L.map fun x => ((F x).map fun l => l.lay.ps.size).sum).sum) + 1 := by
    intro L
    induction L with
    | nil => intro _; refine ⟨by simp, by simp [cost_traverseL]⟩
    | cons x L ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      obtain ⟨o1, o2⟩ := one x (h x List.mem_cons_self)
      constructor
      · rw [val_traverseL] at i1 ⊢; exact List.Forall₂.cons o1 i1
      · rw [cost_traverseL] at i2 ⊢
        simp only [List.map_cons, List.sum_cons, List.length_cons] at i2 ⊢
        set s := ((F x).map fun l => l.lay.ps.size).sum
        set t := (L.map fun x => ((F x).map fun l => l.lay.ps.size).sum).sum
        set m := (L.map fun x => x.pts.length).sum
        have e : U.unit N 0 * (q * (x.pts.length + m) + (q + 1) * (L.length + 1) + (s + t)) = U.unit N 0 * (q * x.pts.length + (q + 1) + s) + U.unit N 0 * (q * m + (q + 1) * L.length + t) := by ring
        rw [e]; omega
  obtain ⟨a1, a2⟩ := all p.entries fun _ h => h
  refine ⟨a1, a2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _) _)) _)⟩
  exact (h8.mass_le h7 k h9).trans (Nat.mul_le_mul_left _ (List.length_filter_le _ _))

end RangeLIS.Curve.MText
