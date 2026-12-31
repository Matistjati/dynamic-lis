import RangeLIS.Curve.GDeskGood

/-!
# Paper, §14: `lem:group-points`, `lem:frozen` and what `tab:desk` is for

**Paper:** `lem:group-points`, `lem:frozen`, `tab:desk`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.MText

open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve.Pass (Probe Row)
open RangeLIS.Curve.High (First)
open DynLIS.CubeOuter (Price)
open RangeLIS.Curve.One (Kit Stand Nums Base Told frozenGood pointsGood' deskGood)

/-- **`lem:group-points`**: "Let `ℓ` requests `(i,z)` at the date `τ` be given in order, each with an interval of sites that contains its entrance, and with the corrections `ω^τ_i - ω^{τ₀}_i` there by runs, of total length and variation `ν`. Then all `g^τ_i(z)` with their entrances, and the first contacts as in `thm:ordered-maxima`, are
found in `≲ 1+ℓ+ν+k+P_G` time. The values `ĝ^τ_i(z)` and their least sites are found in the same way with `ν = 0` and all sites allowed."
`Base` is the desk of the group (`tab:desk`): `G` its terms with their solvers, `Φ` the inputs with the profiles of both dates, `M = T_τ`, `B = P_G`. `Listed`: ordered requests with their intervals and runs; `Φ.weight` is their length and variation. `Told Φ G M _ i z a`: the value, the least site, and the first contacts in all but `(D+1)·miss` layers.
`Φ.still` has the profiles of `τ₀` at both dates, so its maxima are the frozen ones. -/
theorem lem_group_points : ∃ (P : Price) (E : ℕ),
    (∀ (σ τ : Type) [Inhabited σ] (N : Nums) (V : One.View σ τ) (G : Stand σ τ) (Φ : One.Family) (M : Mat) (n k r q miss κ B : ℕ) (L : List Probe), Base N V G Φ M n k r q miss κ B → One.Listed Φ M L →
      List.Forall₂ (fun p a => Told Φ G M ((N.D + 1) * miss) p.i p.j a) L (One.pointsT N V L).val ∧
        (One.pointsT N V L).cost ≤ P.unit n κ * (κ + r + 1) ^ E * (L.length + (L.map Φ.weight).sum + k + B + 1)) ∧
    ∀ (σ τ : Type) [Inhabited σ] (N : Nums) (V : One.View σ τ) (G : Stand σ τ) (Φ : One.Family) (M : Mat) (low : ℤ → Steps ℤ) (n r q miss κ B : ℕ) (L : List (ℤ × ℤ)), Base N V G Φ.still M n 0 r q miss κ B →
      (∀ i, Φ.Name i → (low i).val = Φ.l i ∧ (low i).cost ≤ κ) → OrderedPts L → (∀ x ∈ L, Φ.Name x.1 ∧ Φ.l x.1 ≤ x.2 ∧ x.2 ≤ Φ.e) →
      List.Forall₂ (fun x a => Told Φ.still G M ((N.D + 1) * miss) x.1 x.2 a) L (One.frozenT N V low L).val ∧
        (One.frozenT N V low L).cost ≤ P.unit n κ * (κ + r + 1) ^ E * (L.length + B + 1) := by
  obtain ⟨P, E, hP⟩ := pointsGood'
  obtain ⟨R, F, hR⟩ := frozenGood
  obtain ⟨S, hS⟩ : DynLIS.CubeBlock.K3.Cheap fun n κ => P.unit n κ + R.unit n κ := by cheap
  beta_reduce at hS
  refine ⟨S, E + F, fun σ τ _ N V G Φ M n k r q miss κ B L h1 h2 => ?_, fun σ τ _ N V G Φ M low n r q miss κ B L h1 h2 h3 h4 => ?_⟩
  · obtain ⟨a1, a2⟩ := hP σ τ N V G Φ M n k r q miss κ B L h1 h2
    exact ⟨a1, a2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul ((Nat.le_add_right _ _).trans (hS n κ)) (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right _ _))))⟩
  · obtain ⟨a1, a2⟩ := hR σ τ N V G Φ M low n r q miss κ B L h1 h2 h3 h4
    exact ⟨a1, a2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul ((Nat.le_add_left _ _).trans (hS n κ)) (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _))))⟩

/-- **`lem:frozen`**: "The function `ĝ^τ - g^{τ₀}`, as a function of the input and the end, has a screen with the price `k+P_G` and `≲ k` flags."
`R` is the row, `j` the group, `R.Ice j = ĝ^τ`, `R.F (j+1) false = g^{τ₀}`. `Kit.Ready` is the desk at both dates; `c` events of the group (`k` in the text), `P₀`, `P` the sums `P_G` at `τ₀` and `τ`, `ρ` the price of the tests of `lem:dates`, `(φ+2) c` flags. -/
theorem lem_frozen (B : ℕ) : ∃ (Q : Price) (E : ℕ), ∀ (σ τ : Type) [Inhabited σ] (K : Kit σ τ) (R : Row) (j : ℕ) (Φ₀ Φ : One.Family) (G₀ G : Stand σ τ) (f : Factor) (Note : Bool → ℤ → ℤ → Notes ℕ → Prop) (m c r κ P₀ P φ ρ : ℕ),
    K.Ready B R j Φ₀ Φ G₀ G f Note m c r κ P₀ P φ ρ → let U := Q.unit (2 ^ K.b) κ * (κ + r + 1) ^ E
      (K.desk B).screen.Good (R.shape j) (fun i z => R.Ice j i z - R.F (j + 1) false i z) U ((φ + 2) * c) (U * c + U * (P₀ + P + ρ + 1)) := by
  obtain ⟨Q, E, h⟩ := deskGood B
  exact ⟨Q, E, fun σ τ _ K R j Φ₀ Φ G₀ G f Note m c r κ P₀ P φ ρ k => (h σ τ K R j Φ₀ Φ G₀ G f Note m c r κ P₀ P φ ρ k).screen⟩

/-- **`tab:desk`**: "The following is all that we need from the table": with the solvers of the table (`Kit.Ready`) the group answers its questions about the true maxima `g^τ` (`points`), the frozen ones `ĝ^τ` (`frozen`), the old ones `g^{τ₀}` (`before`) and their difference (`screen`), each with its entrance and contacts.
The four rows of the table (who installs a solver, and when) are not one statement: they are the fields of `Kit.Ready`, which the owners of the regions prove. -/
theorem tab_desk (B : ℕ) : ∃ (Q : Price) (E : ℕ), ∀ (σ τ : Type) [Inhabited σ] (K : Kit σ τ) (R : Row) (j : ℕ) (Φ₀ Φ : One.Family) (G₀ G : Stand σ τ) (f : Factor) (Note : Bool → ℤ → ℤ → Notes ℕ → Prop) (m c r κ P₀ P φ ρ : ℕ),
    K.Ready B R j Φ₀ Φ G₀ G f Note m c r κ P₀ P φ ρ → let U := Q.unit (2 ^ K.b) κ * (κ + r + 1) ^ E; let D := K.desk B; let Y := U * (P₀ + P + ρ + 1)
      (∀ L : List Probe, L.Pairwise Probe.Before → (∀ p ∈ L, R.Asked j p) →
        List.Forall₂ (fun p a => a.val = R.F (j + 1) true p.i p.j ∧ R.From j p.i p.j a.site ∧ Note true a.site p.j a.note) L (D.points L).val ∧
          (D.points L).cost ≤ U * (L.length + (L.map fun p => R.weight j p.i p.x₀ p.x₁ p.runs).sum + m + c + 1) + Y) ∧
      (∀ L : List (ℤ × ℤ), OrderedPts L → (∀ x ∈ L, (R.shape j).Feas x.1 x.2) →
        List.Forall₂ (fun x a => a.val = R.Ice j x.1 x.2 ∧ First (R.l x.1) x.2 (R.iceGoal j x.1 x.2) a.site ∧ Note true a.site x.2 a.note) L (D.frozen L).val ∧
          (D.frozen L).cost ≤ U * (L.length + c + 1) + Y) ∧
      (∀ i z, (R.shape j).Feas i z → (D.before i z).val = R.F (j + 1) false i z ∧ (D.before i z).cost ≤ U) ∧
      D.screen.Good (R.shape j) (fun i z => R.Ice j i z - R.F (j + 1) false i z) U ((φ + 2) * c) (U * c + Y) := by
  obtain ⟨Q, E, h⟩ := deskGood B
  refine ⟨Q, E, fun σ τ _ K R j Φ₀ Φ G₀ G f Note m c r κ P₀ P φ ρ k => ?_⟩
  obtain ⟨a, b, c, d⟩ := h σ τ K R j Φ₀ Φ G₀ G f Note m c r κ P₀ P φ ρ k
  exact ⟨a, b, c, d⟩

end RangeLIS.Curve.MText
