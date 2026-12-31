import RangeLIS.Short.GroupIntClaim

/-!
# Short proof, contract 8b: one group (lem:group-points, lem:group-boxes, lem:group-intervals)

The words are in `ClaimsGroupDefs.lean`.  Programs and proofs: `Group*.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.Curve (Piece Box Runs Ordered)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

/-! ### The programs and the lemmas -/

/-- **Program of lem:group-points.** -/
def groupPointsT {τ : Type} (Y : Station τ) (qs : List Quest) : Steps (List Rep) := Grp.pointsG Y qs
/-- **Program of lem:group-boxes.** -/
def groupBoxesT {τ : Type} (Y : Station τ) (qs : List Block) : Steps (List (Option ℤ)) := Grp.groupB Y qs
/-- **Program of lem:group-intervals.** -/
def groupIntervalsT {τ : Type} (Y : Station τ) (qs : List Quest) : Steps (List (List Piece)) := Grp.intsG Y qs

section
variable {τ : Type}

/-- **lem:group-points**: "the present values `F^f_i(z)`, the sites and the reports of all pairs are found in `≲ 1 + ℓ + ν + k + Σ P_c` time". -/
theorem lem_group_pointsT (b a : ℕ) : ∃ a', ∀ (τ : Type) (n κ cφ cρ : ℕ) (C : Calc) (W : Truth) (K : Desk τ) (X : Parts) (u D : ℕ) (src : ℕ → List PaperText.Below.Pt), At b n (L n ^ a) κ cφ cρ C W K X u D src →
    ∀ f, 1 ≤ f → f ≤ C.t → 1 ≤ (C.I.own W u D).length → ∀ qs : List Quest, (∀ q ∈ qs, q.Ok C W (X.group f) D f u ∧ q.z₁ = q.z₂) → qs.Pairwise Quest.Before → qs.length ≤ n ^ 2 →
      let r := groupPointsT (stationOf n C W K X u D f) qs
      List.Forall₂ (fun q x => (x.i = q.i ∧ x.z = q.z₁) ∧ RepOk C W (X.group f) D f x ∧ Told C W (X.group f) D f q x) qs r.val ∧
        r.cost ≤ L n ^ a' * groupN κ cφ cρ (qs.length + (qs.map fun q => q.runs.length).sum) (C.I.own W u D).length (C.evts W u D f) := Grp.points_claim b a

/-- **lem:group-boxes**: "one finds for all but `≲ k + Σ C_c` boxes a constant that is the value of `ΔF^f` on the whole box". -/
theorem lem_group_boxesT (b a : ℕ) : ∃ a', ∀ (τ : Type) (n κ cφ cρ : ℕ) (C : Calc) (W : Truth) (K : Desk τ) (X : Parts) (u D : ℕ) (src : ℕ → List PaperText.Below.Pt), At b n (L n ^ a) κ cφ cρ C W K X u D src →
    ∀ f, 1 ≤ f → f ≤ C.t → 1 ≤ (C.I.own W u D).length → ∀ qs : List Block, (∀ q ∈ qs, q.Ok C W (X.group f) D f u) → Ordered (qs.map Block.B) → qs.length ≤ n ^ 2 →
      let r := groupBoxesT (stationOf n C W K X u D f) qs
      List.Forall₂ (fun q o => ∀ c ∈ o, ∀ i z, q.B.Has i z → C.F D f i z - C.F u f i z = c) qs r.val ∧
        r.val.countP Option.isNone ≤ L n ^ a' * ((C.I.own W u D).length + cφ * C.evts W u D f) ∧ r.cost ≤ L n ^ a' * groupN κ cφ cρ qs.length (C.I.own W u D).length (C.evts W u D f) := Grp.boxes_claim b a

/-- **lem:group-intervals**: "`ΔF^f_i` is found on all these intervals by runs, at most `ℓ + 6 k` in total". -/
theorem lem_group_intervalsT (b a : ℕ) : ∃ a', ∀ (τ : Type) (n κ cφ cρ : ℕ) (C : Calc) (W : Truth) (K : Desk τ) (X : Parts) (u D : ℕ) (src : ℕ → List PaperText.Below.Pt), At b n (L n ^ a) κ cφ cρ C W K X u D src →
    ∀ f, 1 ≤ f → f ≤ C.t → 1 ≤ (C.I.own W u D).length → ∀ qs : List Quest, (∀ q ∈ qs, q.Ok C W (X.group f) D f u) → qs.Pairwise Quest.Before → qs.length ≤ n ^ 2 →
      let r := groupIntervalsT (stationOf n C W K X u D f) qs
      List.Forall₂ (fun q P => Runs (fun z => C.F D f q.i z - C.F u f q.i z) q.z₁ q.z₂ P) qs r.val ∧ (r.val.map List.length).sum ≤ qs.length + 6 * (C.I.own W u D).length ∧
        r.cost ≤ L n ^ a' * groupN κ cφ cρ (qs.length + (qs.map fun q => q.runs.length).sum) (C.I.own W u D).length (C.evts W u D f) := Grp.intervals_claim b a
end

end RangeLIS.Short
