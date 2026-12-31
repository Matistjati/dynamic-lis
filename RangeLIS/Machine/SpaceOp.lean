import RangeLIS.Machine.SpaceTree

/-!
# One operation of the program for the operations

`prog_assign`, `prog_query`: the rules of `SpaceLogic.lean`, applied to `Top.progV`. After a query the state is the same word as before. `stP_rep`: the eight words of a state, one by one.
`steps_det`: a run that has ended has one result.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.Space

open V State RangeLIS.Corridor
open Final (Heap)
open Final.Word
open Sim

variable {σ : Setting} {M : Final.Machine} {T : ℕ} {h h' : Heap} {w d : Final.Word} {x y : V}

/-! ### The program -/

theorem HT.branch_ne {a b : V} {B Q : Pr} {z : ℤ} (hz : z ≠ 0) (ha : HT M T a B Q) : HT M T (Machine.branch a b) (.pair (.num z) B) Q := fun h cw x k f d rc hx fin => by
  obtain ⟨p, _, _, rfl, h1, rfl, q, u, v, rfl, h2, h3, h4⟩ := rc
  obtain ⟨p', _, y, rfl, h5, rfl, h7⟩ := hx
  exact ha d h3 h7 (fin.step d.busy (by simp [Final.step, Final.State.get, Final.Heap.at, h1, h2, h5, hz]))

section
attribute [local irreducible] C.RangeLIS.Machine.assignT.code Top.queryV

theorem prog_assign {St Q : Pr} {Sv : ℕ} (hc : HT M T (C.RangeLIS.Machine.assignT.code (lK := stateK)) (.pair St (.pair (.reach 0) (.reach Sv))) (.pair Q .any)) :
    HT M T Top.progV (.pair St (.pair (.num 0) (.pair (.reach 0) (.reach Sv)))) (.pair Q (.num 0)) := by
  unfold Top.progV Top.assignPart Top.assignV
  refine HT.seq (HT.both (A := .num 0) (by way) HT.ident) (HT.branch_zero ?_)
  refine HT.seq (Q := .pair Q .any) (HT.seq (HT.both (A := St) (B := .pair (.reach 0) (.reach Sv)) (by way) (by way)) ?_) (HT.both HT.path_fst HT.const)
  exact HT.seq (HT.both (by way) (HT.both (by way) (by way))) hc

theorem prog_query {S : ℕ} : HT M T Top.progV (.pair (.is d S) (.pair (.num 1) .any)) (.pair (.is d S) .any) := by
  unfold Top.progV Top.queryPart
  refine HT.seq (HT.both (A := .num 1) (by way) HT.ident) (HT.branch_ne one_ne_zero ?_)
  exact HT.both (by way) HT.any

end

/-! ### Words of trees -/

theorem rep_pair {B C : Pr} (r : Rep h w (pair x y)) (hB : ∀ u, Rep h u x → B.P h u) (hC : ∀ u, Rep h u y → C.P h u) : (Pr.pair B C).P h w :=
  let ⟨a, u, v, h1, h2, h3, h4⟩ := r; ⟨a, u, v, h1, h2, hB u h3, hC v h4⟩

theorem open_pair {B C : Pr} (i : (Pr.pair B C).P h w) (r : Rep h w (pair x y)) : ∃ a u v, w = ptr a ∧ h[a]? = some (u, v) ∧ (B.P h u ∧ Rep h u x) ∧ C.P h v ∧ Rep h v y := by
  obtain ⟨a, u, v, rfl, h1, h2, h3⟩ := i
  obtain ⟨_, _, _, e, k1, k2, k3⟩ := r
  cases e
  cases h1.symm.trans k1
  exact ⟨a, u, v, rfl, h1, ⟨h2, k2⟩, h3, k3⟩

/-- The eight words of a state: what is known about them, how to say something else about them, and what they reach together. -/
theorem stP_rep {I L J b a : Pr} {x0 x1 x2 x3 x4 x5 x6 x7 : V} (i : (stP I L J b a).P h d)
    (r : Rep h d (pair x0 (pair x1 (pair x2 (pair x3 (pair x4 (pair x5 (pair x6 x7)))))))) :
    ∃ w0 w3 w4 w6 w7, (I.P h w0 ∧ Rep h w0 x0) ∧ (L.P h w3 ∧ Rep h w3 x3) ∧ (J.P h w4 ∧ Rep h w4 x4) ∧ (b.P h w6 ∧ Rep h w6 x6) ∧ (a.P h w7 ∧ Rep h w7 x7) ∧
      (∀ I' L' J' b' a' : Pr, I'.P h w0 → L'.P h w3 → J'.P h w4 → b'.P h w6 → a'.P h w7 → (stP I' L' J' b' a').P h d) ∧
      ∀ S S', Rch h w0 S → Rch h w4 S' → Rch h d (S + S' + (x1.pairs + x2.pairs + x3.pairs + x5.pairs + x6.pairs + x7.pairs) + 7) := by
  obtain ⟨a0, w0, _, rfl, e0, i0, i, r⟩ := open_pair i r
  obtain ⟨a1, w1, _, rfl, e1, i1, i, r⟩ := open_pair i r
  obtain ⟨a2, w2, _, rfl, e2, i2, i, r⟩ := open_pair i r
  obtain ⟨a3, w3, _, rfl, e3, i3, i, r⟩ := open_pair i r
  obtain ⟨a4, w4, _, rfl, e4, i4, i, r⟩ := open_pair i r
  obtain ⟨a5, w5, _, rfl, e5, i5, i, r⟩ := open_pair i r
  obtain ⟨a6, w6, w7, rfl, e6, i6, i7⟩ := open_pair i r
  refine ⟨w0, w3, w4, w6, w7, i0, i3, i4, i6, i7, fun _ _ _ _ _ j0 j3 j4 j6 j7 => ?_, fun S S' j0 j4 => ?_⟩
  · exact ⟨a0, _, _, rfl, e0, j0, a1, _, _, rfl, e1, i1.1, a2, _, _, rfl, e2, i2.1, a3, _, _, rfl, e3, j3, a4, _, _, rfl, e4, j4, a5, _, _, rfl, e5, i5.1, a6, _, _, rfl, e6, j6, j7⟩
  · refine (Rch.pair e0 j0 (Rch.pair e1 (Rch.tree i1.2) (Rch.pair e2 (Rch.tree i2.2) (Rch.pair e3 (Rch.tree i3.2) (Rch.pair e4 j4 (Rch.pair e5 (Rch.tree i5.2)
      (Rch.pair e6 (Rch.tree i6.2) (Rch.tree i7.2)))))))).le (by omega)

/-! ### One result -/

theorem steps_det {t t' : ℕ} {s : Final.State} {h₁ h₂ : Heap} {c₁ c₂ v₁ v₂ : Final.Word} {z₁ z₂ : ℤ} (e₁ : Final.steps M t s = some ⟨h₁, false, c₁, v₁, num z₁⟩)
    (e₂ : Final.steps M t' s = some ⟨h₂, false, c₂, v₂, num z₂⟩) : (⟨h₁, false, c₁, v₁, num z₁⟩ : Final.State) = ⟨h₂, false, c₂, v₂, num z₂⟩ := by
  rcases Nat.le_total t t' with le | le
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [steps_add, e₁] at e₂
    exact Option.some.inj ((steps_stay j).symm.trans e₂)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [steps_add, e₂] at e₁
    exact (Option.some.inj ((steps_stay j).symm.trans e₁)).symm

/-- A rule for the whole run. -/
theorem HT.runs {c : V} {P Q : Pr} (hc : HT M T c P Q) {p v : Final.Word} {t t' : ℕ} (rp : Rep h p c) (hx : P.P h w) (r : RunsT M t h p w h' v) (r' : RunsT M t' h p w h' v) (ht : t' ≤ T) :
    Q.P h' v ∧ Ext h h' := by
  obtain ⟨c', z, e⟩ := r'
  obtain ⟨h'', c'', u, ex, q, m, _, e'⟩ := hc (k := num 0) (f := ⟨h', false, c', v, num z⟩) ⟨rfl, z, rfl⟩ rp hx ⟨t', ht, e⟩
  rw [steps_stay] at e'
  cases e'
  exact ⟨q, ex⟩

end RangeLIS.Machine.Space
