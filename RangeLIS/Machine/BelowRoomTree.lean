import RangeLIS.Machine.BelowTop
import RangeLIS.Machine.CubeRoomRules

/-!
# The parts of a state that are stored without sharing

The file, the mirror and the parameters are changed for ever by small changes, so the only useful bound for the pairs that they reach is the size of the tree of their code. Here: at most a constant for each cell.
`file_pairs`: `4 cells + 10`; `mirror_pairs`: `4 size + 2`; `env_pairs`: one for each random word, and 7. The epoch is not here: it shares, and its tree may be large.
-/

set_option autoImplicit false

unseal RangeLIS.Machine.C.RangeLIS.Gap.Lay.ty RangeLIS.Machine.C.RangeLIS.Gap.Lay.R RangeLIS.Machine.C.RangeLIS.Gap.GapSt.ty RangeLIS.Machine.C.RangeLIS.Gap.GapSt.R
unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.File.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.File.R RangeLIS.Machine.C.RangeLIS.BelowHalf.Phase.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Phase.R
unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Frame.Env.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Frame.Env.R

namespace RangeLIS.Machine.BelowRoom

open V CubeRoom

variable {σ : Setting} {m : ℕ} {v : V}

theorem pairs_int {a : ℤ} (h : (Ty.int σ).R m a v) : v.pairs ≤ 0 := by rw [h.1]; exact le_rfl
theorem pairs_bool {a : Bool} (h : Ty.bool.R m a v) : v.pairs ≤ 0 := by rw [show v = _ from h]; exact le_rfl

theorem pairs_optNat : ∀ {o : Option ℕ} {v : V}, (Ty.opt (Ty.nat σ)).R m o v → v.pairs ≤ 1
  | none, v, h => by rw [show v = int 0 from h]; exact Nat.zero_le _
  | some _, _, ⟨_, rfl, h⟩ => by rw [h.1]; exact le_rfl

theorem mirror_pairs {a : Array (Option ℕ)} (h : (Ty.array σ (Ty.nat σ).opt).R m a v) : v.pairs ≤ 4 * a.size + 2 := pairs_array (fun _ _ => pairs_optNat) a v h

theorem env_pairs {e : BelowHalf.Frame.Env} (h : (C.RangeLIS.BelowHalf.Frame.Env.ty σ).R m e v) : v.pairs ≤ e.ws.length + 7 := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have k1 := pairs_nat h1
  have k2 := pairs_nat h2
  have k3 := pairs_nat h3
  have k4 := pairs_list (k := 0) (fun _ _ => pairs_nat) _ _ h4
  have k5 := pairs_nat h5
  have k6 := pairs_nat h6
  have k7 := pairs_nat h7
  have k8 := pairs_nat h8
  simp only [V.pairs] at *
  omega

theorem phase_pairs {z : BelowHalf.Phase} (h : (C.RangeLIS.BelowHalf.Phase.ty σ).R m z v) : v.pairs ≤ 2 := by
  obtain ⟨z1, z2, z3⟩ := z
  obtain ⟨v1, v2, v3, rfl, h1, h2, h3⟩ := h
  have k1 := pairs_nat h1
  have k2 := pairs_nat h2
  have k3 := pairs_bool h3
  simp only [V.pairs] at *
  omega

theorem lay_pairs : ∀ (t : Gap.Lay) (v : V), (C.RangeLIS.Gap.Lay.ty σ).R m t v → v.pairs ≤ t.cells
  | .leaf a xs, v, h => by
    simp only [C.RangeLIS.Gap.Lay.ty, C.RangeLIS.Gap.Lay.R] at h
    obtain ⟨v1, v2, rfl, h1, h2⟩ := h
    have k1 := pairs_nat h1
    have k2 := pairs_list (k := 0) (fun _ _ => pairs_int) _ _ h2
    simp only [V.pairs, Gap.Lay.cells] at *
    omega
  | .node a l r, v, h => by
    simp only [C.RangeLIS.Gap.Lay.ty, C.RangeLIS.Gap.Lay.R] at h
    obtain ⟨v1, v2, v3, rfl, h1, h2, h3⟩ := h
    have k1 := pairs_nat h1
    have k2 := lay_pairs l v2 h2
    have k3 := lay_pairs r v3 h3
    simp only [V.pairs, Gap.Lay.cells] at *
    omega

theorem file_pairs {F : BelowHalf.File} (h : (C.RangeLIS.BelowHalf.File.ty σ).R m F v) : v.pairs ≤ 4 * F.cells + 10 := by
  obtain ⟨⟨g1, g2, g3, g4, g5⟩, own, keys⟩ := F
  obtain ⟨v1, v2, v3, rfl, ⟨w1, w2, w3, w4, w5, rfl, i1, i2, i3, i4, i5⟩, h2, h3⟩ := h
  have k1 := pairs_nat i1
  have k2 := pairs_nat i2
  have k3 := pairs_nat i3
  have k4 := pairs_nat i4
  have k5 := lay_pairs _ _ i5
  have k6 := mirror_pairs h2
  have k7 := pairs_array (k := 0) (fun _ _ => pairs_int) _ _ h3
  simp only [V.pairs, BelowHalf.File.cells] at *
  omega

end RangeLIS.Machine.BelowRoom
