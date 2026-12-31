module

public import DynLIS.Cube.Wave

/-!
# One-path comparison and activity

A part of a larger file of the development: only what the theorems and tests of this project use, `advantage_left`,
`advantage_right`, `one_path`.
-/

@[expose] public section

set_option autoImplicit false

namespace WaveLIS

open DynLIS

variable {X C : List Point} {a p q u v z : Point}

/-- An attaining route from a through z at target q. When z lies southeast
of p, the advantage over p at an earlier target u is at least as large. -/
theorem advantage_left (hX : Sorted X) (az : a ≤ z) (zq : z ≤ q)
    (sp : score X a q ≤ score X a z + score X z q)
    (zp : NW z p) (uq : NW u q) (pu : p ≤ u) :
    a ≤ u ∧ score X a q - score X p q ≤ score X a u - score X p u := by
  obtain ⟨zu, _, monge⟩ := grid_monge hX zp uq zq pu
  have join := score_join hX az zu
  exact ⟨az.trans zu, by omega⟩

/-- Symmetric comparison toward a later target. -/
theorem advantage_right (hX : Sorted X) (az : a ≤ z) (zq : z ≤ q)
    (sp : score X a q ≤ score X a z + score X z q)
    (pz : NW p z) (qv : NW q v) (pv : p ≤ v) :
    a ≤ v ∧ score X a q - score X p q ≤ score X a v - score X p v := by
  obtain ⟨_, zv, monge⟩ := grid_monge hX pz qv pv zq
  have join := score_join hX az zv
  exact ⟨az.trans zv, by omega⟩

/-- Both implications are valid at equality. -/
theorem one_path (hX : Sorted X) (hC : Fits X a q C)
    (e : score X a q = C.length) (aq : a ≤ q) (pq : p ≤ q) (ax : a.1 ≤ p.1) :
    let z := witness C a p.1
    (z.2 ≤ p.2 → ∀ u, NW u q → p ≤ u →
      a ≤ u ∧ score X a q - score X p q ≤ score X a u - score X p u) ∧
    (p.2 ≤ z.2 → ∀ v, NW q v → p ≤ v →
      a ≤ v ∧ score X a q - score X p q ≤ score X a v - score X p v) := by
  intro z
  obtain ⟨az, zq, sp⟩ := split_vertical hX hC e aq p.1 ax pq.1
  exact ⟨fun y _ => advantage_left hX az zq sp.le ⟨le_rfl, y⟩,
    fun y _ => advantage_right hX az zq sp.le ⟨le_rfl, y⟩⟩

end WaveLIS
