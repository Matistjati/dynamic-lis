module

public import RangeLIS.LowerWhole.Band.Patch

/-!
# Whole-array lower bound, combinatorial core 16: an upper bound on the size of the array

`len_array`: `array` has at most `limit = 2·Z(8C+4) + 2 + F + A(Z + F)` entries, `F =
2C·Z·3(8C+8)`.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole.Data
open Site
variable (d : Data)

def slots := 3*width d.C
def fullBody := (2*d.C)*(d.Z*d.slots)
def endLen := d.Z*d.capacity
def limit := 2*d.endLen+2+d.fullBody+d.A*(d.Z+d.fullBody)

theorem cpos : 1 ≤ d.C := d.ja.trans d.jb

theorem len_bins : ((ints 1 d.Z).reverse.length : ℤ) = d.Z := by
  rw [List.length_reverse]
  exact len_pos (by have := d.zp; omega)

theorem len_gates (a : ℤ) : ((d.gates a).length : ℤ) ≤ d.Z := by
  unfold gates
  rw [List.length_map]
  apply le_trans _ d.len_bins.le
  exact Int.ofNat_le.mpr (List.length_filter_le _ _)

theorem len_run (a s z : ℤ) : ((d.runList a s z).length : ℤ) ≤ d.slots := by
  have := d.cpos
  have h := len_ints (show -width d.C ≤ 2*width d.C-1+1 by unfold width; omega)
  unfold runList
  rw [List.length_map]
  refine le_trans (Int.ofNat_le.mpr (List.length_filter_le _ _)) ?_
  unfold slots; omega

theorem len_layer (a s : ℤ) : ((d.layerList a s).length : ℤ) ≤ d.Z*d.slots := by
  have h := len_flat (us := (ints 1 d.Z).reverse) (f := d.runList a s)
    (fun z _ => d.len_run a s z)
  rwa [len_bins] at h

theorem len_body (a : ℤ) : ((d.body a).length : ℤ) ≤ d.fullBody := by
  have h := len_flat (us := ints 1 (2*d.C)) (f := d.layerList a)
    (fun s _ => d.len_layer a s)
  rw [len_pos (show 0 ≤ 2*d.C by have := d.cpos; omega)] at h
  exact h

theorem len_rest : (d.rest.length : ℤ) ≤ d.A*(d.Z+d.fullBody) := by
  have h := len_flat (us := ints 1 d.A) (f := d.stage) (k := d.Z+d.fullBody) (by
    intro a _
    have := d.len_gates a
    have := d.len_body a
    rw [stage, List.length_append]
    omega)
  rwa [len_pos (show 0 ≤ d.A by have := d.Ap; omega)] at h

theorem len_ends (tag : ℤ → ℤ → Site) : ((d.ends tag).length : ℤ) ≤ d.endLen := by
  have h := len_flat (us := ints 1 d.Z)
    (f := fun z => (ints 1 d.capacity).map (tag z)) (k := d.capacity) (by
      intro z _
      rw [List.length_map, len_pos (show 0 ≤ d.capacity by
        have := d.pp; have := d.capacity_ge; omega)])
  rw [len_pos (show 0 ≤ d.Z by have := d.zp; omega)] at h
  exact h

theorem len_array : (d.array.length : ℤ) ≤ d.limit := by
  have := d.len_rest
  have := d.len_ends L
  have := d.len_ends R
  have := d.len_body 0
  simp only [array, raw, tail, core, List.length_map, List.length_append,
    List.length_cons, List.length_nil, limit]
  omega

end RangeLIS.Lower.Whole.Data
