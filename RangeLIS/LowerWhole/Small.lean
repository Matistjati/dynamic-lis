module

public import RangeLIS.LowerWhole.Band.Bounds
public import RangeLIS.LowerSmall.Defs

/-!
# Whole-array lower bound: the values lie in `{1, …, 2N}`

The array of length `N` (without a marker: `paidArray`; with one: one entry more) contains only
integers from `1` to `2N`.
* `Data.len_paid_ge`: `N ≥ 80CZ + 8Z + 1`: both end lists have `Z(8C + 4)` slots, and each of the
  `2CZ` runs of the segments 0 and 1 has at least 16 entries (`run_ge`).
* `Data.cap_le`: the sentinel `80(C + 1)(Z + 1)` is at most `2N`, since `Z ≥ 10`.
* `Data.emit_range`: every entry is between 1 and the sentinel.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS

theorem len_flat_ge {α β : Type} {us : List α} {f : α → List β} {k : ℤ}
    (h : ∀ u ∈ us, k ≤ ((f u).length : ℤ)) :
    us.length * k ≤ ((us.flatMap f).length : ℤ) := by
  induction us with
  | nil => simp
  | cons a us ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Int.natCast_succ,
      Int.natCast_add, Int.add_mul, Int.one_mul]
    have := ih (fun u hu => h u (by simp [hu]))
    have := h a (by simp)
    omega

namespace Data

open Site

variable (d : Data)

theorem filter_ge {a b k : ℤ} {q : ℤ → Bool} (xs : List ℤ) (nd : xs.Nodup)
    (h : ∀ x ∈ xs, a ≤ x ∧ x ≤ b ∧ q x) (hk : k ≤ xs.length) :
    k ≤ (((ints a b).filter q).length : ℤ) := by
  have := nd.length_le_of_subset (l₂ := (ints a b).filter q) (fun x hx =>
    List.mem_filter.mpr ⟨mem_ints.mpr ⟨(h x hx).1, (h x hx).2.1⟩, (h x hx).2.2⟩)
  omega

theorem run_ge (a z : ℤ) {s : ℤ} (hs : 1 ≤ s) (hs' : s ≤ 2 * d.C) :
    16 ≤ ((d.runList a s z).length : ℤ) := by
  have hl := d.layer_bounds hs hs'
  have hm := d.m_bounds a z (d.layer s)
  have hc := hl.1.trans hl.2
  unfold runList
  rw [List.length_map]
  set t := d.layer s
  by_cases hp : proper a z
  · set m := d.middle a z t
    refine filter_ge (ints 1 m ++ ints (d.q + 1) (d.q + width t - m)) ?_ ?_ ?_
    · refine List.nodup_append.mpr ⟨(ord_ints _ _).nodup, (ord_ints _ _).nodup, ?_⟩
      intro x hx y hy
      have := mem_ints.mp hx
      have := mem_ints.mp hy
      unfold q at *
      omega
    · intro x hx
      rw [decide_eq_true_eq]
      have hr : d.InRun a s z x ↔ (1 ≤ x ∧ x ≤ m) ∨ (d.q < x ∧ x ≤ d.q + width t - m) := by
        simp only [InRun, hp, ite_true, m, t]
      rw [hr]
      unfold width q at *
      rcases List.mem_append.mp hx with h | h <;> have := mem_ints.mp h <;> omega
    · rw [List.length_append, Int.natCast_add, len_ints (by omega),
        len_ints (by unfold width; omega)]
      unfold width; omega
  · refine filter_ge (ints (-(width t - 2 * t)) (-1) ++ ints 1 (2 * t)) ?_ ?_ ?_
    · refine List.nodup_append.mpr ⟨(ord_ints _ _).nodup, (ord_ints _ _).nodup, ?_⟩
      intro x hx y hy
      have := mem_ints.mp hx
      have := mem_ints.mp hy
      omega
    · intro x hx
      rw [decide_eq_true_eq]
      have hr : d.InRun a s z x ↔
          (-(width t - 2 * t) ≤ x ∧ x < 0) ∨ (1 ≤ x ∧ x ≤ 2 * t) := by
        simp only [InRun, hp, ite_false, t]
      rw [hr]
      unfold width at *
      rcases List.mem_append.mp hx with h | h <;> have := mem_ints.mp h <;> omega
    · rw [List.length_append, Int.natCast_add, len_ints (by unfold width; omega),
        len_ints (by omega)]
      unfold width; omega

theorem body_ge (a : ℤ) : 2 * d.C * (d.Z * 16) ≤ ((d.body a).length : ℤ) := by
  have h := len_flat_ge (us := ints 1 (2 * d.C)) (f := d.layerList a) (k := d.Z * 16) (by
    intro s hs
    have hs := mem_ints.mp hs
    have := len_flat_ge (us := (ints 1 d.Z).reverse) (f := d.runList a s) (k := 16)
      (fun z _ => d.run_ge a z hs.1 hs.2)
    rwa [len_bins] at this)
  rwa [len_pos (by have := d.cpos; omega)] at h

theorem ends_eq (tag : ℤ → ℤ → Site) : d.Z * d.capacity ≤ ((d.ends tag).length : ℤ) := by
  have h := len_flat_ge (us := ints 1 d.Z)
    (f := fun z => (ints 1 d.capacity).map (tag z)) (k := d.capacity) (by
      intro z _
      rw [List.length_map, len_pos (by have := d.pp; have := d.capacity_ge; omega)])
  rwa [len_pos (by have := d.zp; omega)] at h

theorem rest_ge : 2 * d.C * (d.Z * 16) ≤ (d.rest.length : ℤ) := by
  have h : (d.body 1).length ≤ d.rest.length := by
    have hs : (d.stage 1).Sublist d.rest :=
      List.sublist_flatten_of_mem (List.mem_map.mpr
        ⟨1, mem_ints.mpr ⟨le_rfl, d.Ap⟩, rfl⟩)
    refine le_trans ?_ hs.length_le
    rw [stage, List.length_append]; omega
  have := d.body_ge 1
  omega

theorem len_paid_ge : 80 * (d.C * d.Z) + 8 * d.Z + 1 ≤ (d.paidArray.length : ℤ) := by
  have h1 := d.ends_eq L
  have h2 := d.ends_eq R
  have h3 := d.body_ge 0
  have h4 := d.rest_ge
  simp only [paidArray, bare, tail, List.length_map, List.length_append, List.length_cons,
    List.length_nil, capacity] at *
  push_cast
  linarith

theorem z_ge (hw : 2 ≤ d.w) : 10 ≤ d.Z := by
  have ha := d.Ap
  have hc := d.cpos
  have := Int.mul_le_mul_of_nonneg_left (show 3 ≤ 2 * d.C + 1 by omega) (show 0 ≤ d.A + 1 by omega)
  unfold Z
  omega

/-- The sentinel is at most `2N`. -/
theorem cap_le (hw : 2 ≤ d.w) : d.cap ≤ 2 * (d.paidArray.length : ℤ) := by
  have h := d.len_paid_ge
  have hz := d.z_ge hw
  have hc := d.cpos
  have h1 : (d.C - 1) * (d.Z - 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have e : d.cap = 80 * (d.C * d.Z) + 80 * d.C + 80 * d.Z + 80 := by
    unfold cap num width; ring
  rw [e]
  linarith

theorem key_pos {x : Site} (e : d.Live x) : 1 ≤ d.key x := by
  have := d.cpos
  have hp := d.p_le
  have hW : 1 ≤ width d.C := by unfold width; omega
  have pos {z x : ℤ} (hz : 1 ≤ z) (hx : -2 * width d.C ≤ x) : 1 ≤ d.num z x := by
    have := Int.mul_le_mul_of_nonneg_left hz (show 0 ≤ 10 * width d.C by omega)
    unfold num; omega
  cases x with
  | L z i => exact pos (show 1 ≤ z from e.1) (by have := e.2.2.1; omega)
  | R z i => exact pos (show 1 ≤ z from e.1) (by have := e.2.2.1; omega)
  | K u =>
    change d.Valid u at e
    exact pos e.2.2.1 (by have := (d.offset e).1; omega)

theorem cap_pos : 1 ≤ d.cap := by
  have hz := d.zp
  have := d.key_lt_cap (d.mem_exposed.mp (List.mem_filter.mpr
    ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, d.mem_core.mpr
      (d.at_gate le_rfl (by have := d.Ap; omega)), rfl⟩)), rfl⟩))
  have := d.key_pos (x := K (d.gateOn 0)) (d.at_gate le_rfl (by have := d.Ap; omega))
  omega

/-- Every entry is between 1 and the sentinel. -/
theorem emit_range {x : Site} (h : x ∈ d.raw) : 1 ≤ d.emit x ∧ d.emit x ≤ d.cap := by
  by_cases b : d.used x
  · obtain ⟨h1, h2⟩ := d.emitted h b
    have := d.key_pos (d.mem_exposed.mp (List.mem_filter.mpr ⟨h, b⟩))
    exact ⟨by omega, h2.le⟩
  · have := d.cap_pos
    simp only [emit, b, Bool.false_eq_true, ite_false, le_refl, and_true]
    exact this

theorem paid_range {y : ℤ} (h : y ∈ d.paidArray) : 1 ≤ y ∧ y ≤ d.cap := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact d.emit_range (d.bare_sub.subset hx)
  · rw [List.mem_singleton.mp h]
    exact ⟨d.cap_pos, le_rfl⟩

theorem array_range {y : ℤ} (h : y ∈ d.array) : 1 ≤ y ∧ y ≤ d.cap := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact d.emit_range hx
  · rw [List.mem_singleton.mp h]
    exact ⟨d.cap_pos, le_rfl⟩

end Data

end RangeLIS.Lower.Whole
