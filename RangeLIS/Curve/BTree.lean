import RangeLIS.Curve.BSlight
import RangeLIS.Curve.BHighGood

/-!
# B4, a small triangle: the sums over its terms

**Paper:** `lem:small`, `lem:small-lists`.

"The number of terms and the total pivot occurrences, including repeats, are `≲ 1+m/S`."

* `tree_facts`: the terms have the numbers `0, 1, …`; there are `≲ 1 + m / S` of them; their points are `≲ m` together, at the birth (`mass_le`) and for any later points (`mass_any`).
* `items_spec`: the list of all terms.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (Term band IsPart perNode partS partS_cost nodeCost band_mono band_add halves)
open RangeLIS.BelowHalf.Piece (band_self)

variable {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ now : ℕ}

/-- The sizes of the spans for any points `Y`. -/
theorem mass_any {W : List Point} {x₀ x₁ a b : ℤ} {B S P Q : ℕ} {p : BelowHalf.Part} (Y : List Point) (hQ : 1 ≤ Q) (h : IsPart W x₀ x₁ B S P Q a b p) : ∀ k : ℕ, b - a < 2 ^ k →
    (p.entries.map fun e => (band Y e.term.l e.term.w).length).sum ≤ Q * (k + 1) * (band Y a b).length := by
  induction h with
  | @leaf a b e h1 h2 h3 h4 =>
    intro k _
    simp only [BelowHalf.Part.entries, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, h2]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hQ (Nat.succ_pos k))
  | @node a b es L R h1 h2 h3 h4 h5 hL hR ihL ihR =>
    intro k hk
    obtain ⟨k', rfl, k1, k2⟩ := halves h1 hk
    have a1 := ihL k' k1
    have a2 := ihR k' k2
    have own : (es.map fun e => (band Y e.term.l e.term.w).length).sum ≤ es.length * (band Y a b).length := by
      refine (List.sum_le_card_nsmul _ (band Y a b).length fun x hx => ?_).trans (by rw [List.length_map, nsmul_eq_mul, Nat.cast_id])
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      have := h3.shape _ (List.mem_map_of_mem (f := BelowHalf.Entry.term) he)
      exact band_mono Y (by omega) (by omega)
    have own' := own.trans (Nat.mul_le_mul_right _ h4)
    have add := Nat.mul_le_mul_left (Q * (k' + 1)) (band_add Y (a := a) (u := (a + b + 1) / 2 - 1) (v := (a + b + 1) / 2) (b := b) (by omega) (by omega) (by omega))
    rw [Nat.mul_add] at add
    simp only [BelowHalf.Part.entries, List.map_append, List.sum_append]
    have e : Q * (k' + 1 + 1) * (band Y a b).length = Q * (k' + 1) * (band Y a b).length + Q * (band Y a b).length := by ring
    omega

/-- All terms, in the order of their numbers. -/
theorem items_spec : ∀ (p : BelowHalf.Part) (L : List Item), (itemsT p L).val = p.entries ++ L ∧ (itemsT p L).cost ≤ p.entries.length + 3 * p.splits + 1
  | .leaf e, L => by simp [itemsT, BelowHalf.Part.entries]
  | .node c es A B, L => by
    obtain ⟨b1, b2⟩ := items_spec B L
    obtain ⟨a1, a2⟩ := items_spec A (itemsT B L).val
    simp only [itemsT, val_bind, val_appendL, cost_bind, cost_tick, cost_appendL, BelowHalf.Part.entries, BelowHalf.Part.splits, List.length_append]
    exact ⟨by rw [a1, b1]; simp, by omega⟩

/-- The most terms and points, for one point: `Q` of a crossing and the depth. -/
def Site.fan (q : Site) : ℕ := (q.many + 1) * (lg q.n + 1) + 1

theorem Slight.fan : Slight fun q => q.fan := ((Slight.many.add (.const 1)).mul (Slight.log.add (.const 1))).add (.const 1)

/-- **The terms of a triangle.** -/
structure TreeFacts (q : Site) (Z₀ : List Point) (p : BelowHalf.Part) : Prop where
  ids : p.entries.map BelowHalf.Entry.id = List.range' 0 p.entries.length
  splits : q.S * p.splits ≤ lg q.n * Z₀.length
  count : q.S * p.entries.length ≤ q.fan * (q.S + Z₀.length)
  few : p.entries.length + 3 * p.splits ≤ 4 * q.fan * (Z₀.length + 1)
  mass : ∀ Y : List Point, (p.entries.map fun e => (band Y e.term.l e.term.w).length).sum ≤ q.fan * Y.length
  poly : p.entries.length ≤ (q.n + 2) ^ 8
  deep : q.e - q.d < 2 ^ lg q.n

theorem tree_facts (h : Given q Z act s₀ now) : TreeFacts q (Z s₀) (partOf q (Z s₀)) := by
  have hp := partOf_spec h
  have hq := h.site
  have hh := h.story.holds le_rfl h.story.span
  have l := hq.labels
  have deep : q.e - q.d < 2 ^ lg q.n := lt_of_le_of_lt (show q.e - q.d ≤ (q.n : ℤ) by omega) (by exact_mod_cast lt_scale q.n)
  have bs : band (Z s₀) q.d q.e = Z s₀ := band_self hh
  have sp := hp.splits_le (lg q.n) deep
  have en := hp.entries_le
  rw [bs] at sp
  have S1 : 1 ≤ q.S := hq.spot.scale.1
  have Q1 : 1 ≤ q.many := Nat.le_add_left 1 _
  have sp' : (partOf q (Z s₀)).splits ≤ lg q.n * (Z s₀).length := (Nat.le_mul_of_pos_left _ S1).trans sp
  have fan : q.fan = (q.many + 1) * lg q.n + (q.many + 1) + 1 := by unfold Site.fan; ring
  have g : (Z s₀).length ≤ q.n := hh.size
  refine ⟨?_, sp, ?_, ?_, fun Y => ?_, ?_, deep⟩
  · exact (BelowHalf.next_eq ..).1
  · calc _ ≤ q.S * ((q.many + 1) * (partOf q (Z s₀)).splits + 1) := Nat.mul_le_mul_left _ en
      _ = (q.many + 1) * (q.S * (partOf q (Z s₀)).splits) + q.S := by ring
      _ ≤ (q.many + 1) * (lg q.n * (Z s₀).length) + q.S := Nat.add_le_add_right (Nat.mul_le_mul_left _ sp) _
      _ = ((q.many + 1) * lg q.n) * (Z s₀).length + 1 * q.S := by ring
      _ ≤ q.fan * (Z s₀).length + q.fan * q.S := Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
  · have a : (q.many + 1) * (partOf q (Z s₀)).splits ≤ (q.many + 1) * lg q.n * (Z s₀).length := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ sp'
    have b : lg q.n * (Z s₀).length ≤ (q.many + 1) * lg q.n * (Z s₀).length := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have c : (q.many + 1) * lg q.n * (Z s₀).length ≤ q.fan * (Z s₀).length := Nat.mul_le_mul_right _ (by omega)
    have d : 4 * q.fan * ((Z s₀).length + 1) = 4 * (q.fan * (Z s₀).length) + 4 * q.fan := by ring
    omega
  · have m := mass_any Y Q1 hp (lg q.n) deep
    have o : (band Y q.d q.e).length ≤ Y.length := List.length_filter_le _ _
    calc _ ≤ _ := m
      _ ≤ q.fan * Y.length := Nat.mul_le_mul (by unfold Site.fan; nlinarith [Nat.zero_le (lg q.n)]) o
  · have n1 : lg q.n ≤ q.n + 2 := by
      have : Nat.log 2 (q.n + 2) < q.n + 2 := Nat.log_lt_self 2 (by omega)
      change Nat.log 2 (q.n + 2) + 1 ≤ _; omega
    have n2 : lg q.n + 1 ≤ 2 * (q.n + 2) := by omega
    have M1 : q.M ≤ q.n := by have := hq.bins; omega
    have N2 : 6 ≤ q.n + 2 := by have := hq.bins; omega
    generalize hN : q.n + 2 = N at *
    have k1 : q.many ≤ 4 * N ^ 4 + 1 := by
      change (q.M * (lg q.n + 1)) ^ 2 + 1 ≤ _
      have : q.M * (lg q.n + 1) ≤ N * (2 * N) := Nat.mul_le_mul (by omega) n2
      calc _ ≤ (N * (2 * N)) ^ 2 + 1 := Nat.add_le_add_right (Nat.pow_le_pow_left this 2) 1
        _ = _ := by ring
    have k2 : (partOf q (Z s₀)).splits ≤ N * N := sp'.trans (Nat.mul_le_mul n1 (show (Z s₀).length ≤ N by omega))
    calc _ ≤ (q.many + 1) * (partOf q (Z s₀)).splits + 1 := en
      _ ≤ (4 * N ^ 4 + 1 + 1) * (N * N) + 1 := Nat.add_le_add_right (Nat.mul_le_mul (by omega) k2) 1
      _ = 4 * N ^ 6 + 2 * N ^ 2 + 1 := by ring
      _ ≤ N ^ 8 := by
        have e1 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (by omega)
        have e2 : N ^ 2 ≤ N ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
        have e3 : 36 * N ^ 6 ≤ N ^ 8 := by
          calc 36 * N ^ 6 = 6 ^ 2 * N ^ 6 := by norm_num
            _ ≤ N ^ 2 * N ^ 6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left N2 2)
            _ = _ := by ring
        omega

end RangeLIS.Curve.Little
