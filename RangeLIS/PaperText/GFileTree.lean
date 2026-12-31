import RangeLIS.PaperText.GFileDefs

/-!
# The programs on the tree of numbers do what those on the library's tree do

`At own off t`: the slots from `off` on hold what the tree `t` of the library says.  Then `seatT` finds the same slot in the same number of steps, `gatherT` reads the elements of `t`, and `putInT`, `takeOutT` give the same new contents and the numbers of the
library's new tree, with at most 11 steps more for each rewritten slot.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.TextFile
open RangeLIS.BelowHalf RangeLIS.Steps RangeLIS.Gap
open RangeLIS.SqrtIndel (insL delL)

@[simp] theorem num_thinL (t : Lay) : (thinL t).num = t.cnt := by cases t <;> rfl

theorem seatT_eq (s : ℕ) : ∀ (t : Lay) (w off i : ℕ), seatT s w off i (thinL t) = findLay s w off i t
  | .leaf _ _, _, _, _ => rfl
  | .node m l r, w, off, i => by
    simp only [thinL, seatT, findLay, num_thinL, seatT_eq s l, seatT_eq s r]

theorem numsT_val : ∀ t : Lay, (numsT t).val = thinL t
  | .leaf _ _ => rfl
  | .node m l r => by simp only [numsT, val_bind, val_pure, numsT_val l, numsT_val r, thinL]

theorem numsT_cost {s : ℕ} : ∀ {j : ℕ} {t : Lay}, Good s j t → (numsT t).cost + 1 = 2 * 2 ^ j
  | 0, .leaf m xs, _ => rfl
  | j + 1, .node m l r, h => by
    have h1 := numsT_cost h.2.2.1
    have h2 := numsT_cost h.2.2.2
    have h3 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    simp only [numsT, cost_bind, cost_tick, cost_pure]
    omega
  | 0, .node .., h => h.elim
  | j + 1, .leaf .., h => h.elim

/-! ### Reading the slots below a node -/

theorem gatherT_spec (own : Array (Option ℕ)) (off : ℕ) : ∀ (k : ℕ) (acc : List ℤ), off + k ≤ own.size →
    (gatherT Mem.std own off k acc).val = (owners ((own.toList.drop off).take k)).map Nat.cast ++ acc ∧ (gatherT Mem.std own off k acc).cost = 2 * k + 1
  | 0, acc, _ => ⟨rfl, rfl⟩
  | k + 1, acc, h => by
    have hk : k < (own.toList.drop off).length := by rw [List.length_drop, Array.length_toList]; omega
    have g : own.getD (off + k) none = (own.toList.drop off)[k] := by
      rw [List.getElem_drop, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.getElem?_eq_getElem (by rw [Array.length_toList]; omega)]; rfl
    have t : owners ((own.toList.drop off).take (k + 1)) = owners ((own.toList.drop off).take k) ++ (own.toList.drop off)[k].toList := by
      rw [List.take_succ_eq_append_getElem hk, owners_append, owners_cons]
      simp [owners]
    simp only [gatherT, Mem.std, val_bind, val_pure, cost_bind, cost_tick, cost_pure, g, t]
    cases (own.toList.drop off)[k] with
    | none =>
      obtain ⟨a, b⟩ := gatherT_spec own off k acc (by omega)
      simp only [Mem.std] at a b
      exact ⟨by rw [a]; simp, by rw [b]; omega⟩
    | some q =>
      obtain ⟨a, b⟩ := gatherT_spec own off k ((q : ℤ) :: acc) (by omega)
      simp only [Mem.std] at a b
      exact ⟨by rw [a]; simp, by rw [b]; omega⟩

/-- The slots from `off` on hold the tree `t`, and its elements are positions. -/
def At (s : ℕ) (own : Array (Option ℕ)) (off : ℕ) (t : Lay) : Prop :=
  (∃ X Y : BelowHalf.Slots, own.toList = X ++ (slots s t).map decode ++ Y ∧ X.length = off) ∧ ∀ x ∈ elems t, 0 ≤ x

theorem At.left {s : ℕ} {own : Array (Option ℕ)} {off m : ℕ} {l r : Lay} (h : At s own off (.node m l r)) : At s own off l := by
  obtain ⟨⟨X, Y, e, hX⟩, p⟩ := h
  exact ⟨⟨X, (slots s r).map decode ++ Y, by rw [e, slots]; simp, hX⟩, fun x hx => p x (List.mem_append_left _ hx)⟩

theorem At.right {s j : ℕ} {own : Array (Option ℕ)} {off m : ℕ} {l r : Lay} (h : At s own off (.node m l r)) (hl : Good s j l) : At s own (off + s * 2 ^ j) r := by
  obtain ⟨⟨X, Y, e, hX⟩, p⟩ := h
  exact ⟨⟨X ++ (slots s l).map decode, Y, by rw [e, slots]; simp, by rw [List.length_append, List.length_map, hl.length_slots, hX]⟩, fun x hx => p x (List.mem_append_right _ hx)⟩

theorem cast_toNat {l : List ℤ} (h : ∀ x ∈ l, 0 ≤ x) : (l.map Int.toNat).map (Nat.cast : ℕ → ℤ) = l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun x hx => Int.toNat_of_nonneg (h x hx)

theorem At.inside {s j : ℕ} {own : Array (Option ℕ)} {off : ℕ} {t : Lay} (h : At s own off t) (hg : Good s j t) : off + s * 2 ^ j ≤ own.size := by
  obtain ⟨⟨X, Y, e, hX⟩, -⟩ := h
  have := congrArg List.length e
  rw [Array.length_toList, List.length_append, List.length_append, List.length_map, hg.length_slots] at this
  omega

/-- **"We read its elements from the slots below it."** -/
theorem gather_at {s j : ℕ} {own : Array (Option ℕ)} {off : ℕ} {t : Lay} (h : At s own off t) (hg : Good s j t) :
    (gatherT Mem.std own off (s * 2 ^ j) []).val = elems t ∧ (gatherT Mem.std own off (s * 2 ^ j) []).cost = 2 * (s * 2 ^ j) + 1 := by
  obtain ⟨a, b⟩ := gatherT_spec own off (s * 2 ^ j) [] (h.inside hg)
  obtain ⟨⟨X, Y, e, hX⟩, p⟩ := h
  refine ⟨?_, b⟩
  have : (own.toList.drop off).take (s * 2 ^ j) = (slots s t).map decode := by
    rw [e, List.append_assoc, ← hX, List.drop_left, List.take_left' (by rw [List.length_map, hg.length_slots])]
  rw [a, this, owners_decode, vals_slots, cast_toNat p, List.append_nil]

/-! ### Distribution -/

theorem spreadT_eq {s j : ℕ} {own : Array (Option ℕ)} {off : ℕ} {t : Lay} (h : At s own off t) (hg : Good s j t) (i : ℕ) (y : ℤ) (hc : t.cnt + 1 ≤ 2 ^ j * (s - j)) :
    let R := spread s j (2 ^ j) off t.cnt i y t
    let R' := spreadT Mem.std own s j (2 ^ j) off t.cnt i y
    R'.val = (thinL R.val.1, R.val.2) ∧ R'.cost ≤ R.cost + 4 * R.val.2.length := by
  intro R R'
  obtain ⟨a1, a2⟩ := gather_at h hg
  obtain ⟨b1, -⟩ := flatLay_spec [] hg
  rw [List.append_nil] at b1
  obtain ⟨c1, -, -, -, c5, -, -⟩ := spread_spec hg off i y hc
  have v : R.val = ((mkLay j (t.cnt + 1) (insL y i (elems t)).val).val.1, (writeLay s (2 ^ j) off (mkLay j (t.cnt + 1) (insL y i (elems t)).val).val.1 []).val) := by
    simp only [R, spread, val_bind, val_pure, b1]
  have g : Good s j (mkLay j (t.cnt + 1) (insL y i (elems t)).val).val.1 := by
    have : Good s j R.val.1 := c1
    rwa [v] at this
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0; simp at hc
    · exact h0
  have n1 := numsT_cost g
  have n2 : 2 ^ j ≤ s * 2 ^ j := Nat.le_mul_of_pos_left _ hs
  have len : R.val.2.length = s * 2 ^ j := c5
  refine ⟨?_, ?_⟩
  · rw [v]
    simp only [R', spreadT, val_bind, val_pure, a1, numsT_val]
  · rw [len]
    simp only [R, R', spread, spreadT, cost_bind, cost_tick, cost_pure, a1, a2, b1]
    omega

/-- **Insertion**: the same new contents, and the numbers of the library's new tree. -/
theorem putInT_eq {s : ℕ} {own : Array (Option ℕ)} (y : ℤ) : ∀ {t : Lay} {j : ℕ} (off i : ℕ), At s own off t → Good s j t → i ≤ t.cnt → t.cnt + 1 ≤ 2 ^ j * (s - j) →
    let R := insLay s y j (2 ^ j) off i t
    let R' := putInT Mem.std own s y j (2 ^ j) off i (thinL t)
    R'.val = (thinL R.val.1, R.val.2) ∧ R'.cost ≤ R.cost + 11 * R.val.2.length
  | .leaf m xs, 0, off, i, h, hg, hi, hc => by
    intro R R'
    have hm : m = xs.length := hg.1
    have hc' : m + 1 ≤ s := by simpa [Lay.cnt] using hc
    obtain ⟨a1, a2⟩ := gather_at h hg
    simp only [pow_zero, Nat.mul_one, elems] at a1 a2
    obtain ⟨b1, -⟩ := SqrtIndel.insL_spec y i xs
    have hL : (insL y i xs).val.length = m + 1 := by rw [b1]; simp; omega
    have tk : (insL y i xs).val.take (m + 1) = (insL y i xs).val := List.take_of_length_le hL.le
    obtain ⟨d1, d2⟩ := leafS_spec (insL y i xs).val off s [] (by omega)
    have v : R.val = (.leaf (m + 1) (insL y i xs).val, (Gap.leafS off s (insL y i xs).val []).val) := rfl
    have len : R.val.2.length = s := by rw [v]; simp only [d1, List.append_nil, length_wr]; exact length_leafCells (by omega)
    refine ⟨?_, ?_⟩
    · rw [v]
      simp only [R', thinL, putInT, spreadT, mkLay, writeLay, numsT, val_bind, val_pure, Nat.mul_one, a1, val_takeL, tk]
    · rw [len]
      simp only [R, R', thinL, putInT, spreadT, mkLay, writeLay, numsT, insLay, cost_bind, val_bind, val_pure, cost_tick, cost_pure, Nat.mul_one, a1, a2, val_takeL, cost_takeL, cost_dropL, tk]
      omega
  | .node m l r, j + 1, off, i, h, hg, hi, hc => by
    intro R R'
    have hr := h.right hg.2.2.1
    have sp := spreadT_eq h hg i y hc
    have hm : m = l.cnt + r.cnt := hg.1
    have hi' : i ≤ m := hi
    simp only [Lay.cnt] at sp
    simp only [R, R', thinL, putInT, insLay, half_pow, Nat.add_sub_cancel, num_thinL]
    by_cases h1 : i ≤ l.cnt
    · by_cases h2 : l.cnt < 2 ^ j * (s - j)
      · obtain ⟨a1, a2⟩ := putInT_eq y off i h.left hg.2.2.1 h1 h2
        simp only [h1, h2, ite_true, val_bind, val_pure, cost_bind, cost_tick, cost_pure, a1, thinL]
        exact ⟨trivial, by omega⟩
      · simp only [h1, h2, ite_true, ite_false, val_bind, cost_bind, cost_tick]
        exact ⟨sp.1, by have := sp.2; omega⟩
    · by_cases h2 : r.cnt < 2 ^ j * (s - j)
      · obtain ⟨a1, a2⟩ := putInT_eq y (off + s * 2 ^ j) (i - l.cnt) hr hg.2.2.2 (by omega) h2
        simp only [h1, h2, ite_true, ite_false, val_bind, val_pure, cost_bind, cost_tick, cost_pure, a1, thinL]
        exact ⟨trivial, by omega⟩
      · simp only [h1, h2, ite_false, val_bind, cost_bind, cost_tick]
        exact ⟨sp.1, by have := sp.2; omega⟩
  | .leaf .., j + 1, _, _, _, h, _, _ => h.elim
  | .node .., 0, _, _, _, h, _, _ => h.elim

/-- **Deletion.** -/
theorem takeOutT_eq {s : ℕ} {own : Array (Option ℕ)} (hs : 1 ≤ s) : ∀ {t : Lay} {j : ℕ} (off i : ℕ), At s own off t → Good s j t → i < t.cnt →
    let R := delLay s (2 ^ j) off i t
    let R' := takeOutT Mem.std own s (2 ^ j) off i (thinL t)
    R'.val = (thinL R.val.1, R.val.2) ∧ R'.cost ≤ R.cost + 11 * R.val.2.length
  | .leaf m xs, 0, off, i, h, hg, hi => by
    intro R R'
    obtain ⟨a1, a2⟩ := gather_at h hg
    simp only [pow_zero, Nat.mul_one, elems] at a1 a2
    have len : R.val.2.length = s := (delLay_spec off i hg hi).2.2.2.2.2.1
    refine ⟨?_, ?_⟩
    · simp only [R, R', thinL, takeOutT, delLay, val_bind, val_pure, a1]
    · rw [len]
      simp only [R, R', thinL, takeOutT, delLay, cost_bind, cost_tick, cost_pure, a1, a2]
      omega
  | .node m l r, j + 1, off, i, h, hg, hi => by
    intro R R'
    have hr := h.right hg.2.2.1
    have hm : m = l.cnt + r.cnt := hg.1
    have hi' : i < m := hi
    simp only [R, R', thinL, takeOutT, delLay, half_pow, num_thinL]
    by_cases h1 : i < l.cnt
    · obtain ⟨a1, a2⟩ := takeOutT_eq hs off i h.left hg.2.2.1 h1
      simp only [h1, ite_true, val_bind, val_pure, cost_bind, cost_tick, cost_pure, a1, thinL]
      exact ⟨trivial, by omega⟩
    · obtain ⟨a1, a2⟩ := takeOutT_eq hs (off + s * 2 ^ j) (i - l.cnt) hr hg.2.2.2 (by omega)
      simp only [h1, ite_false, val_bind, val_pure, cost_bind, cost_tick, cost_pure, a1, thinL]
      exact ⟨trivial, by omega⟩
  | .leaf .., j + 1, _, _, _, h, _ => h.elim
  | .node .., 0, _, _, _, h, _ => h.elim

end RangeLIS.PaperText.Below.TextFile
