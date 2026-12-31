module

public import RangeLIS.KernelDefs
public import RangeLIS.Fold

/-!
# The bridge from point lists to `KWin`, and the product F3

A part of a larger file of the development: only what the theorems and tests of this project use, `kAt_succ`,
`kAt_lt_kAt`, `kAt_lt_iff`, `kAt_le_iff`, `inWin_kAt_iff`.
-/

@[expose] public section

namespace RangeLIS

/-! ### The grid keys -/

theorem kAt_succ (ks : List Key) {j : ℕ} (hj : j < ks.length) :
    kAt ks (j + 1) = ((ks[j] : Key) : WithBot Key) := by
  simp [kAt, hj]
  rfl

theorem kAt_lt_kAt {ks : List Key} (hks : ks.Pairwise (· < ·)) {i j : ℕ} (hij : i < j)
    (hj : j ≤ ks.length) : kAt ks i < kAt ks j := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [kAt_succ ks (by omega)]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [kAt]
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [kAt_succ ks (by omega)]
    exact WithBot.coe_lt_coe.2 (List.pairwise_iff_getElem.1 hks i' j' _ _ (by omega))

theorem kAt_lt_iff {ks : List Key} (hks : ks.Pairwise (· < ·)) {a b : ℕ} (ha : a ≤ ks.length)
    (hb : b ≤ ks.length) : kAt ks a < kAt ks b ↔ a < b := by
  constructor
  · intro h
    by_contra h'
    rcases (not_lt.1 h').lt_or_eq with h'' | h''
    · exact lt_asymm h (kAt_lt_kAt hks h'' ha)
    · rw [h''] at h; exact lt_irrefl _ h
  · intro h; exact kAt_lt_kAt hks h hb

theorem kAt_le_iff {ks : List Key} (hks : ks.Pairwise (· < ·)) {a b : ℕ} (ha : a ≤ ks.length)
    (hb : b ≤ ks.length) : kAt ks a ≤ kAt ks b ↔ a ≤ b := by
  rw [← not_lt, ← not_lt, kAt_lt_iff hks hb ha]

/-- The grid window `(a, b]` holds a universe key iff its index is in `a+1..b`. -/
theorem inWin_kAt_iff {ks : List Key} (hks : ks.Pairwise (· < ·)) {a b i : ℕ}
    (ha : a ≤ ks.length) (hb : b ≤ ks.length) (hi : i ≤ ks.length) {p : Pt}
    (hp : (key p : WithBot Key) = kAt ks i) :
    inWin (kAt ks a) (kAt ks b) p = true ↔ a < i ∧ i ≤ b := by
  rw [inWin_iff, hp, kAt_lt_iff hks ha hi, kAt_le_iff hks hi hb]

end RangeLIS
