import RangeLIS.Curve.CMake

/-!
# The search for a date in the list of the openings

**Paper:** `thm:levels`.

`seek_spec`: in an array whose dates rise, `seekT` finds the entry with the date `d`, in at most `log₂` of the length steps, and one.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Comp

open Steps

variable {β : Type}

/-- The dates rise. -/
def Rises (a : Array (ℕ × β)) : Prop := ∀ (i j : ℕ) (x y : ℕ × β), i < j → a[i]? = some x → a[j]? = some y → x.1 < y.1

theorem seek_spec {a : Array (ℕ × β)} (ha : Rises a) {p d : ℕ} {b : β} (hp : a[p]? = some (d, b)) : ∀ f lo hi : ℕ, lo ≤ p → p < hi → hi ≤ a.size → hi - lo ≤ f →
    (seekT a d f lo hi).val = some b ∧ (seekT a d f lo hi).cost ≤ Nat.log 2 (hi - lo) + 1
  | 0, lo, hi, h1, h2, _, h4 => by omega
  | f + 1, lo, hi, h1, h2, h3, h4 => by
    obtain ⟨m, hm⟩ : ∃ m, m = (lo + hi) / 2 := ⟨_, rfl⟩
    have m1 : lo ≤ m ∧ m < hi := by omega
    obtain ⟨x, hx⟩ : ∃ x, a[m]? = some x := ⟨_, Array.getElem?_eq_getElem (by omega)⟩
    have e : seekT a d (f + 1) lo hi = (do
        tick
        if x.1 = d then return some x.2 else if x.1 < d then seekT a d f (m + 1) hi else seekT a d f lo m) := by
      rw [seekT, if_neg (by omega : ¬ hi ≤ lo)]
      simp only [← hm, hx]
    rw [e]
    simp only [val_bind, cost_bind, cost_tick]
    have half : ∀ n, 1 ≤ n → n ≤ (hi - lo) / 2 → 1 + (Nat.log 2 n + 1) ≤ Nat.log 2 (hi - lo) + 1 := fun n hn hn' => by
      have := Nat.log_mono_right (b := 2) hn'
      rw [Nat.log_div_base] at this
      have := Nat.log_pos (b := 2) (by norm_num) (show 2 ≤ hi - lo by omega)
      omega
    rcases Nat.lt_trichotomy m p with h | h | h
    · have lt := ha m p x (d, b) h hx hp
      dsimp only at lt
      rw [if_neg (by omega), if_pos lt]
      obtain ⟨k1, k2⟩ := seek_spec ha hp f (m + 1) hi (by omega) h2 h3 (by omega)
      exact ⟨k1, (Nat.add_le_add_left k2 1).trans (half _ (by omega) (by omega))⟩
    · subst h
      obtain rfl : x = (d, b) := Option.some.inj (hx.symm.trans hp)
      rw [if_pos rfl]
      exact ⟨rfl, by simp⟩
    · have lt := ha p m (d, b) x h hp hx
      dsimp only at lt
      rw [if_neg (by omega), if_neg (by omega)]
      obtain ⟨k1, k2⟩ := seek_spec ha hp f lo m h1 h (by omega) (by omega)
      exact ⟨k1, (Nat.add_le_add_left k2 1).trans (half _ (by omega) (by omega))⟩

/-- In an empty list nothing is found. -/
theorem seek_none {a : Array (ℕ × β)} (h : a.size = 0) (d : ℕ) : (seekT a d a.size 0 a.size).val = none ∧ (seekT a d a.size 0 a.size).cost = 1 := by
  rw [h]; exact ⟨rfl, rfl⟩

end RangeLIS.Curve.Ind.Comp
