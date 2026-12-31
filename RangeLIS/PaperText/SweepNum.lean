import RangeLIS.PaperText.SweepDefs

/-!
# The numbers of one sweeping node

**Paper:** claims (ii) and (iii) of `lem:sweeps`, for one node.  `c j` is the number of records in the slot number `j`, counted in the direction of the sweep; `S c j` is the number of records in the first `j` slots; `m` is the target, `g` what it has received, `a` and `b` the insertions that arrived during the present and the last sweep, `F` the filling of a slot.

`Num` is the invariant.  Slots behind the target: each run of `j` slots that are not all empty has at most `(j - 1) F + (arrivals)` records (`ahead`); slots in front of the target: `behind`.  Every single slot: `capA`, `capB`.  From these: the slot behind the target is empty when the target is full (`next_empty`), and after a sweep the first slot of the other direction is empty and the invariant holds again (`turn`).
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Sweep

def S (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => S c j + c j

theorem S_mono (c : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : S c i ≤ S c j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

theorem S_upd (c : ℕ → ℕ) (l v j : ℕ) : S (Function.update c l v) j + (if l < j then c l else 0) = S c j + (if l < j then v else 0) := by
  induction j with
  | zero => simp [S]
  | succ j ih =>
    rcases lt_trichotomy l j with h | h | h
    · simp only [S, h, Nat.lt_succ_of_lt h, if_true, Function.update_of_ne (ne_of_gt h)] at ih ⊢; omega
    · subst h; simp [S] at ih ⊢; omega
    · have h' : ¬ l < j := by omega
      have h2 : ¬ l < j + 1 := by omega
      simp only [S, h', h2, if_false, Function.update_of_ne (ne_of_lt h)] at ih ⊢; omega

theorem S_lt {c : ℕ → ℕ} {l j : ℕ} (h : l < j) : S c l + c l ≤ S c j := S_mono c (Nat.succ_le_of_lt h)

theorem S_zero {c : ℕ → ℕ} {i j : ℕ} (h : ∀ t, i ≤ t → t < j → c t = 0) (hij : i ≤ j) : S c j = S c i := by
  induction hij with
  | refl => rfl
  | @step j hj ih =>
    have h1 := ih fun t a b => h t a (Nat.lt_succ_of_lt b)
    have h2 := h j hj (Nat.lt_succ_self j)
    simp only [S, h1, h2, Nat.add_zero, Nat.succ_eq_add_one]

structure Num (K F : ℕ) (c : ℕ → ℕ) (m g a b : ℕ) : Prop where
  full : g ≤ F
  room : m + 3 ≤ K
  ahead : ∀ j, m < j → j ≤ K → S c j = S c (m + 1) ∨ S c j + g + F ≤ S c (m + 1) + (j - (m + 1)) * F + b + a
  behind : ∀ j, j ≤ m → S c (m + 1) ≤ S c j + (m - j) * F + g + a
  capA : ∀ j, m < j → j < K → c j ≤ F + b + a
  capB : ∀ j, j < m → c j ≤ F + a

namespace Num
variable {K F m g a b : ℕ} {c : ℕ → ℕ}

theorem target (h : Num K F c m g a b) : c m ≤ g + a := by
  have := h.behind m le_rfl
  simp only [S, Nat.sub_self, Nat.zero_mul] at this; omega

theorem cap (h : Num K F c m g a b) {j : ℕ} (hj : j < K) : c j ≤ F + b + a := by
  rcases lt_trichotomy j m with h1 | h1 | h1
  · have := h.capB j h1; omega
  · subst h1; have := h.target; have := h.full; omega
  · exact h.capA j h1 hj

/-- An insertion arrives in a slot with a record. -/
theorem arrive (h : Num K F c m g a b) {l : ℕ} (_hl : l < K) (hc : 0 < c l) : Num K F (Function.update c l (c l + 1)) m g (a + 1) b where
  full := h.full
  room := h.room
  ahead j h1 h2 := by
    have e1 := S_upd c l (c l + 1) j
    have e2 := S_upd c l (c l + 1) (m + 1)
    have h3 := h.ahead j h1 h2
    generalize (j - (m + 1)) * F = X at h3 ⊢
    by_cases q1 : l < m + 1
    · have q2 : l < j := by omega
      simp only [q1, q2, if_true] at e1 e2; omega
    · by_cases q2 : l < j
      · have := S_lt (c := c) q2
        have := S_mono c (show m + 1 ≤ l by omega)
        simp only [q1, q2, if_true, if_false] at e1 e2; omega
      · simp only [q1, q2, if_false] at e1 e2; omega
  behind j h1 := by
    have e1 := S_upd c l (c l + 1) j
    have e2 := S_upd c l (c l + 1) (m + 1)
    have h3 := h.behind j h1
    generalize (m - j) * F = X at h3 ⊢
    split_ifs at e1 e2 <;> omega
  capA j h1 h2 := by
    have := h.capA j h1 h2
    by_cases q : j = l
    · subst q; simp; omega
    · rw [Function.update_of_ne q]; omega
  capB j h1 := by
    have := h.capB j h1
    by_cases q : j = l
    · subst q; simp; omega
    · rw [Function.update_of_ne q]; omega

/-- A record goes away. -/
theorem delete (h : Num K F c m g a b) {l : ℕ} (hc : 0 < c l) : Num K F (Function.update c l (c l - 1)) m g a b where
  full := h.full
  room := h.room
  ahead j h1 h2 := by
    have e1 := S_upd c l (c l - 1) j
    have e2 := S_upd c l (c l - 1) (m + 1)
    have h3 := h.ahead j h1 h2
    generalize (j - (m + 1)) * F = X at h3 ⊢
    by_cases q1 : l < m + 1
    · have q2 : l < j := by omega
      have := S_lt (c := c) q1
      simp only [q1, q2, if_true] at e1 e2; omega
    · by_cases q2 : l < j
      · have := S_lt (c := c) q2
        have := S_mono c (show m + 1 ≤ l by omega)
        simp only [q1, q2, if_true, if_false] at e1 e2; omega
      · simp only [q1, q2, if_false] at e1 e2; omega
  behind j h1 := by
    have e1 := S_upd c l (c l - 1) j
    have e2 := S_upd c l (c l - 1) (m + 1)
    have h3 := h.behind j h1
    have h4 := S_mono c (show j ≤ m + 1 by omega)
    generalize (m - j) * F = X at h3 ⊢
    by_cases q1 : l < j
    · have q2 : l < m + 1 := by omega
      simp only [q1, q2, if_true] at e1 e2; omega
    · simp only [q1, if_false] at e1
      split_ifs at e2 <;> omega
  capA j h1 h2 := by
    have := h.capA j h1 h2
    by_cases q : j = l
    · subst q; simp; omega
    · rwa [Function.update_of_ne q]
  capB j h1 := by
    have := h.capB j h1
    by_cases q : j = l
    · subst q; simp; omega
    · rwa [Function.update_of_ne q]

/-- The target receives a record, and nothing lies behind it. -/
theorem put (h : Num K F c m g a b) (hg : g < F) (h0 : S c K = S c (m + 1)) : Num K F (Function.update c m (c m + 1)) m (g + 1) a b where
  full := hg
  room := h.room
  ahead j h1 h2 := by
    have e1 := S_upd c m (c m + 1) j
    have e2 := S_upd c m (c m + 1) (m + 1)
    have := S_mono c h2
    have := S_mono c (Nat.succ_le_of_lt h1)
    simp only [h1, Nat.lt_succ_self, if_true, Nat.succ_eq_add_one] at *; omega
  behind j h1 := by
    have e1 := S_upd c m (c m + 1) j
    have e2 := S_upd c m (c m + 1) (m + 1)
    have h3 := h.behind j h1
    generalize (m - j) * F = X at h3 ⊢
    have q : ¬ m < j := by omega
    simp only [q, Nat.lt_succ_self, if_true, if_false] at e1 e2; omega
  capA j h1 h2 := by rw [Function.update_of_ne (by omega)]; exact h.capA j h1 h2
  capB j h1 := by rw [Function.update_of_ne (by omega)]; exact h.capB j h1

/-- **A move**: the first record behind the target, from the slot `s`, goes to the target. -/
theorem move (h : Num K F c m g a b) (hg : g < F) {s : ℕ} (h1s : m < s) (_hs : s < K) (hc : 0 < c s) (h0 : ∀ t, m < t → t < s → c t = 0) :
    Num K F (Function.update (Function.update c s (c s - 1)) m (c m + 1)) m (g + 1) a b := by
  have hm : (Function.update c s (c s - 1)) m = c m := Function.update_of_ne (by omega) _ _
  have key : ∀ j, S (Function.update (Function.update c s (c s - 1)) m (c m + 1)) j + (if s < j then 1 else 0) = S c j + (if m < j then 1 else 0) := fun j => by
    have e1 := S_upd c s (c s - 1) j
    have e2 := S_upd (Function.update c s (c s - 1)) m (c m + 1) j
    rw [hm] at e2
    by_cases q : s < j
    · have := S_lt (c := c) q
      split_ifs at e1 e2 ⊢ <;> omega
    · split_ifs at e1 e2 ⊢ <;> omega
  refine ⟨hg, h.room, fun j h1 h2 => ?_, fun j h1 => ?_, fun j h1 h2 => ?_, fun j h1 => ?_⟩
  · have e1 := key j
    have e2 := key (m + 1)
    have h3 := h.ahead j h1 h2
    generalize (j - (m + 1)) * F = X at h3 ⊢
    have q0 : ¬ s < m + 1 := by omega
    simp only [h1, q0, Nat.lt_succ_self, if_true, if_false] at e1 e2
    by_cases q : s < j
    · have := S_lt (c := c) q
      have := S_mono c (show m + 1 ≤ s by omega)
      simp only [q, if_true] at e1; omega
    · have := S_zero (c := c) (i := m + 1) (j := j) (fun t a b => h0 t (by omega) (by omega)) h1
      simp only [q, if_false] at e1; omega
  · have e1 := key j
    have e2 := key (m + 1)
    have h3 := h.behind j h1
    generalize (m - j) * F = X at h3 ⊢
    have q0 : ¬ s < m + 1 := by omega
    have q1 : ¬ s < j := by omega
    have q2 : ¬ m < j := by omega
    simp only [q0, q1, q2, Nat.lt_succ_self, if_true, if_false] at e1 e2; omega
  · rw [Function.update_of_ne (by omega)]
    have := h.capA j h1 h2
    by_cases q : j = s
    · subst q; simp; omega
    · rwa [Function.update_of_ne q]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h.capB j h1

/-- "When a slot becomes a target it is empty." -/
theorem next_empty (h : Num K F c m F a b) (hab : a + b ≤ F) : c (m + 1) = 0 := by
  have h1 := h.ahead (m + 2) (by omega) (by have := h.room; omega)
  have e : (m + 2 - (m + 1)) * F = F := by rw [show m + 2 - (m + 1) = 1 by omega, Nat.one_mul]
  rw [e] at h1
  simp only [S] at h1; omega

/-- The next slot becomes the target. -/
theorem adv (h : Num K F c m F a b) (hab : a + b ≤ F) (hr : m + 4 ≤ K) : Num K F c (m + 1) 0 a b := by
  have h0 := h.next_empty hab
  have e0 : S c (m + 1 + 1) = S c (m + 1) := by simp only [S, h0]; omega
  refine ⟨Nat.zero_le _, hr, fun j h1 h2 => ?_, fun j h1 => ?_, fun j h1 h2 => h.capA j (by omega) h2, fun j h1 => ?_⟩
  · have h3 := h.ahead j (by omega) h2
    obtain ⟨t, rfl⟩ : ∃ t, j = m + 2 + t := ⟨j - (m + 2), by omega⟩
    rw [show m + 2 + t - (m + 1) = t + 1 by omega, Nat.succ_mul] at h3
    rw [show m + 2 + t - (m + 1 + 1) = t by omega, e0]; omega
  · rw [e0]
    rcases Nat.lt_or_ge j (m + 1) with q | q
    · have h3 := h.behind j (by omega)
      rw [show m + 1 - j = (m - j) + 1 by omega, Nat.succ_mul]; omega
    · have := S_mono c q; omega
  · rcases Nat.lt_or_ge j m with q | q
    · exact h.capB j q
    · have : j = m := by omega
      subst this; exact h.target

/-- **A sweep has ended, and the next one goes the other way**: `c'` is `c` from the other end. -/
theorem turn (h : Num K F c m g a b) (h0 : S c K = S c (m + 1)) {c' : ℕ → ℕ} (hc : ∀ j, j < K → c' j = c (K - 1 - j)) (hS : ∀ j, j ≤ K → S c' j + S c (K - j) = S c K) :
    Num K F c' 0 0 0 a ∧ c' 0 = 0 := by
  have hr := h.room
  have z : ∀ j, m < j → j < K → c j = 0 := fun j h1 h2 => by
    have := S_mono c (Nat.succ_le_of_lt h1); have := S_lt (c := c) h2; simp only [Nat.succ_eq_add_one] at *; omega
  have z0 : c' 0 = 0 := by rw [hc 0 (by omega)]; exact z _ (by omega) (by omega)
  have e1 : S c' (0 + 1) = 0 := by simp [S, z0]
  refine ⟨⟨Nat.zero_le _, by omega, fun j h1 h2 => ?_, fun j h1 => ?_, fun j h1 h2 => ?_, fun j h1 => absurd h1 (Nat.not_lt_zero _)⟩, z0⟩
  · rw [e1]
    have h3 := hS j h2
    rcases Nat.lt_or_ge m (K - j) with q | q
    · left; have := S_mono c (Nat.succ_le_of_lt q); simp only [Nat.succ_eq_add_one] at this; omega
    · right
      have h4 := h.behind (K - j) q
      have h5 : (m - (K - j)) * F + F + F ≤ (j - (0 + 1)) * F := by
        rw [← Nat.succ_mul, ← Nat.succ_mul]; exact Nat.mul_le_mul_right F (by omega)
      have := h.full; omega
  · rw [e1]; exact Nat.zero_le _
  · rw [hc j h2]
    rcases lt_trichotomy (K - 1 - j) m with q | q | q
    · have := h.capB _ q; omega
    · rw [q]; have := h.target; have := h.full; omega
    · rw [z _ q (by omega)]; exact Nat.zero_le _

theorem empty (hK : 3 ≤ K) (hc : S c K = 0) : Num K F c 0 0 0 0 := by
  have h : ∀ j, j ≤ K → S c j = 0 := fun j hj => Nat.le_zero.1 (hc ▸ S_mono c hj)
  have h' : ∀ j, j < K → c j = 0 := fun j hj => by have := S_lt (c := c) hj; omega
  exact ⟨Nat.zero_le _, by omega, fun j _ h2 => .inl (by rw [h j h2, h _ (by omega)]), fun j _ => by rw [h _ (by omega)]; exact Nat.zero_le _,
    fun j _ h2 => by rw [h' j h2]; exact Nat.zero_le _, fun j h1 => absurd h1 (Nat.not_lt_zero _)⟩

end Num
end RangeLIS.PaperText.Sweep
