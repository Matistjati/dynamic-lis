import RangeLIS.PaperText.CTimeLoc

/-! # Time, 11: the windows of one scale in an array

The windows of a scale are in an array, from low to high keys. "Every `z` is in at most three of the closed intervals `[α,β]`" (`lem:windows`), and these are
neighbours. So they are found by one binary search. `near` reads them, `change3` changes those of them that pass a test. `mapArr` goes through the whole array and
makes a new one (this is for local events, where the old and the new version are both needed). -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {α β : Type} [Inhabited α]

/-- The array is sorted, and the windows number `i` and `i+3` have no common element. `W x` is the window of the cell `x`. -/
structure WinArr (W : α → ℕ × ℕ) (a : Array α) : Prop where
  lo : ∀ i j, i < j → j < a.size → (W a[i]!).1 ≤ (W a[j]!).1
  hi : ∀ i j, i < j → j < a.size → (W a[i]!).2 < (W a[j]!).2
  three : ∀ z i, i + 3 < a.size → z ≤ (W a[i]!).2 → ¬ (W a[i+3]!).1 ≤ z

/-- The first window with `z ≤ β`. -/
def seek (W : α → ℕ × ℕ) (a : Array α) (z : ℕ) : Steps ℕ := TreeAlg.searchS (fun i => do tick; return decide (z ≤ (W a[i]!).2)) 0 a.size

theorem seek_spec {W : α → ℕ × ℕ} {a : Array α} (h : WinArr W a) (z : ℕ) {lam : ℕ} (hs : a.size ≤ 2 ^ lam) :
    (∀ i < a.size, (W a[i]!).1 ≤ z → z ≤ (W a[i]!).2 → i = (seek W a z).val ∨ i = (seek W a z).val + 1 ∨ i = (seek W a z).val + 2) ∧
    (seek W a z).cost ≤ 2 * lam + 3 := by
  obtain ⟨s1, s2⟩ := TreeAlg.searchS_spec (fun i => do tick; return decide (z ≤ (W a[i]!).2)) 0 a.size 1 a.size (fun _ _ _ => by simp) (by omega)
  have hlog : Nat.log 2 a.size ≤ lam := (Nat.log_mono_right hs).trans (Nat.log_pow (by norm_num) lam).le
  have mono : ∀ i j, i ≤ j → j < a.size → (W a[i]!).2 ≤ (W a[j]!).2 := fun i j hij hj => by
    rcases hij.eq_or_lt with e | e
    · rw [e]
    · exact (h.hi i j e hj).le
  constructor
  · intro i hi h1 h2
    obtain ⟨-, -, b3, b4⟩ := bsearch_spec (fun i => (do tick; return decide (z ≤ (W a[i]!).2) : Steps Bool).val) (Nat.zero_le a.size) fun x y _ hxy hy h1 => by
      simp only [val_bind, val_pure, decide_eq_true_iff] at h1 ⊢; exact h1.trans (mono x y hxy hy)
    unfold seek; rw [s1]
    generalize (bsearch (fun i => (do tick; return decide (z ≤ (W a[i]!).2) : Steps Bool).val) 0 a.size).1 = q at *
    simp only [val_bind, val_pure, decide_eq_true_iff, decide_eq_false_iff_not] at b3 b4
    have hq : q ≤ i := by by_contra h3; exact b4 i (Nat.zero_le _) (not_le.1 h3) h2
    by_contra hne
    have h3 : q + 3 ≤ i := by omega
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
    exact h.three z j hi ((b3 (by omega)).trans (mono q j (by omega) (by omega))) h1
  · unfold seek; exact s2.trans (by have := Nat.mul_le_mul_right (1 + 1) (Nat.add_le_add_right hlog 1); omega)

/-! ## Reading -/

/-- The result for the cell number `i`, if it exists and passes the test. -/
def one (t : α → Bool) (g : α → Steps β) (a : Array α) (i : ℕ) : Steps (Option β) := do
  tick
  if i < a.size then
    if t a[i]! = true then
      let b ← g a[i]!
      return some b
    else return none
  else return none

/-- The results for the windows that contain `z` and pass the test. -/
def near (W : α → ℕ × ℕ) (t : α → Bool) (g : α → Steps β) (a : Array α) (z : ℕ) : Steps (List (Option β)) := do
  let i ← seek W a z
  let r0 ← one t g a i
  let r1 ← one t g a (i+1)
  let r2 ← one t g a (i+2)
  return [r0, r1, r2]

theorem one_spec {t : α → Bool} {g : α → Steps β} {a : Array α} {c : ℕ} (hc : ∀ i < a.size, t a[i]! = true → (g a[i]!).cost ≤ c) (i : ℕ) :
    (one t g a i).val = (if i < a.size ∧ t a[i]! = true then some (g a[i]!).val else none) ∧ (one t g a i).cost ≤ c + 1 := by
  unfold one; rw [ite_nest]
  by_cases h : i < a.size ∧ t a[i]! = true
  · simp only [ite_eq_left h, val_bind, val_pure, cost_bind, cost_pure, cost_tick, true_and]; have := hc i h.1 h.2; omega
  · simp only [ite_eq_right h, val_bind, val_pure, cost_bind, cost_pure, cost_tick, true_and]; omega

theorem near_spec {W : α → ℕ × ℕ} {t : α → Bool} {g : α → Steps β} {a : Array α} (h : WinArr W a) {z : ℕ}
    (ht : ∀ i < a.size, t a[i]! = true → (W a[i]!).1 ≤ z ∧ z ≤ (W a[i]!).2) {c lam : ℕ} (hc : ∀ i < a.size, t a[i]! = true → (g a[i]!).cost ≤ c) (hs : a.size ≤ 2 ^ lam) :
    (∀ b, some b ∈ (near W t g a z).val ↔ ∃ i < a.size, t a[i]! = true ∧ b = (g a[i]!).val) ∧ (near W t g a z).val.length = 3 ∧
      (near W t g a z).cost ≤ 2 * lam + 3 * c + 6 := by
  obtain ⟨s1, s2⟩ := seek_spec h z hs
  have o := one_spec hc
  refine ⟨fun b => ?_, rfl, ?_⟩
  · simp only [near, val_bind, val_pure, (o _).1, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h1 | h1 | h1) <;> split_ifs at h1 with h2 <;> simp only [Option.some.injEq] at h1 <;> exact ⟨_, h2.1, h2.2, h1⟩
    · rintro ⟨i, hi, hti, rfl⟩
      rcases s1 i hi (ht i hi hti).1 (ht i hi hti).2 with e | e | e
      · left; rw [← e, ite_eq_left ⟨hi, hti⟩]
      · right; left; rw [← e, ite_eq_left ⟨hi, hti⟩]
      · right; right; rw [← e, ite_eq_left ⟨hi, hti⟩]
  · simp only [near, cost_bind, cost_pure]
    have a0 := (o (seek W a z).val).2; have a1 := (o ((seek W a z).val + 1)).2; have a2 := (o ((seek W a z).val + 2)).2
    omega

/-! ## Changing the windows that contain a key -/

def modify1 (t : α → Bool) (g : α → Steps α) (a : Array α) (i : ℕ) : Steps (Array α) := do
  tick
  if i < a.size then
    if t a[i]! = true then
      let b ← g a[i]!
      writeA a i b
    else return a
  else return a

/-- Change the windows that contain `z` and pass the test. The array is not used in its old form afterwards. -/
def change3 (W : α → ℕ × ℕ) (t : α → Bool) (g : α → Steps α) (a : Array α) (z : ℕ) : Steps (Array α) := do
  let i ← seek W a z
  let a0 ← modify1 t g a i
  let a1 ← modify1 t g a0 (i+1)
  modify1 t g a1 (i+2)

theorem modify1_spec {t : α → Bool} {g : α → Steps α} {a : Array α} (i : ℕ) :
    (modify1 t g a i).val.size = a.size ∧ (∀ j < a.size, (modify1 t g a i).val[j]! = if j = i ∧ t a[j]! = true then (g a[j]!).val else a[j]!) ∧
    ∀ c, (i < a.size → t a[i]! = true → (g a[i]!).cost ≤ c) → (modify1 t g a i).cost ≤ c + 2 := by
  unfold modify1; rw [ite_nest]
  by_cases h : i < a.size ∧ t a[i]! = true
  · simp only [ite_eq_left h, val_bind, cost_bind, cost_tick, val_writeA, cost_writeA, Array.size_setIfInBounds, true_and]
    refine ⟨fun j hj => ?_, fun c hc => by have := hc h.1 h.2; omega⟩
    by_cases e : j = i
    · subst e; rw [ite_eq_left ⟨rfl, h.2⟩]; simp [hj]
    · simp [e, Array.getElem!_eq_getD, Array.getD, hj, Ne.symm e]
  · simp only [ite_eq_right h, val_bind, val_pure, cost_bind, cost_tick, cost_pure, true_and]
    refine ⟨fun j hj => ?_, fun c _ => by omega⟩
    have : ¬ (j = i ∧ t a[j]! = true) := by rintro ⟨rfl, h2⟩; exact h ⟨hj, h2⟩
    rw [ite_eq_right this]

theorem change3_spec {W : α → ℕ × ℕ} {t : α → Bool} {g : α → Steps α} {a : Array α} (h : WinArr W a) {z : ℕ}
    (ht : ∀ i < a.size, t a[i]! = true → (W a[i]!).1 ≤ z ∧ z ≤ (W a[i]!).2) {c lam : ℕ} (hc : ∀ i < a.size, t a[i]! = true → (g a[i]!).cost ≤ c) (hs : a.size ≤ 2 ^ lam) :
    (change3 W t g a z).val.size = a.size ∧ (∀ i < a.size, (change3 W t g a z).val[i]! = if t a[i]! = true then (g a[i]!).val else a[i]!) ∧
      (change3 W t g a z).cost ≤ 2 * lam + 3 * c + 9 := by
  obtain ⟨s1, s2⟩ := seek_spec h z hs
  simp only [change3, val_bind, cost_bind]
  generalize (seek W a z).val = q at *
  obtain ⟨m1, m2, m3⟩ := modify1_spec (t := t) (g := g) (a := a) q
  generalize modify1 t g a q = r0 at *
  obtain ⟨n1, n2, n3⟩ := modify1_spec (t := t) (g := g) (a := r0.val) (q+1)
  generalize modify1 t g r0.val (q+1) = r1 at *
  obtain ⟨o1, o2, o3⟩ := modify1_spec (t := t) (g := g) (a := r1.val) (q+2)
  generalize modify1 t g r1.val (q+2) = r2 at *
  rw [m1] at n1 n2 n3; rw [n1] at o1 o2 o3
  have e0 : ∀ i < a.size, i ≠ q → r0.val[i]! = a[i]! := fun i hi hne => by rw [m2 i hi, ite_eq_right (fun h => hne h.1)]
  have e1 : ∀ i < a.size, i ≠ q → i ≠ q + 1 → r1.val[i]! = a[i]! := fun i hi h1 h2 => by rw [n2 i hi, ite_eq_right (fun h => h2 h.1), e0 i hi h1]
  refine ⟨o1, fun i hi => ?_, ?_⟩
  · by_cases hq : i = q + 2
    · rw [o2 i hi, e1 i hi (by omega) (by omega)]; simp [hq]
    · rw [o2 i hi, ite_eq_right (fun h => hq h.1)]
      by_cases hq1 : i = q + 1
      · rw [n2 i hi, e0 i hi (by omega)]; simp [hq1]
      · rw [n2 i hi, ite_eq_right (fun h => hq1 h.1)]
        by_cases hq0 : i = q
        · rw [m2 i hi]; simp [hq0]
        · rw [e0 i hi hq0]
          have : ¬ t a[i]! = true := fun h1 => by have := s1 i hi (ht i hi h1).1 (ht i hi h1).2; omega
          rw [ite_eq_right this]
  · have c0 := m3 c fun h1 h2 => hc q h1 h2
    have c1 := n3 c fun h1 h2 => by rw [e0 _ h1 (by omega)] at h2 ⊢; exact hc _ h1 h2
    have c2 := o3 c fun h1 h2 => by rw [e1 _ h1 (by omega) (by omega)] at h2 ⊢; exact hc _ h1 h2
    omega

/-! ## Going through the whole array -/

def mapFrom (g : α → Steps β) (a : Array α) : ℕ → ℕ → Steps (List β)
  | 0, _ => do tick; return []
  | n+1, i => do
    tick
    let b ← g a[i]!
    let r ← mapFrom g a n (i+1)
    return b :: r

/-- A new array with the changed cells. -/
def mapArr (g : α → Steps β) (a : Array α) : Steps (Array β) := do
  let l ← mapFrom g a a.size 0
  toArrayL l

theorem mapFrom_spec [Inhabited β] {g : α → Steps β} {a : Array α} : ∀ n i, (mapFrom g a n i).val.length = n ∧ (∀ j < n, (mapFrom g a n i).val[j]! = (g a[i+j]!).val) ∧
    (mapFrom g a n i).cost = ∑ j ∈ range n, (g a[i+j]!).cost + n + 1 := by
  intro n; induction n with
  | zero => intro i; simp [mapFrom]
  | succ n ih =>
    intro i
    obtain ⟨h1, h2, h3⟩ := ih (i+1)
    simp only [mapFrom, val_bind, val_pure, cost_bind, cost_pure, cost_tick, List.length_cons, h1, h3, true_and]
    constructor
    · intro j hj
      cases j with
      | zero => simp
      | succ j => rw [List.getElem!_cons_succ, h2 j (by omega), show i + 1 + j = i + (j + 1) by omega]
    · rw [sum_range_succ', add_zero]
      have : ∀ j ∈ range n, (g a[i+1+j]!).cost = (g a[i+(j+1)]!).cost := fun j _ => by rw [show i + 1 + j = i + (j + 1) by omega]
      rw [sum_congr rfl this, add_zero]; omega

theorem mapArr_spec [Inhabited β] {g : α → Steps β} {a : Array α} : (mapArr g a).val.size = a.size ∧ (∀ i < a.size, (mapArr g a).val[i]! = (g a[i]!).val) ∧
    (mapArr g a).cost = ∑ i ∈ range a.size, (g a[i]!).cost + 2 * a.size + 2 := by
  obtain ⟨h1, h2, h3⟩ := mapFrom_spec (g := g) (a := a) a.size 0
  refine ⟨by simp [mapArr, h1], fun i hi => ?_, ?_⟩
  · have := h2 i hi; rw [zero_add] at this; rw [← this]; simp [mapArr]
  · simp only [mapArr, cost_bind, cost_toArrayL, h1, h3, zero_add]; omega

end RangeLIS.PaperText.Cube
