import RangeLIS.Curve.Basic

/-!
# A search tree for intervals of labels, for O3 ("found by height-path search")

**Paper:** `lem:opening`.

O3: "Only terms spanning an internal boundary need a visit, found by height-path search"; item 4: "compare offers of terms incident to its terminal".
A captured block numbers its terms.  `Stab`: a binary tree over the labels `lo … lo + 2^k - 1`; a number that belongs to the interval `p … q` stands at the `O(k)` largest nodes inside of it.
* `Stab.putT`: one more interval, `≤ 4 k + 1` steps (`put_cost`).
* `Stab.askT`: all numbers whose interval has the label `y`, `≤ 2 k + 2 +` their number (`ask_spec`).
* `Stab.fillT`: an interval for every member of a list; `fill_spec`: the numbers at `y` are, in some order and without repetition, those of the members whose interval has `y`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve

open Steps

/-- The tree; a missing part has no intervals. -/
inductive Stab where
  | nil : Stab
  | node (here : List ℕ) (l r : Stab) : Stab

namespace Stab

def here : Stab → List ℕ
  | nil => []
  | node L _ _ => L

def left : Stab → Stab
  | nil => nil
  | node _ l _ => l

def right : Stab → Stab
  | nil => nil
  | node _ _ r => r

/-- One more number `m` for the interval `p … q`; the node has the labels `lo … lo + 2^k - 1`. -/
def putT : ℕ → ℤ → Stab → ℤ → ℤ → ℕ → Steps Stab
  | 0, lo, T, p, q, m => do
    tick
    if p ≤ lo ∧ lo ≤ q then return .node (m :: T.here) T.left T.right else return T
  | k + 1, lo, T, p, q, m => do
    tick
    if q < lo ∨ lo + 2 ^ (k + 1) ≤ p then return T
    else if p ≤ lo ∧ lo + 2 ^ (k + 1) ≤ q + 1 then return .node (m :: T.here) T.left T.right
    else
      let l ← putT k lo T.left p q m
      let r ← putT k (lo + 2 ^ k) T.right p q m
      return .node T.here l r

/-- The numbers at the label `y`. -/
def askT : ℕ → ℤ → Stab → ℤ → Steps (List ℕ)
  | 0, _, T, _ => do tick; return T.here
  | k + 1, lo, T, y => do
    tick
    let L ← (if y < lo + 2 ^ k then askT k lo T.left y else askT k (lo + 2 ^ k) T.right y : Steps (List ℕ))
    appendL T.here L

/-- The members of a list get the numbers `i, i+1, …`; `f x` is the interval of `x`, nothing if it is empty. -/
def fillT {α : Type} (k : ℕ) (f : α → ℤ × ℤ) : List α → ℕ → Stab → Steps Stab
  | [], _, T => do tick; return T
  | x :: L, i, T => do
    tick
    let T' ← (if (f x).1 ≤ (f x).2 then putT k 0 T (f x).1 (f x).2 i else pure T : Steps Stab)
    fillT k f L (i + 1) T'

/-! ### Reading -/

theorem ask_nil : ∀ (k : ℕ) (lo y : ℤ), (askT k lo .nil y).val = []
  | 0, _, _ => rfl
  | k + 1, lo, y => by
    simp only [askT, val_bind, val_appendL, left, right, here, List.nil_append]
    split_ifs <;> exact ask_nil k _ y

theorem ask_cost : ∀ (k : ℕ) (lo y : ℤ) (T : Stab), (askT k lo T y).cost ≤ 2 * k + 1 + (askT k lo T y).val.length
  | 0, _, _, _ => by simp [askT]
  | k + 1, lo, y, T => by
    have h1 := ask_cost k lo y T.left
    have h2 := ask_cost k (lo + 2 ^ k) y T.right
    simp only [askT, val_bind, cost_bind, cost_tick, val_appendL, cost_appendL, List.length_append]
    split_ifs <;> omega

/-! ### One more interval -/

theorem put_ask : ∀ (k : ℕ) (lo : ℤ) (T : Stab) (p q : ℤ) (m : ℕ) (y : ℤ), lo ≤ y → y < lo + 2 ^ k →
    (askT k lo (putT k lo T p q m).val y).val.Perm (if p ≤ y ∧ y ≤ q then m :: (askT k lo T y).val else (askT k lo T y).val)
  | 0, lo, T, p, q, m, y, h1, h2 => by
    have e : y = lo := by rw [pow_zero] at h2; omega
    subst e
    simp only [putT, askT, val_bind, val_ite, val_pure]
    split_ifs <;> exact List.Perm.refl _
  | k + 1, lo, T, p, q, m, y, h1, h2 => by
    have hp : (2 : ℤ) ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have h0 : (0 : ℤ) < 2 ^ k := by positivity
    simp only [putT, val_bind, val_ite, val_pure]
    by_cases a1 : q < lo ∨ lo + 2 ^ (k + 1) ≤ p
    · rw [ite_eq_left a1, ite_eq_right (by omega)]
    · rw [ite_eq_right a1]
      by_cases a2 : p ≤ lo ∧ lo + 2 ^ (k + 1) ≤ q + 1
      · rw [ite_eq_left a2, ite_eq_left (by omega)]
        simp only [askT, val_bind, val_appendL, left, right, here, List.cons_append]
        exact List.Perm.refl _
      · rw [ite_eq_right a2]
        simp only [askT, val_bind, val_appendL, left, right, here]
        by_cases c : y < lo + 2 ^ k
        · rw [ite_eq_left c, ite_eq_left c]
          have ih := (put_ask k lo T.left p q m y h1 c).append_left T.here
          refine ih.trans ?_
          split_ifs
          · exact List.perm_middle
          · exact List.Perm.refl _
        · rw [ite_eq_right c, ite_eq_right c]
          have ih := (put_ask k (lo + 2 ^ k) T.right p q m y (not_lt.1 c) (by omega)).append_left T.here
          refine ih.trans ?_
          split_ifs
          · exact List.perm_middle
          · exact List.Perm.refl _

/-- One step if the node is inside or outside; one path if the interval has an end of the node. -/
theorem put_cost : ∀ (k : ℕ) (lo : ℤ) (T : Stab) (p q : ℤ) (m : ℕ), p ≤ q → (putT k lo T p q m).cost ≤ 4 * k + 1 ∧
    (p ≤ lo ∨ lo + 2 ^ k ≤ q + 1 → (putT k lo T p q m).cost ≤ 2 * k + 1) ∧ ((q < lo ∨ lo + 2 ^ k ≤ p) ∨ (p ≤ lo ∧ lo + 2 ^ k ≤ q + 1) → (putT k lo T p q m).cost ≤ 1)
  | 0, lo, T, p, q, m, _ => by
    have : (putT 0 lo T p q m).cost = 1 := by simp only [putT, cost_bind, cost_tick, cost_ite, cost_pure]; split_ifs <;> rfl
    rw [this]; exact ⟨le_rfl, fun _ => le_rfl, fun _ => le_rfl⟩
  | k + 1, lo, T, p, q, m, hpq => by
    have hp : (2 : ℤ) ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have h0 : (0 : ℤ) < 2 ^ k := by positivity
    obtain ⟨l1, l2, l3⟩ := put_cost k lo T.left p q m hpq
    obtain ⟨r1, r2, r3⟩ := put_cost k (lo + 2 ^ k) T.right p q m hpq
    simp only [putT, cost_bind, cost_tick, cost_ite, cost_pure]
    generalize (putT k lo T.left p q m).cost = x at *
    generalize (putT k (lo + 2 ^ k) T.right p q m).cost = z at *
    rw [hp]
    generalize (2 : ℤ) ^ k = e at *
    split_ifs with a1 a2
    · omega
    · omega
    · refine ⟨?_, fun h => ?_, fun h => by omega⟩
      · by_cases b1 : q < lo + e
        · have := r3 (Or.inl (Or.inl b1)); omega
        · by_cases b2 : lo + e ≤ p
          · have := l3 (Or.inl (Or.inr b2)); omega
          · have := l2 (Or.inr (by omega)); have := r2 (Or.inl (by omega)); omega
      · rcases h with h | h
        · by_cases b1 : lo + e ≤ q + 1
          · have := l3 (Or.inr ⟨h, b1⟩); have := r2 (Or.inl (by omega)); omega
          · have := r3 (Or.inl (Or.inl (by omega))); have := l2 (Or.inl h); omega
        · by_cases b1 : p ≤ lo + e
          · have := r3 (Or.inr ⟨b1, by omega⟩); have := l2 (Or.inr (by omega)); omega
          · have := l3 (Or.inl (Or.inr (by omega))); have := r2 (Or.inr (by omega)); omega

/-! ### A list of intervals -/

variable {α : Type} (f : α → ℤ × ℤ)

theorem fill_ask {k : ℕ} {y : ℤ} (h1 : 0 ≤ y) (h2 : y < 2 ^ k) : ∀ (L : List α) (i : ℕ) (T : Stab),
    (askT k 0 (fillT k f L i T).val y).val.Perm (((L.zipIdx i).filter fun x => decide ((f x.1).1 ≤ y ∧ y ≤ (f x.1).2)).map Prod.snd ++ (askT k 0 T y).val)
  | [], i, T => List.Perm.refl _
  | x :: L, i, T => by
    simp only [fillT, val_bind, List.zipIdx_cons, List.filter_cons, decide_eq_true_eq]
    refine (fill_ask h1 h2 L (i + 1) _).trans ?_
    by_cases c : (f x).1 ≤ y ∧ y ≤ (f x).2
    · rw [ite_eq_left (c.1.trans c.2), ite_eq_left c, List.map_cons, List.cons_append]
      have := put_ask k 0 T (f x).1 (f x).2 i y h1 (by omega)
      rw [ite_eq_left c] at this
      exact (this.append_left _).trans List.perm_middle
    · rw [ite_eq_right c]
      split_ifs with d
      · have := put_ask k 0 T (f x).1 (f x).2 i y h1 (by omega)
        rw [ite_eq_right c] at this
        exact this.append_left _
      · exact List.Perm.refl _

theorem fill_cost (k : ℕ) : ∀ (L : List α) (i : ℕ) (T : Stab), (fillT k f L i T).cost ≤ (4 * k + 2) * L.length + 1
  | [], _, _ => by simp [fillT]
  | x :: L, i, T => by
    simp only [fillT, cost_bind, cost_tick, cost_ite, cost_pure, List.length_cons]
    have ih := fill_cost k L (i + 1) (if (f x).1 ≤ (f x).2 then putT k 0 T (f x).1 (f x).2 i else pure T : Steps Stab).val
    have e : (4 * k + 2) * (L.length + 1) = (4 * k + 2) * L.length + (4 * k + 2) := by ring
    split_ifs with c
    · have := (put_cost k 0 T (f x).1 (f x).2 i c).1
      rw [ite_eq_left c] at ih; omega
    · rw [ite_eq_right c] at ih; omega

/-- **The whole search structure** for a list: at every label the numbers of the members whose interval has it. -/
theorem fill_spec {k : ℕ} (L : List α) {y : ℤ} (h1 : 0 ≤ y) (h2 : y < 2 ^ k) : let R := askT k 0 (fillT k f L 0 .nil).val y
    R.val.Nodup ∧ (∀ m, m ∈ R.val ↔ ∃ x, L[m]? = some x ∧ (f x).1 ≤ y ∧ y ≤ (f x).2) ∧ R.val.length = L.countP (fun x => decide ((f x).1 ≤ y ∧ y ≤ (f x).2)) ∧ R.cost ≤ 2 * k + 1 + R.val.length := by
  have P := fill_ask f h1 h2 L 0 .nil
  rw [ask_nil, List.append_nil] at P
  refine ⟨P.nodup_iff.2 ?_, fun m => P.mem_iff.trans ?_, P.length_eq.trans ?_, ask_cost _ _ _ _⟩
  · have : ((L.zipIdx 0).map Prod.snd).Nodup := by rw [List.zipIdx_map_snd]; exact List.nodup_range'
    exact this.sublist (List.filter_sublist.map _)
  · rw [List.mem_map]
    constructor
    · rintro ⟨⟨x, i⟩, h, rfl⟩
      obtain ⟨h3, h4⟩ := List.mem_filter.1 h
      exact ⟨x, List.mem_zipIdx_iff_getElem?.1 h3, by simpa using h4⟩
    · rintro ⟨x, h3, h4⟩
      exact ⟨(x, m), List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 h3, by simpa using h4⟩, rfl⟩
  · rw [List.length_map, ← List.countP_eq_length_filter]
    have : (L.zipIdx 0).map Prod.fst = L := List.zipIdx_map_fst 0 L
    conv_rhs => rw [← this, List.countP_map]
    rfl

end Stab

end RangeLIS.Curve
