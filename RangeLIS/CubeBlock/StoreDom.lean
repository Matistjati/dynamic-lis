module

public import RangeLIS.CubeBlock.StoreMap

/-!
# The store for weighted cells is correct and cheap: `domGood`

The programs are in `StoreDefs.lean`; the range is that of `StoreMap.lean` (`wide_spec`).

* `put_val`, for any contents of the nodes: if `f` raises every reading `g` by `u`, then `put` at `c` raises the prefix sums `ask g s` with
  `c < s` by `u` and leaves the others. It is used twice: for the trees over the second coordinate (`g` reads a number), and for the tree
  over the first one (`g` is a prefix sum in the inner tree). It needs no invariant.
* `Tr.Ok p k t`: depth at most `k`, and all nodes keep something with the property `p`. `put` keeps this and visits one path (`put_ok`), and
  so does `ask` (`ask_cost`).
* `domGood`: with `L = lg n`, `empty` takes at most `L + 1` steps, `add` at most `(L + 2)(L + 3)` and `sum` at most `(L + 2)(L + 4) + 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open CubeOuter RangeLIS RangeLIS.Steps

namespace K3

variable {α : Type}

/-! ### Values -/

theorem ask_split {g : α → Run ℤ} {z : α} (hz : (g z).val = 0) (s a b : ℤ) (t : Tr α) :
    (ask g s t a b).val = if s < mid a b then (ask g s t.left a (mid a b)).val else (g (t.top z)).val + (ask g s t.right (mid a b) b).val := by
  cases t with
  | nil => simp [ask, Tr.left, Tr.right, Tr.top, hz]
  | node x l r => simp [ask, Tr.left, Tr.right, Tr.top]

theorem put_val {g : α → Run ℤ} {z : α} {f : α → Run α} {u : ℤ} (hz : (g z).val = 0) (hf : ∀ x, (g (f x).val).val = (g x).val + u) (c s : ℤ) :
    ∀ (k : ℕ) (a b : ℤ) (t : Tr α), b - a ≤ 2 ^ k → a ≤ c → c < b → a ≤ s → s ≤ b →
      (ask g s (put z f c k a b t).val a b).val = (ask g s t a b).val + if c < s then u else 0 := by
  intro k
  induction k with
  | zero =>
    intro a b t h h1 h2 h3 h4
    have hm := mid_le a b
    rw [pow_zero] at h
    rw [ask_split hz, ask_split hz s a b t]
    simp only [put, val_bind, val_pure, Tr.left, Tr.right, Tr.top, hf]
    split_ifs <;> omega
  | succ k ih =>
    intro a b t h h1 h2 h3 h4
    have hm := mid_le a b
    obtain ⟨h5, h6⟩ := halves h
    rw [ask_split hz, ask_split hz s a b t]
    simp only [put, val_bind, val_ite]
    by_cases c1 : c < mid a b
    · simp only [c1, ↓reduceIte, val_pure, Tr.left, Tr.right, Tr.top, hf]
      by_cases c2 : s < mid a b
      · simp only [c2, ↓reduceIte]
        exact ih _ _ _ h5 h1 c1 h3 c2.le
      · simp only [c2, ↓reduceIte]
        rw [ite_eq_left (by omega)]; ring
    · simp only [c1, ↓reduceIte, val_pure, Tr.left, Tr.right, Tr.top]
      by_cases c2 : s < mid a b
      · simp only [c2, ↓reduceIte]
        rw [ite_eq_right (by omega), add_zero]
      · simp only [c2, ↓reduceIte]
        rw [ih _ _ _ h6 (by omega) h2 (by omega) h4, add_assoc]

/-! ### Steps -/

def Tr.Ok (p : α → Prop) : ℕ → Tr α → Prop
  | _, nil => True
  | 0, node _ _ _ => False
  | k + 1, node x l r => p x ∧ l.Ok p k ∧ r.Ok p k

theorem Tr.Ok.nil {p : α → Prop} (k : ℕ) : (Tr.nil : Tr α).Ok p k := by cases k <;> trivial

theorem Tr.Ok.parts {p : α → Prop} {z : α} (hz : p z) {k : ℕ} {t : Tr α} (h : t.Ok p (k + 1)) :
    p (t.top z) ∧ t.left.Ok p k ∧ t.right.Ok p k := by
  cases t with
  | nil => exact ⟨hz, .nil k, .nil k⟩
  | node x l r => exact h

theorem put_ok {p : α → Prop} {z : α} {f : α → Run α} {κ : ℕ} (hz : p z) (hf : ∀ x, p x → p (f x).val ∧ (f x).cost ≤ κ) (c : ℤ) :
    ∀ (k : ℕ) (a b : ℤ) (t : Tr α), t.Ok p (k + 1) → (put z f c k a b t).val.Ok p (k + 1) ∧ (put z f c k a b t).cost ≤ (k + 1) * (κ + 1) := by
  intro k
  induction k with
  | zero =>
    intro a b t h
    obtain ⟨h1, h2, h3⟩ := h.parts hz
    obtain ⟨h4, h5⟩ := hf _ h1
    simp only [put, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
    exact ⟨⟨h4, h2, h3⟩, by omega⟩
  | succ k ih =>
    intro a b t h
    obtain ⟨h1, h2, h3⟩ := h.parts hz
    obtain ⟨h4, h5⟩ := hf _ h1
    obtain ⟨l1, l2⟩ := ih a (mid a b) t.left h2
    obtain ⟨r1, r2⟩ := ih (mid a b) b t.right h3
    simp only [put, val_bind, val_ite, cost_bind, cost_tick, cost_ite]
    rw [Nat.succ_mul]
    split_ifs
    · exact ⟨⟨h4, l1, h3⟩, by simp only [cost_pure]; omega⟩
    · exact ⟨⟨h1, h2, r1⟩, by simp only [cost_pure]; omega⟩

theorem ask_cost {p : α → Prop} {g : α → Run ℤ} {κ : ℕ} (hg : ∀ x, p x → (g x).cost ≤ κ) (s : ℤ) :
    ∀ (t : Tr α) (k : ℕ) (a b : ℤ), t.Ok p k → (ask g s t a b).cost ≤ k * (κ + 1) + 1 := by
  intro t
  induction t with
  | nil => intro k a b _; simp [ask]
  | node x l r hl hr =>
    intro k a b h
    cases k with
    | zero => exact h.elim
    | succ k =>
      obtain ⟨h1, h2, h3⟩ := h
      have h4 := hg x h1
      have h5 := hl k a (mid a b) h2
      have h6 := hr k (mid a b) b h3
      simp only [ask, cost_bind, cost_tick, cost_ite, cost_pure]
      rw [Nat.succ_mul]
      split_ifs <;> omega

end K3

open K3

/-- The state `d` answers the sums `F s t` for `s`, `t` in `-n … n`. -/
def domInv (n : ℕ) (d : CellSum) (F : ℤ → ℤ → ℤ) : Prop :=
  (n < d.w ∧ 2 * d.w = 2 ^ d.k) ∧ d.k ≤ lg n + 1 ∧ d.t.Ok (Tr.Ok (fun _ => True) (d.k + 1)) (d.k + 1) ∧
    ∀ s t, Fit n s → Fit n t → (d.sum s t).val = F s t

/-- **The store for weighted cells.** -/
def domGood : {P // DomGood domOps domInv P} := by
  obtain ⟨P, hP⟩ : Cheap fun n _ => (lg n + 2) * (lg n + 4) + 1 := by cheap
  refine ⟨P, fun n => ⟨?_, fun d F hd => ?_⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := wide_spec n
    refine ⟨⟨⟨h1, h2⟩, h3, .nil _, fun s t _ _ => rfl⟩, le_trans ?_ (hP n 0)⟩
    simp only [domOps, CellSum.empty, cost_bind, cost_pure]; nlinarith
  · obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hd
    refine ⟨fun e c v he hc => ?_, fun s t hs ht => ⟨h5 s t hs ht, le_trans ?_ (hP n 0)⟩⟩
    · have hin := fun u hu => put_ok (p := fun _ : ℤ => True) (z := 0) (f := fun x => return x + v) (κ := 0) trivial
        (fun x _ => ⟨trivial, le_rfl⟩) c d.k (-d.w) d.w u hu
      obtain ⟨o1, o2⟩ := put_ok (p := Tr.Ok (fun _ : ℤ => True) (d.k + 1)) (z := .nil) (f := put 0 (fun x => return x + v) c d.k (-d.w) d.w)
        (.nil _) hin e d.k (-d.w) d.w d.t h4
      refine ⟨⟨⟨h1, h2⟩, h3, o1, fun s t hs ht => ?_⟩, le_trans ?_ (hP n 0)⟩
      · have e1 := he.1; have e2 := he.2; have c1 := hc.1; have c2 := hc.2
        have s1 := hs.1; have s2 := hs.2; have t1 := ht.1; have t2 := ht.2
        have inner := fun u => put_val (g := fun x : ℤ => (return x : Run ℤ)) (z := 0) (f := fun x => return x + v) (u := v) rfl (fun _ => rfl)
          c t d.k (-d.w) d.w u (by omega) (by omega) (by omega) (by omega) (by omega)
        have outer := put_val (g := fun u => ask (fun x => return x) t u (-d.w) d.w) (z := .nil) rfl inner
          e s d.k (-d.w) d.w d.t (by omega) (by omega) (by omega) (by omega) (by omega)
        change _ = F s t + if e < s ∧ c < t then v else 0
        rw [← h5 s t hs ht, ite_and]
        exact outer
      · simp only [domOps, CellSum.add, cost_bind, cost_pure]
        calc _ ≤ (d.k + 1) * ((d.k + 1) * (0 + 1) + 1) := o2
          _ ≤ (lg n + 2) * (lg n + 3) := Nat.mul_le_mul (by omega) (by omega)
          _ ≤ _ := by nlinarith
    · have hin := fun u hu => ask_cost (p := fun _ : ℤ => True) (g := fun x => return x) (κ := 0) (fun x _ => le_rfl) t u (d.k + 1) (-d.w) d.w hu
      calc _ ≤ (d.k + 1) * ((d.k + 1) * (0 + 1) + 1 + 1) + 1 := ask_cost hin s d.t (d.k + 1) (-d.w) d.w h4
        _ ≤ _ := Nat.succ_le_succ (Nat.mul_le_mul (by omega) (by omega))

end DynLIS.CubeBlock
