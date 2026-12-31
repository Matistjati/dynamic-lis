import RangeLIS.Curve.HList

/-!
# One group: lists that are divided among terms, and lists with equal neighbours

**Paper:** `lem:group-points`.

* `byT`: "At one depth … gather the sublists going to the same term … They form one ordered list in each use described below.  Empty sublists make no call.".  The members of a list have keys in `lo … hi`; the operation `g k` is called once for every key `k` that occurs, on the sublist of its members in the old order; the answers come in the order of the whole list.
* `packT`: equal neighbours of a list are asked once.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open Steps
open RangeLIS.Curve.High (sumL)

variable {α β γ : Type}

/-- The answers of the members with `p` are `A`, those of the others are `B`: all in the order of the list. -/
def mixT (p : α → Bool) : List α → List β → List β → Steps (List β)
  | [], _, _ => do tick; return []
  | x :: L, A, B => do
    tick
    if p x then
      match A with
      | [] => return []
      | a :: A => do
        let r ← mixT p L A B
        return a :: r
    else
      match B with
      | [] => return []
      | b :: B => do
        let r ← mixT p L A B
        return b :: r

/-- **One call for each key.**  The first number is the number of halvings. -/
def byT (key : α → ℕ) (g : ℕ → List α → Steps (List β)) : ℕ → (lo hi : ℕ) → List α → Steps (List β)
  | _, _, _, [] => do tick; return []
  | 0, lo, _, x :: L => do tick; g lo (x :: L)
  | e + 1, lo, hi, x :: L => do
    tick
    if hi ≤ lo then g lo (x :: L)
    else do
      let A ← filterL (fun y => decide (key y ≤ (lo + hi) / 2)) (x :: L)
      let B ← filterL (fun y => !decide (key y ≤ (lo + hi) / 2)) (x :: L)
      let a ← byT key g e lo ((lo + hi) / 2) A
      let b ← byT key g e ((lo + hi) / 2 + 1) hi B
      mixT (fun y => decide (key y ≤ (lo + hi) / 2)) (x :: L) a b

/-- The last member of every run of equal neighbours. -/
def lastsT [DecidableEq γ] (key : α → γ) : List α → Steps (List α)
  | [] => do tick; return []
  | [x] => do tick; return [x]
  | x :: y :: L => do
    tick
    let r ← lastsT key (y :: L)
    if key x = key y then return r else return x :: r

/-- Every member gets the answer of its run. -/
def spreadT [DecidableEq γ] (key : α → γ) : List α → List β → Steps (List β)
  | [], _ => do tick; return []
  | _ :: _, [] => do tick; return []
  | [_], a :: _ => do tick; return [a]
  | x :: y :: L, a :: A => do
    tick
    if key x = key y then do
      let r ← spreadT key (y :: L) (a :: A)
      return a :: r
    else do
      let r ← spreadT key (y :: L) A
      return a :: r

/-- **Equal neighbours are asked once.** -/
def packT [DecidableEq γ] (key : α → γ) (f : List α → Steps (List β)) (L : List α) : Steps (List β) := do
  let A ← lastsT key L
  let r ← f A
  spreadT key L r

/-! ### Dividing -/

theorem mixT_spec {R : α → β → Prop} (p : α → Bool) : ∀ (L : List α) (A B : List β), List.Forall₂ R (L.filter p) A → List.Forall₂ R (L.filter fun x => !p x) B →
    List.Forall₂ R L (mixT p L A B).val ∧ (mixT p L A B).cost = L.length + 1
  | [], _, _, _, _ => by simp [mixT]
  | x :: L, A, B, hA, hB => by
    by_cases h : p x = true
    · rw [List.filter_cons_of_pos h] at hA
      rw [List.filter_cons_of_neg (by simp [h])] at hB
      cases hA with
      | cons a hA =>
        obtain ⟨h1, h2⟩ := mixT_spec p L _ B hA hB
        simp only [mixT, if_pos h, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons]
        exact ⟨.cons a h1, by omega⟩
    · rw [List.filter_cons_of_neg h] at hA
      rw [List.filter_cons_of_pos (by simp [h])] at hB
      cases hB with
      | cons a hB =>
        obtain ⟨h1, h2⟩ := mixT_spec p L A _ hA hB
        simp only [mixT, if_neg h, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons]
        exact ⟨.cons a h1, by omega⟩

theorem sum_part (p : α → Bool) (w : α → ℕ) (L : List α) : sumL (L.filter p) w + sumL (L.filter fun x => !p x) w = sumL L w := by
  unfold sumL
  induction L with
  | nil => simp
  | cons x L ih =>
    by_cases h : p x = true
    · rw [List.filter_cons_of_pos h, List.filter_cons_of_neg (by simp [h])]; simp only [List.map_cons, List.sum_cons]; omega
    · rw [List.filter_cons_of_neg h, List.filter_cons_of_pos (by simp [h])]; simp only [List.map_cons, List.sum_cons]; omega

theorem length_part (p : α → Bool) (L : List α) : (L.filter p).length + (L.filter fun x => !p x).length = L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    by_cases h : p x = true
    · rw [List.filter_cons_of_pos h, List.filter_cons_of_neg (by simp [h])]; simp only [List.length_cons]; omega
    · rw [List.filter_cons_of_neg h, List.filter_cons_of_pos (by simp [h])]; simp only [List.length_cons]; omega

/-- **`byT` is right**: what holds for every single call holds for the whole list; the allowances `B k` of the keys are paid once each. -/
theorem byT_spec {key : α → ℕ} {g : ℕ → List α → Steps (List β)} {R : α → β → Prop} {B : ℕ → ℕ} {w : α → ℕ} {L₀ : List α}
    (hg : ∀ k Q, Q.Sublist L₀ → Q ≠ [] → (∀ x ∈ Q, key x = k) → List.Forall₂ R Q (g k Q).val ∧ (g k Q).cost ≤ B k + sumL Q w) :
    ∀ (e lo hi : ℕ) (L : List α), L.Sublist L₀ → (∀ x ∈ L, lo ≤ key x ∧ key x ≤ hi) → hi < lo + 2 ^ e →
      List.Forall₂ R L (byT key g e lo hi L).val ∧ (byT key g e lo hi L).cost ≤ (∑ k ∈ Finset.Icc lo hi, B k) + sumL L w + (9 * e + 1) * L.length + 1
  | _, _, _, [], _, _, _ => by simp [byT]
  | 0, lo, hi, x :: L, hs, hk, he => by
    have hx := hk x List.mem_cons_self
    obtain rfl : hi = lo := by simp at he; omega
    obtain ⟨h1, h2⟩ := hg hi _ hs (by simp) fun y hy => by have := hk y hy; omega
    simp only [byT, val_bind, cost_bind, cost_tick]
    refine ⟨h1, ?_⟩
    rw [Finset.Icc_self, Finset.sum_singleton]
    omega
  | e + 1, lo, hi, x :: L, hs, hk, he => by
    have hx := hk x List.mem_cons_self
    simp only [byT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_filterL, cost_filterL]
    generalize hN : x :: L = N at *
    have hn : 1 ≤ N.length := by rw [← hN]; simp
    split_ifs with h
    · obtain rfl : hi = lo := by omega
      obtain ⟨h1, h2⟩ := hg hi _ hs (by rw [← hN]; simp) fun y hy => by have := hk y hy; omega
      refine ⟨h1, ?_⟩
      rw [Finset.Icc_self, Finset.sum_singleton]
      have : (9 * (e + 1) + 1) * N.length = 9 * e * N.length + 10 * N.length := by ring
      omega
    · set m := (lo + hi) / 2 with hm
      have p2 : 2 ^ (e + 1) = 2 * 2 ^ e := by ring
      obtain ⟨a1, a2⟩ := byT_spec hg e lo m (N.filter fun y => decide (key y ≤ m)) (List.filter_sublist.trans hs) (fun y hy => by
        obtain ⟨y1, y2⟩ := List.mem_filter.1 hy
        exact ⟨(hk y y1).1, of_decide_eq_true y2⟩) (by omega)
      obtain ⟨b1, b2⟩ := byT_spec hg e (m + 1) hi (N.filter fun y => !decide (key y ≤ m)) (List.filter_sublist.trans hs) (fun y hy => by
        obtain ⟨y1, y2⟩ := List.mem_filter.1 hy
        have : ¬ key y ≤ m := by simpa using y2
        exact ⟨by omega, (hk y y1).2⟩) (by omega)
      obtain ⟨c1, c2⟩ := mixT_spec (fun y => decide (key y ≤ m)) N _ _ a1 b1
      refine ⟨c1, ?_⟩
      have s1 := sum_part (fun y => decide (key y ≤ m)) w N
      have s2 := length_part (fun y => decide (key y ≤ m)) N
      have s3 : (∑ k ∈ Finset.Icc lo m, B k) + ∑ k ∈ Finset.Icc (m + 1) hi, B k = ∑ k ∈ Finset.Icc lo hi, B k := by
        have e1 : ∀ a b : ℕ, Finset.Icc a b = Finset.Ico a (b + 1) := fun a b => by ext z; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [e1, e1, e1]
        exact Finset.sum_Ico_consecutive _ (by omega) (by omega)
      set u := (N.filter fun y => decide (key y ≤ m)).length
      set v := (N.filter fun y => !decide (key y ≤ m)).length
      have s4 : (9 * e + 1) * u + (9 * e + 1) * v = (9 * e + 1) * N.length := by rw [← s2]; ring
      have s5 : (9 * (e + 1) + 1) * N.length = (9 * e + 1) * N.length + 9 * N.length := by ring
      rw [c2]
      omega

/-! ### Equal neighbours -/

section

variable [DecidableEq γ] {key : α → γ}

theorem lastsT_spec : ∀ L : List α, (lastsT key L).val.Sublist L ∧ ((lastsT key L).val.IsChain fun x y => key x ≠ key y) ∧ (∀ x ∈ L.head?, ∃ y ∈ (lastsT key L).val.head?, key y = key x) ∧ (lastsT key L).cost ≤ L.length + 1
  | [] => by simp [lastsT]
  | [x] => by simp [lastsT]
  | x :: y :: L => by
    obtain ⟨h1, h2, h3, h4⟩ := lastsT_spec (y :: L)
    obtain ⟨z, z1, z2⟩ := h3 y (by simp)
    simp only [lastsT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure]
    split_ifs with h
    · exact ⟨h1.trans (List.sublist_cons_self _ _), h2, fun u hu => by simp only [List.head?_cons, Option.mem_some_iff] at hu; subst hu; exact ⟨z, z1, z2.trans h.symm⟩, by simp only [List.length_cons] at h4 ⊢; omega⟩
    · refine ⟨h1.cons₂ _, ?_, fun u hu => ⟨x, by simp, by simp only [List.head?_cons, Option.mem_some_iff] at hu; rw [hu]⟩, by simp only [List.length_cons] at h4 ⊢; omega⟩
      rw [List.isChain_cons]
      refine ⟨fun u hu => ?_, h2⟩
      rw [Option.mem_def] at z1 hu
      rw [z1, Option.some.injEq] at hu
      rw [← hu, z2]; exact h

theorem spreadT_spec {R : α → β → Prop} : ∀ (L : List α) (A : List β), (L.IsChain fun x y => key x = key y → ∀ a, R y a → R x a) → List.Forall₂ R (lastsT key L).val A →
    List.Forall₂ R L (spreadT key L A).val ∧ (spreadT key L A).cost ≤ L.length + 1
  | [], _, _, _ => by simp [spreadT]
  | [x], A, _, h => by
    simp only [lastsT, val_bind, val_pure] at h
    cases h with
    | cons a h => cases h; simp [spreadT, a]
  | x :: y :: L, A, hL, h => by
    obtain ⟨g1, g2⟩ := List.isChain_cons_cons.1 hL
    simp only [lastsT, val_bind, val_ite, val_pure] at h
    split_ifs at h with e
    · obtain ⟨-, -, h3, -⟩ := lastsT_spec (key := key) (y :: L)
      obtain ⟨z, z1, -⟩ := h3 y (by simp)
      cases A with
      | nil => have := h.length_eq; rw [List.length_nil, List.length_eq_zero_iff] at this; rw [this] at z1; simp at z1
      | cons a A =>
        obtain ⟨h1, h2⟩ := spreadT_spec (y :: L) (a :: A) g2 h
        simp only [spreadT, val_bind, cost_bind, cost_tick, if_pos e, val_pure, cost_pure]
        have hd : (spreadT key (y :: L) (a :: A)).val.head? = some a := by
          cases L with
          | nil => simp [spreadT]
          | cons z L => simp only [spreadT, val_bind]; split_ifs <;> simp
        cases hr : (spreadT key (y :: L) (a :: A)).val with
        | nil => rw [hr] at hd; simp at hd
        | cons b r =>
          rw [hr] at hd h1
          simp only [List.head?_cons, Option.some.injEq] at hd
          subst hd
          cases h1 with
          | cons k1 k2 => exact ⟨.cons (g1 e _ k1) (.cons k1 k2), by simp only [List.length_cons] at h2 ⊢; omega⟩
    · cases h with
      | cons a h =>
        rename_i b A
        obtain ⟨h1, h2⟩ := spreadT_spec (y :: L) A g2 h
        simp only [spreadT, val_bind, cost_bind, cost_tick, if_neg e, val_pure, cost_pure]
        exact ⟨.cons a h1, by simp only [List.length_cons] at h2 ⊢; omega⟩

/-- **`packT` is right**: the operation gets a sublist whose neighbours have different keys. -/
theorem packT_spec {R : α → β → Prop} {f : List α → Steps (List β)} {L : List α} {c : ℕ} (hL : L.IsChain fun x y => key x = key y → ∀ a, R y a → R x a)
    (hf : ∀ A, A.Sublist L → (A.IsChain fun x y => key x ≠ key y) → List.Forall₂ R A (f A).val ∧ (f A).cost ≤ c) :
    List.Forall₂ R L (packT key f L).val ∧ (packT key f L).cost ≤ c + 2 * L.length + 2 := by
  obtain ⟨h1, h2, -, h4⟩ := lastsT_spec (key := key) L
  obtain ⟨f1, f2⟩ := hf _ h1 h2
  obtain ⟨g1, g2⟩ := spreadT_spec L _ hL f1
  simp only [packT, val_bind, cost_bind]
  exact ⟨g1, by omega⟩

end

/-- A list whose neighbours increase a number is not longer than the range of the number. -/
theorem length_climb (u : α → ℤ) {l h : ℤ} : ∀ L : List α, (L.IsChain fun x y => u x < u y) → (∀ x ∈ L, l ≤ u x ∧ u x ≤ h) → (L.length : ℤ) ≤ max 0 (h + 1 - (L.head?.elim h u))
  | [], _, _ => by simp
  | [x], _, hr => by have := hr x (by simp); simp; omega
  | x :: y :: L, hL, hr => by
    obtain ⟨g1, g2⟩ := List.isChain_cons_cons.1 hL
    have ih := length_climb u (y :: L) g2 fun z hz => hr z (List.mem_cons_of_mem _ hz)
    have := hr y (by simp)
    simp only [List.head?_cons, Option.elim_some, List.length_cons] at ih ⊢
    push_cast at ih ⊢
    omega

end RangeLIS.Curve.One
