module

public import RangeLIS.BelowHalf.PieceNameDefs

/-!
# Part 7: loops, the best of several answers, and the votes

* `val_eachFrom`, `each_getD`, `cost_each`: the loops over the layers.
* `Sums P r`: `r` is the right answer for the offers `P v z` (the site `z` offers `v`): the greatest value, the first and the last site that offer it. **`bestOf_does`**:
  the best of a list is right for all offers together. Used for the layers of a term and for the terms of a name.
* **`most_does`**: if the places that more than half of the intervals contain form an interval, `most` returns it.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps

/-! ### Loops -/

section Loops

variable {β : Type} (f : ℕ → Steps β)

theorem val_eachFrom : ∀ (d k : ℕ), (eachFrom f k d).val = (List.range d).map fun i => (f (k + i)).val
  | 0, k => rfl
  | d + 1, k => by
    simp only [eachFrom, val_bind, val_pure, val_eachFrom d (k + 1), List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply]
    rw [show k + 1 + i = k + (i + 1) by omega]

theorem cost_eachFrom {C : ℕ} : ∀ (d k : ℕ), (∀ i, k ≤ i → i < k + d → (f i).cost ≤ C) → (eachFrom f k d).cost ≤ d * (C + 1) + 1
  | 0, k, _ => by simp [eachFrom]
  | d + 1, k, h => by
    have h1 := h k le_rfl (by omega)
    have h2 := cost_eachFrom d (k + 1) fun i a b => h i (by omega) (by omega)
    simp only [eachFrom, cost_bind, cost_tick, cost_pure]
    have : (d + 1) * (C + 1) = d * (C + 1) + (C + 1) := by ring
    omega

theorem each_getD {d k : ℕ} (hk : k < d) (x : β) : (each d f).val.getD k x = (f k).val := by
  simp [each, val_eachFrom, Array.getD, hk]

theorem cost_each {C d : ℕ} (h : ∀ i, i < d → (f i).cost ≤ C) : (each d f).cost ≤ d * (C + 1) + d + 2 := by
  have := cost_eachFrom f d 0 fun i _ hi => h i (by omega)
  simp only [each, cost_bind, cost_toArrayL, val_eachFrom, List.length_map, List.length_range]
  omega

end Loops

/-! ### The best of several answers -/

/-- The right answer for the offers `P v z`. -/
def Sums (P : ℤ → ℤ → Prop) : Option (ℤ × ℤ × ℤ) → Prop
  | none => ∀ v z, ¬ P v z
  | some r => (∀ v z, P v z → v ≤ r.1) ∧ IsLeast {z | P r.1 z} r.2.1 ∧ IsGreatest {z | P r.1 z} r.2.2

theorem Sums.congr {P Q : ℤ → ℤ → Prop} {r : Option (ℤ × ℤ × ℤ)} (h : Sums P r) (e : ∀ v z, Q v z ↔ P v z) : Sums Q r := by
  have : Q = P := funext fun v => funext fun z => propext (e v z)
  rw [this]; exact h

theorem better_does {P Q : ℤ → ℤ → Prop} {r s : Option (ℤ × ℤ × ℤ)} (hr : Sums P r) (hs : Sums Q s) : Sums (fun v z => P v z ∨ Q v z) (better r s) := by
  rcases r with _ | ⟨v, l, g⟩
  · have : better none s = s := by cases s <;> rfl
    rw [this]
    exact hs.congr fun v z => ⟨fun h => h.resolve_left (hr v z), Or.inr⟩
  rcases s with _ | ⟨v', l', g'⟩
  · exact Sums.congr hr fun v z => ⟨fun h => h.resolve_right (hs v z), Or.inl⟩
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨k1, k2, k3⟩ := hs
  simp only [better]
  simp only at h1 h2 h3 k1 k2 k3
  split_ifs with a b
  · refine ⟨fun w z h => ?_, ⟨Or.inr k2.1, fun z h => ?_⟩, Or.inr k3.1, fun z h => ?_⟩
    · rcases h with h | h
      · have := h1 w z h; simp only; omega
      · exact k1 w z h
    · rcases h with h | h
      · have := h1 _ z h; simp only at this; omega
      · exact k2.2 h
    · rcases h with h | h
      · have := h1 _ z h; simp only at this; omega
      · exact k3.2 h
  · refine ⟨fun w z h => ?_, ⟨Or.inl h2.1, fun z h => ?_⟩, Or.inl h3.1, fun z h => ?_⟩
    · rcases h with h | h
      · exact h1 w z h
      · have := k1 w z h; simp only; omega
    · rcases h with h | h
      · exact h2.2 h
      · have := k1 _ z h; simp only at this; omega
    · rcases h with h | h
      · exact h3.2 h
      · have := k1 _ z h; simp only at this; omega
  · have e : v = v' := by omega
    subst e
    refine ⟨fun w z h => h.elim (h1 w z) (k1 w z), ⟨?_, fun z h => ?_⟩, ?_, fun z h => ?_⟩
    · rcases min_choice l l' with c | c
      · exact Or.inl (by simp only [c]; exact h2.1)
      · exact Or.inr (by simp only [c]; exact k2.1)
    · exact h.elim (fun h => (min_le_left _ _).trans (h2.2 h)) fun h => (min_le_right _ _).trans (k2.2 h)
    · rcases max_choice g g' with c | c
      · exact Or.inl (by simp only [c]; exact h3.1)
      · exact Or.inr (by simp only [c]; exact k3.1)
    · exact h.elim (fun h => (h3.2 h).trans (le_max_left _ _)) fun h => (k3.2 h).trans (le_max_right _ _)

/-- **The best of a list.** `P x`: the offers behind the entry of `x`. -/
theorem bestOf_does {α : Type} (P : α → ℤ → ℤ → Prop) (r : α → Option (ℤ × ℤ × ℤ)) : ∀ (l : List α), (∀ x ∈ l, Sums (P x) (r x)) →
    Sums (fun v z => ∃ x ∈ l, P x v z) (bestOf (l.map r)).val ∧ (bestOf (l.map r)).cost = l.length + 1
  | [], _ => ⟨fun v z ⟨x, hx, _⟩ => by simp at hx, rfl⟩
  | x :: l, h => by
    obtain ⟨h1, h2⟩ := bestOf_does P r l fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine ⟨(better_does (h x List.mem_cons_self) h1).congr fun v z => ?_, ?_⟩
    · simp
    · simp only [List.map_cons, bestOf, cost_bind, cost_tick, cost_pure, h2, List.length_cons]; omega

/-! ### Votes -/

/-- The number of intervals of `Vs` that contain `x`. -/
def votes (x : ℤ) (Vs : List (ℤ × ℤ)) : ℕ := (Vs.filter fun J => decide (J.1 ≤ x ∧ x ≤ J.2)).length

theorem count_does (x : ℤ) : ∀ Vs, (count x Vs).val = votes x Vs ∧ (count x Vs).cost = Vs.length + 1
  | [] => ⟨rfl, rfl⟩
  | J :: Vs => by
    obtain ⟨h1, h2⟩ := count_does x Vs
    refine ⟨?_, ?_⟩
    · simp only [count, val_bind, val_pure, h1, votes, List.filter_cons, decide_eq_true_eq]
      split_ifs <;> simp
    · simp only [count, cost_bind, cost_tick, cost_pure, h2, List.length_cons]; omega

/-- `x` is an end of an interval of `Js` that is not empty. -/
def EndOf (Js : List (ℤ × ℤ)) (x : ℤ) : Prop := ∃ J ∈ Js, J.1 ≤ J.2 ∧ (x = J.1 ∨ x = J.2)

/-- The hull of the places `x` with `Q x`. -/
def Hull (Q : ℤ → Prop) : Option (ℤ × ℤ) → Prop
  | none => ∀ x, ¬ Q x
  | some r => (Q r.1 ∧ Q r.2) ∧ ∀ x, Q x → r.1 ≤ x ∧ x ≤ r.2

def wide (y : ℤ) : Option (ℤ × ℤ) → ℤ × ℤ
  | none => (y, y)
  | some x => (min x.1 y, max x.2 y)

theorem hull_add {Q : ℤ → Prop} {r : Option (ℤ × ℤ)} (h : Hull Q r) (y : ℤ) (p : Prop) [Decidable p] :
    Hull (fun x => Q x ∨ x = y ∧ p) (if p then some (wide y r) else r) := by
  split_ifs with hp
  · rcases r with _ | ⟨a, b⟩
    · exact ⟨⟨Or.inr ⟨rfl, hp⟩, Or.inr ⟨rfl, hp⟩⟩, fun x hx => hx.elim (fun hx => absurd hx (h x)) fun hx => by simp only [wide]; omega⟩
    · obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only at h1 h2 h3
      refine ⟨⟨?_, ?_⟩, fun x hx => ?_⟩
      · rcases min_choice a y with c | c
        · exact Or.inl (by simp only [wide, c]; exact h1)
        · exact Or.inr ⟨c, hp⟩
      · rcases max_choice b y with c | c
        · exact Or.inl (by simp only [wide, c]; exact h2)
        · exact Or.inr ⟨c, hp⟩
      · rcases hx with hx | hx
        · have := h3 x hx; simp only [wide]; omega
        · simp only [wide]; omega
  · rcases r with _ | ⟨a, b⟩
    · exact fun x hx => hx.elim (h x) fun hx => hp hx.2
    · obtain ⟨⟨h1, h2⟩, h3⟩ := h
      exact ⟨⟨Or.inl h1, Or.inl h2⟩, fun x hx => h3 x (hx.resolve_right fun hx => hp hx.2)⟩

theorem mostOf_does (d : ℕ) (Vs : List (ℤ × ℤ)) : ∀ Js : List (ℤ × ℤ), Hull (fun x => EndOf Js x ∧ d < 2 * votes x Vs) (mostOf d Vs Js).val ∧
    (mostOf d Vs Js).cost ≤ Js.length * (2 * Vs.length + 3) + 1
  | [] => ⟨fun x h => by obtain ⟨⟨J, hJ, _⟩, _⟩ := h; simp at hJ, by simp [mostOf]⟩
  | J :: Js => by
    obtain ⟨h1, h2⟩ := mostOf_does d Vs Js
    have e : (Js.length + 1) * (2 * Vs.length + 3) = Js.length * (2 * Vs.length + 3) + (2 * Vs.length + 3) := by ring
    by_cases c : J.1 ≤ J.2
    · simp only [mostOf, val_bind, cost_bind, cost_tick, if_pos c, val_pure, cost_pure, (count_does _ Vs).1, (count_does _ Vs).2, List.length_cons]
      refine ⟨?_, by omega⟩
      have a := hull_add h1 J.1 (d < 2 * votes J.1 Vs)
      have b := hull_add a J.2 (d < 2 * votes J.2 Vs)
      refine cast (congrArg (fun Q => Hull Q _) (funext fun x => propext ?_)) b
      constructor
      · rintro ((⟨⟨K, hK, k1, k2⟩, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩)
        · exact ⟨⟨K, List.mem_cons_of_mem _ hK, k1, k2⟩, h⟩
        · exact ⟨⟨J, List.mem_cons_self, c, Or.inl rfl⟩, h⟩
        · exact ⟨⟨J, List.mem_cons_self, c, Or.inr rfl⟩, h⟩
      · rintro ⟨⟨K, hK, k1, k2⟩, h⟩
        rcases List.mem_cons.1 hK with rfl | hK
        · rcases k2 with rfl | rfl
          · exact Or.inl (Or.inr ⟨rfl, h⟩)
          · exact Or.inr ⟨rfl, h⟩
        · exact Or.inl (Or.inl ⟨⟨K, hK, k1, k2⟩, h⟩)
    · simp only [mostOf, val_bind, cost_bind, cost_tick, if_neg c, val_pure, cost_pure, List.length_cons]
      refine ⟨?_, by omega⟩
      refine cast (congrArg (fun Q => Hull Q _) (funext fun x => propext ?_)) h1
      constructor
      · rintro ⟨⟨K, hK, k1, k2⟩, h⟩; exact ⟨⟨K, List.mem_cons_of_mem _ hK, k1, k2⟩, h⟩
      · rintro ⟨⟨K, hK, k1, k2⟩, h⟩
        rcases List.mem_cons.1 hK with rfl | hK
        · exact absurd k1 c
        · exact ⟨⟨K, hK, k1, k2⟩, h⟩

/-- Of the intervals with `x` the one that begins last: its begin has all votes of `x`. -/
theorem votes_begin {Vs : List (ℤ × ℤ)} {x : ℤ} (h : 0 < votes x Vs) : ∃ y, y ≤ x ∧ EndOf Vs y ∧ votes x Vs ≤ votes y Vs := by
  obtain ⟨J₀, h0⟩ := List.exists_mem_of_length_pos h
  obtain ⟨J, hJ, hmax⟩ := Finset.exists_max_image (Vs.filter fun J => decide (J.1 ≤ x ∧ x ≤ J.2)).toFinset Prod.fst ⟨J₀, List.mem_toFinset.2 h0⟩
  obtain ⟨m, hm⟩ := List.mem_filter.1 (List.mem_toFinset.1 hJ)
  have hm := of_decide_eq_true hm
  refine ⟨J.1, hm.1, ⟨J, m, by omega, Or.inl rfl⟩, ?_⟩
  unfold votes
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  refine List.countP_mono_left fun K hK h => ?_
  have h' := of_decide_eq_true h
  have := hmax K (List.mem_toFinset.2 (List.mem_filter.2 ⟨hK, h⟩))
  exact decide_eq_true ⟨this, by omega⟩

theorem votes_end {Vs : List (ℤ × ℤ)} {x : ℤ} (h : 0 < votes x Vs) : ∃ y, x ≤ y ∧ EndOf Vs y ∧ votes x Vs ≤ votes y Vs := by
  obtain ⟨J₀, h0⟩ := List.exists_mem_of_length_pos h
  obtain ⟨J, hJ, hmin⟩ := Finset.exists_min_image (Vs.filter fun J => decide (J.1 ≤ x ∧ x ≤ J.2)).toFinset Prod.snd ⟨J₀, List.mem_toFinset.2 h0⟩
  obtain ⟨m, hm⟩ := List.mem_filter.1 (List.mem_toFinset.1 hJ)
  have hm := of_decide_eq_true hm
  refine ⟨J.2, hm.2, ⟨J, m, by omega, Or.inr rfl⟩, ?_⟩
  unfold votes
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  refine List.countP_mono_left fun K hK h => ?_
  have h' := of_decide_eq_true h
  have := hmin K (List.mem_toFinset.2 (List.mem_filter.2 ⟨hK, h⟩))
  exact decide_eq_true ⟨by omega, this⟩

/-- **The majority.** `conv`: the places with a majority form an interval. -/
theorem most_does (Vs : List (ℤ × ℤ)) (conv : ∀ x y z, x ≤ y → y ≤ z → Vs.length < 2 * votes x Vs → Vs.length < 2 * votes z Vs → Vs.length < 2 * votes y Vs) :
    (∀ x, (most Vs).val.1 ≤ x ∧ x ≤ (most Vs).val.2 ↔ Vs.length < 2 * votes x Vs) ∧ (most Vs).cost ≤ Vs.length * (2 * Vs.length + 4) + 2 := by
  obtain ⟨h1, h2⟩ := mostOf_does Vs.length Vs Vs
  have e : Vs.length * (2 * Vs.length + 4) = Vs.length * (2 * Vs.length + 3) + Vs.length := by ring
  simp only [most, val_bind, cost_bind, val_lenL, cost_lenL, val_pure, cost_pure]
  refine ⟨fun x => ?_, by omega⟩
  generalize (mostOf Vs.length Vs Vs).val = r at h1
  have left : Vs.length < 2 * votes x Vs → ∃ y, y ≤ x ∧ EndOf Vs y ∧ Vs.length < 2 * votes y Vs := fun h => by
    obtain ⟨y, a, b, c⟩ := votes_begin (Vs := Vs) (x := x) (by omega); exact ⟨y, a, b, by omega⟩
  have right : Vs.length < 2 * votes x Vs → ∃ y, x ≤ y ∧ EndOf Vs y ∧ Vs.length < 2 * votes y Vs := fun h => by
    obtain ⟨y, a, b, c⟩ := votes_end (Vs := Vs) (x := x) (by omega); exact ⟨y, a, b, by omega⟩
  rcases r with _ | ⟨a, b⟩
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [Option.getD_none] at h; omega
    · obtain ⟨y, _, k⟩ := left h; exact absurd k (h1 y)
  · obtain ⟨⟨p1, p2⟩, p3⟩ := h1
    simp only [Option.getD_some] at p1 p2 p3 ⊢
    refine ⟨fun h => conv a x b h.1 h.2 p1.2 p2.2, fun h => ?_⟩
    obtain ⟨y, y1, y2⟩ := left h
    obtain ⟨z, z1, z2⟩ := right h
    have := p3 y y2
    have := p3 z z2
    omega

end RangeLIS.BelowHalf.Piece
