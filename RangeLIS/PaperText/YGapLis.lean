import RangeLIS.PaperText.YGapDefs

/-!
# An array with empty positions as an array without them: the lengths, the assignments, the stored array

* `lis_front`: the length for the new array is the length for the old one plus 1.
* `arrAt_front`: the new array after `i` assignments is the new array of the old one after `i` assignments.
* `frontS_spec`: the program `frontS` makes the new array, in `n+2` steps; `pushS_inside`: it reads no cell outside of the old array.
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube.Gap

open RangeLIS.PaperText Steps

variable {n U : ℕ} {A : Arr}

theorem bot_lt {v : ℤ} (h : |v| ≤ U) : bot U < v := by have := (abs_le.1 h).1; unfold bot; omega

theorem front_one (U : ℕ) (A : Arr) : front U A 1 = some (bot U) := rfl

theorem front_succ {h : ℕ} (h1 : 1 ≤ h) : front U A (h + 1) = some (fill U (A h)) := by
  have : ¬ h + 1 ≤ 1 := by omega
  simp only [front, this, if_false, Nat.add_sub_cancel]

theorem front_some (h : ℕ) : (front U A h).isSome := by unfold front; split_ifs <;> rfl

/-- The sets of positions over which `lisArr` takes the maximum. -/
def Inc (n : ℕ) (A : Arr) (I : Finset ℕ) : Prop := I ⊆ Icc 1 n ∧ (∀ i ∈ I, (A i).isSome) ∧ ∀ i ∈ I, ∀ j ∈ I, i < j → (A i).getD 0 < (A j).getD 0

theorem le_lis {I : Finset ℕ} (h : Inc n A I) : #I ≤ lisArr n A :=
  le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 h.1, h.2⟩)

theorem lis_le {k : ℕ} (h : ∀ I, Inc n A I → #I ≤ k) : lisArr n A ≤ k :=
  Finset.sup_le fun I hI => h I ⟨mem_powerset.1 (mem_filter.1 hI).1, (mem_filter.1 hI).2⟩

theorem exists_lis (n : ℕ) (A : Arr) : ∃ I, Inc n A I ∧ #I = lisArr n A := by
  obtain ⟨I, h1, h2⟩ := exists_mem_eq_sup ((Icc 1 n).powerset.filter fun I => (∀ i ∈ I, (A i).isSome) ∧ ∀ i ∈ I, ∀ j ∈ I, i < j → (A i).getD 0 < (A j).getD 0)
    ⟨∅, by simp⟩ card
  exact ⟨I, ⟨mem_powerset.1 (mem_filter.1 h1).1, (mem_filter.1 h1).2⟩, h2.symm⟩

/-- `⊥` in front of a sequence for the old array. -/
theorem inc_front (hA : Small n U A) {I : Finset ℕ} (h : Inc n A I) : Inc (n + 1) (front U A) (insert 1 (I.image (· + 1))) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : ∀ i ∈ I, 1 ≤ i ∧ (front U A (i + 1)).getD 0 = (A i).getD 0 ∧ bot U < (A i).getD 0 := fun i hi => by
    obtain ⟨a, b⟩ := mem_Icc.1 (h1 hi)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h2 i hi)
    rw [front_succ a, hv]
    exact ⟨a, rfl, bot_lt (hA i v a b hv)⟩
  refine ⟨fun x hx => ?_, fun x _ => front_some x, fun x hx y hy hxy => ?_⟩
  · rcases mem_insert.1 hx with rfl | hx
    · exact mem_Icc.2 ⟨le_rfl, by omega⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      have := mem_Icc.1 (h1 hi); exact mem_Icc.2 ⟨by omega, by omega⟩
  · rcases mem_insert.1 hx with rfl | hx <;> rcases mem_insert.1 hy with rfl | hy
    · omega
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
      rw [front_one, (hv j hj).2.1]; exact (hv j hj).2.2
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      have := (hv i hi).1; omega
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
      rw [(hv i hi).2.1, (hv j hj).2.1]; exact h3 i hi j hj (by omega)

/-- A sequence for the new array without its `⊥`. -/
theorem inc_back {I : Finset ℕ} (h : Inc (n + 1) (front U A) I) :
    Inc n A ((I.filter fun x => front U A x ≠ some (bot U)).image (· - 1)) ∧ #I ≤ #((I.filter fun x => front U A x ≠ some (bot U)).image (· - 1)) + 1 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : ∀ x ∈ I.filter fun x => front U A x ≠ some (bot U), 2 ≤ x ∧ (A (x - 1)).isSome ∧ (front U A x).getD 0 = (A (x - 1)).getD 0 := fun x hx => by
    obtain ⟨hx, hb⟩ := mem_filter.1 hx
    have a := (mem_Icc.1 (h1 hx)).1
    rcases Nat.lt_or_ge x 2 with g | g
    · exact absurd (by rw [show x = 1 by omega]; rfl) hb
    · obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
      rw [front_succ (by omega)] at hb ⊢
      rw [Nat.add_sub_cancel]
      rcases ho : A y with _ | v
      · rw [ho] at hb; exact absurd rfl hb
      · exact ⟨g, rfl, rfl⟩
  have hinj : Set.InjOn (· - 1) (I.filter fun x => front U A x ≠ some (bot U) : Set ℕ) := fun x hx y hy e => by
    have := (hv x hx).1; have := (hv y hy).1; dsimp only at e; omega
  refine ⟨⟨fun z hz => ?_, fun z hz => ?_, fun z hz w hw hzw => ?_⟩, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    have := mem_Icc.1 (h1 (mem_filter.1 hx).1); have := (hv x hx).1
    exact mem_Icc.2 ⟨by omega, by omega⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz; exact (hv x hx).2.1
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hw
    rw [← (hv x hx).2.2, ← (hv y hy).2.2]
    exact h3 x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 (by omega)
  · rw [card_image_of_injOn hinj]
    have e := card_filter_add_card_filter_not (s := I) (fun x => front U A x ≠ some (bot U))
    have o : #(I.filter fun x => ¬ front U A x ≠ some (bot U)) ≤ 1 := card_le_one.2 fun x hx y hy => by
      obtain ⟨hx, bx⟩ := mem_filter.1 hx
      obtain ⟨hy, b'⟩ := mem_filter.1 hy
      have bx := not_not.1 bx; have b' := not_not.1 b'
      rcases lt_trichotomy x y with g | g | g
      · have := h3 x hx y hy g; rw [bx, b'] at this; exact absurd this (lt_irrefl _)
      · exact g
      · have := h3 y hy x hx g; rw [bx, b'] at this; exact absurd this (lt_irrefl _)
    omega

/-- **The length for the new array is the length for the old one plus 1.** -/
theorem lis_front (hA : Small n U A) : lisArr (n + 1) (front U A) = lisArr n A + 1 := by
  apply le_antisymm
  · exact lis_le fun I hI => by
      obtain ⟨h1, h2⟩ := inc_back hI
      have := le_lis h1; omega
  · obtain ⟨I, h1, h2⟩ := exists_lis n A
    have h3 := le_lis (inc_front hA h1)
    have h4 : 1 ∉ I.image (· + 1) := fun h => by
      obtain ⟨i, hi, e⟩ := mem_image.1 h
      have := (mem_Icc.1 (h1.1 hi)).1; omega
    rw [card_insert_of_notMem h4, card_image_of_injective _ (add_left_injective 1), h2] at h3
    exact h3

/-! ## Assignments -/

theorem fill_small {o : Option ℤ} (h : ∀ v, o = some v → |v| ≤ U) : |fill U o| ≤ ((U + 1 : ℕ) : ℤ) := by
  rcases o with _ | v
  · change |bot U| ≤ _; unfold bot; rw [abs_neg, abs_of_nonneg (by positivity)]; push_cast; exact le_rfl
  · have := h v rfl; change |v| ≤ _; push_cast; omega

theorem front_small (hA : Small n U A) : Small (n + 1) (U + 1) (front U A) := fun h v h1 h2 e => by
  rcases Nat.lt_or_ge h 2 with g | g
  · have : h = 1 := by omega
    subst this; rw [front_one, Option.some.injEq] at e; rw [← e]
    exact fill_small (o := none) fun _ h => nomatch h
  · obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    rw [front_succ (by omega), Option.some.injEq] at e; rw [← e]
    exact fill_small fun w hw => hA k w (by omega) (by omega) hw

theorem advF_ok {adv : List ℕ → ℕ × Option ℤ} (h : IsAdvE n U adv) : IsAdv (n + 1) (U + 1) (advF U adv) := fun r => by
  obtain ⟨h1, h2, h3⟩ := h (r.map (· - 1))
  exact ⟨by change 1 ≤ _ + 1; omega, by change _ + 1 ≤ _; omega, fill_small h3⟩

theorem front_update {h : ℕ} (h1 : 1 ≤ h) (y : Option ℤ) : front U (Function.update A h y) = Function.update (front U A) (h + 1) (some (fill U y)) := by
  funext x
  rcases Nat.lt_or_ge x 2 with g | g
  · have e : x ≠ h + 1 := by omega
    have : x ≤ 1 := by omega
    rw [Function.update_of_ne e]; simp only [front, this, ite_true]
  · obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
    rw [front_succ (by omega)]
    rcases eq_or_ne k h with rfl | hk
    · rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hk, Function.update_of_ne (by omega), front_succ (by omega)]

theorem arrAtE_small (hA : Small n U A) {adv : List ℕ → ℕ × Option ℤ} (h : IsAdvE n U adv) (r : List ℕ) : ∀ i, Small n U (arrAtE A adv r i)
  | 0 => hA
  | i+1 => fun x v h1 h2 e => by
    rw [arrAtE] at e
    rcases eq_or_ne x (adv (r.take i)).1 with g | g
    · rw [g, Function.update_self] at e; exact (h _).2.2 v e
    · rw [Function.update_of_ne g] at e; exact arrAtE_small hA h r i x v h1 h2 e

/-- The new array after `i` assignments. `r` are the lengths for the new array. -/
theorem arrAt_front {adv : List ℕ → ℕ × Option ℤ} (h : IsAdvE n U adv) (r : List ℕ) : ∀ i, arrAt (front U A) (advF U adv) r i = front U (arrAtE A adv (r.map (· - 1)) i)
  | 0 => rfl
  | i+1 => by
    rw [arrAt, arrAtE, arrAt_front h r i, front_update (h _).1, ← List.map_take]; rfl

/-- **The reports**: a list of right lengths for the new array, each minus 1, is a list of right lengths for the old one. -/
theorem reports_front (hA : Small n U A) {adv : List ℕ → ℕ × Option ℤ} (h : IsAdvE n U adv) {r : List ℕ} {t : ℕ}
    (hr : r.length = t ∧ ∀ i < t, r[i]? = some (lisArr (n + 1) (arrAt (front U A) (advF U adv) r (i+1)))) :
    (r.map (· - 1)).length = t ∧ ∀ i < t, (r.map (· - 1))[i]? = some (lisArr n (arrAtE A adv (r.map (· - 1)) (i+1))) :=
  ⟨by rw [List.length_map]; exact hr.1, fun i hi => by
    rw [List.getElem?_map, hr.2 i hi, arrAt_front h, lis_front (arrAtE_small hA h _ _)]; rfl⟩

/-! ## The stored array -/

theorem pushS_spec (U : ℕ) (a : Array (Option ℤ)) : ∀ (k : ℕ) (b : Array (Option ℤ)), 1 ≤ b.size → (pushS U a k b).cost = k + 1 ∧ (pushS U a k b).val.size = b.size + k ∧
    (∀ x, x < b.size → (pushS U a k b).val[x]! = b[x]!) ∧ ∀ x, b.size ≤ x → x < b.size + k → (pushS U a k b).val[x]! = some (fill U a[x - 1]!)
  | 0, b, _ => ⟨rfl, rfl, fun _ _ => rfl, fun x h1 h2 => by omega⟩
  | k+1, b, hb => by
    obtain ⟨h1, h2, h3, h4⟩ := pushS_spec U a k (b.push (some (fill U a[b.size - 1]!))) (by rw [Array.size_push]; omega)
    rw [Array.size_push] at h2 h3 h4
    simp only [pushS, cost_bind, cost_tick, val_bind]
    refine ⟨by omega, by omega, fun x hx => ?_, fun x hx hx' => ?_⟩
    · rw [h3 x (by omega), getElem!_pos (b.push _) x (by rw [Array.size_push]; omega), getElem!_pos b x hx, Array.getElem_push_lt]
    · rcases Nat.eq_or_lt_of_le hx with e | e
      · subst e
        rw [h3 _ (by omega), getElem!_pos (b.push _) b.size (by rw [Array.size_push]; omega), Array.getElem_push_eq]
      · exact h4 x (by omega) (by omega)

/-- **`frontS` makes the new array**, in `n+2` steps. Cell 0, which is no position, is empty. -/
theorem frontS_spec {a : Array (Option ℤ)} (ha : Cells (cubePar n U) A a) :
    Cells (par n U) (front U A) (frontS U n a).val ∧ (frontS U n a).cost = n + 2 ∧ (frontS U n a).val[0]! = none := by
  obtain ⟨h1, h2, h3, h4⟩ := pushS_spec U a n #[none, some (bot U)] (by change 1 ≤ 2; omega)
  change _ = 2 + n at h2
  change ∀ x, x < 2 → _ at h3
  change ∀ x, 2 ≤ x → x < 2 + n → _ at h4
  simp only [frontS, cost_bind, cost_tick, val_bind]
  refine ⟨⟨by rw [h2]; change _ = n + 1 + 1; omega, fun h g1 g2 => ?_⟩, by omega, h3 0 (by omega)⟩
  have g2 : h ≤ n + 1 := g2
  rcases Nat.lt_or_ge h 2 with g | g
  · have : h = 1 := by omega
    subst this; exact h3 1 (by omega)
  · rw [h4 h g (by omega), ha.2 (h - 1) (by omega) (by change _ ≤ n; omega)]
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    rw [front_succ (by omega)]; rfl

/-- `pushS` with a proof that the cell exists. -/
def pushI (U : ℕ) (a : Array (Option ℤ)) : (k : ℕ) → (b : Array (Option ℤ)) → 1 ≤ b.size → b.size + k ≤ a.size + 1 → Steps (Array (Option ℤ))
  | 0, b, _, _ => do
    tick
    return b
  | k+1, b, h1, h2 => do
    tick
    pushI U a k (b.push (some (fill U (a[b.size - 1]'(by omega))))) (by rw [Array.size_push]; omega) (by rw [Array.size_push]; omega)

/-- **`frontS` reads no cell outside of the stored array.** -/
theorem pushS_inside (U : ℕ) (a : Array (Option ℤ)) : ∀ (k : ℕ) (b : Array (Option ℤ)) (h1 : 1 ≤ b.size) (h2 : b.size + k ≤ a.size + 1), pushS U a k b = pushI U a k b h1 h2
  | 0, _, _, _ => rfl
  | k+1, b, h1, h2 => by
    rw [pushS, pushI, getElem!_pos a (b.size - 1) (by omega), pushS_inside]

end RangeLIS.PaperText.Cube.Gap
