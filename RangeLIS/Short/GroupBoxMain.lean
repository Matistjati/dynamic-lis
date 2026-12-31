import RangeLIS.Short.GroupBoxAll

/-!
# Short proof: lem:group-boxes, the array of the results, and the sums

* `endF_out`: what stands in the array for a box is the result of its `Work`.
* `seen_sum`, `sum_marked`: sums over the marked terms.
* `refuse_sum`, `cost_sum`: the arithmetic of the two bounds.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot Path Box Ordered)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L lt_L six_le)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.Short.Pass

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ} {P : Mk (X.group f) → Placed}
variable {pr : ℕ → Pre} {l : ℕ} {wk : Mk (X.group f) → ℕ → Work (Mk (X.group f)) (fun t => Fin (lays (tvOf (X.group f) t.1)).length)}

/-- What one marked term writes. -/
noncomputable def writes (H : GroupStep (Mk (X.group f)) fun t => Fin (lays (tvOf (X.group f) t.1)).length) (pr : ℕ → Pre) (l : ℕ) (wk : Mk (X.group f) → ℕ → Work (Mk (X.group f)) (fun t => Fin (lays (tvOf (X.group f) t.1)).length)) (t : Mk (X.group f)) : List (ℕ × Option ℤ) :=
  ((inL (bx _ t) pr l).map fun i => (i, (wk t i).out H)) ++ (cutL (bx _ t) pr l).map fun i => (i, none)

/-- **The array holds the results.** -/
theorem endF_out (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {H : GroupStep (Mk (X.group f)) fun t => Fin (lays (tvOf (X.group f) t.1)).length} (good : ∀ i < l, PreGood C W (X.group f) D f u (pr i)) {i : ℕ} (hi : i < l) {Q : List (ℕ × Option ℤ)}
    (hQ : ∀ x, x ∈ Q ↔ ∃ t, x ∈ writes H pr l wk t) {o : Option (Option ℤ)} (ho : ((∀ x ∈ Q, x.1 ≠ i) ∧ o = none) ∨ ∃ x ∈ Q, x.1 = i ∧ o = some x.2) : endF (pr i) o = (workAt (X.group f) pr wk i).out H := by
  have g := good i hi
  have wr : ∀ t x, x ∈ writes H pr l wk t → x.1 = i → (inT (bx _ t) (pr i) = true ∧ x.2 = (wk t i).out H) ∨ (meets (bx _ t) (pr i) = true ∧ inT (bx _ t) (pr i) = false ∧ x.2 = none) := fun t x hx e => by
    unfold writes at hx
    rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx <;> obtain rfl : j = i := e
    · exact Or.inl ⟨(mem_inL.1 hj).2, rfl⟩
    · exact Or.inr ⟨(mem_cutL.1 hj).2.1, (mem_cutL.1 hj).2.2, rfl⟩
  by_cases h : ∃ t, inT (bx (X.group f) t) (pr i) = true
  · obtain ⟨t, ht⟩ := h
    rw [workAt_in A hf g ht]
    rcases ho with ⟨no, -⟩ | ⟨x, hx, e, rfl⟩
    · exact absurd rfl (no (i, (wk t i).out H) ((hQ _).2 ⟨t, List.mem_append_left _ (List.mem_map.2 ⟨i, mem_inL.2 ⟨hi, ht⟩, rfl⟩)⟩))
    · obtain ⟨t', ht'⟩ := (hQ x).1 hx
      rcases wr t' x ht' e with ⟨a, b⟩ | ⟨a, b, -⟩
      · obtain rfl := in_unique A hf g ht (in_meets A hf g a)
        exact b
      · obtain rfl := in_unique A hf g ht a
        rw [ht] at b; cases b
  · by_cases c : ∃ t, meets (bx (X.group f) t) (pr i) = true
    · have e : workAt (X.group f) pr wk i = workOf (X.group f) (pr i) .cut none fun _ => none := by unfold workAt; rw [dif_neg h, if_pos c]
      obtain ⟨t, ht⟩ := c
      rw [e]
      rcases ho with ⟨no, -⟩ | ⟨x, hx, e, rfl⟩
      · exact absurd rfl (no (i, none) ((hQ _).2 ⟨t, List.mem_append_right _ (List.mem_map.2 ⟨i, mem_cutL.2 ⟨hi, ht, by simpa using fun a => h ⟨t, a⟩⟩, rfl⟩)⟩))
      · obtain ⟨t', ht'⟩ := (hQ x).1 hx
        rcases wr t' x ht' e with ⟨a, -⟩ | ⟨-, -, b⟩
        · exact absurd ⟨t', a⟩ h
        · show x.2 = none; exact b
    · have e : workAt (X.group f) pr wk i = workOf (X.group f) (pr i) .low (some 0) fun _ => none := by unfold workAt; rw [dif_neg h, if_neg c]
      rw [e]
      rcases ho with ⟨-, rfl⟩ | ⟨x, hx, e, rfl⟩
      · rfl
      · obtain ⟨t', ht'⟩ := (hQ x).1 hx
        rcases wr t' x ht' e with ⟨a, -⟩ | ⟨a, -⟩
        · exact absurd ⟨t', a⟩ h
        · exact absurd ⟨t', a⟩ c

/-- "every event concerns `≲ 1` of the terms", summed up. -/
theorem seen_sum (hf : 1 ≤ f) (T : Tree P ω ω) : ∑ t, seen W (C.slab C.I f) u D (P t).X₀ (P t).C₁ ≤ ω * ω * C.evts W u D f := by
  classical
  have e : ∀ t, seen W (C.slab C.I f) u D (P t).X₀ (P t).C₁ = ∑ v, if con C W u D f (P t) v then 1 else 0 := fun t => by rw [← con_card hf (P t), Finset.card_filter]
  rw [Finset.sum_congr rfl fun t _ => e t, Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ (ω * ω) fun v _ => ?_).trans (by rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm])
  rw [← Finset.card_filter]
  convert con_few (C := C) (W := W) (u := u) (D := D) (f := f) T v

/-- A sum over the list of the marked terms. -/
theorem sum_marked {G : GView} (nd : G.marked.val.Nodup) (g : ℕ → ℕ) : (G.marked.val.map g).sum = ∑ t : Mk G, g t.1 := by
  rw [← List.sum_toFinset g nd]
  exact Finset.sum_subtype _ (fun x => List.mem_toFinset) g

/-- The boxes that are contained in terms are different ones. -/
theorem sum_in (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (good : ∀ i < l, PreGood C W (X.group f) D f u (pr i)) : ∑ t, (inL (bx (X.group f) t) pr l).length ≤ l := by
  classical
  have e : ∀ t, (inL (bx (X.group f) t) pr l).length = ((Finset.range l).filter fun i => inT (bx (X.group f) t) (pr i) = true).card := fun t => by
    unfold inL
    rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
    congr 1; ext i; simp
  rw [Finset.sum_congr rfl fun t _ => e t, ← Finset.card_biUnion fun s _ t _ st => ?_]
  · refine (Finset.card_le_card fun i hi => ?_).trans (Finset.card_range l).le
    obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.1 hi
    exact (Finset.mem_filter.1 ht).1
  · refine Finset.disjoint_left.2 fun i hi hi' => st ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    have g := good i (Finset.mem_range.1 h1)
    exact in_unique A hf g h2 (in_meets A hf g (Finset.mem_filter.1 hi').2)

end

theorem refuse_sum {ω k kf cφ T Z : ℕ} (hω : 1 ≤ ω) (hk : kf ≤ k) (hT : T ≤ cφ * (ω * ω * kf)) (hZ : Z ≤ 2 * ω * (cφ * (ω * ω * kf))) :
    T + Z + (6 * (3 * k + kf) + 4 * (ω * ω * kf) + 12 * ω * (ω * ω * kf + 2 * ω * ω * (3 * k))) ≤ 120 * ω ^ 3 * (k + cφ * kf) := by
  have o3 : 1 ≤ ω ^ 3 := Nat.one_le_pow _ _ hω
  have o2 : ω * ω ≤ ω ^ 3 := by nlinarith [Nat.mul_le_mul_left (ω * ω) hω]
  have a1 : cφ * (ω * ω * kf) ≤ ω ^ 3 * (cφ * kf) := by
    calc _ = ω * ω * (cφ * kf) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ o2
  have a2 : 2 * ω * (cφ * (ω * ω * kf)) = 2 * (ω ^ 3 * (cφ * kf)) := by ring
  have a3 : ω * ω * kf ≤ ω ^ 3 * k := Nat.mul_le_mul o2 hk
  have a4 : 12 * ω * (ω * ω * kf + 2 * ω * ω * (3 * k)) = 12 * (ω ^ 3 * kf) + 72 * (ω ^ 3 * k) := by ring
  have a5 : ω ^ 3 * kf ≤ ω ^ 3 * k := Nat.mul_le_mul_left _ hk
  have a6 : k ≤ ω ^ 3 * k := Nat.le_mul_of_pos_left _ o3
  have e : 120 * ω ^ 3 * (k + cφ * kf) = 120 * (ω ^ 3 * k) + 120 * (ω ^ 3 * (cφ * kf)) := by ring
  rw [a2] at hZ; rw [a4, e]
  omega

/-- `S`: the marked terms; `N`: their number; `I`: the contained boxes. -/
theorem cost_sum {ω κ cρ v l k kf S N I : ℕ} (hω : 1 ≤ ω) (k1 : 1 ≤ κ) (hk : kf ≤ k) (hN : N ≤ ω * ω * kf) (hI : I ≤ l) (hS : S ≤ 70 * ω ^ 2 * (κ * (I + N) + cρ * (ω * ω * kf)) + ((ω + 4 * v + 20) * N + 8 * I)) :
    (32 * ω ^ 4 + 1) * l + ω * (1 + k) + S + 10 * l + 10 * N + 10 * I + 20 ≤ (300 + 4 * v) * ω ^ 5 * (κ * (1 + l + k) + cρ * kf) := by
  have p : ∀ a, a ≤ 5 → ω ^ a ≤ ω ^ 5 := fun a h => Nat.pow_le_pow_right hω h
  have o5 : 1 ≤ ω ^ 5 := Nat.one_le_pow _ _ hω
  set Z := 1 + l + k with hZ
  have z1 : Z ≤ κ * Z := Nat.le_mul_of_pos_left _ k1
  have n1 : N ≤ ω ^ 2 * Z := hN.trans (by rw [← pow_two]; exact Nat.mul_le_mul_left _ (by omega))
  have b1 : 32 * ω ^ 4 * l ≤ 32 * (ω ^ 5 * (κ * Z)) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (p 4 (by norm_num)) (le_trans (by omega) z1))
  have b2 : ω * (1 + k) ≤ ω ^ 5 * (κ * Z) := Nat.mul_le_mul (by simpa using p 1 (by norm_num)) (le_trans (by omega) z1)
  have w1 : ω ^ 5 * Z ≤ ω ^ 5 * (κ * Z) := Nat.mul_le_mul_left _ z1
  have b3 : 70 * ω ^ 2 * (κ * (I + N) + cρ * (ω * ω * kf)) ≤ 140 * (ω ^ 5 * (κ * Z)) + 70 * (ω ^ 5 * (cρ * kf)) := by
    have h1 : I + N ≤ 2 * (ω ^ 2 * Z) := by
      have : I ≤ ω ^ 2 * Z := (hI.trans (by omega)).trans (Nat.le_mul_of_pos_left Z (Nat.one_le_pow 2 _ hω))
      omega
    calc _ ≤ 70 * ω ^ 2 * (κ * (2 * (ω ^ 2 * Z)) + cρ * (ω * ω * kf)) := by gcongr
      _ = 140 * (ω ^ 4 * (κ * Z)) + 70 * (ω ^ 4 * (cρ * kf)) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (p 4 (by norm_num)))) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (p 4 (by norm_num))))
  have b4 : (ω + 4 * v + 20) * N ≤ (21 + 4 * v) * (ω ^ 5 * (κ * Z)) := by
    calc _ ≤ ((21 + 4 * v) * ω ^ 3) * (ω ^ 2 * Z) := Nat.mul_le_mul (by
          have h1 : ω ≤ ω ^ 3 := Nat.le_self_pow (by norm_num) ω
          have h2 : 1 ≤ ω ^ 3 := Nat.one_le_pow _ _ hω
          nlinarith) n1
      _ = (21 + 4 * v) * (ω ^ 5 * Z) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ w1
  have n2 : N ≤ ω ^ 5 * (κ * Z) := n1.trans (Nat.mul_le_mul (p 2 (by norm_num)) z1)
  have z2 : Z ≤ ω ^ 5 * (κ * Z) := z1.trans (Nat.le_mul_of_pos_left _ o5)
  have e : (300 + 4 * v) * ω ^ 5 * (κ * Z + cρ * kf) = 279 * (ω ^ 5 * (κ * Z)) + (21 + 4 * v) * (ω ^ 5 * (κ * Z)) + (300 + 4 * v) * (ω ^ 5 * (cρ * kf)) := by ring
  have b5 : 70 * (ω ^ 5 * (cρ * kf)) ≤ (300 + 4 * v) * (ω ^ 5 * (cρ * kf)) := Nat.mul_le_mul_right _ (by omega)
  have e2 : (32 * ω ^ 4 + 1) * l = 32 * ω ^ 4 * l + l := by ring
  rw [e, e2]
  omega

end RangeLIS.Short.Grp
