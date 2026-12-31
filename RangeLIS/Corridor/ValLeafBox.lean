module

public import RangeLIS.Corridor.ValLeafBase

/-!
# Leaves of the corridor tree (2): boxes

`leafBox` compares the farthest and the nearest feasible pair of a box. Since present minus snapshot is monotone (`Leafy`), it answers
`some c` if the difference is `c` on the whole box (`leafBox_some`) and `none` only if it is not constant (`leafBox_none`).
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V2

open Steps

/-- A monotone difference that has the same value at the farthest and at the nearest pair is constant. -/
theorem Leafy.const {D : ℕ → ℕ → ℤ} (h : Leafy D) {q : Box} (hn : (if q.x1 ≤ q.z0 then D q.x1 q.z0 else 0) = D q.x0 q.z1) :
    Const D q (D q.x0 q.z1) := by
  intro x z h1 h2 h3 h4 h5
  obtain ⟨h0, h⟩ := h
  have key : (D x z ≤ D q.x0 q.z1 ∧ (if q.x1 ≤ q.z0 then D q.x1 q.z0 else 0) ≤ D x z) ∨
      (D q.x0 q.z1 ≤ D x z ∧ D x z ≤ if q.x1 ≤ q.z0 then D q.x1 q.z0 else 0) := by
    rcases h with h | h
    · refine Or.inl ⟨h _ _ _ _ h1 h4, ?_⟩
      split_ifs
      · exact h _ _ _ _ h2 h3
      · rw [← h0 x]; exact h _ _ _ _ le_rfl h5
    · refine Or.inr ⟨h _ _ _ _ h1 h4, ?_⟩
      split_ifs
      · exact h _ _ _ _ h2 h3
      · rw [← h0 x]; exact h _ _ _ _ le_rfl h5
  rw [hn] at key
  omega

/-- In a good box both pairs are feasible, so a constant difference has the same value there. -/
theorem Leafy.of_const {D : ℕ → ℕ → ℤ} (h : Leafy D) {q : Box} (hq : q.Good) {c : ℤ} (hc : Const D q c) :
    (if q.x1 ≤ q.z0 then D q.x1 q.z0 else 0) = c ∧ D q.x0 q.z1 = c := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  refine ⟨?_, hc _ _ le_rfl h1 h2 le_rfl (by omega)⟩
  split_ifs with h5
  · exact hc _ _ h1 le_rfl le_rfl h2 h5
  · rw [← h.1 q.z0]; exact hc _ _ h3 (by omega) le_rfl h2 le_rfl

variable {n : ℕ} {b : Leaf} {v : View}

/-- The answer of `leafBox`. -/
theorem leafBox_val (h : LeafIs n b v) (rev : Bool) (q : Box) :
    (leafBox b rev q).val =
      let D := fun x z => v.C n rev x z - v.C₀ n rev x z
      if (if q.x1 ≤ q.z0 then D q.x1 q.z0 else 0) = D q.x0 q.z1 then some (D q.x0 q.z1) else none := by
  simp only [leafBox, val_bind, val_ite, val_pure, leafDiff_val h]
  split_ifs <;> simp_all

/-- A certified value is right, on every box. -/
theorem leafBox_some (h : LeafIs n b v) (rev : Bool) (q : Box) {c : ℤ} (hc : (leafBox b rev q).val = some c) :
    Const (fun x z => v.C n rev x z - v.C₀ n rev x z) q c := by
  rw [leafBox_val h] at hc
  obtain ⟨h1, h2⟩ := Option.ite_none_right_eq_some.mp hc
  rw [← Option.some.inj h2]
  exact (leafIs_leafy h rev).const h1

/-- A good box is left undecided only if the difference is not constant on it. -/
theorem leafBox_none (h : LeafIs n b v) (rev : Bool) (q : Box) (hq : q.Good) (hc : (leafBox b rev q).val = none) :
    ¬ ∃ c, Const (fun x z => v.C n rev x z - v.C₀ n rev x z) q c := by
  rintro ⟨c, h1⟩
  have h2 := (leafIs_leafy h rev).of_const hq h1
  rw [leafBox_val h] at hc
  dsimp only at hc h2
  rw [ite_eq_left (h2.1.trans h2.2.symm)] at hc
  exact absurd hc (by simp)

/-! ### Screening -/

/-- Without edits nothing changes. -/
theorem const_zero (h0 : FactsStmt) (h : LeafIs n b v) (hd : b.d = 0) (rev : Bool) (q : Box) :
    Const (fun x z => v.C n rev x z - v.C₀ n rev x z) q 0 := by
  have h1 : v.C n rev = v.C₀ n rev := (h0 _ n b v h.1 rev).2.2.2.2.2.2.1 (h.1.d.symm.trans hd)
  intro x z _ _ _ _ _
  simp [h1]

theorem leafScreen_val (rev : Bool) (qs : List Box) : (leafScreen b rev qs).val =
    if b.d = 0 then qs.map fun _ => some 0 else qs.map fun q => (leafBox b rev q).val := by
  simp [leafScreen]

theorem forall₂_map_self {α β : Type} {R : α → β → Prop} {f : α → β} {l : List α} (h : ∀ a ∈ l, R a (f a)) :
    List.Forall₂ R l (l.map f) := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .cons (h a (by simp)) (ih fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

theorem leaf_screenGood (h0 : FactsStmt) (n : ℕ) : ScreenGood n (LeafIs n) leafScreen := by
  intro b v h rev qs _ _
  rw [leafScreen_val]
  split_ifs with hd
  · refine forall₂_map_self fun q _ c hc => ?_
    rw [← Option.some.inj hc]
    exact const_zero h0 h hd rev q
  · exact forall₂_map_self fun q _ c hc => leafBox_some h rev q hc

/-! ### Certificates -/

/-- The box between two paths through one child. -/
theorem boxOf_eq {p : List ℕ × List ℕ} (h1 : p.1.length = 2) (h2 : p.2.length = 2) :
    boxOf p = ⟨bdF p.1 0, bdF p.2 0, bdF p.1 1, bdF p.2 1⟩ := by
  obtain ⟨l, l'⟩ := p
  obtain ⟨a, c, rfl⟩ := List.length_eq_two.mp h1
  obtain ⟨a', c', rfl⟩ := List.length_eq_two.mp h2
  rfl

theorem leaf_certsGood (n : ℕ) : CertsGood n (LeafIs n) leafCerts := by
  intro b v h rev ps hps _
  have e : (leafCerts b rev ps).val = ps.map fun p => (leafBox b rev (boxOf p)).val.isSome := by simp [leafCerts]
  rw [e]
  refine forall₂_map_self fun p hp hc t ht => ?_
  obtain ⟨h1, h2, _⟩ := hps p hp
  rw [leafIs_k h] at h1 h2 ht
  obtain rfl : t = 0 := by omega
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hc
  have h3 := leafBox_some h rev _ hc
  rw [boxOf_eq h1 h2] at h3
  rw [(leafIs_A h rev).1, (leafIs_A h rev).2]
  exact ⟨c, h3⟩

end RangeLIS.Corridor.Alg.V2
