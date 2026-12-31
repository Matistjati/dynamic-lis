import RangeLIS.Machine.BelowJoinWide

/-!
# The conditions of the file, start: the file is built from an array

`build_safe`: if all numbers up to `Z` fit and `12 n + 14 ≤ Z`, then the building of the file (`buildS`) of an array of `n ≥ 1` numbers is safe. `file_build`: the same from `Wide`, in the form that `BelowJoinParts.lean` asks for.

The program computes: the positions `1 … n`, a list length, the two numbers of digits with their double, and the powers of two up to `2 ^ slotH n ≤ 12 n`. The sorting (`msort`), the tree (`mkLay`) and the cells (`cellsLay`)
ask for nothing. The numbers of the array are compared and copied, so nothing is asked of them (`hy` is not used).

NOT said here: that the file is right (`buildS_spec`), its cost, and that the input numbers fit into words, which the reading of the input needs. One assignment is `BelowFileGap.lean` and what follows it.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowFile

open RangeLIS.Steps RangeLIS.Gap RangeLIS.BelowHalf
open RangeLIS.SqrtIndel (digitsS digitsS_spec)

variable {σ : Setting} {Z : ℕ}

theorem size_le (n : ℕ) : Nat.size n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self

/-- Nothing is asked of the function: a pass over a list is safe. -/
theorem map_safe {α β : Type} {f : α → β} {D : α → Prop} (h : ∀ x, D x) (l : List α) : C.RangeLIS.Steps.mapL.Safe σ α β f l D :=
  ⟨fun _ => True, trivial, fun _ _ => ⟨fun _ _ _ => trivial, fun x _ _ => h x⟩⟩

section
variable (small : ∀ m : ℕ, m ≤ Z → σ.fits m = true)
include small

/-- The positions of the array. -/
theorem pair_safe {p : ℕ} {A : List ℤ} (h : p + A.length ≤ Z) : C.RangeLIS.BelowHalf.pairS.Safe σ p A := by
  refine ⟨fun p A => p + A.length ≤ Z, h, fun p A h => ⟨?_, ?_⟩⟩ <;> rintro x xs rfl <;> rw [List.length_cons] at h
  · change p + 1 + xs.length ≤ Z; omega
  · exact small _ (by omega)

/-- The number of digits. -/
theorem digits_safe {n : ℕ} (h : n ≤ Z) : C.RangeLIS.SqrtIndel.digitsS.Safe σ n := by
  refine ⟨fun n => n ≤ Z, h, fun n h => ⟨fun _ => (Nat.div_le_self n 2).trans h, ?_⟩⟩
  rintro h0 _ rfl
  rw [(digitsS_spec _).1]
  have := size_le (n / 2)
  exact small _ (by omega)

theorem pow_safe {H : ℕ} (h : 2 ^ H ≤ Z) : C.RangeLIS.Gap.powS.Safe σ H := by
  refine ⟨fun H => 2 ^ H ≤ Z, h, fun H h => ⟨?_, ?_⟩⟩
  · rintro x rfl; exact (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ x)).trans h
  · rintro x rfl _ rfl
    rw [(powS_spec x).1, ← pow_succ']; exact small _ h

theorem len_safe {α : Type} {l : List α} (h : l.length ≤ Z) : C.RangeLIS.Steps.lenL.Safe σ α l := by
  refine ⟨fun l => l.length ≤ Z, h, fun l h => ⟨?_, ?_⟩⟩
  · rintro x xs rfl; rw [List.length_cons] at h; change xs.length ≤ Z; omega
  · rintro x xs rfl _ rfl; rw [val_lenL]; exact small _ h

/-- **The slots are made**, for at most `n` elements. -/
theorem start_safe {n : ℕ} {xs : List ℤ} (hn : 1 ≤ n) (hl : xs.length ≤ n) (hZ : 12 * n + 14 ≤ Z) : C.RangeLIS.Gap.gapStart.Safe σ n xs := by
  have s := size_le (n + 2)
  refine ⟨⟨small _ (by omega), digits_safe small (by omega), fun x _ => digits_safe small ((Nat.div_le_self n x).trans (by omega)), ?_⟩, ?_⟩
  · rintro _ rfl; rw [(digitsS_spec _).1]; exact small _ (by omega)
  · rintro _ rfl
    rw [(slotNums_spec n).1]
    have s1 : 1 ≤ slotS n := by unfold slotS; have := Gap.two_le_lg n; omega
    have w : 2 ^ slotH n ≤ 12 * n := (Nat.le_mul_of_pos_left _ s1).trans (slotN_le' hn)
    exact ⟨len_safe small (by omega), pow_safe small (by dsimp only; omega)⟩

/-- **The file of an array is built.** -/
theorem build_safe {A : List ℤ} (hA : 1 ≤ A.length) (hZ : 12 * A.length + 14 ≤ Z) : C.RangeLIS.BelowHalf.buildS.Safe σ A := by
  refine ⟨pair_safe small (by omega), fun _ _ _ _ _ _ => map_safe (fun _ => trivial) _, ?_, ?_⟩
  · rintro _ rfl _ rfl _ rfl _ rfl
    have n : (toArrayL A).val.size = A.length := by rw [val_toArrayL]; exact List.size_toArray ..
    refine start_safe small (by omega) (le_of_eq ?_) (by omega)
    rw [val_mapL, List.length_map, val_ofPair, msort_length, (pairS_spec A 0).1, List.length_map, List.length_range, n]
  · intro _ _ _ _ _ _ _ _ _ _ _ _
    exact map_safe (fun _ _ _ => trivial) _

end

end RangeLIS.Machine.BelowFile

namespace RangeLIS.Machine.BelowJoin

open BelowRoom (Wide)

variable {σ : Setting} {K e a c B : ℕ} {A : List ℤ}

/-- **The file is built**, in a setting that is `Wide`. -/
theorem file_build (w : Wide σ K e a c (2 * roomG K e a c) A.length B) (hA : 1 ≤ A.length) (_hy : ∀ y ∈ A, |y| ≤ B) : C.RangeLIS.BelowHalf.buildS.Safe σ A := by
  have c := w.count (m := 2 ^ 4 * (A.length + B + 2)) (k := 4) (i := 1) (by rw [pow_one]) (by unfold roomG; omega)
  exact BelowFile.build_safe (Z := σ.lim) w.small hA (by omega)

end RangeLIS.Machine.BelowJoin
