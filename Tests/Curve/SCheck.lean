import RangeLIS.Curve.STreeGood

/-!
# The assumed operations exist

**Paper:** `thm:two-dates`.

`Walker.Good` is not contradictory: for every product whose factors change by `ev k` signed masks there is such a `Walker`, whose tests are the ordinary ones and fail at most `4 (ev k)` times (`walker_exists`).  This says nothing about the price of these operations: the steps are not counted here.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat)

theorem walker_exists {f : ℕ → Factor} {n : ℕ} {S : Shape} {D : Bool → Mat} (hf : ∀ k < n, (f k).Good) (hS : ∀ i j, Joined f n i j ↔ S.Feas i j) {ev : ℕ → ℕ} (hm : ∀ k < n, ∃ T : Shape, (f k).F = T.Feas ∧ Masks T (ev k) (f k).gain) :
    ∃ (W : Walker Unit) (can : Bool → ℤ × ℤ → ℕ → ℤ), W.Good f n S D can (fun _ _ _ _ _ => True) (fun k => 4 * ev k) 0 0 fun _ => 0 := by
  classical
  have ex : ∀ (d : Bool) (x : ℤ × ℤ), ∃ P, S.Feas x.1 x.2 → Canon f n d x.1 x.2 P := fun d x => by
    by_cases h : S.Feas x.1 x.2
    · exact (canon_exists hf d ((hS _ _).2 h)).imp fun _ h _ => h
    · exact ⟨fun _ => 0, fun g => absurd g h⟩
  choose can hcan using ex
  let bad : ℕ → Case Unit → Prop := fun k x => ∀ d, FlatOn (f k).F (f k).gain (x.box d)
  refine ⟨⟨fun d L => ⟨L.map fun x => ((List.range' 0 (n + 1)).map (can d x), List.replicate n (), D d x.1 x.2), 0⟩, fun k L => ⟨L.map fun x => decide (bad k x), 0⟩, fun i => ⟨S.adm i, 0⟩⟩, can, hcan, fun d L _ _ => ⟨?_, Nat.zero_le _⟩,
    fun k hk L _ ho => ⟨?_, ?_, Nat.zero_le _⟩, fun x _ => ⟨rfl, le_rfl⟩⟩
  · rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact fun x _ => ⟨⟨rfl, rfl⟩, List.length_replicate, fun _ _ _ => trivial⟩
  · rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact fun x _ h => Test.plain (of_decide_eq_true h)
  · obtain ⟨T, hT, hM⟩ := hm k hk
    have one : ∀ d, places (fun i : Fin L.length => ¬ FlatOn (f k).F (f k).gain ((L.get i).box d)) ≤ 2 * ev k := fun d => by
      rw [hT]; exact nonflat_two hM fun i i' hi => List.pairwise_iff_getElem.1 ho i i' i.2 i'.2 hi d
    have h1 := places_date _ one
    have h2 := places_mono (P := fun i : Fin L.length => ¬ bad k (L.get i)) (Q := fun i => ∃ d, ¬ FlatOn (f k).F (f k).gain ((L.get i).box d)) fun i h => not_forall.1 h
    rw [places_get L fun x => ¬ bad k x] at h2
    rw [List.countP_map]
    have e : ((fun t : Bool => !t) ∘ fun x => decide (bad k x)) = fun x => decide (¬ bad k x) := funext fun x => by simp
    rw [e]
    omega

end RangeLIS.Curve
