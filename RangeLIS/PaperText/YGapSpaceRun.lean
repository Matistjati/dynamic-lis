import RangeLIS.PaperText.YGapListGrow
import RangeLIS.Headline.CubeSpace

/-!
# The structure of `thm:space` as a program for single assignments

`Headline.CubeSpace` speaks of lists of cells with positions from 0, and its `policy` gets the reports latest first. `YGapBatch.lean` speaks of positions from 1 and of reports oldest first. `stepB` is one assignment of the one in the words of the other (one step more, for the position), `polOf` the
adversary. `bridge`: the runs agree: reports, states, times. `right_of_fine`: the reports are right in the words of `YGapBatch.lean`.
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube.GapSpace

open RangeLIS.PaperText Steps
open RangeLIS.PaperText.Cube.Gap (runL tm runL_length runL_take)
open DynLIS.CubeOuter DirectLIS

variable {γ : Type} {M R : ℕ}

/-- One assignment. -/
def stepB (E : ChainOps γ M R) (ω : Tape (Shared.Scale M) R) (a : ℕ × ℤ) (W : γ) : Steps (γ × ℕ) := do
  tick
  E.step ω W (a.1 - 1, a.2)

/-- The adversary. -/
def polOf (av : List ℕ → ℕ × ℤ) (h : List ℕ) : ℕ × ℤ := ((av h.reverse).1 - 1, (av h.reverse).2)

variable {E : ChainOps γ M R} {ω : Tape (Shared.Scale M) R} {W₀ : γ} {av : List ℕ → ℕ × ℤ}

theorem runL_next (N : ℕ) : let o := E.step ω (runL (stepB E ω) W₀ av N).val.1 (polOf av (runL (stepB E ω) W₀ av N).val.2.reverse)
    (runL (stepB E ω) W₀ av (N+1)).val.1 = o.val.1 ∧ (runL (stepB E ω) W₀ av (N+1)).val.2.reverse = o.val.2 :: (runL (stepB E ω) W₀ av N).val.2.reverse ∧
    (runL (stepB E ω) W₀ av (N+1)).val.2 = (runL (stepB E ω) W₀ av N).val.2 ++ [o.val.2] ∧ tm (stepB E ω) W₀ av N = o.cost + 1 := by
  intro o
  have e : polOf av (runL (stepB E ω) W₀ av N).val.2.reverse = ((av (runL (stepB E ω) W₀ av N).val.2).1 - 1, (av (runL (stepB E ω) W₀ av N).val.2).2) := by rw [polOf, List.reverse_reverse]
  have h : (runL (stepB E ω) W₀ av (N+1)).val = (o.val.1, (runL (stepB E ω) W₀ av N).val.2 ++ [o.val.2]) := by
    rw [runL]; simp only [val_bind, val_pure, stepB]; rw [← e]
  refine ⟨by rw [h], by rw [h, List.reverse_append]; rfl, by rw [h], ?_⟩
  rw [tm, stepB]; simp only [cost_bind, cost_tick]; rw [← e]; exact Nat.add_comm _ _

/-- **The runs agree**, from any assignment `N` on. -/
theorem bridge_from : ∀ (s N : ℕ), let g := (runL (stepB E ω) W₀ av N).val.1; let h := (runL (stepB E ω) W₀ av N).val.2.reverse
    (runL (stepB E ω) W₀ av (N+s)).val.2 = (runL (stepB E ω) W₀ av N).val.2 ++ (play E (polOf av) ω s g h).1 ∧
    ∀ j < s, ∃ c ∈ costs E (polOf av) ω s g h, tm (stepB E ω) W₀ av (N+j) = c + 1
  | 0, N => ⟨(List.append_nil _).symm, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | s+1, N => by
    obtain ⟨e1, e2, e3, e4⟩ := runL_next (E := E) (ω := ω) (W₀ := W₀) (av := av) N
    obtain ⟨h1, h2⟩ := bridge_from s (N+1)
    rw [e1, e2] at h1 h2
    refine ⟨?_, fun j hj => ?_⟩
    · rw [show N + (s + 1) = N + 1 + s by omega, h1, e3, List.append_assoc]; rfl
    · cases j with
      | zero => exact ⟨_, List.mem_cons_self, e4⟩
      | succ j =>
        obtain ⟨c, c1, c2⟩ := h2 j (by omega)
        exact ⟨c, List.mem_cons_of_mem _ c1, by rw [show N + (j + 1) = N + 1 + j by omega]; exact c2⟩

/-- **The runs agree**: reports and times. -/
theorem bridge (s : ℕ) : (runL (stepB E ω) W₀ av s).val.2 = (play E (polOf av) ω s W₀ []).1 ∧ ∀ j < s, ∃ c ∈ costs E (polOf av) ω s W₀ [], tm (stepB E ω) W₀ av j = c + 1 := by
  obtain ⟨h1, h2⟩ := bridge_from (E := E) (ω := ω) (W₀ := W₀) (av := av) s 0
  simp only [Nat.zero_add] at h1 h2
  exact ⟨h1, h2⟩

/-- The state. -/
theorem bridge_state {δ : Type} {E : ChainOps (Space.State δ) M R} {W₀ : Space.State δ} : ∀ s N,
    (Space.reached E (polOf av) ω s (runL (stepB E ω) W₀ av N).val.1 (runL (stepB E ω) W₀ av N).val.2.reverse).1 = (runL (stepB E ω) W₀ av (N+s)).val.1
  | 0, _ => rfl
  | s+1, N => by
    obtain ⟨e1, e2, -, -⟩ := runL_next (E := E) (ω := ω) (W₀ := W₀) (av := av) N
    have := bridge_state (E := E) (W₀ := W₀) s (N+1)
    rw [e1, e2] at this
    rw [show N + (s + 1) = N + 1 + s by omega, ← this]; rfl

/-! ## The arrays -/

/-- The array after `k` assignments. -/
theorem played_arr {n U : ℕ} {A : Arr} (h : IsAdv n U av) (r : List ℕ) : ∀ k, DynLIS.applyOps (toList n A) (DynLIS.Headline.played (polOf av) r k) = toList n (arrAt A av r k)
  | 0 => rfl
  | k+1 => by
    have e : DynLIS.Headline.played (polOf av) r (k+1) = DynLIS.Headline.played (polOf av) r k ++ [polOf av (r.take k).reverse] := by
      rw [DynLIS.Headline.played, List.range_succ, List.map_append]; rfl
    have f : ∀ (a : List (Option ℤ)) (l : List (ℕ × ℤ)) (o : ℕ × ℤ), DynLIS.applyOps a (l ++ [o]) = DynLIS.assign (DynLIS.applyOps a l) o.1 o.2 := fun a l o => by simp only [DynLIS.applyOps, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [e, f, played_arr h r k, arrAt, toList_update (h (r.take k)).1, polOf, List.reverse_reverse]

/-- **The reports are right.** -/
theorem right_of_fine {n U s : ℕ} {A : Arr} (h : IsAdv n U av) (g : ¬ DynLIS.Headline.SomeWrong (toList n A) (polOf av) s (play E (polOf av) ω s W₀ []).1) :
    ∀ m < s, (runL (stepB E ω) W₀ av s).val.2[m]? = some (lisArr n (arrAt A av (runL (stepB E ω) W₀ av s).val.2 (m+1))) := by
  intro m hm
  rw [(bridge s).1]
  have := not_exists.1 g m
  rw [not_and, not_not] at this
  rw [this hm, played_arr h, lis_toList]

/-- The new array of `YGapDefs.lean` as a list of cells. -/
theorem front_list (U : ℕ) (c : List (Option ℤ)) : toList (c.length + 1) (Gap.front U (GapList.arrOf c)) = some (Gap.bot U) :: c.map fun o => some (Gap.fill U o) := by
  refine List.ext_getElem (by simp [toList]) fun i h1 h2 => ?_
  simp only [toList, List.getElem_map, List.getElem_range]
  cases i with
  | zero => rfl
  | succ i =>
    have h3 : i < c.length := by rw [length_toList] at h1; omega
    rw [List.getElem_cons_succ, List.getElem_map, Gap.front, if_neg (by omega), Nat.add_sub_cancel, GapList.arrOf, if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel, List.getElem?_eq_getElem h3]; rfl

/-- Its values are at most `U + 1`. -/
theorem front_list_small {U : ℕ} {c : List (Option ℤ)} (h : ∀ v, some v ∈ c → |v| ≤ U) : ∀ y, some y ∈ (some (Gap.bot U) :: c.map fun o => some (Gap.fill U o)) → |y| ≤ ((U + 1 : ℕ) : ℤ) := by
  intro y hy
  rcases List.mem_cons.1 hy with e | e
  · rw [Option.some.inj e]; exact Gap.fill_small (o := none) fun _ h => nomatch h
  · obtain ⟨o, ho, e⟩ := List.mem_map.1 e
    rw [← Option.some.inj e]; exact Gap.fill_small fun v hv => h v (hv ▸ ho)

theorem polOf_small {n U : ℕ} (h : IsAdv n U av) (r : List ℕ) : |(polOf av r).2| ≤ U := (h r.reverse).2.2

end RangeLIS.PaperText.Cube.GapSpace
