module

public import RangeLIS.Corridor.AlgDefsPaths
public import RangeLIS.Corridor.PathsBisect
public import RangeLIS.SqrtAlgBal

/-!
# The list passes of the bisection, and how many midpoints it solves

`nextSpans` is `spanNext` of `Paths*.lean` on every span; `writeMids` makes every midpoint solved; `cellsA` reads the array. `spansAt N d`: the
open spans at depth `d` of a list of `N` asks.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V3

open Steps

/-- The two definitions of the midpoint are the same. -/
theorem spanMid_eq : Alg.spanMid = Corridor.spanMid := rfl

/-! ### Passes -/

theorem nextSpans_val (L : List (ℕ × ℕ)) : (nextSpans L).val = L.flatMap spanNext := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    simp only [nextSpans, val_bind, val_pure, ih, List.flatMap_cons, spanNext, spanMid_eq]
    split_ifs <;> simp

theorem cellsA_val {α : Type} (a : Array α) (x : α) (i : ℕ) (acc : List α) :
    (cellsA a x i acc).val = (List.range i).map (fun j => a.getD j x) ++ acc := by
  induction i generalizing acc with
  | zero => simp [cellsA]
  | succ i ih => simp [cellsA, ih, List.range_succ]

theorem getD_set {α : Type} (a : Array α) (i j : ℕ) (p x : α) (h : i < a.size) :
    (a.setIfInBounds i p).getD j x = if j = i then p else a.getD j x := by
  by_cases h1 : j = i
  · subst h1; simp [Array.getD_eq_getD_getElem?, h]
  · simp [Array.getD_eq_getD_getElem?, h1, Array.getElem?_setIfInBounds_ne (Ne.symm h1)]

/-- Writing the midpoints: what holds for the solved cells and for the new paths holds afterwards for both. -/
theorem writeMids_val {R : ℕ → Path → Prop} : ∀ (L : List (ℕ × ℕ)) (ps : List Path) (res : Array Path) (solved : ℕ → Prop),
    List.Forall₂ (fun s p => R (Corridor.spanMid s) p) L ps → (∀ s ∈ L, Corridor.spanMid s < res.size) →
    (∀ i, solved i → R i (res.getD i default)) →
    (writeMids L ps res).val.size = res.size ∧
      ∀ i, (solved i ∨ ∃ s ∈ L, i = Corridor.spanMid s) → R i ((writeMids L ps res).val.getD i default)
  | [], _, res, solved, h, _, hs => by
    cases h
    exact ⟨rfl, fun i hi => hs i (by simpa using hi)⟩
  | s :: L, _, res, solved, h, hL, hs => by
    obtain _ | ⟨h1, h2⟩ := h
    rename_i p ps
    have hm := hL s (by simp)
    have key := writeMids_val L ps (res.setIfInBounds (Corridor.spanMid s) p) (fun i => solved i ∨ i = Corridor.spanMid s) h2
      (fun s' hs' => by simpa using hL s' (by simp [hs'])) (fun i hi => by
        rw [getD_set _ _ _ _ _ hm]
        split_ifs with h3
        · exact h3 ▸ h1
        · exact hs i (hi.resolve_right h3))
    have e : (writeMids (s :: L) (p :: ps) res).val = (writeMids L ps (res.setIfInBounds (Corridor.spanMid s) p)).val := rfl
    rw [e]
    refine ⟨by simpa using key.1, fun i hi => key.2 i ?_⟩
    rcases hi with hi | ⟨s', hs', hi⟩
    · exact Or.inl (Or.inl hi)
    · rcases List.mem_cons.mp hs' with rfl | hs'
      · exact Or.inl (Or.inr hi)
      · exact Or.inr ⟨s', hs', hi⟩

/-! ### Counting -/

/-- The number of requests in the spans. -/
def total (L : List (ℕ × ℕ)) : ℕ := (L.map fun s => s.2 + 1 - s.1).sum

theorem total_append (L L' : List (ℕ × ℕ)) : total (L ++ L') = total L + total L' := by simp [total]

theorem total_spanNext {s : ℕ × ℕ} (h : s.1 ≤ s.2) : total (spanNext s) + 1 = s.2 + 1 - s.1 := by
  have hm := spanMid_mem h
  unfold spanNext
  split_ifs <;> simp [total] <;> omega

/-- A depth solves one request of every span. -/
theorem total_next (L : List (ℕ × ℕ)) (h : ∀ s ∈ L, s.1 ≤ s.2) : total (L.flatMap spanNext) + L.length = total L := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    have h1 := total_spanNext (h s (by simp))
    have h2 := ih fun s' hs' => h s' (by simp [hs'])
    have h3 : total (s :: L) = (s.2 + 1 - s.1) + total L := by simp [total]
    rw [List.flatMap_cons, total_append, List.length_cons, h3]
    omega

theorem length_le_total (L : List (ℕ × ℕ)) (h : ∀ s ∈ L, s.1 ≤ s.2) : L.length ≤ total L := by
  have := total_next L h
  omega

variable {N : ℕ}

theorem gapSpans_start (hN : 1 ≤ N) : GapSpans N [(0, N - 1)] := by
  refine ⟨fun s hs => ?_, by simp⟩
  rw [List.mem_singleton.mp hs]
  simp only
  omega

end RangeLIS.Corridor.Alg.V3
