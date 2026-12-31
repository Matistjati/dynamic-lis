module

public import RangeLIS.Corridor.ValScreenGo

/-!
# How many spans and how many undecided boxes the screening has

`Few n U tst`: the test leaves at most `U` boxes of every list of at most `2 U + 1` ordered good boxes undecided. Then
* `spansAt_le`: every depth after the first one has at most `2 U` spans (`spansAt tst A i L` is what `screenGo` tests at depth `i`);
* `screenWith_undecided`: the final answer has at most `2 U` undecided boxes.

For the second bound: at every depth all spans have `m` or `m + 1` boxes for one `m`, and the next depth has `m / 2` or `m / 2 + 1`. So
single boxes occur at most at the depth with `m = 1` and at the next one, and a box can only stay undecided as a single box.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V8

open Steps

/-- The number of undecided answers. -/
def undecided (l : List (Option ℤ)) : ℕ := (l.filter Option.isNone).length

/-- On ordered good boxes, at most `2 U + 1` (more never occur): one answer for every box, and at most `U` of them undecided. -/
def Few (n U : ℕ) (tst : List Box → Steps (List (Option ℤ))) : Prop :=
  ∀ hs, Batch n hs → hs.length ≤ 2 * U + 1 → (tst hs).val.length = hs.length ∧ undecided (tst hs).val ≤ U

variable {n U : ℕ} {tst : List Box → Steps (List (Option ℤ))} {qs : List Box}

/-! ### One depth -/

/-- The single boxes that stay undecided. -/
def lost (sv : List ((ℕ × ℕ) × Option ℤ)) : List ℕ :=
  (sv.filter fun t => t.2.isNone && decide (t.1.1 = t.1.2)).map fun t => t.1.1

/-- Every undecided span is lost or makes two new ones, or neither. -/
theorem lost_add_halves (sv : List ((ℕ × ℕ) × Option ℤ)) :
    2 * (lost sv).length + (halves sv).val.length ≤ 2 * undecided (sv.map Prod.snd) := by
  rw [val_halves]
  unfold lost undecided
  induction sv with
  | nil => simp
  | cons t l ih =>
    obtain ⟨s, v⟩ := t
    cases v with
    | some c => simpa [halvesOf] using ih
    | none =>
      rcases lt_trichotomy s.1 s.2 with h | h | h
      · simp [halvesOf, h, h.ne] at ih ⊢; omega
      · simp [halvesOf, h] at ih ⊢; omega
      · simp [halvesOf, h.ne', h.not_gt] at ih ⊢; omega

theorem halves_size {sv : List ((ℕ × ℕ) × Option ℤ)} {m : ℕ}
    (h : ∀ t ∈ sv, t.1.2 + 1 = t.1.1 + m ∨ t.1.2 + 1 = t.1.1 + m + 1) :
    ∀ s ∈ (halves sv).val, s.2 + 1 = s.1 + m / 2 ∨ s.2 + 1 = s.1 + m / 2 + 1 := by
  intro s hs
  rw [val_halves] at hs
  obtain ⟨t, ht, hs⟩ := List.mem_flatMap.1 hs
  have h1 := h t ht
  have e : spanMid t.1 = (t.1.1 + t.1.2) / 2 := rfl
  unfold halvesOf at hs
  split_ifs at hs with h2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> dsimp only <;> omega
  · simp at hs

theorem halves_single {sv : List ((ℕ × ℕ) × Option ℤ)} (h : ∀ t ∈ sv, t.1.1 = t.1.2) : (halves sv).val = [] := by
  rw [val_halves, List.flatMap_eq_nil_iff]
  intro t ht
  have := h t ht
  exact ite_eq_right (by omega)

theorem lost_nil {sv : List ((ℕ × ℕ) × Option ℤ)} (h : ∀ t ∈ sv, t.1.1 ≠ t.1.2) : lost sv = [] := by
  unfold lost
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro t ht
  simp [h t ht]

/-- A box that is open after a depth was open before; it is lost, or in a new span, or it was in no span. -/
theorem open_after (sv : List ((ℕ × ℕ) × Option ℤ)) (ans : Array (Option ℤ)) {j : ℕ} (hj : j < ans.size)
    (h : (writeSpans sv ans).val.getD j none = none) : ans.getD j none = none ∧
      (j ∈ lost sv ∨ (∃ s ∈ (halves sv).val, s.1 ≤ j ∧ j ≤ s.2) ∨ ∀ s ∈ sv.map Prod.fst, ¬ (s.1 ≤ j ∧ j ≤ s.2)) := by
  obtain ⟨h1, h2⟩ := ((writeSpans_spec sv ans).2 j hj).2 h
  refine ⟨h1, ?_⟩
  by_cases hc : ∀ s ∈ sv.map Prod.fst, ¬ (s.1 ≤ j ∧ j ≤ s.2)
  · exact Or.inr (Or.inr hc)
  push Not at hc
  obtain ⟨s, hs, i1, i2⟩ := hc
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  have hn := h2 t ht i1 i2
  rcases (i1.trans i2).eq_or_lt with he | hlt
  · refine Or.inl (List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, by simp [hn, he]⟩, by omega⟩)
  · refine Or.inr (Or.inl ?_)
    rw [val_halves]
    have e : halvesOf t = [(t.1.1, spanMid t.1), (spanMid t.1 + 1, t.1.2)] := ite_eq_left ⟨by simp [hn], hlt⟩
    rcases Nat.lt_or_ge (spanMid t.1) j with h3 | h3
    · exact ⟨(spanMid t.1 + 1, t.1.2), List.mem_flatMap.2 ⟨t, ht, by simp [e]⟩, h3, i2⟩
    · exact ⟨(t.1.1, spanMid t.1), List.mem_flatMap.2 ⟨t, ht, by simp [e]⟩, i1, h3⟩

theorem screenGo_nil (A : Array Box) (ans : Array (Option ℤ)) : ∀ fuel, (screenGo tst A fuel [] ans).val = ans
  | 0 => rfl
  | fuel + 1 => by rw [screenGo_succ]; simp

/-! ### All depths -/

/-- `lo` lists all boxes in `L` that are open at the end; a box outside `L` keeps its answer. -/
def OpenIn (N : ℕ) (L : List (ℕ × ℕ)) (ans res : Array (Option ℤ)) (lo : List ℕ) : Prop :=
  ∀ j < N, res.getD j none = none → ans.getD j none = none ∧ (j ∈ lo ∨ ∀ s ∈ L, ¬ (s.1 ≤ j ∧ j ≤ s.2))

/-- One depth, and then the rest. -/
theorem open_step (hU : Few n U tst) (hq : Batch n qs) {L : List (ℕ × ℕ)} {ans : Array (Option ℤ)} (hL : SpansOK qs.length L) (hN : L.length ≤ 2 * U + 1)
    (hs : ans.size = qs.length) (hne : L ≠ []) {fuel : ℕ} {lo : List ℕ}
    (h : OpenIn qs.length (halves (answered tst qs.toArray L)).val (writeSpans (answered tst qs.toArray L) ans).val
      (screenGo tst qs.toArray fuel (halves (answered tst qs.toArray L)).val (writeSpans (answered tst qs.toArray L) ans).val).val lo) :
    OpenIn qs.length L ans (screenGo tst qs.toArray (fuel + 1) L ans).val (lost (answered tst qs.toArray L) ++ lo) := by
  intro j hj hn
  rw [screenGo_succ, ite_eq_right hne] at hn
  obtain ⟨h1, h2⟩ := h j hj hn
  obtain ⟨h3, h4⟩ := open_after _ ans (hs.symm ▸ hj) h1
  rw [answered_fst (hU _ (hq.hull hL) (by simpa using hN)).1] at h4
  refine ⟨h3, ?_⟩
  rcases h4 with h4 | ⟨s, hs, h4⟩ | h4
  · exact Or.inl (List.mem_append_left _ h4)
  · rcases h2 with h2 | h2
    · exact Or.inl (List.mem_append_right _ h2)
    · exact absurd h4 (h2 s hs)
  · exact Or.inr h4

theorem lost_le (hU : Few n U tst) (hq : Batch n qs) {L : List (ℕ × ℕ)} (hL : SpansOK qs.length L) (hN : L.length ≤ 2 * U + 1) :
    2 * (lost (answered tst qs.toArray L)).length + (halves (answered tst qs.toArray L)).val.length ≤ 2 * U := by
  obtain ⟨h1, h2⟩ := hU _ (hq.hull hL) (by simpa using hN)
  have h3 := lost_add_halves (answered tst qs.toArray L)
  rw [answered_snd h1] at h3
  omega

theorem mem_answered (hU : Few n U tst) (hq : Batch n qs) {L : List (ℕ × ℕ)} (hL : SpansOK qs.length L) (hN : L.length ≤ 2 * U + 1)
    {t : (ℕ × ℕ) × Option ℤ} (h : t ∈ answered tst qs.toArray L) : t.1 ∈ L := by
  rw [← answered_fst (hU _ (hq.hull hL) (by simpa using hN)).1]; exact List.mem_map_of_mem h

/-- Only single boxes: one more depth. -/
theorem screenGo_single (hU : Few n U tst) (hq : Batch n qs) (fuel : ℕ) {L : List (ℕ × ℕ)} {ans : Array (Option ℤ)}
    (hL : SpansOK qs.length L) (hN : L.length ≤ 2 * U + 1) (hs : ans.size = qs.length) (h1 : ∀ s ∈ L, s.1 = s.2) :
    ∃ lo : List ℕ, lo.length ≤ U ∧ OpenIn qs.length L ans (screenGo tst qs.toArray (fuel + 1) L ans).val lo := by
  by_cases hne : L = []
  · subst hne
    exact ⟨[], Nat.zero_le _, fun j _ h => ⟨by rwa [screenGo_nil] at h, Or.inr (by simp)⟩⟩
  refine ⟨lost (answered tst qs.toArray L) ++ [], ?_, open_step hU hq hL hN hs hne fun j _ h => ⟨?_, Or.inr ?_⟩⟩
  · have := lost_le hU hq hL hN
    simp only [List.append_nil]; omega
  · rwa [halves_single fun t ht => h1 _ (mem_answered hU hq hL hN ht), screenGo_nil] at h
  · rw [halves_single fun t ht => h1 _ (mem_answered hU hq hL hN ht)]; simp

theorem size_after (sv : List ((ℕ × ℕ) × Option ℤ)) {ans : Array (Option ℤ)} {N : ℕ} (h : ans.size = N) :
    (writeSpans sv ans).val.size = N := (writeSpans_spec sv ans).1.trans h

/-- Spans of one or two boxes: two more depths. -/
theorem screenGo_two (hU : Few n U tst) (hq : Batch n qs) (fuel : ℕ) {L : List (ℕ × ℕ)} {ans : Array (Option ℤ)}
    (hL : SpansOK qs.length L) (hN : L.length ≤ 2 * U + 1) (hs : ans.size = qs.length) (h1 : ∀ s ∈ L, s.2 + 1 = s.1 + 1 ∨ s.2 + 1 = s.1 + 1 + 1) :
    ∃ lo : List ℕ, lo.length ≤ 2 * U ∧ OpenIn qs.length L ans (screenGo tst qs.toArray (fuel + 2) L ans).val lo := by
  by_cases hne : L = []
  · subst hne
    exact ⟨[], Nat.zero_le _, fun j _ h => ⟨by rwa [screenGo_nil] at h, Or.inr (by simp)⟩⟩
  have e := answered_fst (hU _ (hq.hull hL) (by simpa using hN)).1
  have hn : SpansOK qs.length (halves (answered tst qs.toArray L)).val := SpansOK.next (e.symm ▸ hL)
  obtain ⟨lo, h2, h3⟩ := screenGo_single hU hq fuel hn (by have := lost_le hU hq hL hN; omega) (size_after _ hs) fun s hs => by
    have h4 := halves_size (fun t ht => h1 _ (mem_answered hU hq hL hN ht)) s hs
    have h5 := (hn.1 s hs).1
    omega
  refine ⟨_, ?_, open_step hU hq hL hN hs hne h3⟩
  have := lost_le hU hq hL hN
  rw [List.length_append]; omega

/-- All spans have `m` or `m + 1` boxes, and the fuel is enough: at most `2 U` boxes stay open. -/
theorem screenGo_open (hU : Few n U tst) (hq : Batch n qs) : ∀ (f m : ℕ) (L : List (ℕ × ℕ)) (ans : Array (Option ℤ)),
    1 ≤ m → m + 1 ≤ 2 ^ (f + 1) → SpansOK qs.length L → L.length ≤ 2 * U + 1 → (∀ s ∈ L, s.2 + 1 = s.1 + m ∨ s.2 + 1 = s.1 + m + 1) →
    ans.size = qs.length →
    ∃ lo : List ℕ, lo.length ≤ 2 * U ∧ OpenIn qs.length L ans (screenGo tst qs.toArray (f + 2) L ans).val lo := by
  intro f
  induction f with
  | zero =>
    intro m L ans hm hf hL hN hz hs
    obtain rfl : m = 1 := by simp at hf; omega
    exact screenGo_two hU hq 0 hL hN hs hz
  | succ f ih =>
    intro m L ans hm hf hL hN hz hs
    obtain rfl | hm2 : m = 1 ∨ 2 ≤ m := by omega
    · exact screenGo_two hU hq (f + 1) hL hN hs hz
    by_cases hne : L = []
    · subst hne
      exact ⟨[], Nat.zero_le _, fun j _ h => ⟨by rwa [screenGo_nil] at h, Or.inr (by simp)⟩⟩
    have e := answered_fst (hU _ (hq.hull hL) (by simpa using hN)).1
    obtain ⟨lo, h2, h3⟩ := ih (m / 2) (halves (answered tst qs.toArray L)).val _ (by omega) (by rw [pow_succ] at hf; omega)
      (SpansOK.next (e.symm ▸ hL)) (by have := lost_le hU hq hL hN; omega) (halves_size fun t ht => hz _ (mem_answered hU hq hL hN ht)) (size_after _ hs)
    refine ⟨_, ?_, open_step hU hq hL hN hs hne h3⟩
    rw [lost_nil fun t ht => ?_]
    · exact h2
    · have := hz _ (mem_answered hU hq hL hN ht)
      omega

/-- **The final answer has at most `2 U` undecided boxes.** -/
theorem screenWith_undecided (hU : Few n U tst) (hq : Batch n qs) {d : ℕ} (hd : d ≠ 0) :
    undecided (screenWith tst d qs).val ≤ 2 * U := by
  rw [screenWith_val tst hd]
  rcases Nat.eq_zero_or_pos qs.length with h0 | h0
  · simp [h0, undecided]
  obtain ⟨lo, h1, h2⟩ := screenGo_open hU hq (Nat.log 2 qs.length) qs.length [(0, qs.length - 1)] (List.replicate qs.length none).toArray
    h0 (Nat.lt_pow_succ_log_self Nat.one_lt_two _) (spansOK_start h0) (by simp) (by simp; omega) (by simp)
  refine le_trans ?_ h1
  rw [undecided, List.filter_map, List.length_map]
  refine (List.subperm_of_subset (List.nodup_range.filter _) fun j hj => ?_).length_le
  obtain ⟨h3, h4⟩ := List.mem_filter.1 hj
  have h3 := List.mem_range.1 h3
  refine (h2 j h3 (Option.isNone_iff_eq_none.1 h4)).2.resolve_right fun h => h _ List.mem_cons_self ?_
  dsimp only; omega

/-- A block without edits has no undecided box. -/
theorem screenWith_zero (qs : List Box) : (screenWith tst 0 qs).val = qs.map fun _ => some 0 := by simp [screenWith]

/-! ### The depths -/

/-- The spans that `screenGo` tests at depth `i`, from the spans `L`. -/
def spansAt (tst : List Box → Steps (List (Option ℤ))) (A : Array Box) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, L => L
  | i + 1, L => spansAt tst A i (halves (answered tst A L)).val

theorem spansAt_succ (A : Array Box) : ∀ (i : ℕ) (L : List (ℕ × ℕ)),
    spansAt tst A (i + 1) L = (halves (answered tst A (spansAt tst A i L))).val
  | 0, _ => rfl
  | i + 1, L => spansAt_succ A i (halves (answered tst A L)).val

/-- At every depth the spans are as they should be, so their hulls are ordered good boxes (`Batch.hull`), and no more than `2 U + 1`. -/
theorem spansAt_ok (hU : Few n U tst) (hq : Batch n qs) {L : List (ℕ × ℕ)} (hL : SpansOK qs.length L) (hN : L.length ≤ 2 * U + 1) :
    ∀ i, SpansOK qs.length (spansAt tst qs.toArray i L) ∧ (spansAt tst qs.toArray i L).length ≤ 2 * U + 1
  | 0 => ⟨hL, hN⟩
  | i + 1 => by
    rw [spansAt_succ]
    obtain ⟨h, h'⟩ := spansAt_ok hU hq hL hN i
    exact ⟨SpansOK.next ((answered_fst (hU _ (hq.hull h) (by simpa using h')).1).symm ▸ h), by have := lost_le hU hq h h'; omega⟩

/-- **Every depth after the first one has at most `2 U` spans.** -/
theorem spansAt_le (hU : Few n U tst) (hq : Batch n qs) {L : List (ℕ × ℕ)} (hL : SpansOK qs.length L) (hN : L.length ≤ 2 * U + 1)
    {i : ℕ} (hi : 1 ≤ i) : (spansAt tst qs.toArray i L).length ≤ 2 * U := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [spansAt_succ]
  obtain ⟨h, h'⟩ := spansAt_ok hU hq hL hN i
  have := lost_le hU hq h h'
  omega

end RangeLIS.Corridor.Alg.V8
