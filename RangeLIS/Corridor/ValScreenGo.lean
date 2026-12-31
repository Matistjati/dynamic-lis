module

public import RangeLIS.Corridor.AlgSpec
public import RangeLIS.SqrtAlgBal

/-!
# Screening a batch by its hulls, correctness

`screenGo` for any test `tst` on ordered boxes. A span `(i, j)` stands for the boxes `i, …, j` of the batch; its hull is a good box, hulls
of consecutive spans are ordered, and a constant on a hull is a constant on every box in it.

* `val_zipL`, `val_cellsA`, `val_halves`, `writeSpan_spec`, `writeSpans_spec`: the passes as pure functions.
* `SpansOK`, `SpansOK.next`, `Batch.hull`: the invariant of the spans, and what it gives for the hulls.
* `screenGo_right`, `screenWith_right`: if `tst` is right on ordered good boxes, so is `screenWith tst`.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V8

open Steps

variable {α β : Type}

/-! ### Passes -/

theorem val_zipL : ∀ (l : List α) (l' : List β), (zipL l l').val = l.zip l'
  | [], _ => by simp [zipL]
  | _ :: _, [] => by simp [zipL]
  | x :: l, y :: l' => by simp [zipL, val_zipL l l']

theorem val_cellsA (a : Array α) (x : α) : ∀ (i : ℕ) (acc : List α),
    (cellsA a x i acc).val = (List.range i).map (fun j => a.getD j x) ++ acc
  | 0, acc => by simp [cellsA]
  | i + 1, acc => by simp [cellsA, val_cellsA a x i, List.range_succ]

theorem getD_set (a : Array α) (i j : ℕ) (x d : α) :
    (a.setIfInBounds i x).getD j d = if i = j ∧ j < a.size then x else a.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h
    by_cases h' : i < a.size
    · simp [h']
    · simp [h']
  · simp [h]

theorem writeSpan_spec (x d : α) : ∀ (cnt i : ℕ) (a : Array α), (writeSpan x cnt i a).val.size = a.size ∧
    ∀ j, (writeSpan x cnt i a).val.getD j d = if i ≤ j ∧ j < i + cnt ∧ j < a.size then x else a.getD j d
  | 0, i, a => by
    refine ⟨rfl, fun j => ?_⟩
    rw [ite_eq_right (by omega)]; rfl
  | cnt + 1, i, a => by
    obtain ⟨h1, h2⟩ := writeSpan_spec x d cnt (i + 1) (a.setIfInBounds i x)
    simp only [writeSpan, val_bind, val_writeA]
    refine ⟨by rw [h1, Array.size_setIfInBounds], fun j => ?_⟩
    rw [h2, getD_set, Array.size_setIfInBounds]
    split_ifs <;> first | rfl | omega

/-- After writing, a cell has its old content or the answer of a span that covers it; an open cell was open before and all spans that
cover it are undecided. -/
theorem writeSpans_spec : ∀ (sv : List ((ℕ × ℕ) × Option ℤ)) (a : Array (Option ℤ)), (writeSpans sv a).val.size = a.size ∧
    ∀ j < a.size,
      (∀ c, (writeSpans sv a).val.getD j none = some c →
        a.getD j none = some c ∨ ∃ t ∈ sv, (t.1.1 ≤ j ∧ j ≤ t.1.2) ∧ t.2 = some c) ∧
      ((writeSpans sv a).val.getD j none = none →
        a.getD j none = none ∧ ∀ t ∈ sv, t.1.1 ≤ j → j ≤ t.1.2 → t.2 = none)
  | [], a => ⟨rfl, fun j _ => ⟨fun c h => Or.inl h, fun h => ⟨h, by simp⟩⟩⟩
  | (s, some c0) :: l, a => by
    obtain ⟨g1, g2⟩ := writeSpan_spec (some c0) none (s.2 + 1 - s.1) s.1 a
    obtain ⟨h1, h2⟩ := writeSpans_spec l (writeSpan (some c0) (s.2 + 1 - s.1) s.1 a).val
    simp only [writeSpans, val_bind]
    refine ⟨h1.trans g1, fun j hj => ?_⟩
    obtain ⟨h3, h4⟩ := h2 j (g1.symm ▸ hj)
    rw [g2] at h3 h4
    refine ⟨fun c hc => ?_, fun hc => ?_⟩
    · rcases h3 c hc with h | ⟨t, ht, h, h'⟩
      · by_cases hs : s.1 ≤ j ∧ j < s.1 + (s.2 + 1 - s.1) ∧ j < a.size
        · rw [ite_eq_left hs] at h
          exact Or.inr ⟨(s, some c0), List.mem_cons_self, by dsimp only; omega, h⟩
        · rw [ite_eq_right hs] at h
          exact Or.inl h
      · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, h, h'⟩
    · obtain ⟨h, h'⟩ := h4 hc
      by_cases hs : s.1 ≤ j ∧ j < s.1 + (s.2 + 1 - s.1) ∧ j < a.size
      · rw [ite_eq_left hs] at h; cases h
      rw [ite_eq_right hs] at h
      refine ⟨h, fun t ht i1 i2 => ?_⟩
      rcases List.mem_cons.1 ht with rfl | ht
      · dsimp only at i1 i2; omega
      · exact h' t ht i1 i2
  | (s, none) :: l, a => by
    obtain ⟨h1, h2⟩ := writeSpans_spec l a
    simp only [writeSpans, val_bind]
    refine ⟨h1, fun j hj => ⟨fun c hc => ?_, fun hc => ?_⟩⟩
    · rcases (h2 j hj).1 c hc with h | ⟨t, ht, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, h⟩
    · obtain ⟨h, h'⟩ := (h2 j hj).2 hc
      refine ⟨h, fun t ht i1 i2 => ?_⟩
      rcases List.mem_cons.1 ht with rfl | ht
      · rfl
      · exact h' t ht i1 i2

/-! ### Spans -/

/-- The spans of one depth: not empty, inside the batch, from left to right. -/
def SpansOK (N : ℕ) (L : List (ℕ × ℕ)) : Prop := (∀ s ∈ L, s.1 ≤ s.2 ∧ s.2 < N) ∧ L.Pairwise fun s s' => s.2 < s'.1

/-- The halves of one span. -/
def halvesOf (t : (ℕ × ℕ) × Option ℤ) : List (ℕ × ℕ) :=
  if t.2.isNone = true ∧ t.1.1 < t.1.2 then [(t.1.1, spanMid t.1), (spanMid t.1 + 1, t.1.2)] else []

theorem val_halves : ∀ sv : List ((ℕ × ℕ) × Option ℤ), (halves sv).val = sv.flatMap halvesOf
  | [] => rfl
  | (s, v) :: l => by
    simp only [halves, val_bind, val_pure, val_halves l, List.flatMap_cons, halvesOf]
    split_ifs <;> rfl

theorem mem_halvesOf {t : (ℕ × ℕ) × Option ℤ} {s : ℕ × ℕ} (h : s ∈ halvesOf t) :
    t.2 = none ∧ t.1.1 ≤ s.1 ∧ s.1 ≤ s.2 ∧ s.2 ≤ t.1.2 := by
  unfold halvesOf at h
  split_ifs at h with h1
  · have e : spanMid t.1 = (t.1.1 + t.1.2) / 2 := rfl
    refine ⟨Option.isNone_iff_eq_none.1 h1.1, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> dsimp only <;> omega
  · simp at h

theorem SpansOK.next {N : ℕ} {sv : List ((ℕ × ℕ) × Option ℤ)} (h : SpansOK N (sv.map Prod.fst)) : SpansOK N (halves sv).val := by
  rw [val_halves]
  refine ⟨fun s hs => ?_, ?_⟩
  · obtain ⟨t, ht, hs⟩ := List.mem_flatMap.1 hs
    have h1 := mem_halvesOf hs
    have h2 := h.1 t.1 (List.mem_map_of_mem ht)
    omega
  · rw [List.pairwise_flatMap]
    refine ⟨fun t _ => ?_, ?_⟩
    · unfold halvesOf
      split_ifs <;> simp
    · refine (List.pairwise_map.1 h.2).imp fun {t t'} htt s hs s' hs' => ?_
      have h1 := mem_halvesOf hs
      have h2 := mem_halvesOf hs'
      omega

/-! ### Hulls -/

/-- What `screen` is given: good boxes on the grid, from left to right. -/
def Batch (n : ℕ) (qs : List Box) : Prop := (∀ q ∈ qs, q.Good ∧ q.z1 ≤ n) ∧ qs.Pairwise Box.Before

/-- The box number `i`. -/
def boxAt (qs : List Box) (i : ℕ) : Box := qs.toArray.getD i ⟨0, 0, 0, 0⟩

theorem boxAt_eq {qs : List Box} {i : ℕ} (h : i < qs.length) : boxAt qs i = qs[i] := by
  simp [boxAt, Array.getD_eq_getD_getElem?, h]

theorem Batch.good {n : ℕ} {qs : List Box} (h : Batch n qs) {i : ℕ} (hi : i < qs.length) :
    (boxAt qs i).Good ∧ (boxAt qs i).z1 ≤ n := by
  rw [boxAt_eq hi]; exact h.1 _ (List.getElem_mem hi)

theorem Batch.before {n : ℕ} {qs : List Box} (h : Batch n qs) {i j : ℕ} (hij : i < j) (hj : j < qs.length) :
    (boxAt qs i).Before (boxAt qs j) := by
  rw [boxAt_eq hj, boxAt_eq (hij.trans hj)]; exact List.pairwise_iff_getElem.1 h.2 i j _ _ hij

/-- All four ends of the boxes are nondecreasing. -/
theorem Batch.mono {n : ℕ} {qs : List Box} (h : Batch n qs) {i j : ℕ} (hij : i ≤ j) (hj : j < qs.length) :
    (boxAt qs i).x0 ≤ (boxAt qs j).x0 ∧ (boxAt qs i).x1 ≤ (boxAt qs j).x1 ∧ (boxAt qs i).z0 ≤ (boxAt qs j).z0 ∧
      (boxAt qs i).z1 ≤ (boxAt qs j).z1 := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  · have h1 := h.before hlt hj
    have h2 := (h.good (hlt.trans hj)).1
    have h3 := (h.good hj).1
    unfold Box.Before at h1
    unfold Box.Good at h2 h3
    omega

theorem Batch.hull {n : ℕ} {qs : List Box} (h : Batch n qs) {L : List (ℕ × ℕ)} (hL : SpansOK qs.length L) :
    Batch n (L.map (hullOf qs.toArray)) := by
  refine ⟨fun q hq => ?_, List.pairwise_map.2 (hL.2.imp_of_mem fun {s s'} hs hs' hlt => ?_)⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hq
    obtain ⟨h1, h2⟩ := hL.1 s hs
    have m := h.mono h1 h2
    have g := h.good h2
    have g' := h.good (h1.trans_lt h2)
    change ((boxAt qs s.1).x0 ≤ (boxAt qs s.2).x1 ∧ (boxAt qs s.1).z0 ≤ (boxAt qs s.2).z1 ∧ (boxAt qs s.1).x0 ≤ (boxAt qs s.1).z0 ∧
      (boxAt qs s.2).x1 ≤ (boxAt qs s.2).z1) ∧ (boxAt qs s.2).z1 ≤ n
    unfold Box.Good at g g'
    omega
  · have h2 := hL.1 s' hs'
    exact h.before hlt (h2.1.trans_lt h2.2)

theorem Batch.const {n : ℕ} {qs : List Box} (h : Batch n qs) {s : ℕ × ℕ} (hs : s.2 < qs.length) {i : ℕ} (h1 : s.1 ≤ i) (h2 : i ≤ s.2)
    {D : ℕ → ℕ → ℤ} {c : ℤ} (hc : Const D (hullOf qs.toArray s) c) : Const D (boxAt qs i) c := by
  have m1 := h.mono h1 (h2.trans_lt hs)
  have m2 := h.mono h2 hs
  exact fun x z i1 i2 i3 i4 => hc x z (m1.1.trans i1) (i2.trans m2.2.1) (m1.2.2.1.trans i3) (i4.trans m2.2.2.2)

/-! ### The bisection -/

/-- The test answers every list of ordered good boxes, and its answers are constants of `D`. -/
def Right (D : ℕ → ℕ → ℤ) (n : ℕ) (tst : List Box → Steps (List (Option ℤ))) : Prop :=
  ∀ hs, Batch n hs → List.Forall₂ (fun q o => ∀ c, o = some c → Const D q c) hs (tst hs).val

/-- The spans of a depth with their answers. -/
def answered (tst : List Box → Steps (List (Option ℤ))) (A : Array Box) (L : List (ℕ × ℕ)) : List ((ℕ × ℕ) × Option ℤ) :=
  L.zip (tst (L.map (hullOf A))).val

theorem screenGo_succ (tst : List Box → Steps (List (Option ℤ))) (A : Array Box) (fuel : ℕ) (L : List (ℕ × ℕ))
    (ans : Array (Option ℤ)) : (screenGo tst A (fuel + 1) L ans).val =
      if L = [] then ans
      else (screenGo tst A fuel (halves (answered tst A L)).val (writeSpans (answered tst A L) ans).val).val := by
  simp only [screenGo, val_bind, val_ite, val_pure, val_mapL, val_zipL, List.isEmpty_iff]; rfl

theorem answered_fst {tst : List Box → Steps (List (Option ℤ))} {A : Array Box} {L : List (ℕ × ℕ)}
    (h : (tst (L.map (hullOf A))).val.length = (L.map (hullOf A)).length) : (answered tst A L).map Prod.fst = L :=
  List.map_fst_zip (by simpa using h.ge)

theorem answered_snd {tst : List Box → Steps (List (Option ℤ))} {A : Array Box} {L : List (ℕ × ℕ)}
    (h : (tst (L.map (hullOf A))).val.length = (L.map (hullOf A)).length) :
    (answered tst A L).map Prod.snd = (tst (L.map (hullOf A))).val :=
  List.map_snd_zip (by simpa using h.le)

theorem screenGo_right {D : ℕ → ℕ → ℤ} {n : ℕ} {tst : List Box → Steps (List (Option ℤ))} (ht : Right D n tst) {qs : List Box}
    (hq : Batch n qs) : ∀ (fuel : ℕ) (L : List (ℕ × ℕ)) (ans : Array (Option ℤ)), SpansOK qs.length L → ans.size = qs.length →
    (∀ j < qs.length, ∀ c, ans.getD j none = some c → Const D (boxAt qs j) c) →
    (screenGo tst qs.toArray fuel L ans).val.size = qs.length ∧
      ∀ j < qs.length, ∀ c, (screenGo tst qs.toArray fuel L ans).val.getD j none = some c → Const D (boxAt qs j) c
  | 0, L, ans, _, h2, h3 => ⟨h2, h3⟩
  | fuel + 1, L, ans, h1, h2, h3 => by
    rw [screenGo_succ]
    split_ifs with hL
    · exact ⟨h2, h3⟩
    · have hf := ht _ (hq.hull h1)
      have e := answered_fst (tst := tst) hf.length_eq.symm
      obtain ⟨g1, g2⟩ := writeSpans_spec (answered tst qs.toArray L) ans
      refine screenGo_right ht hq fuel _ _ (SpansOK.next (e.symm ▸ h1)) (g1.trans h2) fun j hj c hc => ?_
      rcases (g2 j (h2.symm ▸ hj)).1 c hc with h | ⟨t, ht', ⟨i1, i2⟩, h⟩
      · exact h3 j hj c h
      · have hs : t.1 ∈ L := e ▸ List.mem_map_of_mem ht'
        have hz : (t.1, t.2) ∈ L.zip (tst (L.map (hullOf qs.toArray))).val := ht'
        exact hq.const (h1.1 _ hs).2 i1 i2 ((List.forall₂_iff_zip.1 (List.forall₂_map_left_iff.1 hf)).2 hz c h)

/-- The answers of the bisection for the whole batch. -/
def answers (tst : List Box → Steps (List (Option ℤ))) (qs : List Box) : Array (Option ℤ) :=
  (screenGo tst qs.toArray (Nat.log 2 qs.length + 2) [(0, qs.length - 1)] (List.replicate qs.length none).toArray).val

theorem screenWith_val (tst : List Box → Steps (List (Option ℤ))) {d : ℕ} (hd : d ≠ 0) (qs : List Box) :
    (screenWith tst d qs).val = (List.range qs.length).map fun j => (answers tst qs).getD j none := by
  cases qs with
  | nil => simp [screenWith]
  | cons q qs => simp [screenWith, hd, val_cellsA, SqrtAlg.log2S_spec, answers]

theorem spansOK_start {N : ℕ} (h : 0 < N) : SpansOK N [(0, N - 1)] := ⟨by simp; omega, by simp⟩

/-- **Screening by hulls is right** if the test is right on ordered good boxes. -/
theorem screenWith_right {D : ℕ → ℕ → ℤ} {n : ℕ} {tst : List Box → Steps (List (Option ℤ))} (ht : Right D n tst) {d : ℕ} (hd : d ≠ 0) :
    Right D n (screenWith tst d) := by
  intro qs hq
  rw [screenWith_val tst hd]
  refine List.forall₂_iff_get.2 ⟨by simp, fun i h1 h2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
  intro c hc
  rw [← boxAt_eq h1]
  refine (screenGo_right ht hq _ _ _ (spansOK_start (Nat.zero_lt_of_lt h1)) (by simp) fun j hj c hc => ?_).2 i h1 c hc
  simp [Array.getD_eq_getD_getElem?, hj] at hc

end RangeLIS.Corridor.Alg.V8
