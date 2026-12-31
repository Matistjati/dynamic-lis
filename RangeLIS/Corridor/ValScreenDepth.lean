module

public import RangeLIS.Corridor.ValScreenCount

/-!
# The steps of the screening, depth by depth

`spansAt` is what `screenGo` really tests: `screenGo_cost_le` bounds its steps by the steps of the test on the hulls of `spansAt … i …` for
`i < fuel`, eight steps for every span, and one for every box (an answer is written at most once). `screenWith_cost_le`: the same for
`screenWith`. With `spansAt_le` this leaves only the steps of the test itself.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V8

open Steps Finset

variable {n U : ℕ} {tst : List Box → Steps (List (Option ℤ))} {qs : List Box}

/-- The number of boxes in the spans. -/
def cells (L : List (ℕ × ℕ)) : ℕ := (L.map fun s => s.2 + 1 - s.1).sum

theorem cost_zipL {α β : Type} : ∀ (l : List α) (l' : List β), (zipL l l').cost ≤ l.length + 1
  | [], _ => by simp [zipL]
  | _ :: _, [] => by simp [zipL]
  | x :: l, y :: l' => by
    have := cost_zipL l l'
    simp only [zipL, cost_bind, cost_tick, cost_pure, List.length_cons]; omega

theorem cost_halves : ∀ sv : List ((ℕ × ℕ) × Option ℤ), (halves sv).cost = sv.length + 1
  | [] => rfl
  | (s, v) :: l => by simp only [halves, cost_bind, cost_tick, cost_pure, cost_halves l, List.length_cons]; omega

theorem cost_writeSpan {α : Type} (x : α) : ∀ (cnt i : ℕ) (a : Array α), (writeSpan x cnt i a).cost = 2 * cnt + 1
  | 0, _, _ => rfl
  | cnt + 1, i, a => by simp only [writeSpan, cost_bind, cost_tick, cost_writeA, cost_writeSpan x cnt]; omega

theorem cost_cellsA {α : Type} (a : Array α) (x : α) : ∀ (i : ℕ) (acc : List α), (cellsA a x i acc).cost = i + 1
  | 0, _ => rfl
  | i + 1, acc => by simp only [cellsA, cost_bind, cost_tick, cost_cellsA a x i]; omega

/-- What is written at a depth is not in a span of the next depth. -/
theorem cost_writeSpans : ∀ (sv : List ((ℕ × ℕ) × Option ℤ)) (a : Array (Option ℤ)),
    (writeSpans sv a).cost + 2 * cells (halves sv).val ≤ 2 * cells (sv.map Prod.fst) + 2 * sv.length + 1
  | [], _ => by simp [writeSpans, val_halves, cells]
  | (s, some c) :: l, a => by
    have h := cost_writeSpans l (writeSpan (some c) (s.2 + 1 - s.1) s.1 a).val
    rw [val_halves] at h ⊢
    simp only [writeSpans, cost_bind, cost_tick, cost_writeSpan, List.flatMap_cons, List.length_cons, List.map_cons, cells,
      List.sum_cons, halvesOf, Option.isNone_some, Bool.false_eq_true, false_and, ite_false, List.nil_append] at h ⊢
    omega
  | (s, none) :: l, a => by
    have h := cost_writeSpans l a
    have e : spanMid s = (s.1 + s.2) / 2 := rfl
    rw [val_halves] at h ⊢
    simp only [writeSpans, cost_bind, cost_tick, List.flatMap_cons, List.length_cons, List.map_cons, cells, List.sum_cons, halvesOf,
      Option.isNone_none, true_and, List.map_append, List.sum_append] at h ⊢
    split_ifs with hs
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
    · simp only [List.map_nil, List.sum_nil]; omega

/-- The steps that depth `i` of `screenGo` may use; without spans there is no test. -/
def depthCost (tst : List Box → Steps (List (Option ℤ))) (A : Array Box) (L : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  if spansAt tst A i L = [] then 0
  else (tst ((spansAt tst A i L).map (hullOf A))).cost + 8 * (spansAt tst A i L).length + 8

/-- **The steps of the bisection.** -/
theorem screenGo_cost_le (hU : Few n U tst) (hq : Batch n qs) : ∀ (fuel : ℕ) (L : List (ℕ × ℕ)) (ans : Array (Option ℤ)),
    SpansOK qs.length L → L.length ≤ 2 * U + 1 →
    (screenGo tst qs.toArray fuel L ans).cost ≤ 2 * cells L + ∑ i ∈ range fuel, depthCost tst qs.toArray L i + 1
  | 0, L, ans, _, _ => by simp [screenGo]
  | fuel + 1, L, ans, hL, hN => by
    by_cases hne : L = []
    · subst hne
      simp [screenGo]
    have hl := (hU _ (hq.hull hL) (by simpa using hN)).1
    have e := answered_fst hl
    have ih := screenGo_cost_le hU hq fuel (halves (answered tst qs.toArray L)).val
      (writeSpans (answered tst qs.toArray L) ans).val (SpansOK.next (e.symm ▸ hL))
      (by have := lost_le hU hq hL hN; omega)
    have h1 := cost_writeSpans (answered tst qs.toArray L) ans
    have h2 := cost_halves (answered tst qs.toArray L)
    have h3 := cost_zipL L (tst (L.map (hullOf qs.toArray))).val
    have h4 : (answered tst qs.toArray L).length = L.length := by rw [← List.length_map (f := Prod.fst), e]
    rw [e] at h1
    have h5 : ∑ i ∈ range fuel, depthCost tst qs.toArray (halves (answered tst qs.toArray L)).val i =
        ∑ i ∈ range fuel, depthCost tst qs.toArray L (i + 1) := rfl
    have h6 : depthCost tst qs.toArray L 0 = (tst (L.map (hullOf qs.toArray))).cost + 8 * L.length + 8 := ite_eq_right hne
    have h7 : (screenGo tst qs.toArray (fuel + 1) L ans).cost = 1 + ((L.length + 1) + ((tst (L.map (hullOf qs.toArray))).cost +
        ((zipL L (tst (L.map (hullOf qs.toArray))).val).cost + ((writeSpans (answered tst qs.toArray L) ans).cost +
          ((halves (answered tst qs.toArray L)).cost + (screenGo tst qs.toArray fuel (halves (answered tst qs.toArray L)).val
            (writeSpans (answered tst qs.toArray L) ans).val).cost))))) := by
      simp only [screenGo, cost_bind, cost_tick, val_mapL, cost_mapL, val_zipL, List.isEmpty_iff, hne, ite_false]
      rfl
    rw [sum_range_succ', h6]
    omega

/-- **The steps of `screenWith`**: the tests at `⌊log₂ N⌋ + 2` depths, and a few steps for every span and every box. -/
theorem screenWith_cost_le (hU : Few n U tst) (hq : Batch n qs) (d : ℕ) : (screenWith tst d qs).cost ≤
    6 * qs.length + Nat.log 2 qs.length + 8 +
      ∑ i ∈ range (Nat.log 2 qs.length + 2), depthCost tst qs.toArray [(0, qs.length - 1)] i := by
  by_cases h : d = 0 ∨ qs = []
  · simp only [screenWith, cost_bind, cost_tick, cost_mapL, List.isEmpty_iff, h, ite_true]; omega
  · have h0 : 0 < qs.length := List.length_pos_iff.2 fun h' => h (Or.inr h')
    have h1 := screenGo_cost_le hU hq (Nat.log 2 qs.length + 2) _ (List.replicate qs.length none).toArray (spansOK_start h0) (by simp)
    have h2 : cells [(0, qs.length - 1)] = qs.length := by simp [cells]; omega
    rw [h2] at h1
    simp only [screenWith, cost_bind, cost_tick, List.isEmpty_iff, h, ite_false, cost_toArrayL, cost_replicateL,
      val_toArrayL, val_replicateL, List.length_replicate, SqrtAlg.log2S_spec, cost_cellsA, List.size_toArray]
    omega

end RangeLIS.Corridor.Alg.V8
