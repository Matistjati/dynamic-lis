import RangeLIS.PaperText.SweepNum

/-!
# Children in the order of a sweep, records and positions

`ch d sl j` is the number of records of the child number `j` in the direction `d`; `S (ch d sl)` sums them.  `recs`: the records of a tree from left to right.  `cells`: its positions in the array.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Sweep
open Steps Gap

/-- The number of records, as it is stored. -/
def cnt : (i : ℕ) → T i → ℕ
  | 0, l => List.length l
  | _ + 1, x => Nd.c x

theorem cntS_val {i : ℕ} (x : T i) : (cntS i x).val = cnt i x := by
  cases i with
  | zero => exact val_lenL (α := ℤ) x
  | succ i => rfl

def recs : (i : ℕ) → T i → List ℤ
  | 0, l => l
  | i + 1, x => (Nd.sl x).flatMap (recs i)

def cells (p : Par) : (i : ℕ) → T i → List (Option ℤ)
  | 0, l => page p.P l
  | i + 1, x => (Nd.sl x).flatMap (cells p i)

/-- The list of the children in the direction `d`. -/
def phs {β : Type} (d : Bool) (sl : List β) : List β := if d then sl else sl.reverse

def ch {i : ℕ} (d : Bool) (sl : List (T i)) (j : ℕ) : ℕ := ((phs d sl).map (cnt i)).getD j 0

/-- The sum of the stored numbers. -/
def tot {i : ℕ} (sl : List (T i)) : ℕ := (sl.map (cnt i)).sum

theorem S_getD (l : List ℕ) (j : ℕ) : S (fun t => l.getD t 0) j = (l.take j).sum := by
  induction j with
  | zero => simp [S]
  | succ j ih =>
    rw [S, ih, List.take_succ, List.sum_append]
    cases h : l[j]? <;> simp [List.getD_eq_getElem?_getD, h]

section
variable {i K : ℕ} {sl : List (T i)}

theorem phs_length (d : Bool) : (phs d sl).length = sl.length := by cases d <;> simp [phs]

theorem S_ch (d : Bool) (j : ℕ) : S (ch d sl) j = (((phs d sl).map (cnt i)).take j).sum := S_getD _ j

theorem S_tot (hl : sl.length = K) (d : Bool) : S (ch d sl) K = tot sl := by
  rw [S_ch, List.take_of_length_le (by simp [phs_length, hl])]
  cases d <;> simp [phs, tot, List.sum_reverse]

theorem ab_lt {d : Bool} {j : ℕ} (hj : j < K) : ab d K j < K := by unfold ab; split <;> omega

theorem ab_ab {d : Bool} {j : ℕ} (hj : j < K) : ab d K (ab d K j) = j := by unfold ab; split <;> simp_all; omega

theorem ab_inj {d : Bool} {j t : ℕ} (hj : j < K) (ht : t < K) (h : ab d K j = ab d K t) : j = t := by rw [← ab_ab (d := d) hj, h, ab_ab ht]

theorem ab_not {d : Bool} {j : ℕ} (hj : j < K) : ab (!d) K j = ab d K (K - 1 - j) := by cases d <;> simp [ab]; omega

theorem phs_get (hl : sl.length = K) {d : Bool} {j : ℕ} (hj : j < K) : (phs d sl)[j]? = sl[ab d K j]? := by
  cases d
  · simp only [phs, ab, Bool.false_eq_true, if_false]; rw [List.getElem?_reverse (by omega), hl]
  · simp [phs, ab]

theorem ch_get (hl : sl.length = K) {d : Bool} {j : ℕ} (hj : j < K) {y : T i} (h : sl[ab d K j]? = some y) : ch d sl j = cnt i y := by
  rw [ch, List.getD_eq_getElem?_getD, List.getElem?_map, phs_get hl hj, h]; rfl

theorem ch_not (hl : sl.length = K) (d : Bool) {j : ℕ} (hj : j < K) : ch (!d) sl j = ch d sl (K - 1 - j) := by
  obtain ⟨y, hy⟩ : ∃ y, sl[ab (!d) K j]? = some y := ⟨_, List.getElem?_eq_getElem (by rw [hl]; exact ab_lt hj)⟩
  rw [ch_get hl hj hy, ch_get hl (by omega) (by rw [← ab_not hj]; exact hy)]

theorem S_not (hl : sl.length = K) (d : Bool) {j : ℕ} (hj : j ≤ K) : S (ch (!d) sl) j + S (ch d sl) (K - j) = S (ch d sl) K := by
  induction j with
  | zero => simp [S]
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 : S (ch d sl) (K - j) = S (ch d sl) (K - (j + 1)) + ch d sl (K - 1 - j) := by
      rw [show K - j = (K - (j + 1)) + 1 by omega, show K - 1 - j = K - (j + 1) by omega]; rfl
    rw [S, ch_not hl d hj]; omega

theorem ch_set (hl : sl.length = K) {d : Bool} {j : ℕ} (hj : j < K) (y : T i) : ch d (sl.set (ab d K j) y) = Function.update (ch d sl) j (cnt i y) := by
  have e : phs d (sl.set (ab d K j) y) = (phs d sl).set j y := by
    cases d
    · simp only [phs, ab, Bool.false_eq_true, if_false]
      apply List.ext_getElem? ; intro t
      rcases Nat.lt_or_ge t K with ht | ht
      · rw [List.getElem?_reverse (by simpa [hl] using ht), List.getElem?_set, List.getElem?_set, List.getElem?_reverse (by simpa [hl] using ht)]
        simp only [List.length_set, List.length_reverse, hl]
        by_cases q : j = t
        · subst q; simp [hj]; omega
        · rw [if_neg (by omega), if_neg q]
      · rw [List.getElem?_eq_none (by simp [hl, ht]), List.getElem?_eq_none (by simp [hl, ht])]
    · simp [phs, ab]
  funext t
  show ((phs d (sl.set (ab d K j) y)).map (cnt i)).getD t 0 = _
  rw [e, List.map_set, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases q : j = t
  · subst q; simp [phs_length, hl, hj]
  · rw [if_neg q, Function.update_of_ne (Ne.symm q), ← List.getD_eq_getElem?_getD]; rfl

theorem tot_set (hl : sl.length = K) {l : ℕ} (hlt : l < K) {y y' : T i} (h : sl[l]? = some y) : tot (sl.set l y') + cnt i y = tot sl + cnt i y' := by
  have e := S_upd (ch true sl) l (cnt i y') K
  have e2 := ch_set (d := true) hl hlt y'
  have e3 : ch true sl l = cnt i y := ch_get hl hlt (by simpa [ab] using h)
  simp only [ab, if_true] at e2
  rw [← e2, S_tot (by simp [hl]), S_tot hl, e3] at e
  simpa [hlt] using e

end

/-! ### The program that changes one child -/

theorem atL_val {β γ : Type} (f : β → ℕ → Steps (β × γ)) (s : ℕ) (e : γ) : ∀ (l : List β) (off j : ℕ) (y : β), l[j]? = some y →
    (atL f s e off j l).val = (l.set j (f y (off + j * s)).val.1, (f y (off + j * s)).val.2)
  | [], _, _, _, h => by simp at h
  | x :: l, off, 0, y, h => by simp at h; subst h; simp [atL]
  | x :: l, off, j + 1, y, h => by
    have := atL_val f s e l (off + s) j y (by simpa using h)
    simp [atL, this, Nat.succ_mul, Nat.add_assoc, Nat.add_comm s]

/-- `l` is `X`, the child `y`, and `Y`. -/
theorem split_at {β : Type} {l : List β} {j : ℕ} {y : β} (h : l[j]? = some y) : ∃ X Y, l = X ++ y :: Y ∧ X.length = j ∧ ∀ y', l.set j y' = X ++ y' :: Y := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
  refine ⟨l.take j, l.drop (j + 1), ?_, by simp; omega, fun y' => ?_⟩
  · rw [← h2, List.cons_getElem_drop_succ, List.take_append_drop]
  · rw [List.set_eq_take_append_cons_drop, if_pos h1]

end RangeLIS.PaperText.Sweep
