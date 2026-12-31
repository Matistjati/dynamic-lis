import RangeLIS.PaperText.SweepPutSpec
import RangeLIS.PaperText.SweepSub

/-!
# A move, and the moves of one node after an insertion

**Paper:** "A *move* takes the last source and puts it in front of all records of the target.  This keeps the order, because the slots between the target and that source are empty."
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Sweep
open Steps Gap

variable {p : Par} {C τ : ℕ → ℕ}

/-! ### The nearest source -/

theorem firstL_val {i : ℕ} : ∀ l : List (T i), match (firstL l).val with
    | none => ∀ t, (l.map (cnt i)).getD t 0 = 0
    | some j => 0 < (l.map (cnt i)).getD j 0 ∧ ∀ t, t < j → (l.map (cnt i)).getD t 0 = 0
  | [] => by simp [firstL]
  | y :: l => by
    have ih := firstL_val l
    by_cases c : 0 < cnt i y
    · simp [firstL, cntS_val, c]
    · have c0 : cnt i y = 0 := by omega
      simp only [firstL, val_bind, val_tick, cntS_val, if_neg c]
      rcases h : (firstL l).val with _ | j
      · rw [h] at ih
        simp only [val_pure, Option.map_none]
        intro t; cases t with
        | zero => simpa using c0
        | succ t => simpa using ih t
      · rw [h] at ih
        simp only [val_pure, Option.map_some]
        refine ⟨by simpa using ih.1, fun t ht => ?_⟩
        cases t with
        | zero => simpa using c0
        | succ t => simpa using ih.2 t (by omega)

theorem revT_val {β : Type} : ∀ l acc : List β, (revT l acc).val = l.reverse ++ acc
  | [], acc => rfl
  | y :: l, acc => by simp [revT, revT_val l]

theorem seekS_val {i : ℕ} (d : Bool) (f : ℕ) (sl : List (T i)) : match (seekS d f sl).val with
    | none => ∀ t, f ≤ t → ch d sl t = 0
    | some j => f ≤ j ∧ 0 < ch d sl j ∧ ∀ t, f ≤ t → t < j → ch d sl t = 0 := by
  have e : (seekS d f sl).val = (firstL ((phs d sl).drop f)).val.map (· + f) := by cases d <;> simp [seekS, phs, revT_val]
  have g : ∀ t, (((phs d sl).drop f).map (cnt i)).getD t 0 = ch d sl (f + t) := fun t => by simp [ch, List.getD_eq_getElem?_getD]
  have h := firstL_val ((phs d sl).drop f)
  rw [e]
  generalize (firstL ((phs d sl).drop f)).val = o at h ⊢
  rcases o with _ | j
  · simp only [Option.map_none, g] at h ⊢
    intro t ht; have := h (t - f); rwa [Nat.add_sub_cancel' ht] at this
  · simp only [Option.map_some, g] at h ⊢
    refine ⟨Nat.le_add_left _ _, by rw [Nat.add_comm]; exact h.1, fun t ht h2 => ?_⟩
    have := h.2 (t - f) (by omega); rwa [Nat.add_sub_cancel' ht] at this

theorem ch_out {i K : ℕ} {sl : List (T i)} (hl : sl.length = K) {d : Bool} {j : ℕ} (h : 0 < ch d sl j) : j < K := by
  by_contra hj
  rw [ch, List.getD_eq_default _ _ (by simp [phs_length, hl]; omega)] at h; omega

/-! ### The order is kept -/

theorem move_recs {i : ℕ} {d : Bool} {sl : List (T i)} {s t : ℕ} {ys ys' y y' : T i} {v : ℤ} (hs : sl[s]? = some ys) (ht : sl[t]? = some y) (h : if d then t < s else s < t)
    (hb : ∀ (u : ℕ) (w : T i), sl[u]? = some w → (if d then t < u ∧ u < s else s < u ∧ u < t) → recs i w = []) (h1 : recs i ys = if d then v :: recs i ys' else recs i ys' ++ [v]) (h2 : recs i y' = ext d (recs i y) v) :
    ((sl.set s ys').set t y').flatMap (recs i) = sl.flatMap (recs i) := by
  obtain ⟨X, Y, e, hX, e'⟩ := split_at hs
  cases d with
  | true =>
    simp only [if_true] at h h1 hb
    have ht' : X[t]? = some y := by rw [e, List.getElem?_append_left (by omega)] at ht; exact ht
    obtain ⟨X1, M, f, hX1, f'⟩ := split_at ht'
    have hM : M.flatMap (recs i) = [] := flat_nil fun w hw => by
      obtain ⟨u, hu⟩ := List.mem_iff_getElem?.1 hw
      have ul := (List.getElem?_eq_some_iff.1 hu).1
      have len : X.length = X1.length + (M.length + 1) := by rw [f]; simp
      refine hb (t + 1 + u) w ?_ ⟨by omega, by omega⟩
      rw [e, List.getElem?_append_left (by omega), f, List.getElem?_append_right (by omega), show t + 1 + u - X1.length = u + 1 by omega]; exact hu
    rw [e', List.set_append_left _ _ (by omega), f', e, f]
    simp [List.flatMap_append, List.flatMap_cons, hM, h1, h2, ext]
  | false =>
    simp only [Bool.false_eq_true, if_false] at h h1 hb
    have ht' : Y[t - s - 1]? = some y := by
      rw [e, List.getElem?_append_right (by omega), show t - X.length = (t - s - 1) + 1 by omega] at ht; exact ht
    obtain ⟨M, Z, f, hM1, f'⟩ := split_at ht'
    have hM : M.flatMap (recs i) = [] := flat_nil fun w hw => by
      obtain ⟨u, hu⟩ := List.mem_iff_getElem?.1 hw
      have ul := (List.getElem?_eq_some_iff.1 hu).1
      refine hb (s + 1 + u) w ?_ ⟨by omega, by omega⟩
      rw [e, List.getElem?_append_right (by omega), show s + 1 + u - X.length = u + 1 by omega, List.getElem?_cons_succ, f, List.getElem?_append_left ul]; exact hu
    rw [e', List.set_append_right _ _ (by omega), show t - X.length = (t - s - 1) + 1 by omega, List.set_cons_succ, f', e, f]
    simp [List.flatMap_append, List.flatMap_cons, hM, h1, h2, ext]

theorem S_move {c : ℕ → ℕ} {s m : ℕ} (hsm : m ≠ s) (hc : 0 < c s) (j : ℕ) :
    S (Function.update (Function.update c s (c s - 1)) m (c m + 1)) j + (if s < j then 1 else 0) = S c j + (if m < j then 1 else 0) := by
  have e1 := S_upd c s (c s - 1) j
  have e2 := S_upd (Function.update c s (c s - 1)) m (c m + 1) j
  rw [Function.update_of_ne hsm] at e2
  by_cases q : s < j
  · have := S_lt (c := c) q
    split_ifs at e1 e2 ⊢ <;> omega
  · split_ifs at e1 e2 ⊢ <;> omega

/-! ### The program -/

theorem move_none {i : ℕ} {x : Nd (T i)} (off : ℕ) (h : (seekS x.d (x.m + 1) x.sl).val = none) : (move p x off).val = ({ x with sw := false }, []) := by
  simp only [move, val_bind, h]; rfl

theorem move_some {i : ℕ} {x x1 : Nd (T i)} (off : ℕ) {j : ℕ} (h : (seekS x.d (x.m + 1) x.sl).val = some j) (hx : (adv p x).val = x1) {ys y : T i} {w1 : T i × ℤ × Moves} {w2 : T i × Moves}
    (hs : x1.sl[ab x1.d p.K j]? = some ys) (e1 : (sub p none i ys (if x1.d then 0 else cnt i ys - 1) (off + ab x1.d p.K j * p.sz i)).val = w1)
    (ht : (x1.sl.set (ab x1.d p.K j) w1.1)[ab x1.d p.K x1.m]? = some y) (e2 : (put p x1.d w1.2.1 i y (off + ab x1.d p.K x1.m * p.sz i)).val = w2) :
    (move p x off).val = ({ x1 with g := x1.g + 1, sl := (x1.sl.set (ab x1.d p.K j) w1.1).set (ab x1.d p.K x1.m) w2.1 }, w1.2.2 ++ w2.2) := by
  subst hx
  simp only [move, val_bind, h, szS_val]
  rw [atL_val _ _ _ _ _ _ _ hs]
  simp only [val_bind, cntS_val, e1]
  rw [atL_val _ _ _ _ _ _ _ ht, e2]; rfl

end RangeLIS.PaperText.Sweep
