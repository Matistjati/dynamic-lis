import RangeLIS.PaperText.CTimeExt

/-! # Time, 7: a stored layer at an external event (§"Probes and external events")

"In the second tree the rows are the pivots, and their weights are the maxima of the first tree. By `lem:interval` the weights change on an interval of pivots.
It is found by binary search with the first tree in the higher state. So here, too, there are at most two seams." -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {Q : ℕ} {C : View Q} {W : ℕ × ℕ} {D q τ lam : ℕ} {f : ℕ → ℕ} {x1 x2 : ℕ}

/-- A weight changes if and only if all best rows for the higher profile are in `I = [x₁,x₂]`. `C` is the higher state, `f` the lower profile. -/
theorem wt_changed (hC : IsView C) (h : ∀ x ≤ C.Y, C.f x = f x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0) (hW : W.2 ≤ C.Y) {r : ℕ × ℕ}
    (hr : r ∈ layer C.P0 W D q) :
    wt C.P C.K C.f W r ≠ wt C.P C.K f W r ↔ ∀ x, BestIn (legRows C.K W r) (fstVal C.P C.f r) x → x1 ≤ x ∧ x ≤ x2 := by
  obtain ⟨y, hy⟩ := exists_bestIn (fstVal C.P f r) (legRows_nonempty hC hr)
  obtain ⟨y', hy'⟩ := exists_bestIn (fstVal C.P C.f r) (legRows_nonempty hC hr)
  have hv : ∀ x ∈ legRows C.K W r, fstVal C.P C.f r x = fstVal C.P f r x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0 := fun x hx => by
    have := mem_legRows.1 hx
    unfold fstVal; rw [h x (by omega)]; push_cast; ring
  have hyl : fstVal C.P f r y ≤ fstVal C.P C.f r y := by rw [hv y hy.1]; split_ifs <;> omega
  constructor
  · intro hne x hx
    by_contra hn
    have a := hv x hx.1; rw [ite_eq_right hn, add_zero] at a
    refine hne ?_
    rw [wt_eq hx, wt_eq hy]
    exact le_antisymm (a.trans_le (hy.2 x hx.1)) (hyl.trans (hx.2 y hy.1))
  · intro hall he
    rw [wt_eq hy, wt_eq hy'] at he
    have hin := hall y ⟨hy.1, fun x hx => (hy'.2 x hx).trans (he.trans_le hyl)⟩
    have a := hy'.2 y hy.1; rw [hv y hy.1, ite_eq_left hin] at a; omega

/-- "The interval `[i₁,i₂]` of the pivots whose weight changes, with the first tree in the state `↑`": the numbers `i₁` and `i₂+1`, by two binary searches: the first
pivot with least best row `≥ x₁`, and the first one with greatest best row `> x₂`. -/
def findI (rf : ℕ → Steps ℤ) (ra : ℕ → ℕ → Steps ℤ) (F : Duo ℕ) (r x1 x2 : ℕ) : Steps (ℕ × ℕ) := do
  let a ← TreeAlg.searchS (fun j => do let x ← askD id (evF rf ra) true F j; return decide (x1 ≤ x.elim 0 Prod.snd)) 0 r
  let b ← TreeAlg.searchS (fun j => do let x ← askD id (evF rf ra) false F j; return decide (x2 < x.elim 0 Prod.snd)) 0 r
  return (a, b)

theorem findI_spec (hC : IsView C) (h : ∀ x ≤ C.Y, C.f x = f x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0) (hW : W.2 ≤ C.Y) {R : Array (ℕ × ℕ)}
    (hL : Listed (layer C.P0 W D q) R) {R1 : Finset ℕ} {F : Duo ℕ} (hF : IsDuo (firstTab C W R) R1 lam F) {rf : ℕ → Steps ℤ} {ra : ℕ → ℕ → Steps ℤ}
    (hrf : RdF C rf τ) (hra : RdA C W R ra τ) (hl : 1 ≤ lam) (h2 : R.size ≤ 2 ^ lam) :
    (∀ j < R.size, wt C.P C.K C.f W R[j]! ≠ wt C.P C.K f W R[j]! ↔ (findI rf ra F R.size x1 x2).val.1 ≤ j ∧ j < (findI rf ra F R.size x1 x2).val.2) ∧
    (findI rf ra F R.size x1 x2).cost ≤ 44 * (lam * (lam + 2 * τ)) := by
  have hlog : Nat.log 2 R.size ≤ lam := (Nat.log_mono_right h2).trans (Nat.log_pow (by norm_num) lam).le
  -- the least and the greatest best row of a pivot, from the tree
  have tree : ∀ st, ∀ j < R.size, ((askD id (evF rf ra) st F j).cost ≤ 9 * (lam + 2 * τ)) ∧
      BestIn (legRows C.K W R[j]!) (fstVal C.P C.f R[j]!) ((askD id (evF rf ra) st F j).val.elim 0 Prod.snd) ∧
      ∀ y, BestIn (legRows C.K W R[j]!) (fstVal C.P C.f R[j]!) y → if st then (askD id (evF rf ra) st F j).val.elim 0 Prod.snd ≤ y else
        y ≤ (askD id (evF rf ra) st F j).val.elim 0 Prod.snd := fun st j hj => by
    obtain ⟨a1, a2⟩ := askD_spec hF (firstTab_ok hC hW hL) (evF_ok hrf hra hL hW) hl (show j < (firstTab C W R).N from hj) st
    obtain ⟨v, x, e, b1, b2⟩ := first_some hC hL hj a1
    change (askD id (evF rf ra) st F j).val = _ at e
    exact ⟨a2, by rw [e]; exact b1, by rw [e]; exact b2⟩
  let lo := fun j => (askD id (evF rf ra) true F j).val.elim 0 Prod.snd
  let hi := fun j => (askD id (evF rf ra) false F j).val.elim 0 Prod.snd
  have lomono : ∀ i j, i ≤ j → j < R.size → lo i ≤ lo j := fun i j hij hj =>
    layer_least hC (hL.mem (show i < R.size by omega)) (hL.mem hj) hW (hL.le hij hj)
      ⟨(tree true i (by omega)).2.1, fun y hy => (tree true i (by omega)).2.2 y hy⟩ (tree true j hj).2.1
  have himono : ∀ i j, i ≤ j → j < R.size → hi i ≤ hi j := fun i j hij hj =>
    layer_greatest hC (hL.mem (show i < R.size by omega)) (hL.mem hj) hW (hL.le hij hj)
      ⟨(tree false j hj).2.1, fun y hy => (tree false j hj).2.2 y hy⟩ (tree false i (by omega)).2.1
  obtain ⟨s1, s2⟩ := TreeAlg.searchS_spec (fun j => do let x ← askD id (evF rf ra) true F j; return decide (x1 ≤ x.elim 0 Prod.snd)) 0 R.size
    (9 * (lam + 2 * τ)) R.size (fun j _ hj => by simpa using (tree true j hj).1) (by omega)
  obtain ⟨t1, t2⟩ := TreeAlg.searchS_spec (fun j => do let x ← askD id (evF rf ra) false F j; return decide (x2 < x.elim 0 Prod.snd)) 0 R.size
    (9 * (lam + 2 * τ)) R.size (fun j _ hj => by simpa using (tree false j hj).1) (by omega)
  constructor
  · intro j hj
    simp only [findI, val_bind, val_pure, s1, t1]
    obtain ⟨-, -, b3, b4⟩ := bsearch_spec (fun j => decide (x1 ≤ lo j)) (Nat.zero_le R.size) fun a b _ hab hb h1 => by
      simp only [decide_eq_true_iff] at h1 ⊢; exact h1.trans (lomono a b hab hb)
    obtain ⟨-, -, c3, c4⟩ := bsearch_spec (fun j => decide (x2 < hi j)) (Nat.zero_le R.size) fun a b _ hab hb h1 => by
      simp only [decide_eq_true_iff] at h1 ⊢; exact h1.trans_le (himono a b hab hb)
    simp only [decide_eq_true_iff, decide_eq_false_iff_not] at b3 b4 c3 c4
    change _ ↔ (bsearch (fun j => decide (x1 ≤ lo j)) 0 R.size).1 ≤ j ∧ j < (bsearch (fun j => decide (x2 < hi j)) 0 R.size).1
    generalize (bsearch (fun j => decide (x1 ≤ lo j)) 0 R.size).1 = i1 at *
    generalize (bsearch (fun j => decide (x2 < hi j)) 0 R.size).1 = i2 at *
    rw [wt_changed hC h hW (hL.mem hj)]
    have e1 : i1 ≤ j ↔ x1 ≤ lo j := ⟨fun h1 => (b3 (by omega)).trans (lomono _ _ h1 hj), fun h1 => by by_contra h2; exact b4 j (Nat.zero_le _) (not_le.1 h2) h1⟩
    have e2 : j < i2 ↔ hi j ≤ x2 := ⟨fun h1 => not_lt.1 (c4 j (Nat.zero_le _) h1), fun h1 => by
      by_contra h2; have := (c3 (by omega)).trans_le (himono _ _ (not_lt.1 h2) hj); omega⟩
    rw [e1, e2]
    exact ⟨fun h1 => ⟨(h1 _ (tree true j hj).2.1).1, (h1 _ (tree false j hj).2.1).2⟩, fun h1 x hx =>
      ⟨h1.1.trans ((tree true j hj).2.2 x hx), ((tree false j hj).2.2 x hx).trans h1.2⟩⟩
  · simp only [findI, cost_bind, cost_pure, add_zero]
    have a := Nat.mul_le_mul_right (9 * (lam + 2 * τ) + 1) (show Nat.log 2 R.size + 1 ≤ 2 * lam by omega)
    have b : 2 * lam * (9 * (lam + 2 * τ) + 1) ≤ 2 * lam * (10 * (lam + 2 * τ)) := Nat.mul_le_mul_left _ (by omega)
    have e : 2 * lam * (10 * (lam + 2 * τ)) = 20 * (lam * (lam + 2 * τ)) := by ring
    have p : 1 * 1 ≤ lam * (lam + 2 * τ) := Nat.mul_le_mul hl (by omega)
    omega

/-- The key of the pivot number `i`; `0` if there is no such pivot (then the seam behind the last pivot is not needed, and the seam `0` changes nothing). -/
def keyAt (R : Array (ℕ × ℕ)) (i : ℕ) : ℕ := if i < R.size then R[i]!.2 else 0

theorem keyAt_eq (R : Array (ℕ × ℕ)) (i : ℕ) : keyAt R i = R[i]!.2 := by
  unfold keyAt; split_ifs with h
  · rfl
  · rw [getElem!_neg R i h]; rfl

/-- `External`, a layer: "repair the first tree at the same seams; find the interval `[i₁,i₂]` of the pivots whose weight changes, with the first tree in the state `↑`;
repair the second tree at the seams `i₁` and `i₂+1`". `up`: the profile increases, so the new state is the higher one. `rfo` and `rfn` read the old and the new
profile. (A seam of the second tree is given by the key of its upper pivot, as in `repairT`.) -/
def extLay (rfo rfn : ℕ → Steps ℤ) (ra rb : ℕ → ℕ → Steps ℤ) (β x1 x2 : ℕ) (up : Bool) (L : Lay) : Steps Lay := do
  let F ← repairD id L.second.R.size (evF rfn ra) L.first [x1, x2 + 1]
  let i ← if up then findI rfn ra F L.second.R.size x1 x2 else findI rfo ra L.first L.second.R.size x1 x2
  let T ← repairT Prod.snd (β + 1) (evB rfn ra rb F) L.second [keyAt L.second.R i.1, keyAt L.second.R i.2]
  return ⟨F, T⟩

/-- The seams of the second tree. -/
theorem second_seam {R : Array (ℕ × ℕ)} (hL : Listed (layer C.P0 W D q) R) {w w' : ℕ × ℕ → ℤ} {i1 i2 : ℕ}
    (hi : ∀ j < R.size, w' R[j]! ≠ w R[j]! ↔ i1 ≤ j ∧ j < i2) (hw : (∀ p ∈ layer C.P0 W D q, w' p = w p ∨ w' p = w p + 1) ∨ ∀ p ∈ layer C.P0 W D q, w p = w' p ∨ w p = w' p + 1)
    {x y : ℕ × ℕ} (hx : x ∈ layer C.P0 W D q) (hy : y ∈ layer C.P0 W D q) (hxy : x.2 < y.2) (hne : w' y - w' x ≠ w y - w x) :
    ∃ c ∈ [R[i1]!.2, R[i2]!.2], x.2 < c ∧ c ≤ y.2 := by
  obtain ⟨a, ha, rfl⟩ := (hL.set x).1 hx; obtain ⟨b, hb, rfl⟩ := (hL.set y).1 hy
  have hab : a < b := by by_contra h; exact absurd (hL.le (not_lt.1 h) ha) (by omega)
  have ia := hi a ha; have ib := hi b hb
  have one : (w' R[a]! = w R[a]! ∧ w' R[b]! ≠ w R[b]!) ∨ (w' R[a]! ≠ w R[a]! ∧ w' R[b]! = w R[b]!) := by
    rcases hw with h | h
    · have := h _ hx; have := h _ hy; omega
    · have := h _ hx; have := h _ hy; omega
  rcases one with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 := ib.1 h2; have h4 : ¬ (i1 ≤ a ∧ a < i2) := fun h => ia.2 h h1
    exact ⟨_, by simp, hL.sorted a i1 (by omega) (by omega), hL.le h3.1 hb⟩
  · have h3 := ia.1 h1; have h4 : ¬ (i1 ≤ b ∧ b < i2) := fun h => ib.2 h h2
    exact ⟨R[i2]!.2, by simp, hL.sorted a i2 (by omega) (by omega), hL.le (by omega) hb⟩

end RangeLIS.PaperText.Cube
