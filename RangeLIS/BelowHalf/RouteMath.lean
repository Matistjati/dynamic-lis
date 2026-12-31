module

public import RangeLIS.BelowHalf.RouteKit

/-!
# Parts 8 and 9: the pure identities

* `thru`: a maximum over sites (`le_thru`, `exists_thru`, `thru_eq`, `thru_congr`); **`thru_join`**: two neighbouring strips compose.
* `strip_anti`, `strip_diag`, `strip_nonneg`: scores in the first argument.
* **`level_exact`**: the weights `level q (q i)`, where `q t = H(min(t, c), c)`, sent through the full width give `H(i, j)` for `i ≤ c ≤ j`.
* **`level_drop`**: from one level of `q` to the next lower one, the weights go down by one on the heights before the drop. So there is one vector for each level.
* **`level_turned`**: the three cases for the change of the weights of one start when `q` changes by one on an interval.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open WaveLIS (Point score Sorted)
open Piece (sign)

variable {H H' : ℤ → ℤ → ℤ} {l j t b : ℤ} {w w' : ℤ → ℤ} {Z : List Point}

/-! ### Changes -/

theorem at_empty {e : Wave} (h : e.hi < e.lo) (t : ℤ) : e.at t = 0 := by
  unfold Wave.at; rw [if_neg]; omega

@[simp] theorem at_none (t : ℤ) : Wave.none.at t = 0 := at_empty (by simp [Wave.none]) t

/-! ### Maxima -/

theorem le_thru (h1 : l ≤ t) (h2 : t ≤ j) : w t + H t j ≤ thru H l w j := by
  unfold thru
  rw [dif_pos (h1.trans h2)]
  exact Finset.le_sup' (fun t => w t + H t j) (Finset.mem_Icc.2 ⟨h1, h2⟩)

theorem exists_thru (H : ℤ → ℤ → ℤ) (w : ℤ → ℤ) (h : l ≤ j) : ∃ t, l ≤ t ∧ t ≤ j ∧ thru H l w j = w t + H t j := by
  unfold thru
  rw [dif_pos h]
  obtain ⟨t, ht, e⟩ := Finset.exists_mem_eq_sup' (s := Finset.Icc l j) ⟨l, Finset.mem_Icc.2 ⟨le_rfl, h⟩⟩ fun t => w t + H t j
  exact ⟨t, (Finset.mem_Icc.1 ht).1, (Finset.mem_Icc.1 ht).2, e⟩

theorem thru_eq {v : ℤ} (h1 : l ≤ t) (h2 : t ≤ j) (e : w t + H t j = v) (hle : ∀ s, l ≤ s → s ≤ j → w s + H s j ≤ v) : thru H l w j = v := by
  obtain ⟨s, s1, s2, s3⟩ := exists_thru H w (h1.trans h2)
  exact le_antisymm (s3 ▸ hle s s1 s2) (e ▸ le_thru h1 h2)

theorem thru_congr (hw : ∀ t, l ≤ t → t ≤ b → w t = w' t) (hH : ∀ i j, l ≤ i → i ≤ j → j ≤ b → H i j = H' i j) (hj : j ≤ b) :
    thru H l w j = thru H' l w' j := by
  by_cases h : l ≤ j
  · obtain ⟨t, t1, t2, t3⟩ := exists_thru H' w' h
    refine thru_eq t1 t2 (by rw [t3, hw t t1 (t2.trans hj), hH t j t1 t2 hj]) fun s s1 s2 => ?_
    rw [hw s s1 (s2.trans hj), hH s j s1 s2 hj]; exact le_thru s1 s2
  · unfold thru; rw [dif_neg h, dif_neg h]

/-- **Two neighbouring strips compose.** -/
theorem thru_join (hZ : Sorted Z) {a c b : ℤ} (h1 : a ≤ c) (h2 : c ≤ b) (l : ℤ) (w : ℤ → ℤ) (j : ℤ) :
    thru (strip Z c b) l (thru (strip Z a c) l w) j = thru (strip Z a b) l w j := by
  by_cases h : l ≤ j
  · obtain ⟨t, t1, t2, t3⟩ := exists_thru (strip Z a b) w h
    obtain ⟨s, s1, s2, s3⟩ := (strip_join hZ h1 h2 t2).2
    obtain ⟨r, r1, r2, r3⟩ := exists_thru (strip Z c b) (thru (strip Z a c) l w) h
    obtain ⟨u, u1, u2, u3⟩ := exists_thru (strip Z a c) w r1
    have a1 : w t + strip Z a c t s ≤ thru (strip Z a c) l w s := le_thru t1 s1
    have a2 : thru (strip Z a c) l w s + strip Z c b s j ≤ thru (strip Z c b) l (thru (strip Z a c) l w) j := le_thru (t1.trans s1) s2
    have a3 := (strip_join hZ h1 h2 (u2.trans r2)).1 r u2 r2
    have a4 : w u + strip Z a b u j ≤ thru (strip Z a b) l w j := le_thru u1 (u2.trans r2)
    omega
  · unfold thru; rw [dif_neg h, dif_neg h]

/-! ### Scores -/

theorem strip_nonneg (Z : List Point) (a b i j : ℤ) : 0 ≤ strip Z a b i j := by
  unfold strip score; positivity

theorem strip_flat (Z : List Point) (a b : ℤ) {i j : ℤ} (h : j ≤ i ∨ b ≤ a) : strip Z a b i j = 0 := by
  unfold strip score
  rw [List.filter_eq_nil_iff.2 fun z _ => ?_]
  · simp [DynLIS.lis]
  · simp only [WaveLIS.interior, decide_eq_true_eq]; omega

theorem strip_anti (hZ : Sorted Z) (a b : ℤ) {i i' : ℤ} (h : i ≤ i') (j : ℤ) : strip Z a b i' j ≤ strip Z a b i j := by
  induction i', h using Int.leInduction with
  | base => exact le_rfl
  | succ k _ ih => exact (strip_start hZ a b k j).1.trans ih

theorem strip_up (hZ : Sorted Z) (a b i : ℤ) {j j' : ℤ} (h : j ≤ j') : strip Z a b i j ≤ strip Z a b i j' := by
  induction j', h using Int.leInduction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (strip_end hZ a b i k).1

/-! ### The weights of one start -/

/-- `q` never increases on `l … b`. -/
def Falls (q : ℤ → ℤ) (l b : ℤ) : Prop := ∀ s t, l ≤ s → s ≤ t → t ≤ b → q t ≤ q s

/-- **Exactness at one date.** -/
theorem level_exact (hZ : Sorted Z) {a x c i : ℤ} {q : ℤ → ℤ} (hax : a ≤ x) (h1 : l ≤ i) (h2 : i ≤ c) (h3 : c ≤ j)
    (hq : ∀ t, l ≤ t → t ≤ j → q t = strip Z a x (min t c) c) : thru (strip Z a x) l (level q (q i)) j = strip Z a x i j := by
  refine thru_eq h1 (h2.trans h3) (by simp [level]) fun s s1 s2 => ?_
  rw [level, hq i h1 (h2.trans h3), hq s s1 s2, min_eq_left h2]
  rcases le_total i s with h | h
  · have := strip_anti hZ a x h j; omega
  · have := strip_monge hZ hax h h2 h3
    rw [min_eq_left (h.trans h2)]; omega

/-- **One level lower**: the weights go down by one exactly before the first height with `q ≤ v`. -/
theorem level_drop {q : ℤ → ℤ} {v x : ℤ} (hx : ∀ t, l ≤ t → t ≤ b → (x ≤ t ↔ q t ≤ v)) (h1 : l ≤ t) (h2 : t ≤ b) :
    level q v t = level q (v + 1) t + (⟨false, l, x - 1⟩ : Wave).at t := by
  have := hx t h1 h2
  simp only [level, Wave.at, sign, Bool.false_eq_true, ↓reduceIte]
  split_ifs with h <;> omega

/-- **The three cases**: what a change of `q` does to the weights of the start `i`. -/
theorem level_turned {q q' : ℤ → ℤ} {e : Wave} {i : ℤ} (hq : Falls q l b) (hq' : Falls q' l b) (he : ∀ t, l ≤ t → t ≤ b → q' t = q t + e.at t)
    (i1 : l ≤ i) (i2 : i ≤ b) (h1 : l ≤ t) (h2 : t ≤ b) : level q' (q' i) t = level q (q i) t + (turned l i e).at t := by
  have a1 := he i i1 i2
  have a2 := he t h1 h2
  have b1 : i ≤ t → q t ≤ q i ∧ q' t ≤ q' i := fun h => ⟨hq i t i1 h h2, hq' i t i1 h h2⟩
  have b2 : t ≤ i → q i ≤ q t ∧ q' i ≤ q' t := fun h => ⟨hq t i h1 h i2, hq' t i h1 h i2⟩
  have hs : (sign (!e.up)) = - sign e.up := by cases e.up <;> rfl
  unfold turned level
  rcases le_total i t with h | h
  · have b := b1 h
    have z : ((if i < e.lo then Wave.none else if i ≤ e.hi then ⟨e.up, l, e.lo - 1⟩ else ⟨!e.up, e.lo, e.hi⟩ : Wave)).at t = 0 := by
      split_ifs with c1 c2
      · exact at_none t
      · unfold Wave.at; rw [if_neg]; simp only; omega
      · unfold Wave.at; rw [if_neg]; simp only; omega
    rw [z]; omega
  · have b := b2 h
    unfold Wave.at at a1 a2
    split_ifs with c1 c2
    · rw [at_none]; split_ifs at a1 a2 <;> omega
    · simp only [Wave.at]; split_ifs at a1 a2 ⊢ <;> omega
    · simp only [Wave.at, hs]; split_ifs at a1 a2 ⊢ <;> omega

end RangeLIS.BelowHalf.Route
