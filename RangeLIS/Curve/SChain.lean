import RangeLIS.Curve.SPath
import RangeLIS.Curve.SClass

/-!
# S3: exchanging prefixes of paths with different dates

**Paper:** `lem:exchange`.  `trade` belongs to `lem:exchange`.

The cuts are `0 … n`; at the date `d` cut `k` has the interval `[p d k, q d k]`, and `m k` is the relation at the cut that is inserted in factor `k`.

* `trade`: "**Suppose the new interval precedes the old at the first disjoint cut** … Use the first step where its exit is strictly larger.  Exchange the prefixes, including the two new edges in (8), keeping each suffix at its own date."
* `even`: all cuts meet.
* `start_way`: one of the two dates is the earlier one at the first disjoint cut.
* `revF`, `revP`, `end_way`: "Transpose the full calculation and use the last disjoint cut to obtain monotonicity in the end."
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Mat)

variable {f : ℕ → Factor} {n : ℕ} {p q : Bool → ℕ → ℤ} {m : ℕ → Ordering}

/-- The two intervals of cut `k` meet. -/
def CutMeets (p q : Bool → ℕ → ℤ) (k : ℕ) : Prop := Touch (p false k) (q false k) (p true k) (q true k)

/-- The path stays in the intervals of the date `d`. -/
def Tube (p q : Bool → ℕ → ℤ) (d : Bool) (n : ℕ) (P : ℕ → ℤ) : Prop := ∀ k ≤ n, p d k ≤ P k ∧ P k ≤ q d k

/-- **The exchange**: `P` is a path at date 0 and `Q` one at date 1 that does not start earlier. -/
def Trade (f : ℕ → Factor) (n : ℕ) (p q : Bool → ℕ → ℤ) : Prop := ∀ i j i' j' P Q, Walk f n i j P → Walk f n i' j' Q → Tube p q false n P → Tube p q true n Q → i ≤ i' →
  ∃ P' Q', Walk f n i j' Q' ∧ Walk f n i' j P' ∧ walkSum f n false P + walkSum f n true Q ≤ walkSum f n true Q' + walkSum f n false P'

theorem edges_of {i j i' j' : ℤ} {P Q : ℕ → ℤ} (hP : Walk f n i j P) (hQ : Walk f n i' j' Q) (tP : Tube p q false n P) (tQ : Tube p q true n Q) {k : ℕ} (hk : k < n) :
    Edges (f k) (shade p q k) (P k) (P (k + 1)) (Q k) (Q (k + 1)) :=
  ⟨⟨⟨tP k hk.le, tP (k + 1) hk⟩, hP.2 k hk⟩, ⟨tQ k hk.le, tQ (k + 1) hk⟩, hQ.2 k hk⟩

theorem trade (half : ∀ k < n, Half (f k) (shade p q k) (m k)) {t : ℕ} (htn : t < n) (meet : ∀ k ≤ t, CutMeets p q k) (same : ∀ k < t, m k = .eq)
    (first : m t = .lt ∨ m t = .eq ∧ q true (t + 1) < p false (t + 1)) : Trade f n p q := by
  intro i j i' j' P Q hP hQ tP tQ hi
  have ex : ∃ k, m k = .lt ∨ Q (k + 1) < P (k + 1) := ⟨t, first.imp_right fun h => (tQ (t + 1) htn).2.trans_lt (h.2.trans_le (tP (t + 1) htn).1)⟩
  obtain ⟨s, hs, least⟩ : ∃ s, (m s = .lt ∨ Q (s + 1) < P (s + 1)) ∧ ∀ k < s, ¬ (m k = .lt ∨ Q (k + 1) < P (k + 1)) := ⟨Nat.find ex, Nat.find_spec ex, fun k hk => Nat.find_min ex hk⟩
  have st : s ≤ t := by
    by_contra hc
    exact least t (by omega) (first.imp_right fun h => (tQ (t + 1) htn).2.trans_lt (h.2.trans_le (tP (t + 1) htn).1))
  have hsn : s < n := by omega
  -- before the step `s` the old path is not later
  have le : ∀ k ≤ s, P k ≤ Q k := fun k hk => by
    cases k with
    | zero => rw [hP.1.1, hQ.1.1]; exact hi
    | succ k => have := least k (by omega); push Not at this; exact this.2
  have E := fun k (hk : k < n) => edges_of hP hQ tP tQ hk
  -- the step `s`
  have X : Crosses (f s) (P s) (P (s + 1)) (Q s) (Q (s + 1)) := by
    by_cases hm : m s = .lt
    · exact (half s hsn).all hm (meet s st) _ _ _ _ (E s hsn) (le s le_rfl)
    · have e : m s = .eq := by
        rcases st.eq_or_lt with rfl | h
        · rcases first with h | h
          · exact absurd h hm
          · exact h.1
        · exact same s h
      exact (half s hsn).cross e (meet s st) _ _ _ _ (E s hsn) (le s le_rfl) (hs.resolve_left hm)
  have w : ∀ {i j i' j' : ℤ} {P Q : ℕ → ℤ}, Walk f n i j P → Walk f n i' j' Q → (f s).F (P s) (Q (s + 1)) → Walk f n i j' (graft s P Q) := fun hP hQ hX =>
    ⟨⟨(graft_le (Nat.zero_le _)).trans hP.1.1, (graft_gt hsn).trans hQ.1.2⟩, fun k hk => by
      rcases lt_trichotomy k s with h | rfl | h
      · rw [graft_le h.le, graft_le h]; exact hP.2 k hk
      · rw [graft_le le_rfl, graft_gt (Nat.lt_succ_self _)]; exact hX
      · rw [graft_gt h, graft_gt (by omega)]; exact hQ.2 k hk⟩
  refine ⟨graft s Q P, graft s P Q, w hP hQ X.1.1, w hQ hP X.1.2, ?_⟩
  unfold walkSum
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  rcases lt_trichotomy k s with h | rfl | h
  · rw [graft_le h.le, graft_le h.le, graft_le (P := P) h, graft_le (P := Q) h]
    exact (half k hk).straight (same k (by omega)) (meet k (by omega)) (meet (k + 1) (by omega)) _ _ _ _ (E k hk)
  · rw [graft_le le_rfl, graft_le le_rfl, graft_gt (P := P) (Nat.lt_succ_self _), graft_gt (P := Q) (Nat.lt_succ_self _)]
    exact X.2
  · rw [graft_gt h, graft_gt h, graft_gt (P := P) (by omega), graft_gt (P := Q) (by omega)]
    omega

/-- **All cuts meet**: the date-0 path of one pair and the date-1 path of another pair, each also tried at the other date. -/
theorem even (half : ∀ k < n, Half (f k) (shade p q k) (m k)) (meet : ∀ k ≤ n, CutMeets p q k) (same : ∀ k < n, m k = .eq) {i j i' j' : ℤ} {P Q : ℕ → ℤ} (hP : Walk f n i j P) (hQ : Walk f n i' j' Q)
    (tP : Tube p q false n P) (tQ : Tube p q true n Q) : walkSum f n false P + walkSum f n true Q ≤ walkSum f n true P + walkSum f n false Q := by
  unfold walkSum
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  exact (half k hk).straight (same k hk) (meet k hk.le) (meet (k + 1) hk) _ _ _ _ (edges_of hP hQ tP tQ hk)

/-! ### The two dates exchanged, the product reversed -/

/-- The dates exchanged. -/
def swapF (f : ℕ → Factor) : ℕ → Factor := fun k => (f k).swap

/-- What is at the cuts, with the dates exchanged. -/
def swapP (p : Bool → ℕ → ℤ) : Bool → ℕ → ℤ := fun d => p !d

/-- The transposed factors in the reverse order. -/
def revF (n : ℕ) (f : ℕ → Factor) : ℕ → Factor := fun k => (f (n - 1 - k)).turn

/-- The cuts in the reverse order. -/
def revP (n : ℕ) (P : ℕ → ℤ) : ℕ → ℤ := fun k => P (n - k)

/-- Somewhere an inserted cut or a cut is disjoint. -/
def Apart (n : ℕ) (p q : Bool → ℕ → ℤ) (m : ℕ → Ordering) : Prop := ∃ k < n, m k ≠ .eq ∨ ¬ CutMeets p q (k + 1)

/-- "Suppose the new interval precedes the old at the first disjoint cut …  If the dates were in the other order at the first disjoint cut, exchange their roles." -/
theorem start_way (fair : ∀ k < n, (f k).Fair) (link : ∀ k < n, Link (f k) (shade p q k) (m k)) (zero : CutMeets p q 0) (apart : Apart n p q m) :
    Trade f n p q ∨ Trade (swapF f) n (swapP p) (swapP q) := by
  obtain ⟨t, ⟨htn, ht⟩, least⟩ : ∃ t, (t < n ∧ (m t ≠ .eq ∨ ¬ CutMeets p q (t + 1))) ∧ ∀ k < t, ¬ (k < n ∧ (m k ≠ .eq ∨ ¬ CutMeets p q (k + 1))) := by
    classical
    exact ⟨Nat.find apart, Nat.find_spec apart, fun k hk => Nat.find_min apart hk⟩
  have same : ∀ k < t, m k = .eq := fun k hk => by by_contra hc; exact least k hk ⟨by omega, Or.inl hc⟩
  have meet : ∀ k ≤ t, CutMeets p q k := fun k hk => by
    cases k with
    | zero => exact zero
    | succ k => by_contra hc; exact least k (by omega) ⟨by omega, Or.inr hc⟩
  have half : ∀ k < n, Half (f k) (shade p q k) (m k) := fun k hk => (link k hk).half (fair k hk)
  have half' : ∀ k < n, Half (swapF f k) (shade (swapP p) (swapP q) k) (m k).swap := fun k hk => (link k hk).swap.half (fair k hk).swap
  have meet' : ∀ k ≤ t, CutMeets (swapP p) (swapP q) k := fun k hk => ⟨(meet k hk).2, (meet k hk).1⟩
  have same' : ∀ k < t, (m k).swap = .eq := fun k hk => by rw [same k hk]; rfl
  cases e : m t with
  | lt => exact Or.inl (trade half htn meet same (Or.inl e))
  | gt => exact Or.inr (trade (m := fun k => (m k).swap) half' htn meet' same' (Or.inl (by rw [e]; rfl)))
  | eq =>
    have h : ¬ CutMeets p q (t + 1) := ht.resolve_left fun h => h e
    by_cases h1 : q true (t + 1) < p false (t + 1)
    · exact Or.inl (trade half htn meet same (Or.inr ⟨e, h1⟩))
    · have h2 : q false (t + 1) < p true (t + 1) := by by_contra h2; exact h ⟨by omega, by omega⟩
      exact Or.inr (trade (m := fun k => (m k).swap) half' htn meet' same' (Or.inr ⟨by rw [e]; rfl, h2⟩))

theorem shade_rev {k : ℕ} (hk : k < n) : shade (fun d => revP n (p d)) (fun d => revP n (q d)) k = fun d => (shade p q (n - 1 - k) d).flip := by
  funext d
  have e1 : n - k = n - 1 - k + 1 := by omega
  have e2 : n - (k + 1) = n - 1 - k := by omega
  simp only [shade, revP, Box.flip, e1, e2]

theorem walk_rev {i j : ℤ} {P : ℕ → ℤ} (h : Walk f n i j P) : Walk (revF n f) n j i (revP n P) := by
  refine ⟨⟨by simpa [revP] using h.1.2, by simpa [revP] using h.1.1⟩, fun k hk => ?_⟩
  have e1 : n - k = n - 1 - k + 1 := by omega
  have e2 : n - (k + 1) = n - 1 - k := by omega
  have := h.2 (n - 1 - k) (by omega)
  simpa only [revF, revP, Factor.turn, e1, e2] using this

theorem walk_rev' {i j : ℤ} {P : ℕ → ℤ} (h : Walk (revF n f) n j i P) : Walk f n i j (revP n P) := by
  refine ⟨⟨by simpa [revP] using h.1.2, by simpa [revP] using h.1.1⟩, fun k hk => ?_⟩
  have e1 : n - k = n - 1 - k + 1 := by omega
  have e2 : n - (k + 1) = n - 1 - k := by omega
  have e3 : n - 1 - (n - 1 - k) = k := by omega
  have := h.2 (n - 1 - k) (by omega)
  simpa only [revF, revP, Factor.turn, e1, e2, e3] using this

theorem sum_rev (d : Bool) (P : ℕ → ℤ) : walkSum (revF n f) n d (revP n P) = walkSum f n d P := by
  unfold walkSum
  rw [← Finset.sum_range_reflect (fun k => (f k).M d (P k) (P (k + 1)))]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  have e1 : n - k = n - 1 - k + 1 := by omega
  have e2 : n - (k + 1) = n - 1 - k := by omega
  simp only [revF, revP, Factor.turn, e1, e2]

theorem sum_rev' (d : Bool) (P : ℕ → ℤ) : walkSum f n d (revP n P) = walkSum (revF n f) n d P := by
  rw [← sum_rev]
  unfold walkSum
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  have e1 : n - (n - k) = k := by omega
  have e2 : n - (n - (k + 1)) = k + 1 := by omega
  simp only [revP, e1, e2]

theorem tube_rev {d : Bool} {P : ℕ → ℤ} (h : Tube p q d n P) : Tube (fun d => revP n (p d)) (fun d => revP n (q d)) d n (revP n P) := fun k _ => h (n - k) (Nat.sub_le _ _)

/-- "Transpose the full calculation and use the last disjoint cut." -/
theorem end_way (fair : ∀ k < n, (f k).Fair) (link : ∀ k < n, Link (f k) (shade p q k) (m k)) (last : CutMeets p q n) (apart : Apart n p q m) :
    Trade (revF n f) n (fun d => revP n (p d)) (fun d => revP n (q d)) ∨ Trade (swapF (revF n f)) n (swapP fun d => revP n (p d)) (swapP fun d => revP n (q d)) := by
  refine start_way (m := fun k => m (n - 1 - k)) (fun k hk => (fair _ (by omega)).turn) (fun k hk => ?_) (by simpa only [CutMeets, revP, Nat.sub_zero] using last) ?_
  · rw [shade_rev hk]; exact (link _ (by omega)).turn
  · obtain ⟨k, hk, h | h⟩ := apart
    · exact ⟨n - 1 - k, by omega, Or.inl (by beta_reduce; rw [show n - 1 - (n - 1 - k) = k by omega]; exact h)⟩
    · have hk' : k + 1 ≠ n := fun e => h (e ▸ last)
      exact ⟨n - 1 - (k + 1), by omega, Or.inr (by simp only [CutMeets, revP]; rw [show n - (n - 1 - (k + 1) + 1) = k + 1 by omega]; exact h)⟩

end RangeLIS.Curve
