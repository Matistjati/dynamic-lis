import RangeLIS.Curve.ESelPRun

/-!
# E2 for a finite life, and the numbers of a small triangle

**Paper:** `lem:pick`.

* **`life`**: (36) for the `N` events that a layer has seen: `SelectorGood` speaks of endless histories; after the last event nothing changes.
* **`few_numbers`**: (37) with the numbers of B4: `S ≤ 2 Λ` (the threshold is `M ⌊S/M⌋`) and `m_C ≤ 2 S²` (a renewed triangle may start with `S² + Q_s` points).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Few

open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve.Rates
open DynLIS.CubeOuter (Price)

/-! ### The numbers -/

theorem few_numbers {S Λ M mC r D : ℕ} (hS : 1 ≤ S) (hM : 1 ≤ M) (hD : D = (Λ + S - 1) / S) (h1 : S ≤ 2 * Λ) (h2 : Λ ≤ mC) (h3 : r * Λ ≤ M * mC) :
    (1 ≤ D ∧ D ≤ Λ) ∧ 1 + r + 2 * Λ ≤ 4 * M * (mC + 1) ∧ (∀ y, mC ≤ S * y ^ 2 → 1 + min D r ≤ 2 * M * (1 + y)) ∧
      (mC ≤ 2 * S ^ 2 → 1 + r ≤ 5 * (M * S) ∧ ∀ m : ℕ, m * (1 + r) + m / D * (1 + r + 2 * Λ) ≤ 12 * (M * S) * m) := by
  have d1 : Λ ≤ D * S := by
    have := Nat.lt_div_mul_add (a := Λ + S - 1) (b := S) hS
    rw [← hD] at this; omega
  have d2 : D * S ≤ Λ + S - 1 := by rw [hD]; exact Nat.div_mul_le_self _ _
  have hΛ : 1 ≤ Λ := by omega
  have d3 : 1 ≤ D := Nat.pos_of_ne_zero fun h => by rw [h] at d1; omega
  have r1 : r ≤ M * mC := (Nat.le_mul_of_pos_right r hΛ).trans h3
  have m1 : mC ≤ M * mC := Nat.le_mul_of_pos_left _ hM
  refine ⟨⟨d3, ?_⟩, by nlinarith, fun y hy => ?_, fun hm => ?_⟩
  · by_contra h
    have := Nat.mul_le_mul_right S (show Λ + 1 ≤ D by omega)
    have := Nat.le_mul_of_pos_right Λ hS
    rw [Nat.add_mul] at *; omega
  · rcases Nat.eq_zero_or_pos (min D r) with e | e
    · rw [e]; nlinarith [Nat.zero_le (M * y)]
    obtain ⟨k, hk⟩ : ∃ k, min D r = k + 1 := ⟨min D r - 1, by omega⟩
    have k1 : k + 1 ≤ D := hk ▸ min_le_left _ _
    have k2 : k + 1 ≤ r := hk ▸ min_le_right _ _
    have k3 : k * S ≤ Λ := by
      have : (k + 1) * S ≤ Λ + S - 1 := (Nat.mul_le_mul_right _ k1).trans d2
      rw [Nat.add_mul] at this; omega
    have k4 : k * k * S ≤ M * y ^ 2 * S := by
      calc k * k * S = k * (k * S) := by ring
        _ ≤ r * Λ := Nat.mul_le_mul (by omega) k3
        _ ≤ M * mC := h3
        _ ≤ M * (S * y ^ 2) := Nat.mul_le_mul_left _ hy
        _ = _ := by ring
    have k5 : k * k ≤ M * y ^ 2 := Nat.le_of_mul_le_mul_right k4 hS
    have k6 : k ≤ M * y := by
      by_contra h
      have h : M * y + 1 ≤ k := by omega
      have a := Nat.mul_le_mul h h
      have b : M * y ^ 2 ≤ M * y * (M * y) := by
        calc M * y ^ 2 = 1 * (M * y ^ 2) := (Nat.one_mul _).symm
          _ ≤ M * (M * y ^ 2) := Nat.mul_le_mul_right _ hM
          _ = _ := by ring
      nlinarith
    rw [hk]; nlinarith
  · have r2 : r ≤ 4 * (M * S) := by
      refine Nat.le_of_mul_le_mul_right (c := S) ?_ hS
      calc r * S ≤ r * (2 * Λ) := Nat.mul_le_mul_left _ h1
        _ = 2 * (r * Λ) := by ring
        _ ≤ 2 * (M * (2 * S ^ 2)) := Nat.mul_le_mul_left _ (h3.trans (Nat.mul_le_mul_left _ hm))
        _ = _ := by ring
    have s1 : 1 ≤ M * S := Nat.mul_pos hM hS
    have r3 : 1 + r ≤ 5 * (M * S) := by omega
    refine ⟨r3, fun m => ?_⟩
    have t1 : m / D * D ≤ m := Nat.div_mul_le_self _ _
    have t2 : m / D ≤ m := Nat.div_le_self _ _
    have t3 : m / D * Λ ≤ m * S := by
      calc _ ≤ m / D * (D * S) := Nat.mul_le_mul_left _ d1
        _ = m / D * D * S := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ t1
    have t4 : m / D * (1 + r) ≤ m * (5 * (M * S)) := Nat.mul_le_mul t2 r3
    have s2 : m * (1 + r) ≤ m * (5 * (M * S)) := Nat.mul_le_mul_left _ r3
    have s3 : m * S ≤ m * (M * S) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hM)
    calc _ = m * (1 + r) + (m / D * (1 + r) + 2 * (m / D * Λ)) := by ring
      _ ≤ m * (5 * (M * S)) + (m * (5 * (M * S)) + 2 * (m * (M * S))) := by omega
      _ = _ := by ring

/-! ### A finite life -/

theorem marked_none (n : ℕ) (k y : ℤ) : ¬ Marked (List.replicate n (1, 0)) k y := by
  unfold Marked
  have : (List.replicate n ((1 : ℤ), (0 : ℤ))).getD (k - 1).toNat (1, 0) = (1, 0) := by
    rcases Nat.lt_or_ge (k - 1).toNat n with h | h
    · exact List.getD_replicate _ h
    · exact List.getD_eq_default _ _ (by simpa using h)
  rw [this]; simp only; omega

/-- Nothing happens. -/
theorem change_none {g : Geo} (hr : 0 ≤ g.r) (h : ℤ → ℤ) (A C : Mat) : Change g h A C A C (List.replicate g.r.toNat (1, 0)) (List.replicate g.r.toNat (1, 0)) where
  size := by simp [hr]
  subA x k _ _ m := (marked_none _ _ _ m).elim
  subC k j _ _ m := (marked_none _ _ _ m).elim
  boxA := fun _ _ _ _ _ _ m => (marked_none _ _ _ m.2).elim
  boxC := fun _ _ _ _ _ _ m => (marked_none _ _ _ m.2).elim
  sign := ⟨0, 0, fun _ _ _ => ⟨fun m => (marked_none _ _ _ m).elim, fun _ => rfl⟩, fun _ _ _ => ⟨fun m => (marked_none _ _ _ m).elim, fun _ => rfl⟩⟩

/-- **(36) for the first `N` events**; `sel t`: the selector after `t` of them. -/
theorem life {P : Price} (hP : SelectorGood P) {n κ D ℓ N : ℕ} {g : Geo} {h : ℤ → ℤ} {A C : ℕ → Mat} {a c : ℕ → List (ℤ × ℤ)} {R : ℕ → Legs} {sel : ℕ → Selector} (hD : 1 ≤ D) (G : g.Ok h) (hr : 0 ≤ g.r)
    (H : ∀ t ≤ N, Scores g h (A t) (C t) ℓ) (hR : ∀ t ≤ N, (R t).Reads g h (A t) (C t) κ) (hE : ∀ t < N, Change g h (A t) (C t) (A (t + 1)) (C (t + 1)) (a t) (c t))
    (h0 : sel 0 = (buildT D (R 0) g).val) (hs : ∀ t < N, sel (t + 1) = (eventT D (R (t + 1)) g (sel t) (a t) (c t)).val)
    (hn : g.x1 - g.x0 ≤ n ∧ g.z1 - g.z0 ≤ n ∧ g.r ≤ n) (hDn : D ≤ n) :
    (buildT D (R 0) g).cost ≤ P.unit n κ * (1 + g.r.toNat + ℓ) ∧
    ∑ t ∈ Finset.range N, (eventT D (R (t + 1)) g (sel t) (a t) (c t)).cost ≤ P.unit n κ * (N * (1 + g.r.toNat) + N / D * (1 + g.r.toNat + ℓ)) ∧
    ∀ t ≤ N, ∀ x j, g.x0 ≤ x → x ≤ g.x1 → g.z0 ≤ j → j ≤ g.z1 → let o := (sel t).askT D (R t) g x j
      Largest (fun k => (1 ≤ k ∧ k ≤ g.r) ∧ x ≤ h k ∧ h k ≤ j) (fun k => A t x k + C t k j) o.val ∧ o.cost ≤ P.unit n κ * (1 + min D g.r.toNat) := by
  -- the endless history
  let a' := fun t => if t < N then a t else List.replicate g.r.toNat (1, 0)
  let c' := fun t => if t < N then c t else List.replicate g.r.toNat (1, 0)
  let R' := fun t => R (min t N)
  obtain ⟨p1, p2, p3⟩ := hP n κ D ℓ g h (fun t => A (min t N)) (fun t => C (min t N)) a' c' R' hD G (fun t => H _ (min_le_right _ _)) (fun t => hR _ (min_le_right _ _)) (fun t => by
    by_cases ht : t < N
    · simp only [a', c', if_pos ht, min_eq_left ht.le, min_eq_left (Nat.succ_le_of_lt ht)]; exact hE t ht
    · simp only [a', c', if_neg ht, min_eq_right (not_lt.1 ht), min_eq_right (show N ≤ t + 1 by omega)]; exact change_none hr h _ _) hn.1 hn.2.1 hn.2.2 hDn
  have e : ∀ t ≤ N, (runT D R' g a' c' t).val = sel t := by
    intro t
    induction t with
    | zero => intro _; show (buildT D (R (min 0 N)) g).val = _; rw [Nat.zero_min, h0]
    | succ t ih =>
      intro ht
      show (eventT D (R (min (t + 1) N)) g (runT D R' g a' c' t).val (a' t) (c' t)).val = _
      rw [ih (by omega), hs t (by omega), min_eq_left ht]
      simp only [a', c', if_pos (show t < N by omega)]
  refine ⟨?_, ?_, fun t ht x j x1 x2 j1 j2 => ?_⟩
  · have : (runT D R' g a' c' 0).cost = (buildT D (R 0) g).cost := by show (buildT D (R (min 0 N)) g).cost = _; rw [Nat.zero_min]
    rw [← this]; exact p1
  · refine (Finset.sum_congr rfl fun t ht => ?_).trans_le (p2 N)
    have ht := Finset.mem_range.1 ht
    show _ = (eventT D (R (min (t + 1) N)) g (runT D R' g a' c' t).val (a' t) (c' t)).cost
    rw [e t (by omega), min_eq_left (show t + 1 ≤ N by omega)]
    simp only [a', c', if_pos ht]
  · have := p3 t x j x1 x2 j1 j2
    simp only [e t ht, R', min_eq_left ht] at this
    exact this

end RangeLIS.Curve.Few
