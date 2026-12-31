import RangeLIS.Curve.TFrom

/-!
# T2: the vote of one layer between two dates, `edgeLineGood`

**Paper:** `lem:adoptions`, `lem:edges`.

"one can recover the entire change of the maximum between any two dates … Compute the two entire output differences from `v` … Subtract the two returned lists."
* `rest_splits`, `minusT_spec`: two lists of pieces walked together.
* **`edgeLineGood`**: `v` is the latest adoption at or before `u`; there are at most `H ≤ P` events from `v` to `u`, "also for its unfinished part".
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Mat Shape Top)
open RangeLIS.BelowHalf.Store (Splits)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

/-- A list of pieces from the place `e + 1` on, where `e` is in the first piece. -/
theorem rest_splits {f : ℤ → ℤ} {h l e : ℤ} {p : Piece} {P : List Piece} (H : Splits f h l (p :: P)) (h1 : l ≤ e) (h2 : e ≤ p.2.1) : Splits f h (e + 1) (restT e (p :: P)) ∧
    (restT e (p :: P)).length + (if p.2.1 ≤ e then 1 else 0) = P.length + 1 := by
  obtain ⟨a1, a2, a3⟩ := H
  simp only [restT]
  split_ifs with c
  · obtain rfl : e = p.2.1 := le_antisymm h2 c
    exact ⟨a3, rfl⟩
  · exact ⟨⟨⟨rfl, by show e + 1 ≤ p.2.1; omega, a1.2.2⟩, fun i i1 i2 => a2 i (by omega) i2, a3⟩, rfl⟩

theorem minusT_spec {f g : ℤ → ℤ} {h : ℤ} : ∀ (N : ℕ) {P R : List Piece} {l : ℤ}, P.length + R.length ≤ N → Splits f h l P → Splits g h l R →
    Splits (fun i => f i - g i) h l (minusT P R).val ∧ (minusT P R).val.length ≤ P.length + R.length ∧ (minusT P R).cost ≤ P.length + R.length + 1
  | N, [], R, l, _, hP, hR => by
    rw [minusT]
    · exact ⟨hP, Nat.zero_le _, by simp⟩
    · intro p P q R' h; cases h
  | N, p :: P, [], l, _, hP, hR => by
    have := hP.1; simp only [Splits] at hR; omega
  | 0, p :: P, q :: R, l, hN, _, _ => by simp at hN
  | N + 1, p :: P, q :: R, l, hN, hP, hR => by
    have p1 := hP.1; have q1 := hR.1
    obtain ⟨a1, a2⟩ := rest_splits hP (e := min p.2.1 q.2.1) (by omega) (min_le_left _ _)
    obtain ⟨b1, b2⟩ := rest_splits hR (e := min p.2.1 q.2.1) (by omega) (min_le_right _ _)
    have drop : 1 ≤ (if p.2.1 ≤ min p.2.1 q.2.1 then 1 else 0) + (if q.2.1 ≤ min p.2.1 q.2.1 then 1 else 0) := by
      rcases le_total p.2.1 q.2.1 with c | c
      · rw [min_eq_left c, if_pos le_rfl]; omega
      · rw [min_eq_right c, if_pos (le_refl q.2.1)]; omega
    simp only [List.length_cons] at hN
    obtain ⟨c1, c2, c3⟩ := minusT_spec N (by omega) a1 b1
    rw [minusT]
    simp only [val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_cons]
    refine ⟨⟨⟨p1.1, by show l ≤ min p.2.1 q.2.1; omega, by show min p.2.1 q.2.1 ≤ h; omega⟩, fun i i1 i2 => ?_, c1⟩, by omega, by omega⟩
    dsimp only at i2 ⊢
    rw [hP.2.1 i i1 (by omega), hR.2.1 i i1 (by omega)]

set_option maxHeartbeats 800000 in
/-- **The change of the maximum of one layer.** -/
def edgeLineGood : {P // EdgeLineGood P} := by
  obtain ⟨P₁, h₁⟩ := fromGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => 4 * P₁.unit n κ + 12 := by cheap
  refine ⟨P, fun n κ φ Pa H birth now E b M ev last G hr hE hG u t hu hut ht => ?_⟩
  have hP := hP n κ
  beta_reduce at hP
  have un := hut.trans ht
  obtain ⟨⟨f1, f2⟩, ⟨f3, f4⟩, f5⟩ := hE.find u hu un
  have pa := hE.allow
  have from_ : ∀ s, u ≤ s → s ≤ now → let r := E.fromT (last u) s
      Runs (fun j => G s j - G (last u) j) E.c₀ E.c₁ r.val ∧ r.val.length ≤ 4 * evs ev (last u) s + 1 ∧ r.cost ≤ P₁.unit n κ * (κ + 1) * (φ + 1) * (Pa + evs ev (last u) s) := fun s h1 h2 =>
    h₁ n κ φ Pa _ (last u) s E b M (G (last u)) (G s) hE.axes pa.2 (hE.tree u hu un) (hE.w u hu un) (hE.m u hu un) (hE.dw _ s f3 (f4.trans h1) h2).1 (hE.dw _ s f3 (f4.trans h1) h2).2
      (hE.dm _ s f3 (f4.trans h1) h2).1 (hE.dm _ s f3 (f4.trans h1) h2).2 (hG _ f3 (f4.trans un)) (hG s (hu.trans h1) h2)
  obtain ⟨a1, a2, a3⟩ := from_ t hut ht
  obtain ⟨b1, b2, b3⟩ := from_ u le_rfl un
  have es := evs_add ev f4 hut
  obtain ⟨c1, c2, c3⟩ := minusT_spec _ le_rfl a1.1 b1.1
  simp only [Edge.lineT, val_bind, cost_bind, cost_tick, if_pos hr, f1]
  set k := evs ev u t
  refine ⟨splits_congr (fun i _ _ => by ring) c1, by omega, ?_⟩
  set q := (κ + 1) * (φ + 1) * (Pa + k)
  have q1 : Pa + k ≤ q := Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have q2 : κ + 1 ≤ q := by
    rw [show q = (κ + 1) * ((φ + 1) * (Pa + k)) from Nat.mul_assoc _ _ _]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
  have big : ∀ x, x ≤ 2 * (Pa + k) → P₁.unit n κ * (κ + 1) * (φ + 1) * x ≤ 2 * P₁.unit n κ * q := fun x hx => by
    refine (Nat.mul_le_mul_left _ hx).trans (le_of_eq ?_)
    simp only [q]; ring
  have a4 := a3.trans (big _ (by omega))
  have b4 := b3.trans (big _ (by omega))
  have t6 := Nat.mul_le_mul_right q hP
  have t7 : (4 * P₁.unit n κ + 12) * q = 2 * P₁.unit n κ * q + 2 * P₁.unit n κ * q + 12 * q := by ring
  have t8 : P.unit n κ * (κ + 1) * (φ + 1) * (Pa + k) = P.unit n κ * q := by simp only [q]; ring
  rw [t8]
  omega

end RangeLIS.Curve
