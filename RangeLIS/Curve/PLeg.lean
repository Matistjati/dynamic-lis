import RangeLIS.Curve.PLine

/-!
# One name on its whole line, and all names one by one: `legT`, `adoptT` are right

**Paper:** `lem:frozen`, `lem:group-line`, `lem:row`.

"Coalesce before sending it on. Thus the next group still receives at most `O(a)` signed intervals from the *whole period history*, even after passing very many groups."
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open Steps
open RangeLIS.BelowHalf.Store (Splits)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {ν : Type} {R : Row} {Note : ℕ → ℤ → ℤ → ν → Prop} {κ φ H : ℕ}

/-- The runs on one whole line. -/
theorem Row.Good.runs_one (hR : R.Good H) {k : ℕ} (hk : k ≤ R.g) {i : ℤ} (hi : R.a k ≤ i ∧ i ≤ R.n₁) {P : List Piece} (h : Runs (R.turn k i) (R.l i) R.e P) : P.length ≤ 2 * H + 1 ∧ vary (R.turn k i) (R.l i) R.e ≤ 2 * H := by
  have e := hR.clip_le hk hi.1 le_rfl hi.2
  have h1 := hR.runs_few hk (L := [i]) (i := fun i => i) (j₀ := fun i => R.l i) (j₁ := fun _ => R.e) (List.pairwise_singleton _ _) (fun q hq => by obtain rfl := List.mem_singleton.1 hq; exact ⟨hi, le_rfl, e.2.2, le_rfl⟩)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
  have := runs_length e.2.2 h
  omega

/-- The price of one group for one name. -/
def legC (d κ φ H PG : ℕ) : ℕ := 2401 * (d + 1) ^ 2 * ((κ + 1) * (φ + 1) * (H + 1) + PG)

theorem legT_spec (hR : R.Good H) {i : ℤ} (only : R.n₁ = i ∧ ∀ k, R.a k = i) {d : ℕ} (hd : R.e - R.d < 2 ^ d) (PG : ℕ → ℕ) : ∀ (Qs : List (Desk ν)) (k : ℕ), k + Qs.length = R.g →
    (∀ m (hm : m < Qs.length), ∃ c ≤ H, (Qs[m]).Good R (Note (k + m)) (k + m) κ φ H c (PG (k + m))) → ∀ P, Runs (R.turn k i) (R.l i) R.e P →
    let r := legT d i (R.l i) R.e Qs P
    r.val.length = Qs.length + 1 ∧ (∀ m ≤ Qs.length, Runs (R.turn (k + m) i) (R.l i) R.e (r.val.getD m [])) ∧ r.cost ≤ (∑ m ∈ Finset.range Qs.length, legC d κ φ H (PG (k + m))) + 1
  | [], k, _, _, P, hP => by
    refine ⟨rfl, fun m hm => ?_, le_rfl⟩
    obtain rfl : m = 0 := by simpa using hm
    exact hP
  | Q :: Qs, k, hk, hQ, P, hP => by
    rw [List.length_cons] at hk
    obtain ⟨c, hc, h0⟩ := hQ 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    have hi : R.a k ≤ i ∧ i ≤ R.n₁ := ⟨(only.2 k).le, only.1.ge⟩
    have e := hR.clip_le (by omega : k ≤ R.g) hi.1 le_rfl hi.2
    have want : ∀ q ∈ [(⟨i, R.l i, R.e, R.l i, R.e, P⟩ : Ask)], R.Wants k q := fun q hq => by
      obtain rfl := List.mem_singleton.1 hq
      exact ⟨hi, ⟨le_rfl, e.2.2, le_rfl⟩, ⟨le_rfl, e.2.2, le_rfl⟩, fun j x _ h2 h3 => ⟨h3.1.1.1, h3.1.1.2.trans h2⟩, hP.1⟩
    obtain ⟨g1, g2⟩ := lineT_spec hR (by omega) h0 hd (List.pairwise_singleton _ _) want
    set N := lineT Q d [⟨i, R.l i, R.e, R.l i, R.e, P⟩] with hN
    have g1' : Runs (R.turn (k + 1) i) (R.l i) R.e (N.val.headD []) := by
      obtain ⟨A, h1, h2⟩ : ∃ A, Runs (R.turn (k + 1) i) (R.l i) R.e A ∧ N.val = [A] := by
        revert g1
        generalize N.val = v
        intro g1
        obtain _ | ⟨a, b⟩ := g1
        obtain _ | _ := b
        exact ⟨_, a, rfl⟩
      rw [h2]; exact h1
    obtain ⟨r1, r2, r3⟩ := legT_spec hR only hd PG Qs (k + 1) (by omega) (fun m hm => by
      obtain ⟨c, hc, h⟩ := hQ (m + 1) (by simpa using hm)
      rw [show k + 1 + m = k + (m + 1) by omega]
      exact ⟨c, hc, h⟩) _ g1'
    have ev : (legT d i (R.l i) R.e (Q :: Qs) P).val = P :: (legT d i (R.l i) R.e Qs (N.val.headD [])).val := rfl
    have ec : (legT d i (R.l i) R.e (Q :: Qs) P).cost = 1 + (N.cost + (legT d i (R.l i) R.e Qs (N.val.headD [])).cost) := rfl
    refine ⟨by rw [ev, List.length_cons, r1]; rfl, fun m hm => ?_, ?_⟩
    · rw [ev]
      match m with
      | 0 => exact hP
      | m + 1 =>
        have := r2 m (by simpa using hm)
        rw [show k + 1 + m = k + (m + 1) by omega] at this
        exact this
    · obtain ⟨p1, p2⟩ := hR.runs_one (by omega) hi hP
      have hw : R.weight k i (R.l i) R.e P ≤ 4 * H + 1 := by unfold Row.weight; omega
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_singleton, add_zero] at g2
      have h1 : N.cost + 1 ≤ legC d κ φ H (PG (k + 0)) := by
        have a1 : (κ + 1) * (φ + 1) * (1 + R.weight k i (R.l i) R.e P + H + c + 1) ≤ 6 * ((κ + 1) * (φ + 1) * (H + 1)) := by
          calc _ ≤ (κ + 1) * (φ + 1) * (6 * (H + 1)) := Nat.mul_le_mul_left _ (by omega)
            _ = _ := by ring
        have a2 : 1 ≤ (d + 1) ^ 2 * ((κ + 1) * (φ + 1) * (H + 1)) := Nat.mul_pos (by positivity) (by positivity)
        calc N.cost + 1 ≤ 400 * (d + 1) ^ 2 * (6 * ((κ + 1) * (φ + 1) * (H + 1)) + PG k) + (d + 1) ^ 2 * ((κ + 1) * (φ + 1) * (H + 1)) := Nat.add_le_add (g2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right a1 _))) a2
          _ ≤ 400 * (d + 1) ^ 2 * (6 * ((κ + 1) * (φ + 1) * (H + 1)) + PG k) + (d + 1) ^ 2 * ((κ + 1) * (φ + 1) * (H + 1)) + 2001 * (d + 1) ^ 2 * PG k := Nat.le_add_right _ _
          _ = legC d κ φ H (PG (k + 0)) := by unfold legC; rw [Nat.add_zero]; ring
      rw [ec, List.length_cons, Finset.sum_range_succ']
      have h2 : (∑ m ∈ Finset.range Qs.length, legC d κ φ H (PG (k + (m + 1)))) = ∑ m ∈ Finset.range Qs.length, legC d κ φ H (PG (k + 1 + m)) := Finset.sum_congr rfl fun m _ => by rw [show k + (m + 1) = k + 1 + m by omega]
      rw [h2]
      omega

theorem leg_all {s : Leg ν} {PG : ℕ → ℕ} (hs : s.Good R Note κ φ H PG) {d : ℕ} (hd : R.e - R.d < 2 ^ d) :
    let r := legT d s.i s.l s.e s.route s.start
    r.val.length = R.g + 1 ∧ (∀ k ≤ R.g, Runs (R.turn k s.i) s.l s.e (r.val.getD k []) ∧ (r.val.getD k []).length ≤ 2 * H + 1) ∧ r.cost ≤ (∑ k ∈ Finset.range R.g, legC d κ φ H (PG k)) + 1 := by
  obtain ⟨o1, o2, o3, o4⟩ := hs.only
  have h := legT_spec (Note := Note) (κ := κ) (φ := φ) hs.row (i := s.i) ⟨o1, o2⟩ hd PG s.route 0 (by rw [Nat.zero_add]; exact hs.route.1) (fun m hm => by rw [Nat.zero_add]; exact hs.route.2 m hm) s.start (by rw [o3, o4]; exact hs.start)
  simp only [Nat.zero_add, hs.route.1] at h
  rw [o3, o4] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun k hk => ⟨h2 k hk, ?_⟩, h3⟩
  have := h2 k hk
  exact (hs.row.runs_one hk ⟨(o2 k).le, o1.ge⟩ (by rw [o3, o4]; exact this)).1

theorem legC_le {d n PG : ℕ} (hn : d ≤ lg n + 1) : legC d κ φ H PG ≤ 2401 * (lg n + 2) ^ 2 * ((κ + 1) * (φ + 1) * (H + 1) + PG) :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))

/-- **P3 for a single name, through its whole route.** -/
def legGood : {P // LegGood P} := by
  obtain ⟨P, hP⟩ : Cheap fun n _ => 2401 * (lg n + 2) ^ 2 := by cheap
  refine ⟨P, fun ν s R Note κ φ H n d PG hs hd hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := leg_all hs hd
  refine ⟨h1, h2, h3.trans (Nat.add_le_add_right ?_ 1)⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => (legC_le hn).trans (Nat.mul_le_mul_right _ (hP n 0))

/-- **The passages of one adoption or private capture.** -/
def adoptGood : {P // AdoptGood P} := by
  obtain ⟨P, hP⟩ : Cheap fun n _ => 2401 * (lg n + 2) ^ 2 := by cheap
  refine ⟨P, fun ν A R Note κ φ H n d PG hA hn => ?_⟩
  have hU : 2401 * (lg n + 2) ^ 2 ≤ P.unit n 0 := hP n 0
  have hU' : 2 ≤ P.unit n 0 := le_trans (by have : 1 ≤ (lg n + 2) ^ 2 := Nat.pos_of_ne_zero (by positivity); omega) hU
  have h1 : (A.map fun s => (legT d s.i s.l s.e s.route s.start).cost).sum ≤ (A.map fun s => P.unit n 0 * (∑ k ∈ Finset.range (R s).g, ((κ + 1) * (φ + 1) * (H + 1) + PG s k)) + 1).sum := by
    refine List.sum_le_sum fun s hs => ((leg_all (hA s hs).1 (hA s hs).2).2.2).trans (Nat.add_le_add_right ?_ 1)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => (legC_le hn).trans (Nat.mul_le_mul_right _ hU)
  rw [List.sum_map_add, List.sum_map_mul_left] at h1
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h1
  unfold adoptT
  rw [cost_traverseL]
  have h2 : 2 * (A.length + 1) ≤ P.unit n 0 * (A.length + 1) := Nat.mul_le_mul_right _ hU'
  generalize (A.map fun s => ∑ k ∈ Finset.range (R s).g, ((κ + 1) * (φ + 1) * (H + 1) + PG s k)).sum = S at h1 ⊢
  exact le_trans (b := P.unit n 0 * S + P.unit n 0 * (A.length + 1)) (by omega) (le_of_eq (by ring))

end RangeLIS.Curve.Pass
