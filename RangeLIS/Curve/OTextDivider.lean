import RangeLIS.Curve.OScreenGood

/-!
# The text word for word, §16.2: the divider on demand; **`lem_divider`** (lem:divider)

**Paper:** `lem:divider`.

| the text | here |
|---|---|
| the low rectangle in its slab at `τ₀` and at the two dates | `Z s : Low`, `s = false, true`: the same slab and rectangle, the points `Z.P` at `τ₀`, the events `es₁` up to the first date, `es₁ ++ es₂` up to the second one (`Between`) |
| `δ_τ - δ_{τ₀}` | `Z.q true x - Z.q false x`, for `Z = Y.since s` |
| "the part of the slab with heights in `(x₁, μ]`, turned, be cut into `q` groups with desks for the one input that is `0` everywhere" | `Turned`, `Z.back q cut'`, `Desk.Good` for each group |
| "with at most `k` events" | `backCount ≤ k` |
| "the difference of the two families `ω`" | `Y.gap.row.turn 0 i x = ω^{τ₂}_i(x) - ω^{τ₁}_i(x)` (the family behind no group is `ω`, `family_eq`) |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.Curve.Pass
open RangeLIS.Curve.Low
open DynLIS.CubeBlock.K3 (Cheap)
open Steps

/-- **From a screen to runs**: "we halve the intervals that the screen flags, all of one depth together". -/
theorem runs_of_screen {a μ b : ℤ} {D : Mat} {Q : Screen} {κ k d : ℕ} (hd : b - a < 2 ^ d) (hQ : Q.Good (full a μ a b) D κ (6 * k) (κ * k)) {L : List (ℤ × ℤ × ℤ)}
    (hL : L.Pairwise fun p q => p.1 ≤ q.1 ∧ p.2.2 ≤ q.2.1) (hin : ∀ q ∈ L, (a ≤ q.1 ∧ q.1 ≤ μ) ∧ a ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ b) :
    List.Forall₂ (fun q A => Runs (fun x => D q.1 x) q.2.1 q.2.2 A) L (firstRunsT Q d L).val ∧ (firstRunsT Q d L).cost ≤ firstC (d + 1) (κ + 1) * (L.length + 3 * k + 1) := by
  set S := L.map fun q : ℤ × ℤ × ℤ => (⟨q.2.1, q.2.2, q.1⟩ : Line) with hS
  obtain ⟨s1, s2, s3⟩ := linesT_spec (turn_good hQ) (d := d + 1) (L := S) (fun s hs => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hs
      obtain ⟨a1, a2, a3, a4⟩ := hin q hq
      refine ⟨⟨a3, le_rfl⟩, fun x i f => ?_⟩
      unfold Box.Has Line.box at f
      simp only at f
      exact feas_full.2 ⟨⟨by omega, by omega⟩, by omega, by omega⟩)
    (fun s hs => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hs
      obtain ⟨a1, a2, a3, a4⟩ := hin q hq
      simp only; rw [pow_succ]; omega)
    (by
      rw [hS, List.map_map]
      exact List.pairwise_map.2 (hL.imp fun h => ⟨h.2, h.1⟩))
  set B := linesT Q.turn (d + 1) S with hB
  obtain ⟨m1, m2⟩ := merge_all (g := fun (q : ℤ × ℤ × ℤ) x => D q.1 x) (lo := fun q => q.2.1) (hi := fun q => q.2.2) (L := L) (B := B.val) (by
    rw [hS] at s1
    exact List.forall₂_map_left_iff.1 s1)
  have lS : S.length = L.length := List.length_map _
  have lB : B.val.length = L.length := by rw [← s1.length_eq, lS]
  refine ⟨m1, ?_⟩
  have ec : (firstRunsT Q d L).cost = L.length + 1 + (B.cost + (traverseL mergeT B.val).cost) := by
    show (mapL (fun q : ℤ × ℤ × ℤ => (⟨q.2.1, q.2.2, q.1⟩ : Line)) L).cost + _ = _
    rw [cost_mapL]; rfl
  rw [ec]
  rw [lS] at s2 s3
  have k1 := firstC_spec (d := d + 1) (κ := κ + 1) (φ := 6 * k) (ρ := κ * k) (N := L.length) (D := 3 * k) (by omega) (Nat.mul_le_mul (by omega) (by omega))
  exact le_trans (by omega) k1

/-- **lem:divider (Divider).**  "Let the part of the slab with heights in `(x₁, μ]`, turned, be cut into `q` groups with desks for the one input that is `0` everywhere, for a period from `τ₀` on with at most `k` events.  For any date `τ` of the period `δ_τ - δ_{τ₀}` is found by runs in `≲ (1+q)(1+k) + ∑_G (P_G - 1)` time.  After this, and with `k'` events between two dates of the period, the difference of the two families `ω` has a screen with the price `1 + k'` and `≲ k'` flags, and it is found by runs on ordered lists of intervals with variation `≲ k'`."

First part, for both dates `s`: the program `dividerT`.  Second part: the screen `Q.val` is made by `inputT` from the two lists of runs in `≲ 1 + k` time (their length); then a list of `ℓ` boxes costs `K (ℓ + 1) + K k'`.  Third part: `firstRunsT` finds the runs on `ℓ` intervals in `≲ ℓ + k' + 1` time, with variation at most `6 k'`. -/
theorem lem_divider : ∃ c₀ e₀ : ℕ, ∀ (ν : Type) (Y : Between) (q : ℕ) (cut' : ℕ → ℤ) (desks : Bool → List (Desk ν)) (Note : ℕ → ℤ → ℤ → ν → Prop) (κ φ k n b : ℕ) (PG : Bool → ℕ → ℕ),
    (∀ s, (Y.since s).Ok ∧ Turned (Y.since s) q cut' ∧ backCount (Y.since s) q cut' ≤ k) → Y.b - Y.a ≤ n → Y.gap.count ≤ n → Y.b - Y.a < 2 ^ b ∧ b ≤ lg n + 1 →
    (∀ s, (desks s).length = q ∧ ∀ f (hf : f < (desks s).length), ∃ c ≤ k, ((desks s)[f]).Good ((Y.since s).back q cut').row (Note f) f κ φ k c (PG s f)) →
    let K := c₀ * lg n ^ e₀
    let A := fun s => dividerT b Y.a Y.μ (desks s)
    let k' := Y.gap.count
    let Q := inputT Y.a Y.μ Y.b (A false).val (A true).val
    (∀ s, Runs (fun x => (Y.since s).q true x - (Y.since s).q false x) Y.a Y.μ (A s).val ∧ (A s).val.length ≤ 2 * k + 1 ∧
      (A s).cost ≤ K * ((κ + 1) * (φ + 1) * ((1 + q) * (1 + k)) + ∑ f ∈ Finset.range q, PG s f)) ∧
    (Q.cost ≤ K * (1 + k + k') ∧ Q.val.Good (full Y.a Y.μ Y.a Y.b) (Y.gap.row.turn 0) K (6 * k') (K * k')) ∧
    ∀ L : List (ℤ × ℤ × ℤ), L.Pairwise (fun p q => p.1 ≤ q.1 ∧ p.2.2 ≤ q.2.1) → (∀ q ∈ L, (Y.a ≤ q.1 ∧ q.1 ≤ Y.μ) ∧ Y.a ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ Y.b) →
      let r := firstRunsT Q.val b L
      List.Forall₂ (fun q A => Runs (fun x => Y.gap.row.turn 0 q.1 x) q.2.1 q.2.2 A) L r.val ∧ r.cost ≤ K * (L.length + k' + 1) ∧
        (L.map fun q => vary (Y.gap.row.turn 0 q.1) q.2.1 q.2.2).sum ≤ 6 * k' := by
  obtain ⟨P, hP⟩ : Cheap fun n _ => dividerGood.1.unit n 0 + 4 * inputGood.1.unit n 0 + 3 * firstC (lg n + 2) (inputGood.1.unit n 0 + 1) := by unfold firstC; cheap
  refine ⟨P.c, P.e, fun ν Y q cut' desks Note κ φ k n b PG hZ hn hk hb hdesk => ?_⟩
  intro K A k' Q
  have h0 := hP n 0
  beta_reduce at h0
  have eK : P.unit n 0 = K := by unfold Price.unit; ring
  rw [eK] at h0
  have hgap : Y.gap.Ok := gap_ok (hZ true).1
  obtain ⟨o1, o2⟩ : Y.a < Y.μ ∧ Y.μ ≤ Y.b := hgap.order
  have dv := fun s => dividerGood.2 ν (Y.since s) q cut' (desks s) Note κ φ k n b (PG s) (hZ s).1 (hZ s).2.1 (hZ s).2.2 (hdesk s).1 (hdesk s).2 (by show Y.μ - Y.a < _; omega) hb.2
  have i2 := inputGood.2 Y.gap n ((Y.since false).q false) (A false).val (A true).val hgap hn hk (by rw [gap_q Y false]; exact (dv false).1) (by rw [gap_q Y true]; exact (dv true).1)
  have gQ : Q.val.Good (full Y.a Y.μ Y.a Y.b) (Y.gap.row.turn 0) (inputGood.1.unit n 0) (6 * k') (inputGood.1.unit n 0 * k') := i2.1
  refine ⟨fun s => ⟨(dv s).1, (dv s).2.1, (dv s).2.2.trans ?_⟩, ⟨i2.2.trans ?_, screen_dearer gQ (by omega) le_rfl (Nat.mul_le_mul_right _ (by omega))⟩, fun L hL hin => ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    refine Nat.mul_le_mul (by omega) ?_
    obtain ⟨X, hX⟩ : ∃ X, X = (κ + 1) * (φ + 1) := ⟨_, rfl⟩
    have X1 : 1 ≤ X := hX ▸ Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    rw [← hX]
    have : k + 1 ≤ X * (k + 1) := Nat.le_mul_of_pos_left _ X1
    have e : X * ((1 + q) * (1 + k)) = q * (X * (k + 1)) + X * (k + 1) := by ring
    omega
  · have l0 : (A false).val.length ≤ 2 * k + 1 := (dv false).2.1
    have l1 : (A true).val.length ≤ 2 * k + 1 := (dv true).2.1
    calc _ ≤ inputGood.1.unit n 0 * (4 * (1 + k + k')) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * inputGood.1.unit n 0 * (1 + k + k') := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · obtain ⟨r1, r2⟩ := runs_of_screen hb.1 gQ hL hin
    refine ⟨r1, r2.trans ?_, ?_⟩
    · calc _ ≤ firstC (lg n + 2) (inputGood.1.unit n 0 + 1) * (3 * (L.length + k' + 1)) := Nat.mul_le_mul (firstC_mono (by omega)) (by omega)
        _ = 3 * firstC (lg n + 2) (inputGood.1.unit n 0 + 1) * (L.length + k' + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    · have m := (Low.near hgap (Nat.zero_le Y.gap.g)).masks
      have := rows_vary m hL (fun q hq => (hin q hq).2.2.1) fun q hq j a b => ⟨⟨(hin q hq).1.1, Int.lt_add_one_iff.2 (hin q hq).1.2⟩, (hin q hq).2.1.trans a, Int.lt_add_one_iff.2 (b.trans (hin q hq).2.2.2)⟩
      exact this.trans (by show 2 * (3 * Y.gap.count) ≤ 6 * Y.gap.count; omega)

end RangeLIS.Curve.Text
