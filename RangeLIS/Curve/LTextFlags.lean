import RangeLIS.Curve.LTextCost
import RangeLIS.Curve.SProgGood

/-!
# The text word for word, §12: **`lem_flags`** (lem:flags, Flags)

**Paper:** `lem:flags`.

| the text | here |
|---|---|
| the path with `q` factors at the dates `false`, `true`; `g¹ = D false`, `g² = D true` | `f`, `Value f q D` |
| "their least paths and the values of `g¹` and `g²` at their feasible corners" | `Walker.path` |
| "each factor test is a screen with `≲ k_f` flags" | `Walker.test`, at most `N f` failures on an ordered list of pairs of corridor boxes, with, or (`Test`) for the others |
| "`g² - g¹` is a sum of `≲ k` signed patches" | `Masks S K (gap D)` |
| "the test of thm:two-dates" with the clipping of partly feasible boxes | `prodScreen W q e` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open Steps
open RangeLIS.BelowHalf.Meet (Mat Shape)

variable {ν : Type} [Inhabited ν]

/-- "A factor without events between the dates needs no test": for the factors with `idle` all boxes pass at once. -/
def skipT (W : Walker ν) (idle : ℕ → Bool) : Walker ν :=
  { W with test := fun f L => if idle f then mapL (fun _ => true) L else W.test f L }

theorem skip_test {f : ℕ → Factor} {W : Walker ν} {idle : ℕ → Bool} {Note : ℕ → Bool → ℤ → ℤ → ν → Prop} {j N l τ : ℕ} (h1 : 1 ≤ l) (hz : idle j = true → ∀ x z, (f j).F x z → (f j).M true x z = (f j).M false x z)
    (ht : idle j = false → TestGood f Note j (W.test j) N l τ) : TestGood f Note j ((skipT W idle).test j) (if idle j then 0 else N) l (if idle j then 0 else τ) := by
  cases e : idle j with
  | false => simpa only [skipT, e, Bool.false_eq_true, if_false] using ht e
  | true =>
    intro K _ _
    simp only [skipT, e, if_true, val_mapL, cost_mapL]
    refine ⟨List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun x _ _ => .plain fun d => ⟨0, fun x z _ h => ?_⟩), ?_, ?_⟩
    · unfold Factor.gain; rw [hz e x z h, sub_self]
    · simp [List.countP_map, Function.comp_def]
    · have := Nat.mul_le_mul_right (K.length + 1) h1
      omega

/-- **lem:flags (Flags).**  "Let `k` events happen between the two dates, let each factor test be a screen with `≲ k_f` flags for the `k_f` events in this factor, `Σ_f k_f ≲ k`, and let `g² - g¹` be a sum of `≲ k` signed patches.  On an ordered list of `ℓ` boxes with their least paths and with the values of `g¹` and `g²` at their feasible corners, the test of thm:two-dates flags `≲ k` boxes.  Besides the screens it takes `≲ 1 + ℓ + k` time for each factor.  A factor without events between the dates needs no test."

`idle f`: the factor `f` has no events, so its scores are the same at both dates.  The tests of the other factors only are assumed and called, and only their screens are paid.

`l ≲ 1` is the price of a read and of one box in a screen, `τ f` what the screen of the factor `f` costs once, `ρ` the same for the least paths and the values.  A box that is not flagged gets the value of `g² - g¹` on its feasible pairs (`gap D`), as thm:two-dates says.  Here the time besides the screens is even `≲ 1 + ℓ`. -/
theorem lem_flags {W : Walker ν} {f : ℕ → Factor} {q e l k K ρ : ℕ} {S : Shape} {D : Bool → Mat} {can : Bool → ℤ × ℤ → ℕ → ℤ} {Note : ℕ → Bool → ℤ → ℤ → ν → Prop} {N τ kf : ℕ → ℕ}
    (hf : ∀ i < q, (f i).Good) (hD : Value f q D) (gS : S.Good) (hS : ∀ i z, Joined f q i z ↔ S.Feas i z) (hK : Masks S K (gap D)) (he : S.hi - S.lo ≤ 2 ^ e) {idle : ℕ → Bool} (hl : 1 ≤ l)
    (canon : ∀ d x, S.Feas x.1 x.2 → Canon f q d x.1 x.2 (can d x)) (path : ∀ d L, (∀ x ∈ L, S.Feas x.1 x.2) → OrderedPts L → List.Forall₂ (PathAns q D can Note d) L (W.path d L).val ∧ (W.path d L).cost ≤ l * (L.length + 1) + ρ)
    (low : ∀ x, S.Row x → (W.low x).val = S.adm x ∧ (W.low x).cost ≤ l)
    (none : ∀ i < q, idle i = true → ∀ x z, (f i).F x z → (f i).M true x z = (f i).M false x z) (test : ∀ i < q, idle i = false → TestGood f Note i (W.test i) (N i) l (τ i))
    (hN : ∀ i < q, N i ≤ l * kf i) (hk : (∑ i ∈ Finset.range q, kf i) ≤ l * k) (hK' : K ≤ l * k) (bs : List Box) (hb : ∀ b ∈ bs, b.In S) (o : Ordered bs) :
    let r := (prodScreen (skipT W idle) q e).test bs
    List.Forall₂ (fun b x => ∀ c ∈ x, ∀ i z, b.Has i z → D true i z - D false i z = c) bs r.val ∧ r.val.countP Option.isNone ≤ (l * l + 2 * l) * k ∧
      r.cost ≤ (q + 1) * (e + 1) * (19 * (l + 1) + 24) * (bs.length + 1) + (8 * ρ + ∑ i ∈ Finset.range q, if idle i then 0 else τ i) := by
  have hW : (skipT W idle).Good f q S D can Note (fun i => if idle i then 0 else N i) l ρ (fun i => if idle i then 0 else τ i) := ⟨canon, path, fun i hi => skip_test hl (none i hi) (test i hi), low⟩
  obtain ⟨a1, a2, a3⟩ := (prodScreen_narrow hf hD gS hS hK he hW).test bs hb o
  refine ⟨a1, a2.trans ?_, a3.trans ?_⟩
  · have : (∑ i ∈ Finset.range q, if idle i then 0 else N i) ≤ l * (l * k) := by
      refine (Finset.sum_le_sum fun i hi => (by split <;> omega : (if idle i then 0 else N i) ≤ N i).trans (hN i (Finset.mem_range.1 hi))).trans ?_
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ hk
    calc _ ≤ l * (l * k) + 2 * (l * k) := by omega
      _ = _ := by ring
  · refine Nat.add_le_add (Nat.mul_le_mul_right _ ?_) le_rfl
    unfold prodκ
    have h1 : q * (l + 4) ≤ (q + 1) * (e + 1) * (l + 4) := by gcongr; nlinarith [Nat.zero_le (q * e)]
    have h2 : e * (l + 1) ≤ (q + 1) * (e + 1) * (l + 1) := by gcongr; nlinarith [Nat.zero_le (q * e)]
    have h3 : 1 * (11 * l + 24) ≤ (q + 1) * (e + 1) * (11 * l + 24) := by gcongr; nlinarith [Nat.zero_le (q * e)]
    calc _ ≤ (q + 1) * (e + 1) * (l + 4) + (q + 1) * (e + 1) * (l + 1) + (q + 1) * (e + 1) * (11 * l + 24) := by omega
      _ = (q + 1) * (e + 1) * (13 * l + 29) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

end RangeLIS.Curve.Text
