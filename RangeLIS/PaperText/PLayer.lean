import RangeLIS.PaperText.PGood

/-!
# `lem:pick` for a history

`lem_layer`: the lemma as the text states it, for the points `P 0, …, P T` of the span at the dates `0 … T`. The legs are an input: `s t` is their state after `t` events, `rep t` is what the
event from `t` to `t + 1` reports, `κ` is the price of one read.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.Steps
open RangeLIS.PaperText.E (pivList)
open DynLIS.CubeOuter (Price lg)

/-- the selector after `t` events, from its build -/
def pickRunAt {σ : Type} (q : PickBox) (L : PickLegs σ) (k : ℕ) (p : ℤ → E.Pt) (s : ℕ → σ) (rep : ℕ → PickReport) (t : ℕ) : Steps (Pick.State σ) :=
  pickAfter pickT q L s rep (pickT.build q L (pivList k p) (s 0)).val t

/-- **`lem:pick`**, in the words of its draft. "For any positive integer period `D` we can return `max_{p: x≤y_p≤z}(F(x,p)+B(p,z))`, `(x,z) ∈ I×Z`, in worst case `O~(1+min(D,k))` time. The additional
build time is `O~(1+k+H)` and the additional amortised cost per incident event is `O~(1+k+H/D)` in every prefix. These bounds include writing all the data used by the selector. They exclude
maintaining the two legs." Here `O~(w)` is `c · lg n ^ e · (κ+1) · w`, with `lg n = ⌊log₂(n+2)⌋+1`, all heights in `-n … n`, and `κ` steps for one read of a leg; `c`, `e` are absolute. -/
theorem lem_layer : ∃ c e : ℕ, ∀ (σ : Type) (q : PickBox) (L : PickLegs σ) (κ : ℕ) (a b : ℤ) (k H T : ℕ) (p : ℤ → E.Pt) (P : ℕ → Finset E.Pt) (s : ℕ → σ) (rep : ℕ → PickReport),
    PickLayer q a b k p → (∀ t ≤ T, PickPts q a b H (P t)) → (∀ t < T, PickStep (P t) (P (t + 1))) → (∀ t ≤ T, PickReads L κ q a b k p (s t) (P t)) →
    (∀ t < T, PickChanged q a b k p (rep t) (P t) (P (t + 1))) → let U := c * lg q.n ^ e * (κ + 1)
    (pickT.build q L (pivList k p) (s 0)).cost ≤ U * (1 + k + H) ∧ ∀ t ≤ T, (pickRunAt q L k p s rep t).cost ≤ U * (t * (1 + k + H / q.D)) ∧
      ∀ x z, q.x1 ≤ x → x ≤ q.x2 → q.z1 ≤ z → z ≤ q.z2 → let r := pickT.read q L (pickRunAt q L k p s rep t).val x z
        PickAnswer a b k p (P t) x z r.val ∧ r.cost ≤ U * (1 + min q.D k) := by
  obtain ⟨R, hR⟩ := pickT_good
  refine ⟨3 * R.c, R.e, fun σ q L κ a b k H T p P s rep hq hP hs hr hc => ?_⟩
  obtain ⟨inv, good⟩ := hR σ
  have hU : 3 * R.c * lg q.n ^ R.e * (κ + 1) = 3 * R.unit q.n κ := by unfold Price.unit; ring
  obtain ⟨g1, g2, g3⟩ := good q L κ a b k H p hq
  obtain ⟨b1, b2⟩ := g1 (s 0) (P 0) (hP 0 (Nat.zero_le _)) (hr 0 (Nat.zero_le _))
  rw [hU]
  refine ⟨b2.trans (Nat.mul_le_mul_right _ (by omega)), fun t ht => ?_⟩
  obtain ⟨⟨j, h1⟩, h2⟩ := pick_prefix good hq hP hr hs hc b1 t ht
  refine ⟨h2.trans (le_of_eq (by ring)), fun x z x1 x2 z1 z2 => ?_⟩
  obtain ⟨a1, a2⟩ := g3 _ _ _ j x z h1 x1 x2 z1 z2
  exact ⟨a1, a2.trans (Nat.mul_le_mul_right _ (by omega))⟩

end RangeLIS.PaperText.Below
