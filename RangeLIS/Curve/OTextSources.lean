import RangeLIS.Curve.PTrace
import RangeLIS.Curve.PLayer

/-!
# The text word for word, §15.1: paths that start inside a group; **`lem_sources`** (lem:sources)

**Paper:** `lem:sources`.

| the text | here |
|---|---|
| the pivots `p_lo, …, p_hi`, "by increasing height, so with decreasing slots", the points at `τ₀` and the events up to `τ` | `Field`: `W.p`, `W.P`, `W.es`, `W.now`; `Field.Good` |
| `ψ^τ_i(x) = ch(p_i, (y, x))` at the right end `y` | `scores (points) W.p y i x` |
| "Let a slab be cut into `q` groups" | the slab `(w, cut g]` with the cuts `cut 0 < … < cut g`: `q = g + 1` groups, the first one is `(w, cut 0]`; the pivots of the slots between `cut (f-1)` and `cut f` are `a f … top hi a f` |
| "A group in which more than one pivot starts is cut into at most `F` parts with about equally many of these pivots, each of these again, and so on" | the program `layerT`, with depth `κ₀ + 1`; "`W ≤ F^{κ₀}`" for the pivots of each group |
| "All these parts are groups with their own regions and desks" | `Nest.Served`: a desk for every group of the tree; `PG` its price; the sum over all groups is `Nest.allow PG` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open DynLIS.CubeOuter (Price lg)
open RangeLIS.PaperText.Below
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Low (scores)
open RangeLIS.Curve.Pass

/-- The slab `(w, cut g]` with its groups and the pivots `a g … hi`; at most `F ^ κ₀` of them start in one group. -/
structure Slab (W : Field) (F κ₀ g : ℕ) (w : ℤ) (cut a : ℕ → ℤ) (hi : ℤ) : Prop where
  pivots : W.Good (a g) hi ∧ a g ≤ hi ∧ a 0 ≤ hi + 1
  cuts : w ≤ cut 0 ∧ ∀ f < g, cut f < cut (f + 1) ∧ a (f + 1) ≤ a f
  starts : ∀ f ≤ g, ∀ i, a f ≤ i → i ≤ top hi a f → west w cut f ≤ (W.p i).1 ∧ (W.p i).1 ≤ cut f
  few : ∀ f ≤ g, top hi a f - a f + 1 ≤ F ^ κ₀

theorem levels_le (n m : ℕ) : levels n m ≤ 6 ^ m * lg n ^ m := by
  have : 1 ≤ lg n := by unfold lg; omega
  unfold levels
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

/-- The arithmetic of (eq:sources-price): `m = κ₀ + 2` rows on a branch, `g + 1` groups in the slab. -/
theorem sources_price {F g ℓ k t : ℕ} (hF : 1 ≤ F) : (1 + g + (t + 2) * F) * (ℓ + k + 2) ≤ 2 * (t + 2) * ((1 + (g + 1) + F) * ℓ + (1 + (g + 1) + F ^ 2) * (1 + k)) := by
  have h1 : F ≤ F ^ 2 := Nat.le_self_pow (by norm_num) F
  have h2 : 1 + g + (t + 2) * F ≤ (t + 2) * (1 + (g + 1) + F) := by nlinarith
  calc _ ≤ (t + 2) * (1 + (g + 1) + F) * (2 * (ℓ + (1 + k))) := Nat.mul_le_mul h2 (by omega)
    _ = 2 * (t + 2) * ((1 + (g + 1) + F) * ℓ + (1 + (g + 1) + F) * (1 + k)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)

/-- **lem:sources (Legs).**  "Let `F ≥ 2` and `W ≤ F^{κ₀}` with a constant `κ₀`.  Let `k` bound the events in the slab in one period.  For `ℓ` ordered requests (pivot, interval of ends) the changes of the second legs since the start of the period, and the least paths, are found in `≲ (1+q+F)ℓ + (1+q+F²)(1+k) + F ∑_G (P_G - 1)` time, with the sum over all these groups."

First the trees are made (`layerT`); its price is linear in the number of groups and pivots.  Then, whenever every group of the tree has a desk: `Nest.solveT` finds the changes, and `Nest.tracesT` the least paths of ordered pairs (pivot, end) with their first contacts and with the value (`Net.Answers`), where `old` reads the values at `τ₀` directly. -/
theorem lem_sources (κ₀ : ℕ) : ∃ c₀ e₀ : ℕ, ∀ (W : Field) (F g : ℕ) (w : ℤ) (cut a : ℕ → ℤ) (hi : ℤ) (slot : ℤ → Steps ℤ) (κ : ℕ), 2 ≤ F → Slab W F κ₀ g w cut a hi →
    (∀ i, a g ≤ i → i ≤ hi → (slot i).val = (W.p i).1 ∧ (slot i).cost ≤ κ) →
    let t := layerT slot F (κ₀ + 1) w g cut a hi
    let N := t.val
    (t.cost : ℤ) ≤ c₀ * ((κ + 1) * (g + (hi - a g + 1) + 1)) ∧ N.Ok W w (cut g) (a g) hi ∧ (N.roles.map Role.id).Nodup ∧
    ∀ (ν : Type) [Inhabited ν] (T : Tools ν) (Note : Role → ℤ → ℤ → ν → Prop) (PG : Role → ℕ) (φ n b h : ℕ), T.Good W (a g) hi κ → N.Served W Note κ φ T.desk PG → W.e - W.d < 2 ^ b → b ≤ lg n + 1 → h ≤ lg n + 1 →
    let q := g + 1
    let k := W.count w (cut g)
    let price := fun ℓ => c₀ * lg n ^ e₀ * ((κ + 1) * (φ + 1) * ((1 + q + F) * ℓ + (1 + q + F ^ 2) * (1 + k)) + F * N.allow PG)
    (∀ L : List (ℤ × ℤ × ℤ), L.length < 2 ^ h → L.Pairwise (fun p q => p.1 ≤ q.1 ∧ p.2.2 ≤ q.2.1) → (∀ q ∈ L, (a g ≤ q.1 ∧ q.1 ≤ hi) ∧ (W.p q.1).2 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ W.e) →
      List.Forall₂ (fun q A => Runs (fun x => scores W.now W.p (cut g) q.1 x - scores W.P W.p (cut g) q.1 x) q.2.1 q.2.2 A) L (N.solveT T b h L).val ∧ (N.solveT T b h L).cost ≤ price L.length) ∧
    ∀ old : ℤ → ℤ → Steps ℤ, (∀ i j, a g ≤ i → i ≤ hi → (W.p i).2 ≤ j → j ≤ W.e → (old i j).val = scores W.P W.p (cut g) i j ∧ (old i j).cost ≤ κ) → (hi + W.e) - (a g + W.d) + 1 < 2 ^ h →
      ∀ L : List (ℤ × ℤ), (∀ x ∈ L, (N.net W (cut g) (a g) hi).shape.Feas x.1 x.2) → OrderedPts L →
        List.Forall₂ (fun x r => (N.net W (cut g) (a g) hi).Answers W.now Note x.1 x.2 r) L (N.tracesT T old b h L).val ∧ (N.tracesT T old b h L).cost ≤ price L.length := by
  obtain ⟨P₁, h₁⟩ := layerGood
  obtain ⟨P₂, h₂⟩ := solveGood
  obtain ⟨P₃, h₃⟩ := traceGood
  refine ⟨P₁.unit 0 0 + (P₂.c + P₃.c) * 6 ^ (κ₀ + 2) * (2 * (κ₀ + 2)), P₂.e + P₃.e + (κ₀ + 2), fun W F g w cut a hi slot κ hF hS hslot => ?_⟩
  obtain ⟨⟨t1, t2, t3⟩, ⟨t4, -⟩, t5⟩ := h₁ W slot κ F κ₀ g w cut a hi hF hS.pivots.1 hS.pivots.2.1 hS.pivots.2.2 hslot hS.cuts.1 hS.cuts.2 hS.starts hS.few
  intro t N
  have hF' : 1 ≤ F := by omega
  refine ⟨t5.trans ?_, t1, t4, fun ν _ T Note PG φ n b h hT hN hb hn hh => ?_⟩
  · have : 0 ≤ ((κ : ℤ) + 1) * (g + (hi - a g + 1) + 1) := mul_nonneg (by omega) (by have := hS.pivots.2.1; omega)
    refine mul_le_mul_of_nonneg_right ?_ this
    push_cast
    have : (0 : ℤ) ≤ (P₂.c + P₃.c) * 6 ^ (κ₀ + 2) * (2 * (κ₀ + 2)) := by positivity
    omega
  intro q k price
  have l1 : 1 ≤ lg n := by unfold lg; omega
  -- both prices
  have key : ∀ (P : Price), (P.c ≤ P₂.c + P₃.c ∧ P.e ≤ P₂.e + P₃.e) → ∀ ℓ, P.unit n 0 * levels n (κ₀ + 2) * ((κ + 1) * (φ + 1) * ((1 + N.width + (κ₀ + 2) * F) * (ℓ + k + 2)) + N.allow PG) ≤ price ℓ := fun P hP ℓ => by
    have u : P.unit n 0 * levels n (κ₀ + 2) ≤ (P₂.c + P₃.c) * 6 ^ (κ₀ + 2) * lg n ^ (P₂.e + P₃.e + (κ₀ + 2)) := by
      calc _ ≤ ((P₂.c + P₃.c) * lg n ^ (P₂.e + P₃.e)) * (6 ^ (κ₀ + 2) * lg n ^ (κ₀ + 2)) := by
            refine Nat.mul_le_mul ?_ (levels_le n _)
            unfold Price.unit
            rw [Nat.zero_add, mul_one]
            exact Nat.mul_le_mul hP.1 (Nat.pow_le_pow_right l1 hP.2)
        _ = _ := by rw [pow_add (lg n) (P₂.e + P₃.e)]; ring
    have v := sources_price (F := F) (g := g) (ℓ := ℓ) (k := k) (t := κ₀) hF'
    have hw : N.width = g := t3
    rw [hw]
    set B := (1 + (g + 1) + F) * ℓ + (1 + (g + 1) + F ^ 2) * (1 + k) with hB
    calc _ ≤ (P₂.c + P₃.c) * 6 ^ (κ₀ + 2) * lg n ^ (P₂.e + P₃.e + (κ₀ + 2)) * ((κ + 1) * (φ + 1) * (2 * (κ₀ + 2) * B) + 2 * (κ₀ + 2) * (F * N.allow PG)) := by
          refine Nat.mul_le_mul u (Nat.add_le_add (Nat.mul_le_mul_left _ v) ?_)
          exact (Nat.le_mul_of_pos_left _ hF').trans (Nat.le_mul_of_pos_left _ (by omega))
      _ = (P₂.c + P₃.c) * 6 ^ (κ₀ + 2) * (2 * (κ₀ + 2)) * lg n ^ (P₂.e + P₃.e + (κ₀ + 2)) * ((κ + 1) * (φ + 1) * B + F * N.allow PG) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  refine ⟨fun L hl hL hq => ?_, fun old hold hh' L hL o => ?_⟩
  · obtain ⟨r1, r2⟩ := h₂ ν W T Note PG κ φ n b h (κ₀ + 2) F N w (cut g) (a g) hi hF' hS.pivots.1 t1 t2 hT hN hb hn hh L hl hL hq
    exact ⟨r1, r2.trans (le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))) _)) (key P₂ ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩ _))⟩
  · obtain ⟨r1, r2⟩ := h₃ ν W T Note PG old κ φ n b h (κ₀ + 2) F N w (cut g) (a g) hi hF' hS.pivots.1 t1 t2 hT hN hb hn hh' hh hold L hL o
    refine ⟨r1, r2.trans (le_trans (le_of_eq ?_) (key P₃ ⟨Nat.le_add_left _ _, Nat.le_add_left _ _⟩ _))⟩
    show _ = P₃.unit n 0 * levels n (κ₀ + 2) * ((κ + 1) * (φ + 1) * ((1 + N.width + (κ₀ + 2) * F) * (L.length + W.count w (cut g) + 2)) + N.allow PG)
    ring

end RangeLIS.Curve.Text
