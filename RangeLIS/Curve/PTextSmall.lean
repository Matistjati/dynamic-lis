import RangeLIS.Curve.PTextSpan
import RangeLIS.PaperText.IText
import RangeLIS.PaperText.IGeneral

/-!
# The text in Lean, §8: lem:small

**Paper:** `lem:small`.

`lem_small_ord`, `lem_small_high`: what one term keeps; `lem_small` puts them together with the division by lem:terms (`PTextTri.lean`).
No density, `m ≤ 2S²`, `S ≥ M`, as in the text; `little` asks for more.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open RangeLIS.PaperText RangeLIS.PaperText.Below RangeLIS.PaperText.E
open RangeLIS.PaperText.Cube (legsT)
open DynLIS.CubeOuter DynLIS.CubeBlock

open RangeLIS.BelowHalf (Term Kind layersS layer band TermOk strip)

/-- **"The scores of every pair in a leaf or low rectangle are read directly at every date; an event returns its patch as a union of `O(S)` products"**: the short transfer of lem:general (a) on the span `(a,b] × (l,w]`, with the points `Q i` after `i` events that concern it. `u` is one unit, `≲ 1`. -/
def ShortKept (u n S : ℕ) (a b l w : ℤ) (T : ℕ) (Q : ℕ → Finset E.Pt) : Prop :=
  ∀ X, E.Lists T Q X → let O := shortsAt n a b
    ∃ s : ℕ → _, s 0 = (O.build (win l w 0) (X 0)).val ∧ (O.build (win l w 0) (X 0)).cost ≤ u * ((Q 0).card + 1) ∧
      (∀ t ≤ T, ∀ x z, l ≤ x → x ≤ z → z ≤ w → (O.read (s t) x z).val = E.ch (Q t) (a, x) (b, z) ∧ (O.read (s t) x z).cost ≤ u) ∧
      ∀ t < T, ∃ (c : E.Pt) (add : Bool), IsEvent Q t c add ∧ let r := O.event (s t) c add
        s (t + 1) = r.val.2.1 ∧ r.cost ≤ u * S ∧ r.val.2.2.length ≤ 1606 * S ∧
        ∀ x z, l ≤ x → x ≤ z → z ≤ w → (E.ch (Q t) (a, x) (b, z) ≠ E.ch (Q (t + 1)) (a, x) (b, z) ↔ ∃ B ∈ r.val.2.2, B.Row x ∧ B.Col z)

/-- **"Both legs of every pivot are read directly at every date; an event returns for each pivot the intervals on which the two legs change"**: lem:general (b) for the pivots `ps` of one layer; an event costs at most `u · S'`. -/
def LegsKept (u n S S' : ℕ) (a b l w : ℤ) (T : ℕ) (Q : ℕ → Finset E.Pt) (ps : List E.Pt) : Prop :=
  ∀ X, E.Lists T Q X → let O := legOps legsT S n a b
    ∃ (k : ℕ) (s : ℕ → _), s 0 = (O.build (win l w k) (X 0) ps).val ∧ (O.build (win l w k) (X 0) ps).cost ≤ u * ((Q 0).card + 1) ∧
      (∀ t ≤ T, ∀ i (h : i < ps.length),
        (∀ x, l ≤ x → x ≤ ps[i].2 → (O.readF (s t) i x).val = E.ch (Q t) (a, x) ps[i] ∧ (O.readF (s t) i x).cost ≤ u) ∧
        ∀ z, ps[i].2 ≤ z → z ≤ w → (O.readB (s t) i z).val = E.ch (Q t) ps[i] (b, z) ∧ (O.readB (s t) i z).cost ≤ u) ∧
      ∀ t < T, ∃ (c : E.Pt) (add : Bool), IsEvent Q t c add ∧ let q := O.event (s t) c add
        s (t + 1) = q.val.2.1 ∧ q.cost ≤ u * S' ∧ ∀ i (h : i < ps.length), ∃ o, q.val.2.2[i]? = some o ∧
          (∀ x, l ≤ x → x ≤ ps[i].2 → (E.ch (Q t) (a, x) ps[i] ≠ E.ch (Q (t + 1)) (a, x) ps[i] ↔ ∃ B ∈ o.1, B.Row x)) ∧
          ∀ z, ps[i].2 ≤ z → z ≤ w → (E.ch (Q t) ps[i] (b, z) ≠ E.ch (Q (t + 1)) ps[i] (b, z) ↔ ∃ I ∈ o.2, I.At z)

theorem ord_kept : ∃ C e : ℕ, ∀ (n S T : ℕ) (a b l w : ℤ) (Q : ℕ → Finset E.Pt), 1 ≤ S → History a b l w S T Q → E.len (Q 0) ≤ 800 * S → Fits n a b l w (Q 0) →
    ShortKept (C * lg n ^ e) n S a b l w T Q := by
  obtain ⟨C, e, h⟩ := lem_general_a_full
  exact ⟨C, e, fun n S T a b l w Q h1 h2 h3 h4 X hX => h n S T a b l w Q h1 h2 h3 h4 X hX⟩

/-- (eq:layercost): `(W+1)(1+2^ξ) ≤ 16 M S` for the least `ξ` with `Λ ≤ 800 · 2^ξ S`. -/
theorem layer_cost {M S Λ m W : ℕ} (hS : 1 ≤ S) (h1 : S ≤ 2 * Λ) (h2 : Λ ≤ m) (h3 : W * Λ ≤ M * m) (hM : 1 ≤ M) (hm : m ≤ 2 * S ^ 2) :
    ∃ k, Λ ≤ 800 * 2 ^ k * S ∧ (W + 1) * (1 + 2 ^ k) ≤ 16 * M * S := by
  classical
  have ex : ∃ k, Λ ≤ 800 * 2 ^ k * S := ⟨Λ, by
    have a : Λ ≤ 2 ^ Λ := Nat.lt_two_pow_self.le
    have b : 2 ^ Λ ≤ 2 ^ Λ * S := Nat.le_mul_of_pos_right _ hS
    have c : 800 * 2 ^ Λ * S = 800 * (2 ^ Λ * S) := by ring
    omega⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  have p : (1 + 2 ^ Nat.find ex) * S ≤ 4 * Λ := by
    cases hk : Nat.find ex with
    | zero => rw [pow_zero]; omega
    | succ k =>
      have := Nat.find_min ex (m := k) (by omega)
      have a : 2 ^ (k + 1) * S = 2 * (2 ^ k * S) := by rw [pow_succ]; ring
      have b : 800 * 2 ^ k * S = 800 * (2 ^ k * S) := by ring
      rw [add_mul, one_mul, a]; omega
  have q : (W + 1) * Λ ≤ 2 * (M * m) := by
    have : m ≤ M * m := Nat.le_mul_of_pos_left _ hM
    rw [add_mul, one_mul]; omega
  refine Nat.le_of_mul_le_mul_right (c := S) ?_ hS
  calc (W + 1) * (1 + 2 ^ Nat.find ex) * S = (W + 1) * ((1 + 2 ^ Nat.find ex) * S) := by ring
    _ ≤ (W + 1) * (4 * Λ) := Nat.mul_le_mul_left _ p
    _ = 4 * ((W + 1) * Λ) := by ring
    _ ≤ 4 * (2 * (M * (2 * S ^ 2))) := Nat.mul_le_mul_left _ (q.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)))
    _ = _ := by ring

theorem high_kept : ∃ C e : ℕ, ∀ (n S T M : ℕ) (a b l w : ℤ) (Q : ℕ → Finset E.Pt) (ps : List E.Pt), 1 ≤ S → 1 ≤ M → History a b l w S T Q → Fits n a b l w (Q 0) →
    S ≤ 2 * E.len (Q 0) → (Q 0).card ≤ 2 * S ^ 2 → ps.length * E.len (Q 0) ≤ M * (Q 0).card →
    (ps.Pairwise fun p q => q.1 < p.1 ∧ p.2 < q.2) → (∀ p ∈ ps, p ∈ Q 0) → LegsKept (C * lg n ^ e) n S (17 * M * S) a b l w T Q ps := by
  obtain ⟨C, e, h⟩ := lem_general_b_text
  refine ⟨C, e, fun n S T M a b l w Q ps hS hM hQ hn h1 h2 h3 anti sub X hX => ?_⟩
  have lm : E.len (Q 0) ≤ (Q 0).card := Finset.sup_le fun C hC => Finset.card_le_card (Finset.mem_powerset.1 (Finset.mem_filter.1 hC).1)
  obtain ⟨k, k1, k2⟩ := layer_cost hS h1 lm h3 hM h2
  obtain ⟨p, hp⟩ : ∃ p : ℤ → E.Pt, p = fun i => ps.getD (i - 1).toNat (0, 0) := ⟨_, rfl⟩
  have get : ∀ i (h : i < ps.length), p (i + 1) = ps[i] := fun i h => by
    rw [hp]; simp [h]
  have get' : ∀ i : ℤ, 1 ≤ i → i ≤ ps.length → ∃ (j : ℕ) (hj : j < ps.length), i = j + 1 ∧ p i = ps[j] := fun i i1 i2 =>
    ⟨(i - 1).toNat, by omega, by omega, by rw [← get (i - 1).toNat (by omega)]; congr 1; omega⟩
  have lst : pivList ps.length p = ps := by
    refine List.ext_getElem? fun i => ?_
    rcases Nat.lt_or_ge i ps.length with hi | hi
    · rw [pivList_get hi, get i hi]; simp [hi]
    · rw [List.getElem?_eq_none hi, List.getElem?_eq_none (by simpa [pivList] using hi)]
  have pw := List.pairwise_iff_getElem.1 anti
  have ha : Anti (ps.length : ℤ) p := by
    refine ⟨fun i j i1 ij j1 => ?_, fun i j i1 i2 j1 j2 lt => ?_⟩
    · obtain ⟨x, hx, rfl, ex⟩ := get' i i1 (by omega)
      obtain ⟨y, hy, rfl, ey⟩ := get' j (by omega) j1
      rw [ex, ey]; exact (pw x y hx hy (by omega)).2
    · obtain ⟨x, hx, rfl, ex⟩ := get' i i1 i2
      obtain ⟨y, hy, rfl, ey⟩ := get' j j1 j2
      rw [ex, ey] at lt
      rcases lt_trichotomy x y with g | g | g
      · have := (pw x y hx hy g).1; have := lt.1; omega
      · subst g; have := lt.1; omega
      · have := (pw y x hy hx g).2; have := lt.2; omega
  obtain ⟨s, s0, s1, s2, s3⟩ := h n S T k ps.length a b l w Q p hS hQ k1 hn ha
    (fun i i1 i2 => by obtain ⟨x, hx, -, ex⟩ := get' i i1 i2; rw [ex]; exact sub _ (List.getElem_mem hx)) X hX
  rw [lst] at s0 s1
  refine ⟨k, s, s0, s1, fun t ht i hi => ?_, fun t ht => ?_⟩
  · have := s2 t ht i hi; rwa [get i hi] at this
  · obtain ⟨c, add, r1, r2, r3, r4⟩ := s3 t ht
    refine ⟨c, add, r1, r2, r3.trans (Nat.mul_le_mul_left _ ?_), fun i hi => ?_⟩
    · have : S ≤ M * S := Nat.le_mul_of_pos_left _ hM
      have e1 : 16 * M * S = 16 * (M * S) := by ring
      have e2 : 17 * M * S = 17 * (M * S) := by ring
      omega
    · have := r4 i hi; rwa [get i hi] at this

end RangeLIS.Curve.Text
