import RangeLIS.PaperText.PLayer
import RangeLIS.PaperText.IText

/-!
# One layer with the legs of `lem:general` (b)

`lem:one-level`, "What a term keeps". From an earlier draft of paper 2, where `lem:pick` is Lemma 2: "For each nonempty one keep both legs by paper 2, Short transfers and legs, part (b), with the least integer `j ≥ 0` such that `Λ ≤ 800·2^j S`. It applies to these
birth points even when later removed. It supplies exactly the current reads and intervals of Lemma 2."

* `legsOf`: the readers of the structure for the legs (`legOps legsT`, `IText.lean`); its states are data and every one can still be read, so the selector may keep the one of its last build.
* `pickLayer_of`, `pickPts_of`: the hypotheses of `lem:pick`, from a `History` in the span `(a,b] × (x1,z2]` and pivots that are points at its beginning.
* **`layer_legs`**: `lem_general_b_text` in the words of `lem:pick`.
  Together with `lem_layer`: one layer with its legs.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.Steps
open RangeLIS.PaperText.E (Anti ch len pivList History Fits IsEvent OnePer win)
open RangeLIS.PaperText.Cube (legsT)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock (legOps)

variable {q : PickBox} {a b : ℤ} {S T : ℕ} {P : ℕ → Finset E.Pt} {k : ℕ} {p : ℤ → E.Pt}

/-- The readers of the legs. -/
def legsOf (S n : ℕ) (a b : ℤ) := (⟨(legOps legsT S n a b).readF, (legOps legsT S n a b).readB⟩ : PickLegs _)

theorem pickLayer_of (h : History a b q.x1 q.z2 S T P) (hn : Fits q.n a b q.x1 q.z2 (P 0)) (ho : q.x1 ≤ q.x2 ∧ q.x2 < q.z1 ∧ q.z1 ≤ q.z2) (hD : 1 ≤ q.D) (hp : Anti k p)
    (hm : ∀ i : ℤ, 1 ≤ i → i ≤ k → p i ∈ P 0) : PickLayer q a b k p where
  slab := hn.slots.1
  order := ho
  keys := hn.keys
  period := hD
  anti := hp
  inside i h1 h2 := by
    have := h.rect 0 (Nat.zero_le _) _ (hm i h1 h2)
    exact ⟨⟨this.1.1.le, this.1.2⟩, this.2.1.le, this.2.2⟩

/-- "The length bound follows from `E ≤ S`": one event changes the length by at most one. -/
theorem pickPts_of (h : History a b q.x1 q.z2 S T P) {H : ℕ} (hH : len (P 0) + T ≤ H) : ∀ t ≤ T, PickPts q a b H (P t) :=
  fun t ht => ⟨h.rect t ht, h.one t ht, (h.len_le t ht).trans (by omega)⟩

/-- **The legs of `lem:general` (b) are legs for `lem:pick`.** `s t`: their state after `t` events; `rep t`: the report of the event from `t` to `t + 1`. -/
theorem layer_legs : ∃ C e : ℕ, ∀ (q : PickBox) (S T j k : ℕ) (a b : ℤ) (P : ℕ → Finset E.Pt) (p : ℤ → E.Pt), 1 ≤ S → History a b q.x1 q.z2 S T P → len (P 0) ≤ 800 * 2 ^ j * S →
    Fits q.n a b q.x1 q.z2 (P 0) → Anti k p → (∀ i : ℤ, 1 ≤ i → i ≤ k → p i ∈ P 0) → ∀ X, E.Lists T P X → let O := legOps legsT S q.n a b; let U := C * lg q.n ^ e
    ∃ (s : ℕ → _) (rep : ℕ → PickReport), s 0 = (O.build (win q.x1 q.z2 j) (X 0) (pivList k p)).val ∧
      (O.build (win q.x1 q.z2 j) (X 0) (pivList k p)).cost ≤ U * ((P 0).card + 1) ∧
      (∀ t ≤ T, PickReads (legsOf S q.n a b) U q a b k p (s t) (P t)) ∧
      ∀ t < T, (∃ (c : E.Pt) (add : Bool), IsEvent P t c add ∧ s (t + 1) = (O.event (s t) c add).val.2.1 ∧ rep t = (O.event (s t) c add).val.2.2 ∧
        (O.event (s t) c add).cost ≤ U * (S + (k + 1) * (1 + 2 ^ j))) ∧ PickStep (P t) (P (t + 1)) ∧ PickChanged q a b k p (rep t) (P t) (P (t + 1)) := by
  classical
  obtain ⟨C, e, h⟩ := lem_general_b_text
  refine ⟨C, e, fun q S T j k a b P p hS hP hl hn hp hm X hX => ?_⟩
  obtain ⟨s, h0, h1, h2, h3⟩ := h q.n S T j k a b q.x1 q.z2 P p hS hP hl hn hp hm X hX
  choose! c add e1 e2 e3 e4 using h3
  refine ⟨s, fun t => ((legOps legsT S q.n a b).event (s t) (c t) (add t)).val.2.2, h0, h1, h2, fun t ht => ⟨⟨c t, add t, e1 t ht, e2 t ht, rfl, e3 t ht⟩, ⟨c t, ?_⟩, e4 t ht⟩⟩
  have := e1 t ht
  unfold IsEvent at this
  split_ifs at this
  · exact Or.inl this
  · exact Or.inr this

end RangeLIS.PaperText.Below
