import RangeLIS.Curve.KSizeLowAll
import RangeLIS.Curve.DoorSizeAll

/-!
# The size of the stored numbers, openings 7: what one capture keeps

**Paper:** `sec:formal`, "The size of the numbers".

| here | says |
|---|---|
| `tookIn M` | a `Took`: the terms of the list with names and boxes, the layer numbers, the ends, pivots and depths of the searches, the depth `h`, both lists of numbers.  `1 ≤ M` is for the item that `slotT` gives outside of the list |
| `took_block` | the searches of such a capture keep small versions (`BlockIn`) |
| `capture_in` | `captureT` gives it, from bounds for the terms and layers in use |

**Not covered**: the readers inside a search (`_a` of `Plain`; `_a`, `_c`, `_h` of `Layered`): they are programs, and a bound says nothing about the numbers in their closures.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps
open RangeLIS.Curve.Ind
open DynLIS.CubeOuter (lg)

/-- One term or layer of a capture. -/
def pieceIn (M : ℤ) : Ind.Item → Prop
  | (C, γ, Q) => Sized M (termN C) ∧ (γ : ℤ) ≤ M ∧ SlotIn M Q

/-- **All numbers of a capture.** -/
def tookIn (M : ℤ) : Took → Prop
  | ⟨list, h, exits, cuts⟩ => 1 ≤ M ∧ ((list.size : ℤ) ≤ M ∧ ∀ x ∈ list.toList, pieceIn M x) ∧ (h : ℤ) ≤ M ∧ Sized M (stabN exits) ∧ Sized M (stabN cuts)

variable {M M' : ℤ}

theorem SlotIn.mono {Q : Ind.Slot} (h : SlotIn M Q) (hM : M ≤ M') : SlotIn M' Q := by
  rcases Q with ⟨x₀, x₁, z₀, z₁, d, a⟩ | ⟨x₀, x₁, z₀, z₁, p₀, p₁, d, a, c, ht⟩
  · obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := h
    exact ⟨⟨a1.trans hM, a2.trans hM⟩, ⟨a3.trans hM, a4.trans hM⟩, a5.trans hM⟩
  · obtain ⟨⟨a1, a2⟩, ⟨a3, a4, a5⟩, ⟨a6, a7⟩, a8⟩ := h
    exact ⟨⟨a1.trans hM, a2.trans hM⟩, ⟨a3.trans hM, a4.trans hM, a5.trans hM⟩, ⟨a6.trans hM, a7.trans hM⟩, a8.trans hM⟩

theorem tookIn.mono {c : Took} (h : tookIn M c) (hM : M ≤ M') : tookIn M' c := by
  obtain ⟨list, d, exits, cuts⟩ := c
  obtain ⟨h0, ⟨h1, h2⟩, h3, h4, h5⟩ := h
  refine ⟨h0.trans hM, ⟨h1.trans hM, fun x hx => ?_⟩, h3.trans hM, h4.mono hM, h5.mono hM⟩
  obtain ⟨C, γ, Q⟩ := x
  obtain ⟨a, b, c⟩ := h2 _ hx
  exact ⟨a.mono hM, b.trans hM, c.mono hM⟩

/-- **The searches of a small capture keep small versions**, for every larger bound. -/
theorem took_block {c : Took} (h : tookIn M c) {H : ℤ} (hH : M ≤ H) : BlockIn H (blockT c) := fun k => by
  obtain ⟨list, d, exits, cuts⟩ := c
  have one : (1 : ℤ) ≤ H := h.1.trans hH
  refine slot_in ?_
  change SlotIn H (list.getD k noTerm).2.2
  rw [Array.getD_eq_getD_getElem?]
  rcases e : list[k]? with _ | x
  · have z : |(0 : ℤ)| ≤ H := by rw [abs_zero]; omega
    exact ⟨⟨z, z⟩, ⟨z, by change |(0 : ℤ) + 1| ≤ H; simpa⟩, by change ((0 : ℕ) : ℤ) ≤ H; omega⟩
  · exact (h.2.1.2 x (by rw [← Array.getElem?_toList] at e; exact List.mem_of_getElem? e)).2.2.mono hH

/-- **A capture is small.** -/
theorem capture_in {n q t : ℕ} {L : LogKit} {T : TermKit} {V : List Gen} {X : ℤ} (hL : (L.all t).val = V) (hX : 1 ≤ X) (hn : (n : ℤ) + 3 ≤ X)
    (terms : ∀ g ∈ V, ∀ C ∈ g.terms, Sized X (termN C)) (few : numTerms V ≤ (n + 1) ^ 2) (hq : 1 ≤ q)
    (high : ∀ g ∈ V, ∀ C ∈ g.terms, T.high C = true → (T.stand C).length ≤ q ∧ ∀ l ∈ T.stand C, l.p₀ = 0 ∧ l.p₁ ≤ n ∧ l.d ≤ lg n + 1)
    (hM : 2 * X + 1 ≤ M) (hM' : ((n : ℤ) + 1) ^ 2 * q ≤ M) (hl : (lg n : ℤ) + 1 ≤ M) : tookIn M (captureT n L T t).val := by
  obtain ⟨a, b, c, d⟩ := capture_val (n := n) (L := L) (T := T) (t := t)
  rw [hL] at a c d
  obtain ⟨-, d2, -⟩ := depth_spec n
  have len : ((takeAll n T t V).length : ℤ) ≤ M := by
    refine le_trans ?_ hM'
    exact_mod_cast (all_length hq V fun g hg C hC hf => (high g hg C hC hf).1).trans (Nat.mul_le_mul_right _ few)
  have q1 : (q : ℤ) ≤ M := by
    refine le_trans ?_ hM'
    exact_mod_cast Nat.le_mul_of_pos_left q (show 0 < (n + 1) ^ 2 by positivity)
  generalize (captureT n L T t).val = k at *
  obtain ⟨list, h, exits, cuts⟩ := k
  dsimp only at a b c d
  subst b c d
  refine ⟨by omega, ⟨by rw [← Array.length_toList, a]; exact len, fun x hx => ?_⟩, by omega, stab_in _ _ _ _ _ (by push_cast; omega) sized_nil, stab_in _ _ _ _ _ (by push_cast; omega) sized_nil⟩
  rw [a] at hx
  obtain ⟨g, hg, C, hC, ⟨-, rfl⟩ | ⟨hf, γ, l, hl', hp, rfl⟩⟩ := Ind.mem_all.1 hx
  all_goals
    have s := terms g hg C hC
    refine ⟨s.mono (by omega), ?_⟩
    obtain ⟨name, r₁, r₂, c₁, c₂⟩ := C
    obtain ⟨-, s⟩ := sized_cons.1 s
    obtain ⟨s1, s⟩ := sized_cons.1 s
    obtain ⟨s2, s⟩ := sized_cons.1 s
    obtain ⟨s3, s⟩ := sized_cons.1 s
    obtain ⟨s4, -⟩ := sized_cons.1 s
    have t4 := abs_le.1 s4
    have t3 := abs_le.1 s3
  · exact ⟨by push_cast; omega, ⟨s1.trans (by omega), s2.trans (by omega)⟩, ⟨s3.trans (by omega), by change |c₂ + 1| ≤ M; rw [abs_le]; omega⟩, by change ((depthOf n : ℕ) : ℤ) ≤ M; omega⟩
  · obtain ⟨u1, u2⟩ := high g hg _ hC hf
    obtain ⟨v1, v2, v3⟩ := u2 l (List.mem_of_getElem? hl')
    have v4 : γ < (T.stand ⟨name, r₁, r₂, c₁, c₂⟩).length := (List.getElem?_eq_some_iff.1 hl').1
    refine ⟨by omega, ⟨s1.trans (by omega), s2.trans (by omega)⟩, ⟨s3.trans (by omega), s4.trans (by omega), by change c₂ + 1 - c₁ ≤ M; omega⟩, ⟨?_, ?_⟩, ?_⟩
    · change |l.p₀| ≤ M; rw [v1, abs_zero]; omega
    · change |l.p₁ + 1| ≤ M; rw [abs_le]; omega
    · change (l.d : ℤ) ≤ M; omega

end RangeLIS.Curve.Size
