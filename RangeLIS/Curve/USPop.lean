import RangeLIS.Curve.WNPart
import RangeLIS.Curve.USItem

/-!
# The points in the span of a term, by slots

**Paper:** `lem:joint`, `lem:layer-solvers`.

`popL W I b t`: the points of the group in the span of the box `b` at the date `t`, in one order.  So two states that list them right list the same (`pts_eq`), and a tale does not depend on a state.  `popL_score`: the raw scores of the group are those of this list.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open WaveLIS (Point Sorted score)
open RangeLIS.PaperText.Below (OneEach pl mem_pl pl_sorted ch ch_eq_score mem_btw btw)
open RangeLIS.Curve.Ind
open RangeLIS.BelowHalf.Meet (Shape Mat)

variable {W : Ind.Truth} {I : Ind.Place} {B n t : ℕ} {b : Box}

/-- **The points in the span of `b`** at the date `t`, by slots. -/
noncomputable def popL (W : Ind.Truth) (I : Ind.Place) (b : Box) (t : ℕ) : List Point := pl ((I.pop W t).filter fun c => b.Sees c.2)

theorem mem_popL {c : Point} : c ∈ popL W I b t ↔ c ∈ I.pop W t ∧ b.Sees c.2 := by unfold popL; rw [mem_pl, Finset.mem_filter]

theorem pop_file {c : Point} : c ∈ I.pop W t ↔ c ∈ I.file W t ∧ (I.a < c.1 ∧ c.1 ≤ I.b) ∧ I.d < c.2 ∧ c.2 ≤ I.e := Finset.mem_filter

theorem popL_spec (hW : W.Ok B) (hI : I.Ok W) (b : Box) (t : ℕ) : Sorted (popL W I b t) ∧ ((popL W I b t).map Prod.snd).Nodup ∧ (popL W I b t).length ≤ W.n := by
  have one := file_one hW I t
  have sub : ∀ c ∈ popL W I b t, c ∈ I.file W t := fun c hc => (pop_file.1 (mem_popL.1 hc).1).1
  have so : Sorted (popL W I b t) := pl_sorted fun c hc c' hc' e => one.slotInj c (pop_file.1 (Finset.mem_filter.1 hc).1).1 c' (pop_file.1 (Finset.mem_filter.1 hc').1).1 e
  have nd := heights_differ one so sub
  refine ⟨so, nd, ?_⟩
  have l := hI.labels
  have s : ((popL W I b t).map Prod.snd).toFinset ⊆ Finset.Ioc 0 (W.n : ℤ) := fun y hy => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
    have := (pop_file.1 (mem_popL.1 hc).1).2.2
    exact Finset.mem_Ioc.2 (by omega)
  have c := Finset.card_le_card s
  rw [List.toFinset_card_of_nodup nd, List.length_map, Int.card_Ioc] at c
  omega

/-- **The raw scores in the box.** -/
theorem popL_score (hW : W.Ok B) (hb : I.d ≤ b.r₁ ∧ b.c₂ ≤ I.e) {x j : ℤ} (hx : b.r₁ ≤ x) (hj : j ≤ b.c₂) : score (popL W I b t) (I.a, x) (I.b, j) = I.score W t x j := by
  have one := file_one hW I t
  have inj : PaperText.Below.SlotInj ((I.pop W t).filter fun c => b.Sees c.2) := fun c hc c' hc' e => one.slotInj c (pop_file.1 (Finset.mem_filter.1 hc).1).1 c' (pop_file.1 (Finset.mem_filter.1 hc').1).1 e
  unfold popL
  rw [← ch_eq_score inj]
  show ((ch _ _ _ : ℕ) : ℤ) = ((ch (I.file W t) (I.a, x) (I.b, j) : ℕ) : ℤ)
  congr 1
  unfold ch
  congr 1
  ext c
  rw [mem_btw, mem_btw, Finset.mem_filter, pop_file]
  show ((c ∈ I.file W t ∧ (I.a < c.1 ∧ c.1 ≤ I.b) ∧ I.d < c.2 ∧ c.2 ≤ I.e) ∧ b.r₁ < c.2 ∧ c.2 ≤ b.c₂) ∧ (I.a < c.1 ∧ x < c.2) ∧ (c.1 ≤ I.b ∧ c.2 ≤ j) ↔ c ∈ I.file W t ∧ (I.a < c.1 ∧ x < c.2) ∧ (c.1 ≤ I.b ∧ c.2 ≤ j)
  constructor
  · rintro ⟨⟨⟨a, _⟩, _⟩, b⟩; exact ⟨a, b⟩
  · rintro ⟨a, ⟨b, c⟩, d, e⟩; exact ⟨⟨⟨a, ⟨b, d⟩, by omega, by omega⟩, by omega, by omega⟩, ⟨b, c⟩, d, e⟩

/-- Two lists by slots with the same points are equal. -/
theorem slots_ext : ∀ {A B : List Point}, A.Pairwise (fun x y => x.1 < y.1) → B.Pairwise (fun x y => x.1 < y.1) → (∀ x, x ∈ A ↔ x ∈ B) → A = B
  | [], [], _, _, _ => rfl
  | [], y :: B, _, _, h => absurd ((h y).2 List.mem_cons_self) List.not_mem_nil
  | x :: A, [], _, _, h => absurd ((h x).1 List.mem_cons_self) List.not_mem_nil
  | x :: A, y :: B, hA, hB, h => by
    obtain ⟨a1, a2⟩ := List.pairwise_cons.1 hA
    obtain ⟨b1, b2⟩ := List.pairwise_cons.1 hB
    have e : x = y := by
      rcases List.mem_cons.1 ((h x).1 List.mem_cons_self) with h1 | h1
      · exact h1
      rcases List.mem_cons.1 ((h y).2 List.mem_cons_self) with h2 | h2
      · exact h2.symm
      exact absurd ((a1 y h2).trans (b1 x h1)) (lt_irrefl _)
    subst e
    refine congrArg _ (slots_ext a2 b2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
    · rcases List.mem_cons.1 ((h z).1 (List.mem_cons_of_mem _ hz)) with rfl | h1
      · exact absurd (a1 z hz) (lt_irrefl _)
      · exact h1
    · rcases List.mem_cons.1 ((h z).2 (List.mem_cons_of_mem _ hz)) with rfl | h1
      · exact absurd (b1 z hz) (lt_irrefl _)
      · exact h1

/-- **What a term answers for its points.** -/
theorem pts_eq (hW : W.Ok B) (hI : I.Ok W) {K D : ℕ} {M : Meaning} {T : TermKit} {g : Gen} {C : Term} (h : PtsAre K W I M T D g C) (ht : I.Serving W M.G g D t) : (T.pts C t).val = popL W I C.dom t ∧ (T.pts C t).cost ≤ K * ((popL W I C.dom t).length + 1) := by
  obtain ⟨h1, h2, h3⟩ := h t ht
  have e : (T.pts C t).val = popL W I C.dom t := slots_ext h2 (popL_spec hW hI C.dom t).1 fun c => (h1 c).trans mem_popL.symm
  exact ⟨e, by rw [← e]; exact h3⟩

end RangeLIS.Curve.Quest
