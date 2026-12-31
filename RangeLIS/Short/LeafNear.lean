import RangeLIS.Short.KindBase
import RangeLIS.Short.LeafLife

/-!
# Leaf units, part 3: a term looks at the points of its span only

**Paper (short proof):** `sec:calculation` ("`k` events concern its object: they are in the slab and have a height in the span"), `lem:steep` (a).

`spanOf I l w`: the place with the heights `(l, w]`.  **`trans_near`**, **`first_near`**, **`second_near`**: on a term with the span `(l, w]` transfer and legs of the whole place change by `seen … l w` patches.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open WaveLIS (Sorted score)
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.BelowHalf.Sel (Marks)

variable {b : ℕ} {W : Truth} {I : Place} {u D : ℕ} {l w : ℤ}

def spanOf (I : Place) (l w : ℤ) : Place := ⟨I.g, I.a, I.b, l, w, I.D₀⟩

theorem mem_span (hl : I.d ≤ l) (hw : w ≤ I.e) {c : PaperText.Below.Pt} : c ∈ (spanOf I l w).pop W D ↔ c ∈ I.pop W D ∧ l < c.2 ∧ c.2 ≤ w := by
  rw [Ind.Logs.mem_pop, Ind.Logs.mem_pop]
  change (c ∈ I.file W D ∧ (I.a < c.1 ∧ c.1 ≤ I.b) ∧ l < c.2 ∧ c.2 ≤ w) ↔ _
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨⟨a, b, by omega, by omega⟩, c⟩
  · rintro ⟨⟨a, b, -⟩, c⟩; exact ⟨a, b, c⟩

theorem score_span (hW : W.Ok b) (hl : I.d ≤ l) (hw : w ≤ I.e) {p r : PaperText.Below.Pt} (hp : l ≤ p.2) (hr : r.2 ≤ w) : score (ptsOf W (spanOf I l w) D) p r = score (ptsOf W I D) p r := by
  rw [score_self' hW p r (I := I)]
  refine score_pop hW (Ind.Tall.pop_single hW I D) fun c c1 c2 => ?_
  rw [mem_span hl hw]
  exact and_iff_left ⟨by omega, by omega⟩

theorem trans_span (hW : W.Ok b) (hl : I.d ≤ l) (hw : w ≤ I.e) {x z : ℤ} (hx : l ≤ x) (hz : z ≤ w) : transAt W (spanOf I l w) D x z = transAt W I D x z := by
  unfold transAt transfer
  rw [score_span hW hl hw (by exact hx) (by exact hz)]
  rfl

theorem first_span (hW : W.Ok b) (hl : I.d ≤ l) (hw : w ≤ I.e) {mk : ℤ → PaperText.Below.Pt} {Ω : ℤ} {x p : ℤ} (hx : l ≤ x) (hp : (mk p).2 ≤ w) :
    legFirst (ptsOf W (spanOf I l w) D) I.a mk Ω x p = legFirst (ptsOf W I D) I.a mk Ω x p := by
  unfold legFirst; rw [score_span hW hl hw (by exact hx) hp]

theorem second_span (hW : W.Ok b) (hl : I.d ≤ l) (hw : w ≤ I.e) {mk : ℤ → PaperText.Below.Pt} {Ω : ℤ} {p z : ℤ} (hz : z ≤ w) (hp : l ≤ (mk p).2) :
    legSecond (ptsOf W (spanOf I l w) D) I.b mk Ω p z = legSecond (ptsOf W I D) I.b mk Ω p z := by
  unfold legSecond; rw [score_span hW hl hw hp (by exact hz)]

/-- The events that a term sees are those of its span. -/
theorem seen_span (hl : I.d ≤ l) (hw : w ≤ I.e) : seen W I u D l w = ((spanOf I l w).own W u D).length := by
  unfold seen
  congr 1
  unfold Place.own
  rw [List.filter_filter]
  refine List.filter_congr fun v _ => ?_
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨a1, a2⟩ := of_decide_eq_true a
    obtain ⟨b1, b2, -, -⟩ := of_decide_eq_true b
    exact decide_eq_true ⟨b1, b2, a1, a2⟩
  · intro h
    obtain ⟨b1, b2, a1, a2⟩ := of_decide_eq_true h
    change l < v.c.2 at a1; change v.c.2 ≤ w at a2
    exact Bool.and_eq_true_iff.2 ⟨decide_eq_true ⟨a1, a2⟩, decide_eq_true ⟨b1, b2, by omega, by omega⟩⟩

/-- A near path between matrices with the same entries. -/
theorem Near.both {S : Shape} {k : ℕ} {M M' N N' : Mat} (hS : ∀ i i', S.Row i → S.Row i' → i ≤ i' → S.adm i ≤ S.adm i') (h : Path S k M M') (e : ∀ p j, S.Feas p j → N p j = M p j)
    (e' : ∀ p j, S.Feas p j → N' p j = M' p j) : Low.Near S k N N' := by
  obtain ⟨L, q, l⟩ := Low.Path.start hS h e
  exact ⟨L, q, fun p j f => (l p j f).trans (e' p j f).symm⟩

section
variable {x₀ x₁ z₀ z₁ p₀ p₁ : ℤ} {mk : ℤ → PaperText.Below.Pt}

theorem trans_near (hW : W.Ok b) (hI : I.a ≤ I.b) (h : u ≤ D) (hl : I.d ≤ l) (hw : w ≤ I.e) (hx : l ≤ x₀) (hz : z₁ ≤ w) : Low.Near (full x₀ x₁ z₀ z₁) (seen W I u D l w) (transAt W I u) (transAt W I D) := by
  rw [seen_span hl hw]
  refine Near.both (fun _ _ _ _ _ => le_rfl) (steep_a_path (Ω := Om W.n) (mk := fun z => (I.b, z)) (p₀ := 0) (p₁ := 0) (dates_own (I := spanOf I l w) hW h) (by have := (Om_big W.n).2; omega) x₀ x₁ z₀ z₁ hI (marks_ends hI 0 0)).1 ?_ ?_ <;>
  · intro p j f
    have := feas_full.1 f
    exact (trans_span hW hl hw (by omega) (by omega)).symm

theorem first_near (hW : W.Ok b) (hI : I.a ≤ I.b) (h : u ≤ D) (hl : I.d ≤ l) (hw : w ≤ I.e) (hm : Marks I.a I.b p₀ p₁ mk) (hx : l ≤ x₀) (hp : ∀ p, p₀ ≤ p → p ≤ p₁ → (mk p).2 ≤ w) :
    Low.Near (full x₀ x₁ p₀ p₁) (seen W I u D l w) (legFirst (ptsOf W I u) I.a mk (Om W.n)) (legFirst (ptsOf W I D) I.a mk (Om W.n)) := by
  rw [seen_span hl hw]
  refine Near.both (fun _ _ _ _ _ => le_rfl) (steep_a_path (Ω := Om W.n) (dates_own (I := spanOf I l w) hW h) (by have := (Om_big W.n).2; omega) x₀ x₁ 0 0 hI hm).2.1 ?_ ?_ <;>
  · intro x p f
    have := feas_full.1 f
    exact (first_span hW hl hw (by omega) (hp p this.2.1 this.2.2)).symm

theorem second_near (hW : W.Ok b) (hI : I.a ≤ I.b) (h : u ≤ D) (hl : I.d ≤ l) (hw : w ≤ I.e) (hm : Marks I.a I.b p₀ p₁ mk) (hz : z₁ ≤ w) (hp : ∀ p, p₀ ≤ p → p ≤ p₁ → l ≤ (mk p).2) :
    Low.Near (full p₀ p₁ z₀ z₁) (seen W I u D l w) (legSecond (ptsOf W I u) I.b mk (Om W.n)) (legSecond (ptsOf W I D) I.b mk (Om W.n)) := by
  rw [seen_span hl hw]
  refine Near.both (fun _ _ _ _ _ => le_rfl) (steep_a_path (Ω := Om W.n) (dates_own (I := spanOf I l w) hW h) (by have := (Om_big W.n).2; omega) 0 0 z₀ z₁ hI hm).2.2.1 ?_ ?_ <;>
  · intro p z f
    have := feas_full.1 f
    exact (second_span hW hl hw (by omega) (hp p this.1.1 this.1.2)).symm
end

end RangeLIS.Short
