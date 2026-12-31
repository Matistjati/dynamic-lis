module

public import RangeLIS.BelowHalf.MeetOrder
public import Mathlib.Data.Int.ConditionallyCompleteOrder

/-!
# Masks: the ends of their rows, also over empty rows

A mask contains the rectangle between any two of its members of which one is `≤` the other. Each row is then an interval, and if an empty
row gets twice the same end, chosen as the lower end of the last nonempty row before it, both ends do not increase over **all** rows.
`exists_band` is this for any such set, so it can be used for the rows and, turned, for the columns.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Meet

/-- The mask with rows and columns exchanged. -/
theorem Boxed.flip {A : ℤ → ℤ → Prop} (h : Boxed A) : Boxed fun x z => A z x :=
  fun s t j k z x h1 h2 a b c d => h j k s t x z h1 h2 c d a b

/-- **Ends of the rows of a mask**, monotone over all rows, with `α z = β z` in an empty row. -/
theorem exists_band {A : ℤ → ℤ → Prop} (box : Boxed A) {c d : ℤ} (hcd : c ≤ d) (bd : ∀ z x, A z x → c ≤ x ∧ x < d) :
    ∃ α β : ℤ → ℤ, Antitone α ∧ Antitone β ∧ (∀ z, c ≤ α z ∧ α z ≤ β z ∧ β z ≤ d) ∧ ∀ z x, A z x ↔ α z ≤ x ∧ x < β z := by
  classical
  let E : ℤ → Set ℤ := fun z => {x | (∃ w ≤ z, A w x) ∨ x = d}
  have Ene : ∀ z, (E z).Nonempty := fun z => ⟨d, .inr rfl⟩
  have Ebd : ∀ z, BddBelow (E z) := fun z => ⟨c, by
    rintro x (⟨w, _, h⟩ | rfl)
    · exact (bd _ _ h).1
    · exact hcd⟩
  let α : ℤ → ℤ := fun z => sInf (E z)
  have αmem : ∀ z, α z ∈ E z := fun z => Int.csInf_mem (Ene z) (Ebd z)
  have αle : ∀ z, ∀ x ∈ E z, α z ≤ x := fun z x hx => csInf_le (Ebd z) hx
  have αrow : ∀ z x, A z x → A z (α z) ∧ α z ≤ x := by
    intro z x h
    have h1 : α z ≤ x := αle z x (.inl ⟨z, le_rfl, h⟩)
    rcases αmem z with ⟨w, hw, h2⟩ | h2
    · exact ⟨box w z (α z) x z (α z) h2 h hw le_rfl le_rfl h1, h1⟩
    · have := (bd z x h).2
      omega
  have last : ∀ z, (∃ x, A z x) → ∃ y, A z y ∧ ∀ x, A z x → x ≤ y := by
    rintro z ⟨x, hx⟩
    have ne : {x | A z x}.Nonempty := ⟨x, hx⟩
    have bb : BddAbove {x | A z x} := ⟨d, fun x hx => (bd z x hx).2.le⟩
    exact ⟨sSup {x | A z x}, Int.csSup_mem ne bb, fun x hx => le_csSup bb hx⟩
  choose! g hg gmax using last
  let β : ℤ → ℤ := fun z => if ∃ x, A z x then g z + 1 else α z
  have βy : ∀ z, (∃ x, A z x) → β z = g z + 1 := fun z h => if_pos h
  have βn : ∀ z, (¬ ∃ x, A z x) → β z = α z := fun z h => if_neg h
  have αd : ∀ z, α z ≤ d := fun z => αle z d (.inr rfl)
  have αanti : Antitone α := fun s t hst => by
    refine αle t _ ?_
    rcases αmem s with ⟨w, hw, h⟩ | h
    · exact .inl ⟨w, hw.trans hst, h⟩
    · exact .inr h
  have αβ : ∀ z, α z ≤ β z := fun z => by
    by_cases h : ∃ x, A z x
    · rw [βy z h]; have := (αrow z _ (hg z h)).2; omega
    · rw [βn z h]
  refine ⟨α, β, αanti, ?_, fun z => ⟨?_, αβ z, ?_⟩, ?_⟩
  · intro s t hst
    by_cases ht : ∃ x, A t x
    · have h1 := hg t ht
      rw [βy t ht]
      by_cases hs : ∃ x, A s x
      · rw [βy s hs]
        by_contra hc
        have := gmax s hs _ (box s t (g s) (g t) s (g t) (hg s hs) h1 le_rfl hst (by omega) le_rfl)
        omega
      · rw [βn s hs]
        rcases αmem s with ⟨w, hw, h⟩ | h
        · by_contra hc
          exact hs ⟨α s, box w t (α s) (g t) s (α s) h h1 hw hst le_rfl (by omega)⟩
        · have := (bd t _ h1).2
          omega
    · rw [βn t ht]
      exact (αanti hst).trans (αβ s)
  · exact le_csInf (Ene z) (by
      rintro x (⟨w, _, h⟩ | rfl)
      · exact (bd _ _ h).1
      · exact hcd)
  · by_cases h : ∃ x, A z x
    · rw [βy z h]; have := (bd z _ (hg z h)).2; omega
    · rw [βn z h]; exact αd z
  · intro z x
    constructor
    · intro h
      refine ⟨(αrow z x h).2, ?_⟩
      rw [βy z ⟨x, h⟩]
      have := gmax z ⟨x, h⟩ x h
      omega
    · rintro ⟨h1, h2⟩
      by_cases h : ∃ x, A z x
      · rw [βy z h] at h2
        exact box z z (α z) (g z) z x (αrow z _ (hg z h)).1 (hg z h) le_rfl le_rfl h1 (by omega)
      · rw [βn z h] at h2
        omega

variable {S : Shape} {M M' : Mat} {A : ℤ → ℤ → Prop}

/-- The ends of the mask columns exist: both do not increase with the argument. -/
theorem Edit.exists_cols (h : Edit S M M' A) (hc : S.lo ≤ S.hi) :
    ∃ a e : ℤ → ℤ, Antitone a ∧ Antitone e ∧ ∀ z x, A z x ↔ a x ≤ z ∧ z < e x := by
  obtain ⟨a, e, h1, h2, _, h4⟩ := exists_band h.box.flip hc fun x z ha => (h.sub z x ha).1
  exact ⟨a, e, h1, h2, fun z x => h4 x z⟩

/-- The empty mask: an event on the weights leaves the matrix. -/
theorem edit_none (S : Shape) (M : Mat) : Edit S M M fun _ _ => False :=
  ⟨fun _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ _ _ => rfl⟩

theorem ends_none (S : Shape) (c : ℤ) : MaskEnds S (fun _ _ => False) (fun _ => c) fun _ => c :=
  ⟨fun _ _ x => ⟨False.elim, fun h => by omega⟩, fun _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl⟩

end RangeLIS.BelowHalf.Meet
