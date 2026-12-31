import RangeLIS.PaperText.FPieceDefs
import RangeLIS.PaperText.FHigh

/-!
# Reading a small piece (a section of an earlier version of the text, "Reading"): the value

`termVal_eq`: in a good term the piece computes the true maximum over the rows.  `read_eq`: Lemma "Small piece"(e),
the value.  The comparisons go through `m ≤ …` for all numbers `m`.
-/

namespace RangeLIS.PaperText.Below
open Finset

/-! ### `WithBot` -/

theorem eq_of_coe_le {A B : WithBot ℤ} (h : ∀ m : ℤ, (m : WithBot ℤ) ≤ A ↔ (m : WithBot ℤ) ≤ B) : A = B := by
  apply le_antisymm
  · cases A with
    | bot => exact bot_le
    | coe m => exact (h m).1 le_rfl
  · cases B with
    | bot => exact bot_le
    | coe m => exact (h m).2 le_rfl

theorem le_of_coe_le {A B : WithBot ℤ} (h : ∀ m : ℤ, (m : WithBot ℤ) ≤ A → (m : WithBot ℤ) ≤ B) : A ≤ B := by
  cases A with
  | bot => exact bot_le
  | coe m => exact h m le_rfl

theorem coe_le_sup {ι : Type*} {S : Finset ι} {f : ι → WithBot ℤ} {m : ℤ} :
    (m : WithBot ℤ) ≤ S.sup f ↔ ∃ i ∈ S, (m : WithBot ℤ) ≤ f i := Finset.le_sup_iff (WithBot.bot_lt_coe m)

theorem coe_le_maxW {R : Finset ℤ} {w : ℤ → ℤ} {m : ℤ} :
    (m : WithBot ℤ) ≤ maxW R w ↔ ∃ s ∈ R, m ≤ w s := by
  unfold maxW; rw [coe_le_sup]; simp only [WithBot.coe_le_coe]

theorem coe_le_add {A : WithBot ℤ} {m c : ℤ} : (m : WithBot ℤ) ≤ A + (c : WithBot ℤ) ↔ ((m - c : ℤ) : WithBot ℤ) ≤ A := by
  cases A with
  | bot => simp
  | coe k =>
    rw [← WithBot.coe_add, WithBot.coe_le_coe, WithBot.coe_le_coe]; omega

namespace Piece
variable {Q : ℕ} {χ : Fin Q → ℕ} {pc : Piece} {P : Finset Pt} {η : Term} {l z s : ℤ} {ω : ℤ → ℤ}

theorem mem_used : s ∈ pc.used η l z ↔ s ∈ η.rows pc.P₀ pc.a pc.b pc.S ∧ l ≤ s ∧ s ≤ z := by
  simp [used]

theorem coe_le_second {L : Finset Pt} {m : ℤ} : (m : WithBot ℤ) ≤ pc.second P η L l ω z ↔
    ∃ p ∈ L, p.2 ≤ z ∧ ∃ s ∈ pc.used η l p.2, m ≤ ω s + ch P (pc.a, s) p + ch P p (pc.b, z) := by
  unfold second
  rw [coe_le_sup]
  constructor
  · rintro ⟨p, hp, h⟩
    rw [coe_le_add, first, coe_le_maxW] at h
    obtain ⟨s, hs, h⟩ := h
    rw [mem_filter] at hp
    exact ⟨p, hp.1, hp.2, s, hs, by omega⟩
  · rintro ⟨p, h1, h2, s, hs, h⟩
    refine ⟨p, mem_filter.2 ⟨h1, h2⟩, ?_⟩
    rw [coe_le_add, first, coe_le_maxW]
    exact ⟨s, hs, by omega⟩

/-- The pivots of the layers lie in the slab. -/
theorem lay_mem {q : Fin Q} {p : Pt} (hp : p ∈ pc.lay χ η q) : pc.a ≤ p.1 ∧ p.1 ≤ pc.b := by
  have := (mem_btw.1 (mem_layerAt hp).1).2
  exact ⟨this.1.1.le, this.2.1⟩

/-- "By (offer) no layer offers too much". -/
theorem second_le (hP : OneEach P) (q : Fin Q) : pc.second P η (pc.lay χ η q) l ω z ≤ pc.trueVal P η l ω z := by
  refine le_of_coe_le fun m h => ?_
  obtain ⟨p, hp, h1, s, hs, h2⟩ := coe_le_second.1 h
  rw [mem_used] at hs
  rw [trueVal, coe_le_maxW]
  refine ⟨s, mem_used.2 ⟨hs.1, hs.2.1, hs.2.2.trans h1⟩, h2.trans ?_⟩
  have := offer_le hP.slotInj (lay_mem hp).1 (lay_mem hp).2 hs.2.2 h1
  unfold offer at this
  omega

/-- A layer that hits the pair of a row and `z` offers the row "with its true value". -/
theorem le_second_of_hit {L : Finset Pt} (hs : s ∈ pc.used η l z) (h : Hits P pc.a pc.b L s z) :
    ((ω s + tr P pc.a pc.b s z : ℤ) : WithBot ℤ) ≤ pc.second P η L l ω z := by
  obtain ⟨p, hp, h1, h2, h3⟩ := h
  rw [mem_used] at hs
  rw [coe_le_second]
  refine ⟨p, hp, h2, s, mem_used.2 ⟨hs.1, hs.2.1, h1⟩, ?_⟩
  unfold offer at h3
  omega

/-- So a layer that hits the pair of a best row of the term has the value of the term. -/
theorem second_eq_of_hit (hP : OneEach P) {q : Fin Q} (hs : s ∈ pc.used η l z)
    (hb : pc.trueVal P η l ω z = ((ω s + tr P pc.a pc.b s z : ℤ) : WithBot ℤ))
    (h : Hits P pc.a pc.b (pc.lay χ η q) s z) :
    pc.second P η (pc.lay χ η q) l ω z = pc.trueVal P η l ω z :=
  le_antisymm (second_le hP q) (hb ▸ le_second_of_hit hs h)

/-- In a good term some layer (even more than `3Q/4`) hits a given pair. -/
theorem exists_hit (hg : η.Good pc.P₀ pc.a pc.b pc.S χ P) (hh : η.isHigh) (hs : s ∈ pc.used η l z)
    (hz : z ∈ η.ends pc.P₀ pc.a pc.b pc.S) : ∃ q, Hits P pc.a pc.b (pc.lay χ η q) s z := by
  have h1 := hg hh s z ⟨(mem_used.1 hs).1, hz, (mem_used.1 hs).2.2⟩
  unfold GoodPair at h1
  have : (univ.filter fun q => Hits P pc.a pc.b (layer pc.P₀ pc.a pc.b (η.x₁ pc.P₀ pc.a pc.b pc.S)
      (η.z₂ pc.P₀ pc.a pc.b pc.S) (χ q)) s z).Nonempty := card_pos.1 (by omega)
  obtain ⟨q, hq⟩ := this
  exact ⟨q, (mem_filter.1 hq).2⟩

/-- **The value of a term** is right if the term is good. -/
theorem termVal_eq (hP : OneEach P) (hg : η.Good pc.P₀ pc.a pc.b pc.S χ P)
    (hz : z ∈ η.ends pc.P₀ pc.a pc.b pc.S) : pc.termVal χ P η l ω z = pc.trueVal P η l ω z := by
  unfold termVal
  split_ifs with hh
  · refine le_antisymm (Finset.sup_le fun q _ => second_le hP q) (le_of_coe_le fun m h => ?_)
    rw [trueVal, coe_le_maxW] at h
    obtain ⟨s, hs, h⟩ := h
    obtain ⟨q, hq⟩ := exists_hit hg hh hs hz
    rw [coe_le_sup]
    exact ⟨q, mem_univ q, le_trans (WithBot.coe_le_coe.2 h) (le_second_of_hit hs hq)⟩
  · rfl

/-! ### All terms together -/

theorem mem_at {z : ℤ} : η ∈ pc.at_ z ↔ η ∈ pc.terms ∧ z ∈ η.ends pc.P₀ pc.a pc.b pc.S := mem_filter

/-- "by Lemma "Terms"(a) the starts of these terms are exactly the rows `s ≤ z`". -/
theorem rows_cover (h : pc.Valid) (hl : pc.xm ≤ l) (hz : z ≤ pc.xp) :
    s ∈ Icc l z ↔ ∃ η ∈ pc.at_ z, s ∈ pc.used η l z := by
  constructor
  · intro hs
    rw [mem_Icc] at hs
    obtain ⟨η, ⟨h1, h2, h3, -⟩, -⟩ := terms_unique (P₀ := pc.P₀) (a := pc.a) (b := pc.b) (Pm := pc.S) h.size
      (hl.trans hs.1) hs.2 hz
    exact ⟨η, mem_at.2 ⟨h1, h3⟩, mem_used.2 ⟨h2, hs⟩⟩
  · rintro ⟨η, -, h2⟩
    exact mem_Icc.2 (mem_used.1 h2).2

/-- The output is the largest `V_η`. -/
theorem out_eq (h : pc.Valid) (hl : pc.xm ≤ l) (hz : z ≤ pc.xp) :
    out P pc.a pc.b l ω z = (pc.at_ z).sup fun η => pc.trueVal P η l ω z := by
  refine eq_of_coe_le fun m => ?_
  rw [out, coe_le_maxW, coe_le_sup]
  constructor
  · rintro ⟨s, hs, h1⟩
    obtain ⟨η, h2, h3⟩ := (rows_cover h hl hz).1 hs
    exact ⟨η, h2, by rw [trueVal, coe_le_maxW]; exact ⟨s, h3, h1⟩⟩
  · rintro ⟨η, h2, h1⟩
    rw [trueVal, coe_le_maxW] at h1
    obtain ⟨s, h3, h1⟩ := h1
    exact ⟨s, (rows_cover h hl hz).2 ⟨η, h2, h3⟩, h1⟩

/-- **Lemma "Small piece"(e), the value**: "So `g_i(z)` is the largest maximum of these terms … So the value is right."
No condition on the input is used (see the text: "The conditions of the lemma on `ω_i` are needed only at the
birth", for the selector). -/
theorem read_eq (h : pc.Valid) (hP : OneEach P) (hg : pc.Good χ P) (hl : pc.xm ≤ l) (hz : z ≤ pc.xp) :
    pc.read χ P l ω z = out P pc.a pc.b l ω z := by
  rw [out_eq h hl hz]
  refine Finset.sup_congr rfl fun η hη => ?_
  have := mem_filter.1 hη
  exact termVal_eq hP (hg η this.1) this.2

/-- **Lemma "Small piece"(f)**: "For (f) we look for the term of the pair and read the short transfer, or the best offer
of all pivots of all layers." -/
theorem raw_eq (hP : OneEach P) (hg : pc.Good χ P) {x : ℤ} (hη : η ∈ pc.terms)
    (hm : η.Mem pc.P₀ pc.a pc.b pc.S x z) (hh : η.isHigh) :
    IsGreatest {o : ℕ | ∃ q, ∃ p ∈ pc.lay χ η q, x ≤ p.2 ∧ p.2 ≤ z ∧ o = ch P (pc.a, x) p + ch P p (pc.b, z)}
      (tr P pc.a pc.b x z) :=
  best_offer hP.slotInj _ (fun _ _ hp => lay_mem hp)
    (exists_hit (l := x) (hg η hη) hh (mem_used.2 ⟨hm.1, le_rfl, hm.2.2⟩) hm.2.1)

end Piece
end RangeLIS.PaperText.Below
