import RangeLIS.PaperText.FLibTerms
import RangeLIS.BelowHalf.PieceFinal

/-!
# Translation to the library, third part: a small piece of the text is a piece (`Spot`) of the library
-/

namespace RangeLIS.PaperText.Below
open Finset
open RangeLIS.BelowHalf.Piece (Spot Ink Setup Covered Turns shifted)

variable {P P₀ : Finset Pt} {a b l x z α β : ℤ} {ω : ℤ → ℤ} {Q : ℕ} {χ : Fin Q → ℕ} {n K κ : ℕ}

namespace Piece
variable (pc : Piece)

/-- The points of the piece, by slot. -/
noncomputable def list (P : Finset Pt) : List Pt := pl (btw P (pc.a, pc.xm) (pc.b, pc.xp))

/-- The piece in the library: `n` bounds all sizes, there are 256 classes to a scale, `K` inputs with the numbers
`0,…,K-1`, and the random numbers `χ`. -/
def spot (n K : ℕ) (χ : Fin Q → ℕ) : Spot := ⟨n, pc.S, 256, List.ofFn χ, pc.a, pc.b, pc.xm, pc.xp, 0, K - 1⟩

/-- The conditions of Lemma "Small piece" on the inputs at the birth, for inputs that are given by programs: input `i`
is `ω_i(s) = (I.wt i s).val` for the heights `s ≥ l_i = (I.low i).val`.  Every value is read in at most `κ` steps.
`n` bounds the coordinates. -/
structure Reads (n K κ : ℕ) (I : Ink) : Prop where
  few : K ≤ pc.S
  size : pc.S ≤ n
  slots : pc.b - pc.a ≤ n
  low : 0 ≤ pc.xm
  high : pc.xp ≤ n
  start : ∀ i : ℤ, 0 ≤ i → i < K → pc.xm ≤ (I.low i).val ∧ (I.low i).val ≤ pc.xp
  later : ∀ i i' : ℤ, 0 ≤ i → i ≤ i' → i' < K → (I.low i).val ≤ (I.low i').val
  mono : ∀ i s : ℤ, 0 ≤ i → i < K → (I.low i).val ≤ s → s + 1 ≤ pc.xp → (I.wt i s).val ≤ (I.wt i (s + 1)).val
  cross : ∀ i i' s s' : ℤ, 0 ≤ i → i < i' → i' < K → (I.low i').val ≤ s → s < s' → s' ≤ pc.xp →
    (I.wt i s').val + (I.wt i' s).val ≤ (I.wt i s).val + (I.wt i' s').val
  time : (∀ i s : ℤ, 0 ≤ i → i < K → (I.low i).val ≤ s → s ≤ pc.xp → (I.wt i s).cost ≤ κ) ∧ ∀ i : ℤ, 0 ≤ i → i < K → (I.low i).cost ≤ κ

variable {pc}

theorem list_sorted (hP : OneEach P) : WaveLIS.Sorted (pc.list P) := pl_sorted (btw_inj hP.slotInj _ _)

theorem mem_list {c : Pt} : c ∈ pc.list P ↔ c ∈ P ∧ (pc.a < c.1 ∧ pc.xm < c.2) ∧ c.1 ≤ pc.b ∧ c.2 ≤ pc.xp := by
  unfold list; rw [mem_pl, mem_btw]; rfl

/-- The points of a piece have different heights in `(x₋,x₊]`, so there are at most `n` of them. -/
theorem holds (hP : OneEach P) (h1 : 0 ≤ pc.xm) (h2 : pc.xp ≤ n) : (pc.spot n K χ).Holds (pc.list P) where
  sorted := list_sorted hP
  heights := (pl_nodup _).map_on fun c hc d hd e => hP c (mem_list.1 hc).1 d (mem_list.1 hd).1 (.inr e)
  inside c hc := by obtain ⟨-, ⟨k1, k2⟩, k3, k4⟩ := mem_list.1 hc; exact ⟨⟨k1, k3⟩, k2, k4⟩
  size := by
    unfold list
    rw [pl_length]
    have h3 : (btw P (pc.a, pc.xm) (pc.b, pc.xp)).card ≤ (Ioc (0 : ℤ) n).card := by
      refine card_le_card_of_injOn Prod.snd (fun c hc => ?_) fun c hc d hd e => ?_
      · have := (mem_btw.1 (mem_coe.1 hc)).2
        exact mem_coe.2 (mem_Ioc.2 ⟨h1.trans_lt this.1.2, this.2.2.trans h2⟩)
      · exact hP c (mem_btw.1 (mem_coe.1 hc)).1 d (mem_btw.1 (mem_coe.1 hd)).1 (.inr e)
    rw [Int.card_Ioc] at h3
    simpa [spot] using h3

/-- The conditions of the library on the installation. -/
theorem setup_good (h : pc.Valid) (h0 : OneEach pc.P₀) {I : Ink} (hr : pc.Reads n K κ I) :
    (⟨pc.spot n K χ, pc.list pc.P₀, I, κ⟩ : Setup).Good := by
  have ix : ∀ i, (pc.spot n K χ).n0 ≤ i → i ≤ (pc.spot n K χ).n1 → 0 ≤ i ∧ i < K := fun i h1 h2 => by
    simp only [spot] at h1 h2; omega
  constructor
  · refine ⟨⟨h.size, hr.size⟩, by simp [spot], ⟨h.slab, hr.slots⟩, ⟨hr.low, h.range, hr.high⟩, ?_⟩
    have := hr.few.trans hr.size
    simp only [spot]; omega
  · exact holds h0 hr.low hr.high
  · constructor
    · intro i h1 h2; exact hr.start i (ix i h1 h2).1 (ix i h1 h2).2
    · intro i k h1 h2 h3; exact hr.later i k (ix i h1 (h2.trans h3)).1 h2 (ix k (h1.trans h2) h3).2
    · intro i t h1 h2 h3 h4; exact hr.mono i t (ix i h1 h2).1 (ix i h1 h2).2 h3 h4
    · intro i k t u h1 h2 h3 h4 h5 h6
      rcases h2.eq_or_lt with rfl | h2
      · change (I.wt i u).val + (I.wt i t).val ≤ (I.wt i t).val + (I.wt i u).val
        rw [add_comm]
      rcases h5.eq_or_lt with rfl | h5
      · exact le_rfl
      · exact hr.cross i k t u (ix i h1 (h2.le.trans h3)).1 h2 (ix k (h1.trans h2.le) h3).2 h4 h5 h6
  · exact ⟨fun i t h1 h2 h3 h4 => ⟨rfl, hr.time.1 i t (ix i h1 h2).1 (ix i h1 h2).2 h3 h4⟩,
      fun i h1 h2 => ⟨rfl, hr.time.2 i (ix i h1 h2).1 (ix i h1 h2).2⟩⟩

/-- Only the points of the piece matter for the offers of its pivots. -/
theorem goodPair_box {x₁ z₂ : ℤ} (h1 : pc.xm ≤ x₁) (h2 : z₂ ≤ pc.xp) (hx : x₁ ≤ x) (hz : z ≤ z₂)
    (h : GoodPair χ P₀ P pc.a pc.b x₁ z₂ x z) : GoodPair χ P₀ (btw P (pc.a, pc.xm) (pc.b, pc.xp)) pc.a pc.b x₁ z₂ x z := by
  unfold GoodPair at *
  refine h.trans_le (Nat.mul_le_mul_left _ (card_le_card fun q hq => ?_))
  rw [mem_filter] at hq ⊢
  refine ⟨hq.1, ?_⟩
  obtain ⟨p, p1, p2, p3, p4⟩ := hq.2
  obtain ⟨-, ⟨q1, q2⟩, q3, q4⟩ := mem_btw.1 (mem_layerAt p1).1
  refine ⟨p, p1, p2, p3, ?_⟩
  rw [tr_box (h1.trans hx) (hz.trans h2), ← p4]
  unfold offer ch
  rw [btw_btw (u := (pc.a, pc.xm)) (v := (pc.b, pc.xp)) (u' := (pc.a, x)) (v' := p) ⟨le_rfl, h1.trans hx⟩ ⟨q3, q4.trans h2⟩,
    btw_btw (u := (pc.a, pc.xm)) (v := (pc.b, pc.xp)) (u' := p) (v' := (pc.b, z)) ⟨q1.le, (h1.trans_lt q2).le⟩ ⟨le_rfl, hz.trans h2⟩]

/-- **"All high rectangles of the piece are good" gives the hypothesis of the library.** -/
theorem covered (h : pc.Valid) (h0 : OneEach pc.P₀) (hP : OneEach P) (hg : pc.Good χ P) :
    Covered (pc.spot n K χ) (pc.list pc.P₀) (pc.list P) := by
  intro e he hk
  obtain ⟨h1, η, h2, h3, h4, h5, h6⟩ := entries_high (Pm := pc.S) h0.slotInj h.size (pc.xp - pc.xm).toNat pc.xm pc.xp 0 h.range le_rfl e he hk
  rw [h1]
  refine cert_of_good h0.slotInj (btw_inj hP.slotInj _ _) fun x z hxz => ?_
  obtain ⟨r1, r2⟩ := termsAux_range _ _ _ η h2
  have m := (h4 x z).1 hxz
  have g := hg η h2 h3 x z m
  rw [← h5, ← h6] at g
  refine goodPair_box ?_ ?_ hxz.1 hxz.2.2.2.1 g
  · rw [h5]; exact (r1 _ (lo_mem ⟨x, m.1⟩)).1
  · rw [h6]; exact (r2 _ (hi_mem ⟨z, m.2.1⟩)).2

/-! ### Outputs -/

theorem strip_list (hP : OneEach P) (h1 : pc.xm ≤ x) (h2 : z ≤ pc.xp) :
    BelowHalf.strip (pc.list P) pc.a pc.b x z = tr P pc.a pc.b x z := by
  unfold list; rw [strip_tr (btw_inj hP.slotInj _ _), tr_box h1 h2]

theorem out_iff (hP : OneEach P) (h1 : pc.xm ≤ l) (h2 : z ≤ pc.xp) (v : ℤ) :
    (pc.spot n K χ).Out (pc.list P) l ω z v ↔ out P pc.a pc.b l ω z = v := by
  unfold out
  rw [maxW_eq_coe]
  have key : ∀ t, l ≤ t → (pc.spot n K χ).bid (pc.list P) ω t z = ω t + tr P pc.a pc.b t z := fun t ht => by
    unfold Spot.bid; exact congrArg _ (strip_list hP (h1.trans ht) h2)
  constructor
  · rintro ⟨⟨t, ht, e⟩, hm⟩
    exact ⟨⟨t, mem_Icc.2 ht, by rw [e, key t ht.1]⟩, fun s hs => hm ⟨s, mem_Icc.1 hs, (key s (mem_Icc.1 hs).1).symm⟩⟩
  · rintro ⟨⟨t, ht, e⟩, hm⟩
    refine ⟨⟨t, mem_Icc.1 ht, by rw [key t (mem_Icc.1 ht).1, e]⟩, ?_⟩
    rintro v' ⟨s, hs, rfl⟩
    rw [key s hs.1]; exact hm s (mem_Icc.2 hs)

theorem wins_iff (hP : OneEach P) (h1 : pc.xm ≤ l) (h2 : z ≤ pc.xp) (s : ℤ) :
    (pc.spot n K χ).Wins (pc.list P) l ω z s ↔ Best P pc.a pc.b l ω z s := by
  unfold Spot.Wins Best
  rw [mem_Icc]
  refine and_congr_right fun hs => ?_
  rw [out_iff hP h1 h2]
  unfold Spot.bid
  rw [show BelowHalf.strip (pc.list P) (pc.spot n K χ).x₀ (pc.spot n K χ).x₁ s z = _ from strip_list hP (h1.trans hs.1) h2]

/-- An event of the text is an edit of the library. -/
theorem turns {e : Ev} (hP : OneEach P) (he : e.Ok P) (hb : e.InBox pc.a pc.b pc.xm pc.xp) :
    Turns e.ins e.c (pc.list P) (pc.list (e.app P)) := by
  have hc : ∀ {R : Finset Pt}, e.c ∈ R → e.c ∈ pc.list R := fun h => mem_list.2 ⟨h, ⟨hb.1, hb.2.2.1⟩, hb.2.1, hb.2.2.2⟩
  have er : ∀ {R R' : Finset Pt}, OneEach R → OneEach R' → R' = R.erase e.c → pc.list R' = (pc.list R).erase e.c := by
    intro R R' h1 h2 h
    refine sorted_ext (list_sorted h2) ((list_sorted h1).sublist List.erase_sublist) fun c => ?_
    have nd : (pc.list R).Nodup := pl_nodup _
    rw [nd.mem_erase_iff, mem_list, mem_list, h, mem_erase, and_assoc]
  have h' := Ev.one_app hP he
  unfold Turns
  unfold Ev.Ok at he
  unfold Ev.app at h' ⊢
  cases hi : e.ins
  · simp only [hi, Bool.false_eq_true, ite_false] at he h' ⊢
    exact ⟨hc he, er hP h' rfl⟩
  · simp only [hi, ite_true] at he h' ⊢
    exact ⟨hc (mem_insert_self _ _), er h' hP (erase_insert he.1).symm⟩

end Piece
end RangeLIS.PaperText.Below
