import RangeLIS.PaperText.FTilingMain
import RangeLIS.PaperText.FReplayMain
import RangeLIS.PaperText.FRanks

/-!
# High rectangles of the outer level (a section of an earlier version of the text): equation (high-query), and that the two routes of a layer are routes
-/

namespace RangeLIS.PaperText.Below
open Finset

variable {P P₀ : Finset Pt} {a b x₁ z₂ x z : ℤ} {Q : ℕ} {χ : Fin Q → ℕ}

/-- **Equation (high-query)**: "The rectangle is good, so a query is the best offer of all pivots:
`T(x,z) = max_{p : x ≤ p₂ ≤ z} (ch((0,x),p) + ch(p,(X,z)))`", over all pivots of all layers.  `P₀` are the points at the
start of the epoch, `P` the present ones; the partition has the slab of all slots, all heights, and any limits `Pm`, `V`
(the text: `S²` and `H`).  Difference: none. -/
theorem eq_high_query (hP : OneEach P) {X n : ℤ} {Pm V : ℕ} {η : Term}
    (hη : η ∈ terms P₀ 0 X Pm V 0 n) (hh : η.isHigh) (hg : η.Good P₀ 0 X V χ P) (hm : η.Mem P₀ 0 X V x z) :
    IsGreatest {o : ℕ | ∃ q, ∃ p ∈ layer P₀ 0 X (η.x₁ P₀ 0 X V) (η.z₂ P₀ 0 X V) (χ q),
      x ≤ p.2 ∧ p.2 ≤ z ∧ o = ch P (0, x) p + ch P p (X, z)} (tr P 0 X x z) := by
  have h1 := hg hh x z hm
  unfold GoodPair at h1
  obtain ⟨q, hq⟩ : (univ.filter fun q => Hits P 0 X (layer P₀ 0 X (η.x₁ P₀ 0 X V) (η.z₂ P₀ 0 X V) (χ q)) x z).Nonempty :=
    card_pos.1 (by omega)
  refine best_offer hP.slotInj _ (fun q p hp => ?_) ⟨q, (mem_filter.1 hq).2⟩
  have := (mem_btw.1 (mem_layerAt hp).1).2
  exact ⟨this.1.1.le, this.2.1⟩

/-- "`ch((0,x),p)` is the turned score from `p̄` to `(X,n-x)`": the first legs are profiles at `X` in the turned grid. -/
theorem first_leg_turned (P : Finset Pt) (X n x : ℤ) (p : Pt) :
    ch (turn X n P) (turnV X n p) (X, n - x) = ch P (0, x) p := by
  have := ch_turn (X := X) (n := n) P (0, x) p
  rw [show turnV X n ((0, x) : Pt) = (X, n - x) by simp [turnV]] at this
  exact this

/-- An antichain with different slots and different heights can be listed as the sources of a route. -/
theorem sources_exist (L : Finset Pt) (anti : ∀ p ∈ L, ∀ q ∈ L, ¬ p ≺ q)
    (slot : ∀ p ∈ L, ∀ q ∈ L, p.1 = q.1 → p = q) (height : ∀ p ∈ L, ∀ q ∈ L, p.2 = q.2 → p = q) :
    ∃ v : Fin L.card → Pt, Sources L.card v ∧ (Function.Injective fun i => (v i).1) ∧ (∀ i, v i ∈ L) ∧
      ∀ p ∈ L, ∃ i, v i = p := by
  have hc : (L.image Prod.snd).card = L.card := card_image_of_injOn height
  set f := (L.image Prod.snd).orderEmbOfFin hc
  have hf : ∀ i, ∃ p ∈ L, p.2 = f i := fun i => mem_image.1 (orderEmbOfFin_mem _ hc i)
  choose v hv1 hv2 using hf
  have inj : ∀ i j, v i = v j → i = j := fun i j e => f.injective (by rw [← hv2 i, ← hv2 j, e])
  refine ⟨v, sources_of (fun i j h e => h (inj i j (slot _ (hv1 i) _ (hv1 j) e))) (fun i j => anti _ (hv1 i) _ (hv1 j))
    (fun i j h => by rw [hv2, hv2]; exact f.strictMono h), fun i j e => inj i j (slot _ (hv1 i) _ (hv1 j) e), hv1,
    fun p hp => ?_⟩
  have : p.2 ∈ Set.range f := by
    rw [range_orderEmbOfFin]; exact mem_image_of_mem _ hp
  obtain ⟨i, hi⟩ := this
  exact ⟨i, height _ (hv1 i) _ hp (by rw [hv2, hi])⟩

/-- "with the pivots as sources": the pivots of a layer are an antichain in different slots, so the conditions of a route
on its sources hold in the grid. -/
theorem layer_sources (h0 : OneEach P₀) (ρ : ℕ) : ∃ v : Fin (layerAt P₀ a b x₁ z₂ ρ).card → Pt,
    Sources _ v ∧ (Function.Injective fun i => (v i).1) ∧ (∀ i, v i ∈ layerAt P₀ a b x₁ z₂ ρ) ∧
      ∀ p ∈ layerAt P₀ a b x₁ z₂ ρ, ∃ i, v i = p := by
  have mem : ∀ p ∈ layerAt P₀ a b x₁ z₂ ρ, p ∈ P₀ := fun p hp => (mem_btw.1 (mem_layerAt hp).1).1
  exact sources_exist _ (fun p hp q hq => layer_anti hp hq) (fun p hp q hq e => h0 p (mem p hp) q (mem q hq) (.inl e))
    fun p hp q hq e => h0 p (mem p hp) q (mem q hq) (.inr e)

/-- "The turned pivots are again an antichain": the same for the route in the turned grid. -/
theorem layer_sources_turned (h0 : OneEach P₀) (X n : ℤ) (ρ : ℕ) :
    ∃ v : Fin ((layerAt P₀ a b x₁ z₂ ρ).image (turnV X n)).card → Pt, Sources _ v ∧
      (Function.Injective fun i => (v i).1) ∧ (∀ i, ∃ p ∈ layerAt P₀ a b x₁ z₂ ρ, v i = turnV X n p) ∧
      ∀ p ∈ layerAt P₀ a b x₁ z₂ ρ, ∃ i, v i = turnV X n p := by
  have mem : ∀ p ∈ layerAt P₀ a b x₁ z₂ ρ, p ∈ P₀ := fun p hp => (mem_btw.1 (mem_layerAt hp).1).1
  obtain ⟨v, h1, h2, h3, h4⟩ := sources_exist ((layerAt P₀ a b x₁ z₂ ρ).image (turnV X n)) (by
      intro p hp q hq h
      obtain ⟨p', hp', rfl⟩ := mem_image.1 hp
      obtain ⟨q', hq', rfl⟩ := mem_image.1 hq
      refine layer_anti hq' hp' ?_
      unfold Slt turnV at *; simp only at h; omega)
    (by
      intro p hp q hq h
      obtain ⟨p', hp', rfl⟩ := mem_image.1 hp
      obtain ⟨q', hq', rfl⟩ := mem_image.1 hq
      rw [h0 p' (mem p' hp') q' (mem q' hq') (.inl (by unfold turnV at h; simp only at h; omega))])
    (by
      intro p hp q hq h
      obtain ⟨p', hp', rfl⟩ := mem_image.1 hp
      obtain ⟨q', hq', rfl⟩ := mem_image.1 hq
      rw [h0 p' (mem p' hp') q' (mem q' hq') (.inr (by unfold turnV at h; simp only at h; omega))])
  exact ⟨v, h1, h2, fun i => by obtain ⟨p, hp, e⟩ := mem_image.1 (h3 i); exact ⟨p, hp, e.symm⟩,
    fun p hp => h4 _ (mem_image_of_mem _ hp)⟩

/-- "A layer has `r ≤ 256 m_*/Λ` pivots.  Since `Λ ≥ 256H`, this is at most `n/H ≤ R³`": for a grid with `n` points and
`n ≤ R³H`. -/
theorem pivots_le {H R n : ℕ} (hH : 1 ≤ H) (hΛ : 256 * H ≤ tr P₀ a b x₁ z₂) (hn : P₀.card ≤ n) (hR : n ≤ R ^ 3 * H)
    (ρ : ℕ) : (layerAt P₀ a b x₁ z₂ ρ).card * H ≤ n ∧ (layerAt P₀ a b x₁ z₂ ρ).card ≤ R ^ 3 := by
  have h1 := layer_card (P₀ := P₀) (a := a) (b := b) (x₁ := x₁) (z₂ := z₂) ρ
  have h2 : (span P₀ a b x₁ z₂).card ≤ n := (card_filter_le _ _).trans hn
  have h3 : (layerAt P₀ a b x₁ z₂ ρ).card * (256 * H) ≤ 256 * n :=
    (Nat.mul_le_mul_left _ hΛ).trans (h1.trans (Nat.mul_le_mul_left _ h2))
  have h4 : (layerAt P₀ a b x₁ z₂ ρ).card * H ≤ n := by nlinarith
  exact ⟨h4, Nat.le_of_mul_le_mul_right (h4.trans hR) (by omega)⟩

end RangeLIS.PaperText.Below
