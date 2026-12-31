import RangeLIS.PaperText.EGeneral

/-!
# `E*.lean`, part 17: `lem:general` (a section of an earlier version of the text), the statements of the mathematical part
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

variable {a b α β : ℤ} {S T : ℕ} {P : ℕ → Finset Pt}

/-- rows and columns are the heights `α … β` -/
def fRect (α β : ℤ) : Frame := ⟨α, β, α, β, fun s => s⟩

/-- one event: at most `2Λ + 2` products for a state of length `Λ` -/
theorem few_products {U : Finset Pt} (hU : OnePer U) (hab : a ≤ b) (c : Pt) :
    ∃ L, IsUnion (fun x z => (α ≤ x ∧ x ≤ z ∧ z ≤ β) ∧ ch (U.erase c) (a, x) (b, z) < ch U (a, x) (b, z)) L ∧ L.length ≤ 2 * len U + 2 := by
  classical
  set up : ℤ → ℤ → ℤ := fun x z => ch U (a, x) (b, z) with eup
  set dn : ℤ → ℤ → ℤ := fun x z => ch (U.erase c) (a, x) (b, z) with edn
  have hp : (fRect α β).ByPatch up dn :=
    byPatch_of (U := fun s => (a, s)) (V := fun z => (b, z)) (fun _ _ _ _ h => ⟨le_rfl, h⟩) (fun _ _ _ _ h => ⟨le_rfl, h⟩)
      (fun _ _ => and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ⟨hab, h⟩, fun h => h.2⟩) hU c
  set A := (fRect α β).patch up dn with eA
  have feas : ∀ x z, (fRect α β).Feas x z ↔ α ≤ x ∧ x ≤ z ∧ z ≤ β := fun x z => by unfold Frame.Feas Frame.Row Frame.Col fRect; dsimp only; omega
  have hA' : ∀ x z, A x z ↔ (α ≤ x ∧ x ≤ z ∧ z ≤ β) ∧ ch (U.erase c) (a, x) (b, z) < ch U (a, x) (b, z) := fun x z => and_congr (feas x z) Int.ofNat_lt
  have hA : InBox A α β α β := fun s z h => ⟨h.1.1, h.1.2.1⟩
  have hm : Frame.Mask A := hp.mask
  set Z := (Finset.Icc α β).filter fun z => ∃ s, A s z
  have hZ : ∀ z, z ∈ Z ↔ ∃ s, A s z := fun z => ⟨fun h => (Finset.mem_filter.1 h).2, fun ⟨s, h⟩ => Finset.mem_filter.2 ⟨Finset.mem_Icc.2 (hA s z h).2, s, h⟩⟩
  obtain ⟨L, h1, h2⟩ := products hA hm hZ
  refine ⟨L, fun x z => (hA' x z).symm.trans (h1 x z), ?_⟩
  rw [h2]
  refine (pairs_le (f := endLo A β) (g := endHi A β) (fun z z' h => endLo_anti hA h) (fun z z' h => endHi_anti hA h)).trans ?_
  rcases Z.eq_empty_or_nonempty with e | hne
  · rw [e]; simp
  -- the first column with a changed row
  set z₀ := Z.min' hne
  have m₀ : z₀ ∈ Z := Finset.min'_mem _ _
  have low : ∀ z ∈ Z, z₀ ≤ z := fun z hz => Finset.min'_le _ z hz
  have sl := fun z (hz : z ∈ Z) => (hZ z).1 hz
  have ends : ∀ z ∈ Z, A (endLo A β z) z ∧ A (endHi A β z) z := fun z hz => by
    obtain ⟨s, hs⟩ := sl z hz
    have := (slice hA hm s z).1 hs
    exact ⟨(slice hA hm _ z).2 ⟨le_rfl, this.1.trans this.2⟩, (slice hA hm _ z).2 ⟨this.1.trans this.2, le_rfl⟩⟩
  have mono : ∀ (Q : Finset Pt) (x y z : ℤ), x ≤ y → (ch Q (a, y) (b, z) : ℤ) ≤ ch Q (a, x) (b, z) := fun Q x y z h =>
    Int.ofNat_le.2 (ch_mono fun d hd h1 h2 => ⟨hd, ⟨h1.1, lt_of_le_of_lt h h1.2⟩, h2⟩)
  -- a drop at column `z` is a drop at column `z₀`
  have back : ∀ (σ : ℤ → ℤ → ℤ), (fRect α β).Crossing σ → ∀ r z, α < r → r ≤ z₀ → z₀ ≤ z → z ≤ β → σ r z < σ (r - 1) z → σ r z₀ < σ (r - 1) z₀ := by
    intro σ hσ r z g1 g2 g3 g4 g5
    have := hσ.drop (s := r - 1) (s' := r) (z := z₀) (z' := z) (by omega) g3 ((feas _ _).2 ⟨by omega, by omega, by omega⟩) ((feas _ _).2 ⟨by omega, g2, by omega⟩) ⟨by unfold fRect; dsimp only; omega, g4⟩
    omega
  have card1 : ((Z.image (endLo A β)).card : ℤ) ≤ len U + 1 := by
    set R := endLo A β z₀
    have hR := ((hA' _ _).1 (ends z₀ m₀).1).1
    have := drops_le (φ := fun x => dn x z₀) (α := α) (R := R) (fun x y _ h _ => mono _ x y z₀ h) hR.1 (D := (Z.image (endLo A β)).erase α) (fun r hr => by
      obtain ⟨n, hr⟩ := Finset.mem_erase.1 hr
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hr
      have e := (hA' _ _).1 (ends z hz).1
      have l : endLo A β z ≤ R := endLo_anti hA (low z hz)
      have g1 : α < endLo A β z := lt_of_le_of_ne e.1.1 (Ne.symm n)
      refine ⟨g1, l, back dn hp.crossDn _ z g1 (l.trans hR.2.1) (low z hz) e.1.2.2 ?_⟩
      have no : ¬ A (endLo A β z - 1) z := fun h => by have := (slice hA hm _ z).1 h; omega
      rw [hA'] at no
      have no : ¬ ch (U.erase c) (a, endLo A β z - 1) (b, z) < ch U (a, endLo A β z - 1) (b, z) := fun q => no ⟨⟨by omega, by omega, e.1.2.2⟩, q⟩
      have := mono U (endLo A β z - 1) (endLo A β z) z (by omega)
      simp only [edn]; omega)
    have b1 := ch_le_len U (a, α) (b, z₀)
    have b2 := (ch_erase hU c (a, α) (b, z₀)).1
    have b3 := Finset.pred_card_le_card_erase (s := Z.image (endLo A β)) (a := α)
    simp only [edn] at this; omega
  have card2 : ((Z.image (endHi A β)).card : ℤ) ≤ len U + 1 := by
    set R := endHi A β z₀
    have hR := ((hA' _ _).1 (ends z₀ m₀).2).1
    have := drops_le (φ := fun x => up x z₀) (α := α) (R := R) (fun x y _ h _ => mono _ x y z₀ h) hR.1 (D := ((Z.image (endHi A β)).erase R).image (· + 1)) (fun r hr => by
      obtain ⟨r', hr₁, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨n, hr₂⟩ := Finset.mem_erase.1 hr₁
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hr₂
      have e := (hA' _ _).1 (ends z hz).2
      have l : endHi A β z ≤ R := endHi_anti hA (low z hz)
      have l : endHi A β z + 1 ≤ R := lt_of_le_of_ne l n
      have lz := low z hz
      refine ⟨by omega, l, back up hp.crossUp _ z (by omega) (l.trans hR.2.1) lz e.1.2.2 ?_⟩
      rw [add_sub_cancel_right]
      have no : ¬ A (endHi A β z + 1) z := fun h => by have := (slice hA hm _ z).1 h; omega
      rw [hA'] at no
      have no : ¬ ch (U.erase c) (a, endHi A β z + 1) (b, z) < ch U (a, endHi A β z + 1) (b, z) := fun q => no ⟨⟨by omega, by omega, e.1.2.2⟩, q⟩
      have := mono (U.erase c) (endHi A β z) (endHi A β z + 1) z (by omega)
      simp only [eup]; omega)
    rw [Finset.card_image_of_injective _ (add_left_injective (1 : ℤ))] at this
    have b1 := ch_le_len U (a, α) (b, z₀)
    have b3 := Finset.pred_card_le_card_erase (s := Z.image (endHi A β)) (a := R)
    simp only [eup] at this; omega
  omega

/-- **`lem:general` (a)**, mathematical part: "The change returns `O(S)` products `X × Z` of two intervals. Their union is exactly the set of the pairs `(x,z)` with `T↑(x,z) > T↓(x,z)`." The states `P t` and `P (t+1)`
before and after event `t + 1`; `T(x,z) = ch((a,x),(b,z))` for `α ≤ x ≤ z ≤ β`. At most `1604 S` products. Difference: none. -/
theorem _root_.RangeLIS.PaperText.lem_general_a (hS : 1 ≤ S) (hab : a ≤ b) (hh : History a b α β S T P) (hl : len (P 0) ≤ 800 * S) {t : ℕ} (ht : t < T) :
    ∃ L : List ((ℤ × ℤ) × ℤ × ℤ), L.length ≤ 1604 * S ∧ ∀ x z, α ≤ x → x ≤ z → z ≤ β →
      (ch (P t) (a, x) (b, z) ≠ ch (P (t + 1)) (a, x) (b, z) ↔ ∃ B ∈ L, (B.1.1 ≤ x ∧ x ≤ B.1.2) ∧ B.2.1 ≤ z ∧ z ≤ B.2.2) := by
  obtain ⟨U, c, m, o, r, l, h⟩ := hh.event ht
  obtain ⟨L, h1, h2⟩ := few_products (α := α) (β := β) o hab c
  refine ⟨L, by omega, fun x z x1 x2 x3 => Iff.trans ?_ (h1 x z)⟩
  have := (ch_erase o c (a, x) (b, z)).1
  rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
  · exact ⟨fun h => ⟨⟨x1, x2, x3⟩, lt_of_le_of_ne this h⟩, fun h => h.2.ne⟩
  · exact ⟨fun h => ⟨⟨x1, x2, x3⟩, lt_of_le_of_ne this (Ne.symm h)⟩, fun h => h.2.ne'⟩

/-- **`lem:general` (b)**, mathematical part: "The change returns for each `i` the interval on which `a_i` changes and the one on which `b_i` changes. The pivots `p_i` stay fixed, also if their points disappear." So `p` is any
vertex. `a_i(x) = ch((a,x),p)` for `α ≤ x ≤ p₂`, `b_i(z) = ch(p,(b,z))` for `p₂ ≤ z ≤ β`. Difference: none. -/
theorem _root_.RangeLIS.PaperText.lem_general_b (hh : History a b α β S T P) (p : Pt) {t : ℕ} (ht : t < T) :
    {x | α ≤ x ∧ x ≤ p.2 ∧ ch (P t) (a, x) p ≠ ch (P (t + 1)) (a, x) p}.OrdConnected ∧ {z | p.2 ≤ z ∧ z ≤ β ∧ ch (P t) p (b, z) ≠ ch (P (t + 1)) p (b, z)}.OrdConnected := by
  obtain ⟨U, c, m, o, -, -, h⟩ := hh.event ht
  have iff : ∀ u v, ch (P t) u v ≠ ch (P (t + 1)) u v ↔ ch (U.erase c) u v < ch U u v := fun u v => by
    have := (ch_erase o c u v).1
    rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> omega
  simp only [iff]
  exact ⟨⟨fun x₁ ⟨a1, _, a3⟩ x₂ ⟨_, b2, b3⟩ x ⟨l1, l2⟩ => ⟨a1.trans l1, l2.trans b2, ch_box o a3 b3 ⟨le_rfl, l1⟩ ⟨le_rfl, l2⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩⟩⟩,
    ⟨fun z₁ ⟨a1, _, a3⟩ z₂ ⟨_, b2, b3⟩ z ⟨l1, l2⟩ => ⟨a1.trans l1, l2.trans b2, ch_box o a3 b3 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, l1⟩ ⟨le_rfl, l2⟩⟩⟩⟩

end E
end RangeLIS.PaperText
