import RangeLIS.PaperText.FUnion

/-!
# The gain of a term by the vote (a section of an earlier version of the text, "The gain of a term")

"More than `3Q/4` layers hit the pair of the first row at the first date, and more than `3Q/4` hit that of the second
row at the second date.  So more than half of the layers have the right value at both dates, and the change of their
value is that of `V_η`."
-/

namespace RangeLIS.PaperText.Below
open Finset

namespace Piece
variable {Q : ℕ} {χ : Fin Q → ℕ} {pc : Piece} {L H : Finset Pt} {η : Term} {l z s : ℤ} {ω : ℤ → ℤ}

/-- "So more than half of the layers have the right value at both dates." -/
theorem most_right (hL : OneEach L) (hH : OneEach H) (gL : η.Good pc.P₀ pc.a pc.b pc.S χ L)
    (gH : η.Good pc.P₀ pc.a pc.b pc.S χ H) (hh : η.isHigh) (hz : z ∈ η.ends pc.P₀ pc.a pc.b pc.S)
    (hne : (pc.used η l z).Nonempty) :
    Q < 2 * (univ.filter fun q => pc.second L η (pc.lay χ η q) l ω z = pc.trueVal L η l ω z ∧
      pc.second H η (pc.lay χ η q) l ω z = pc.trueVal H η l ω z).card := by
  obtain ⟨s, hs, e1, -⟩ := exists_maxW (w := fun s => ω s + tr L pc.a pc.b s z) hne
  obtain ⟨t, ht, e2, -⟩ := exists_maxW (w := fun s => ω s + tr H pc.a pc.b s z) hne
  have h1 := gL hh s z ⟨(mem_used.1 hs).1, hz, (mem_used.1 hs).2.2⟩
  have h2 := gH hh t z ⟨(mem_used.1 ht).1, hz, (mem_used.1 ht).2.2⟩
  unfold GoodPair at h1 h2
  set A := univ.filter fun q => Hits L pc.a pc.b (layer pc.P₀ pc.a pc.b (η.x₁ pc.P₀ pc.a pc.b pc.S)
      (η.z₂ pc.P₀ pc.a pc.b pc.S) (χ q)) s z
  set B := univ.filter fun q => Hits H pc.a pc.b (layer pc.P₀ pc.a pc.b (η.x₁ pc.P₀ pc.a pc.b pc.S)
      (η.z₂ pc.P₀ pc.a pc.b pc.S) (χ q)) t z
  have sub : A ∩ B ⊆ univ.filter fun q => pc.second L η (pc.lay χ η q) l ω z = pc.trueVal L η l ω z ∧
      pc.second H η (pc.lay χ η q) l ω z = pc.trueVal H η l ω z := by
    intro q hq
    rw [mem_inter, mem_filter, mem_filter] at hq
    exact mem_filter.2 ⟨mem_univ q, second_eq_of_hit hL hs e1 hq.1.2, second_eq_of_hit hH ht e2 hq.2.2⟩
  have h3 := card_le_card sub
  have h4 := card_union_add_card_inter A B
  have h5 := card_le_univ (A ∪ B)
  rw [Fintype.card_fin] at h5
  omega

/-- **The vote is right** if the term is good before and after the event. -/
theorem vote_eq (e : Ev) (P : Finset Pt) (hL : OneEach (e.lo P)) (hH : OneEach (e.hi P))
    (gL : η.Good pc.P₀ pc.a pc.b pc.S χ (e.lo P)) (gH : η.Good pc.P₀ pc.a pc.b pc.S χ (e.hi P)) :
    pc.vote χ (e.lo P) (e.hi P) η l ω = pc.gain (e.lo P) (e.hi P) η l ω := by
  unfold vote
  split_ifs with hh
  swap
  · rfl
  ext z
  rw [mem_filter, mem_gain, and_congr_right_iff]
  intro hz
  rcases (pc.used η l z).eq_empty_or_nonempty with he | hne
  · have b1 : pc.trueVal (e.lo P) η l ω z = ⊥ := maxW_empty_iff.2 he
    have b2 : pc.trueVal (e.hi P) η l ω z = ⊥ := maxW_empty_iff.2 he
    have : (univ.filter fun q => pc.second (e.lo P) η (pc.lay χ η q) l ω z ≠
        pc.second (e.hi P) η (pc.lay χ η q) l ω z) = ∅ := by
      refine filter_false_of_mem fun q _ hq => hq ?_
      exact (le_bot_iff.1 ((second_le hL q).trans b1.le)).trans (le_bot_iff.1 ((second_le hH q).trans b2.le)).symm
    rw [this, b1, b2]; simp
  have m := most_right (ω := ω) hL hH gL gH hh hz hne
  set G := univ.filter fun q => pc.second (e.lo P) η (pc.lay χ η q) l ω z = pc.trueVal (e.lo P) η l ω z ∧
      pc.second (e.hi P) η (pc.lay χ η q) l ω z = pc.trueVal (e.hi P) η l ω z
  set D := univ.filter fun q => pc.second (e.lo P) η (pc.lay χ η q) l ω z ≠
      pc.second (e.hi P) η (pc.lay χ η q) l ω z
  constructor
  · intro hD hEq
    have dis : Disjoint G D := by
      rw [disjoint_left]
      intro q h1 h2
      have h1 := (mem_filter.1 h1).2
      exact (mem_filter.1 h2).2 (by rw [h1.1, h1.2, hEq])
    have h4 := card_union_of_disjoint dis
    have h5 := card_le_univ (G ∪ D)
    rw [Fintype.card_fin] at h5
    omega
  · intro hne'
    refine m.trans_le (Nat.mul_le_mul_left 2 (card_le_card fun q hq => ?_))
    have h1 := (mem_filter.1 hq).2
    exact mem_filter.2 ⟨mem_univ q, by rw [h1.1, h1.2]; exact hne'.symm⟩

/-! ### The procedure `Ties` -/

theorem seekDown_eq {ok : ℤ → Bool} {m : ℤ} : ∀ (k : ℕ) (z₁ z : ℤ), (z - z₁).toNat ≤ k → z₁ ≤ m → m ≤ z →
    (∀ y, z₁ ≤ y → y ≤ z → (ok y = true ↔ m ≤ y)) → seekDown ok k z₁ z = m
  | 0, z₁, z, hk, h1, h2, _ => by simp only [seekDown]; omega
  | k + 1, z₁, z, hk, h1, h2, h => by
    unfold seekDown
    split_ifs with c
    · omega
    simp only
    have hy : z₁ ≤ (z₁ + z) / 2 ∧ (z₁ + z) / 2 < z := by omega
    split_ifs with d
    · have := (h _ hy.1 hy.2.le).1 d
      exact seekDown_eq k _ _ (by omega) h1 this fun y y1 y2 => h y y1 (by omega)
    · have : ¬ m ≤ (z₁ + z) / 2 := fun hm => d ((h _ hy.1 hy.2.le).2 hm)
      exact seekDown_eq k _ _ (by omega) (by omega) h2 fun y y1 y2 => h y (by omega) y2

theorem seekUp_eq {ok : ℤ → Bool} {m : ℤ} : ∀ (k : ℕ) (z z₂ : ℤ), (z₂ - z).toNat ≤ k → z ≤ m → m ≤ z₂ →
    (∀ y, z ≤ y → y ≤ z₂ → (ok y = true ↔ y ≤ m)) → seekUp ok k z z₂ = m
  | 0, z, z₂, hk, h1, h2, _ => by simp only [seekUp]; omega
  | k + 1, z, z₂, hk, h1, h2, h => by
    unfold seekUp
    split_ifs with c
    · omega
    simp only
    have hy : z < (z + z₂ + 1) / 2 ∧ (z + z₂ + 1) / 2 ≤ z₂ := by omega
    split_ifs with d
    · have := (h _ hy.1.le hy.2).1 d
      exact seekUp_eq k _ _ (by omega) this h2 fun y y1 y2 => h y (by omega) y2
    · have : ¬ (z + z₂ + 1) / 2 ≤ m := fun hm => d ((h _ hy.1.le hy.2).2 hm)
      exact seekUp_eq k _ _ (by omega) h1 (by omega) fun y y1 y2 => h y y1 (by omega)

/-- "By Lemma "Ties" the search never leaves a tie behind, and the last two searches are correct because `E_η` is an
interval": the loop returns the set `E`, if `E` is an interval inside `[z₁,z₂]`, `val` and `g` agree exactly on `E`, and
the test with the least best row says on which side of `z` there is no tie. -/
theorem tiesLoop_eq {val g : ℤ → WithBot ℤ} {least : ℤ → WithTop ℤ} {R E : Finset ℤ}
    (conv : ∀ x ∈ E, ∀ z ∈ E, ∀ y, x ≤ y → y ≤ z → y ∈ E) : ∀ (k : ℕ) (z₁ z₂ : ℤ), (z₂ - z₁ + 1).toNat ≤ k →
    (∀ z ∈ E, z₁ ≤ z ∧ z ≤ z₂) → (∀ z, z₁ ≤ z → z ≤ z₂ → (val z = g z ↔ z ∈ E)) →
    (∀ z, z₁ ≤ z → z ≤ z₂ → z ∉ E → (∀ t ∈ R, least z < (t : WithTop ℤ)) → ∀ y < z, y ∉ E) →
    (∀ z, z₁ ≤ z → z ≤ z₂ → z ∉ E → ¬ (∀ t ∈ R, least z < (t : WithTop ℤ)) → ∀ y > z, y ∉ E) →
    tiesLoop val g least R k z₁ z₂ = E
  | 0, z₁, z₂, hk, hE, _, _, _ => by
    unfold tiesLoop
    symm; rw [eq_empty_iff_forall_notMem]; intro z hz; have := hE z hz; omega
  | k + 1, z₁, z₂, hk, hE, hv, h1, h2 => by
    unfold tiesLoop
    split_ifs with c
    swap
    · symm; rw [eq_empty_iff_forall_notMem]; intro z hz; have := hE z hz; omega
    simp only
    have hz : z₁ ≤ (z₁ + z₂) / 2 ∧ (z₁ + z₂) / 2 ≤ z₂ := by omega
    set z := (z₁ + z₂) / 2
    split_ifs with d f
    · have hzE := (hv z hz.1 hz.2).1 d
      have m1 := E.min'_mem ⟨z, hzE⟩
      have m2 := E.max'_mem ⟨z, hzE⟩
      have m3 := E.min'_le z hzE
      have m4 := E.le_max' z hzE
      have b1 := hE _ m1
      have b2 := hE _ m2
      rw [seekDown_eq (m := E.min' ⟨z, hzE⟩) k z₁ z (by omega) b1.1 m3 fun y y1 y2 => by
          rw [decide_eq_true_iff, hv y y1 (by omega)]
          exact ⟨fun h => E.min'_le y h, fun h => conv _ m1 _ hzE y h y2⟩,
        seekUp_eq (m := E.max' ⟨z, hzE⟩) k z z₂ (by omega) m4 b2.2 fun y y1 y2 => by
          rw [decide_eq_true_iff, hv y (by omega) y2]
          exact ⟨fun h => E.le_max' y h, fun h => conv _ hzE _ m2 y y1 h⟩]
      ext y
      rw [mem_Icc]
      exact ⟨fun h => conv _ m1 _ m2 y h.1 h.2, fun h => ⟨E.min'_le y h, E.le_max' y h⟩⟩
    · have hzE : z ∉ E := fun h => d ((hv z hz.1 hz.2).2 h)
      have k1 := h1 z hz.1 hz.2 hzE f
      refine tiesLoop_eq conv k _ _ (by omega) (fun y hy => ⟨?_, (hE y hy).2⟩) (fun y y1 y2 => hv y (by omega) y2)
        (fun y y1 y2 => h1 y (by omega) y2) (fun y y1 y2 => h2 y (by omega) y2)
      by_contra hn
      rcases (show y < z ∨ y = z by omega) with a | a
      · exact k1 y a hy
      · exact hzE (a ▸ hy)
    · have hzE : z ∉ E := fun h => d ((hv z hz.1 hz.2).2 h)
      have k1 := h2 z hz.1 hz.2 hzE f
      refine tiesLoop_eq conv k _ _ (by omega) (fun y hy => ⟨(hE y hy).1, ?_⟩) (fun y y1 y2 => hv y y1 (by omega))
        (fun y y1 y2 => h1 y y1 (by omega)) (fun y y1 y2 => h2 y y1 (by omega))
      by_contra hn
      rcases (show y > z ∨ y = z by omega) with a | a
      · exact k1 y a hy
      · exact hzE (a ▸ hy)

end Piece
end RangeLIS.PaperText.Below
