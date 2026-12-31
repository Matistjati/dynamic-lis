import RangeLIS.PaperText.CRank
import RangeLIS.PaperText.CRun

/-! # §"Windows, layers and sampling": `thm:sampling` -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

variable {S M Y D Q : ℕ} {P P0 : Finset (ℕ × ℕ)}

/-! ## Probability: the uniform distribution on a finite set -/

section
variable {Ω : Type*} [Fintype Ω]

theorem Pr_eq (E : Ω → Prop) [DecidablePred E] : Pr E = (#(univ.filter E) : ℝ) / Fintype.card Ω := by
  unfold Pr; congr

theorem Pr_mono {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) : Pr E ≤ Pr F := by
  classical
  rw [Pr_eq, Pr_eq]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (monotone_filter_right _ fun ω _ => h ω)) (Nat.cast_nonneg _)

theorem Pr_zero {E : Ω → Prop} (h : ∀ ω, ¬ E ω) : Pr E = 0 := by
  classical
  rw [Pr_eq, filter_false_of_mem fun ω _ => h ω]; simp

theorem Pr_not [Nonempty Ω] (E : Ω → Prop) : Pr E = 1 - Pr fun ω => ¬ E ω := by
  classical
  have h : #(univ.filter E) + #(univ.filter fun ω => ¬ E ω) = Fintype.card Ω := by
    rw [card_filter_add_card_filter_not]; rfl
  have h0 : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Pr_eq, Pr_eq, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq h0]
  exact_mod_cast h

/-- The union bound. -/
theorem Pr_exists_le {ι : Type*} (s : Finset ι) (E : ι → Ω → Prop) : Pr (fun ω => ∃ i ∈ s, E i ω) ≤ ∑ i ∈ s, Pr (E i) := by
  classical
  simp only [Pr_eq]
  rw [← sum_div]
  have : univ.filter (fun ω => ∃ i ∈ s, E i ω) ⊆ s.biUnion fun i => univ.filter (E i) := fun ω h => by simpa using h
  exact div_le_div_of_nonneg_right (by exact_mod_cast (card_le_card this).trans card_biUnion_le) (Nat.cast_nonneg _)

/-- `Pr` is the uniform probability measure of Mathlib. -/
theorem Pr_eq_uniform [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (E : Ω → Prop) :
    Pr E = (ProbabilityTheory.uniformOn (Set.univ : Set Ω) {ω | E ω}).toReal := by
  classical
  rw [ProbabilityTheory.uniformOn_univ, MeasureTheory.Measure.count_apply_finite _ (Set.toFinite _), ENNReal.toReal_div]
  rw [Pr_eq]
  simp only [ENNReal.toReal_natCast]
  congr 2
  congr 1; ext; simp

end

/-- "They fail with probability at most `(31/32)^Q`": if more than `50 D` ranks are good, `Q` independent numbers all miss them with at most this
probability. -/
theorem Pr_miss (hD : 1 ≤ D) (hDM : D ≤ M) {G : Finset ℕ} (hG : 50 * D < #G) (hG' : ∀ r ∈ G, 1 ≤ r ∧ r ≤ 800 * D) :
    Pr (fun χ : Rnd M Q => ¬ ∃ q, 1 + (χ q : ℕ) % PD D ∈ G) ≤ (31 / 32) ^ Q := by
  classical
  obtain ⟨k, hk⟩ := PD_dvd hDM
  have hPD := PD_bounds hD
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; have := Nat.two_pow_pos (bits M); omega
    · exact h
  -- one number
  have h1 : #(univ.filter fun x : Fin (2 ^ bits M) => 1 + (x : ℕ) % PD D ∈ G) = k * #G := by
    have e1 : #(univ.filter fun x : Fin (2 ^ bits M) => 1 + (x : ℕ) % PD D ∈ G) =
        #((range (PD D * k)).filter fun x => x % PD D ∈ G.image (· - 1)) := by
      rw [← hk]
      refine card_bij (fun x _ => (x : ℕ)) (fun x hx => ?_) (fun x _ y _ h => Fin.ext h) fun x hx => ?_
      · simp only [mem_filter, mem_univ, true_and, mem_range, mem_image] at hx ⊢
        exact ⟨x.2, _, hx, by omega⟩
      · simp only [mem_filter, mem_range, mem_image] at hx
        obtain ⟨h2, r, h3, h4⟩ := hx
        have := hG' r h3
        exact ⟨⟨x, h2⟩, by simp only [mem_filter, mem_univ, true_and]; rwa [show 1 + x % PD D = r by omega], rfl⟩
    rw [e1, card_mod _ _ _ fun r hr => by
      obtain ⟨s, h3, h4⟩ := mem_image.1 hr; have := hG' s h3; omega]
    rw [card_image_of_injOn fun a ha b hb h => by
      have := hG' a ha; have := hG' b hb; omega]
  have h2 : (#(univ.filter fun x : Fin (2 ^ bits M) => ¬ 1 + (x : ℕ) % PD D ∈ G) : ℝ) ≤ 31 / 32 * (2 ^ bits M : ℕ) := by
    have h3 : #(univ.filter fun x : Fin (2 ^ bits M) => 1 + (x : ℕ) % PD D ∈ G) +
        #(univ.filter fun x : Fin (2 ^ bits M) => ¬ 1 + (x : ℕ) % PD D ∈ G) = 2 ^ bits M := by
      rw [card_filter_add_card_filter_not]; simp
    have h4 : PD D * k ≤ 32 * (k * #G) := by
      calc PD D * k ≤ (1600 * D) * k := Nat.mul_le_mul_right _ hPD.2.le
        _ = 32 * (k * (50 * D)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hG.le)
    rw [← hk, ← h1] at h4
    have h5 : 32 * #(univ.filter fun x : Fin (2 ^ bits M) => ¬ 1 + (x : ℕ) % PD D ∈ G) ≤ 31 * 2 ^ bits M := by omega
    have h6 : (32 : ℝ) * #(univ.filter fun x : Fin (2 ^ bits M) => ¬ 1 + (x : ℕ) % PD D ∈ G) ≤ 31 * (2 ^ bits M : ℕ) := by exact_mod_cast h5
    linarith
  -- all of them
  have h7 : #(univ.filter fun χ : Rnd M Q => ¬ ∃ q, 1 + (χ q : ℕ) % PD D ∈ G) =
      #(univ.filter fun x : Fin (2 ^ bits M) => ¬ 1 + (x : ℕ) % PD D ∈ G) ^ Q := by
    rw [← Fintype.card_piFinset_const]
    congr 1; ext χ; simp [Fintype.mem_piFinset]
  have h8 : (0 : ℝ) < (2 ^ bits M : ℕ) := by positivity
  rw [Pr_eq, h7]
  rw [show (Fintype.card (Rnd M Q) : ℝ) = ((2 ^ bits M : ℕ) : ℝ) ^ Q by simp [Rnd]]
  rw [div_le_iff₀ (by positivity), ← mul_pow]
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) h2 Q

/-- One pair is not covered with probability at most `(31/32)^Q`. -/
theorem Pr_pair (hS : 2 ≤ S) (hM : M = S ^ 2) (hY : 1 ≤ Y) (hP0 : IsPts M Y P0) (hP : IsPts M Y P) (h1 : #(P \ P0) ≤ S)
    (h2 : #(P0 \ P) ≤ S) {x z : ℕ} (hxz : x < z) (hz : z ≤ Y) :
    Pr (fun χ : Rnd M Q => ¬ PairCov S M Y P0 (fun q => (χ q : ℕ)) P x z) ≤ (31 / 32) ^ Q := by
  rcases good_ranks hS hM hY hP0 hP h1 h2 hxz hz with h | ⟨D, hD, hDM, G, h3, h4, h5⟩
  · have : Pr (fun χ : Rnd M Q => ¬ PairCov S M Y P0 (fun q => (χ q : ℕ)) P x z) = 0 := Pr_zero fun χ => not_not.2 (h _)
    rw [this]; positivity
  · exact (Pr_mono fun χ h6 h7 => h6 (h5 _ h7)).trans (Pr_miss hD hDM h3 h4)

/-- "We first reduce the number of pairs": it is enough to look at the pairs `(x',z')` with `z'` a key of a point of `P₀` or `P`, and `x'` such a key
or `0`. -/
theorem covered_of_pairs (hS : 1 ≤ S) (hSM : S ≤ M) (hY : 1 ≤ Y) (hP0 : IsPts M Y P0) {K : Finset ℕ} (hK0 : ∀ c ∈ P0, c.2 ∈ K) (hK : ∀ c ∈ P, c.2 ∈ K)
    (χ : Fin Q → ℕ) (h : ∀ x ∈ insert 0 K, ∀ z ∈ K, x < z → PairCov S M Y P0 χ P x z) : Covered S M Y P0 χ P := by
  classical
  intro x z hxz hz
  by_cases hne : ∃ k ∈ K, x < k ∧ k ≤ z
  · -- the largest elements
    obtain ⟨z', hz', hmax⟩ := Finset.exists_max_image (K.filter (· ≤ z)) id (by obtain ⟨k, h1, h2⟩ := hne; exact ⟨k, mem_filter.2 ⟨h1, h2.2⟩⟩)
    obtain ⟨x', hx', hmax'⟩ := Finset.exists_max_image ((insert 0 K).filter (· ≤ x)) id ⟨0, by simp⟩
    rw [mem_filter] at hz' hx'
    simp only [mem_filter, id] at hmax hmax'
    have hxz' : x < z' := by obtain ⟨k, h1, h2, h3⟩ := hne; exact h2.trans_le (hmax k ⟨h1, h3⟩)
    have hnz : ∀ k ∈ K, k ≤ z → k ≤ z' := fun k hk h1 => hmax k ⟨hk, h1⟩
    have hnx : ∀ k ∈ K, k ≤ x → k ≤ x' := fun k hk h1 => hmax' k ⟨mem_insert_of_mem hk, h1⟩
    obtain ⟨D, hD, W, hW, h1, h2, h3⟩ := h x' hx'.1 z' hz'.1 (by omega)
    have hD1 := (hD.pos hS).1
    have hW2 : z ≤ W.2 := by
      obtain ⟨-, -, h4 | ⟨c, hc, h5⟩⟩ := windows_basic hP0 hD1 hY hW
      · omega
      · by_contra h6
        have := hnz _ (hK0 c hc) (by omega); omega
    refine ⟨D, hD, W, hW, h1.trans hx'.2, hW2, h3.imp id ?_⟩
    rintro ⟨h4, q, p, hp, h5, h6, h7⟩
    have hpP : p ∈ P0 := by
      unfold layer at hp; split_ifs at hp
      · simp at hp
      · exact (mem_filter.1 (mem_filter.1 hp).1).1
    have hpx : x < p.2 := by
      by_contra h8; have := hnx _ (hK0 p hpP) (by omega); omega
    refine ⟨h4, q, p, hp, hpx, by omega, ?_⟩
    -- "The three scores are the same for `(x,z)` as for `(x',z')`."
    have e1 : ch P (0, x) p = ch P (0, x') p := by
      rw [ch_of_le ⟨Nat.zero_le _, hpx.le⟩, ch_of_le ⟨Nat.zero_le _, h5.le⟩]
      congr 2; ext c; rw [mem_box, mem_box]
      refine and_congr_right fun hc => and_congr_left fun _ => and_congr_right fun _ => ⟨fun h => lt_of_le_of_lt hx'.2 h, fun h => ?_⟩
      by_contra h8; have := hnx _ (hK c hc) (not_lt.1 h8); dsimp at h; omega
    have e2 : ch P p (M, z) = ch P p (M, z') := by
      rw [ch_of_le ⟨(hP0.pos p hpP).2, by dsimp; omega⟩, ch_of_le ⟨(hP0.pos p hpP).2, h6⟩]
      congr 2; ext c; rw [mem_box, mem_box]
      exact and_congr_right fun hc => and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => hnz _ (hK c hc) h, fun h => h.trans hz'.2⟩
    have e3 : T M P x z = T M P x' z' := by
      rw [T_eq_len hxz.le, T_eq_len (by omega)]
      congr 2; ext c; rw [mem_box, mem_box]
      refine and_congr_right fun hc => and_congr (and_congr_right fun _ => ⟨fun h => lt_of_le_of_lt hx'.2 h, fun h => ?_⟩)
        (and_congr_right fun _ => ⟨fun h => hnz _ (hK c hc) h, fun h => h.trans hz'.2⟩)
      by_contra h8; have := hnx _ (hK c hc) (not_lt.1 h8); dsimp at h; omega
    rw [e1, e2, e3, h7]
  · -- "If `K` has no element in `(x,z]`, then `T₀(x,z) = 0`, and there is a short window."
    refine pairCov_short hS hSM hY hP0 χ hxz hz ?_
    have : T M P0 x z ≤ 0 := (T_le_card hxz.le).trans (by
      rw [filter_false_of_mem fun c hc h => hne ⟨c.2, hK0 c hc, h⟩]; simp)
    omega

/-- `P₀` and the set after `k` events differ in at most `k` points. -/
theorem card_sdiff_of_chain : ∀ (H : Hist) (P : Finset (ℕ × ℕ)), H.head? = some P → H.IsChain (fun P' P => Event P P') →
    #(P \ Hist.base H) ≤ H.length - 1 ∧ #(Hist.base H \ P) ≤ H.length - 1 := by
  classical
  intro H; induction H with
  | nil => intro P h; simp at h
  | cons A r ih =>
    intro P h hc
    have h : A = P := by simpa using h
    subst h
    cases r with
    | nil => simp [Hist.base]
    | cons B r =>
      obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hc
      have h3 := ih B rfl h2
      have h4 : Hist.base (A :: B :: r) = Hist.base (B :: r) := by simp [Hist.base]
      rw [h4]
      obtain ⟨c, h5⟩ := h1
      have h6 : A ⊆ insert c B ∧ B ⊆ insert c A := by
        rcases h5 with ⟨-, rfl⟩ | ⟨h6, rfl⟩
        · exact ⟨Subset.rfl, (subset_insert _ _).trans (subset_insert _ _)⟩
        · exact ⟨(erase_subset _ _).trans (subset_insert _ _), by rw [insert_erase h6]⟩
      have h7 : A \ Hist.base (B :: r) ⊆ insert c (B \ Hist.base (B :: r)) := fun d hd => by
        rw [mem_sdiff] at hd
        rcases mem_insert.1 (h6.1 hd.1) with rfl | h8
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_sdiff.2 ⟨h8, hd.2⟩)
      have h8 : Hist.base (B :: r) \ A ⊆ insert c (Hist.base (B :: r) \ B) := fun d hd => by
        rw [mem_sdiff] at hd
        by_cases h9 : d = c
        · rw [h9]; exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_sdiff.2 ⟨hd.1, fun h10 => hd.2 ((mem_insert.1 (h6.2 h10)).resolve_left h9)⟩)
      have := (card_le_card h7).trans (card_insert_le _ _); have := (card_le_card h8).trans (card_insert_le _ _)
      simp only [List.length_cons] at h3 ⊢; omega

end RangeLIS.PaperText.Cube

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube

/-- **`thm:sampling`** (§"The chain of blocks", proof in §"Windows, layers and sampling"): "Let `P₀` be a set of points of a block, and let a sequence of at
most `S` local events lead from `P₀` to `P`. Let all this be fixed before `Q` random numbers are drawn uniformly. The probability that `P` is not covered
by the copy built from `P₀` is at most `(2M)² (31/32)^Q`." `H` is the sequence of the point sets, the newest first; its last one, `H.base`, is `P₀`.
"Fixed before" is the order of the quantifiers. The numbers are uniform in `{0,…,2^bits - 1}` with `bits = ⌈log₂(1600M)⌉`. `S ≥ 2`, `M = S²` as in
§"The chain of blocks". Difference: none. -/
theorem thm_sampling {S M Y Q : ℕ} (hS : 2 ≤ S) (hM : M = S ^ 2) {H : Hist} (hP : ∀ P ∈ H, IsPts M Y P)
    (hev : H.IsChain fun P' P => Event P P') (hlen : H.length ≤ S + 1) {P : Finset (ℕ × ℕ)} (hPH : H.head? = some P) :
    Pr (fun χ : Rnd M Q => ¬ Covered S M Y (Hist.base H) (fun q => (χ q : ℕ)) P) ≤ (2 * M : ℝ) ^ 2 * (31 / 32) ^ Q := by
  classical
  rcases Nat.eq_zero_or_pos Y with rfl | hY
  · have : Pr (fun χ : Rnd M Q => ¬ Covered S M 0 (Hist.base H) (fun q => (χ q : ℕ)) P) = 0 := Pr_zero fun χ => not_not.2 fun x z h1 h2 => by omega
    rw [this]; positivity
  have hne : H ≠ [] := fun e => by rw [e] at hPH; simp at hPH
  have hPm : P ∈ H := List.mem_of_mem_head? hPH
  have hbm : Hist.base H ∈ H := by
    unfold Hist.base; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hne]; exact List.getLast_mem hne
  obtain ⟨d1, d2⟩ := card_sdiff_of_chain H P hPH hev
  set P0 := Hist.base H with hP0
  have hSM : 2 * S ≤ M := by rw [hM, pow_two]; exact Nat.mul_le_mul_right _ hS
  -- the keys: "`|K| ≤ M + S`"
  set K := (P0 ∪ P).image Prod.snd with hK
  have hKc : #K ≤ M + S := by
    refine card_image_le.trans ?_
    rw [← union_sdiff_self_eq_union]
    have := card_union_le P0 (P \ P0); have := card_pts (hP P0 hbm); omega
  have hKY : ∀ k ∈ K, 1 ≤ k ∧ k ≤ Y := fun k hk => by
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hk
    rcases mem_union.1 hc with hc | hc
    · exact (hP P0 hbm).key c hc
    · exact (hP P hPm).key c hc
  set pairs := ((insert 0 K) ×ˢ K).filter fun p => p.1 < p.2 with hpairs
  have hcard : (#pairs : ℝ) ≤ (2 * M : ℝ) ^ 2 := by
    have h1 : #pairs ≤ (M + S + 1) * (M + S) := (card_le_card (filter_subset _ _)).trans (by
      rw [card_product]; exact Nat.mul_le_mul ((card_insert_le _ _).trans (Nat.succ_le_succ hKc)) hKc)
    have h2 : (M + S + 1) * (M + S) ≤ (2 * M) ^ 2 := by
      rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    exact_mod_cast h1.trans h2
  calc _ ≤ Pr (fun χ : Rnd M Q => ∃ p ∈ pairs, ¬ PairCov S M Y P0 (fun q => (χ q : ℕ)) P p.1 p.2) := Pr_mono fun χ h => by
        by_contra h'
        push Not at h'
        exact h (covered_of_pairs (by omega) (by omega) hY (hP P0 hbm) (fun c hc => mem_image_of_mem _ (mem_union_left _ hc))
          (fun c hc => mem_image_of_mem _ (mem_union_right _ hc)) _ fun x hx z hz hxz => h' (x, z) (mem_filter.2 ⟨mem_product.2 ⟨hx, hz⟩, hxz⟩))
    _ ≤ ∑ p ∈ pairs, Pr (fun χ : Rnd M Q => ¬ PairCov S M Y P0 (fun q => (χ q : ℕ)) P p.1 p.2) := Pr_exists_le _ _
    _ ≤ ∑ _p ∈ pairs, ((31 / 32 : ℝ)) ^ Q := sum_le_sum fun p hp => by
        obtain ⟨h1, h2⟩ := mem_filter.1 hp
        exact Pr_pair hS hM hY (hP P0 hbm) (hP P hPm) (d1.trans (by omega)) (d2.trans (by omega)) h2 (hKY _ (mem_product.1 h1).2).2
    _ = #pairs * (31 / 32 : ℝ) ^ Q := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

end RangeLIS.PaperText
