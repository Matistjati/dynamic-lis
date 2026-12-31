import RangeLIS.PaperText.CTransfer

/-! # §"The chain of blocks": the profiles, equation (profile), and the lemma on the intervals of change -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

variable {M Y m : ℕ} {P : Finset (ℕ × ℕ)}

/-- "`f_k(z)` is the score from the vertex `(0,0)` to `(kM,z)`." -/
theorem prof_eq_ch (hP : IsPts (m * M) Y P) (k z : ℕ) : (prof M P k z : ℤ) = ch P (0, 0) (k * M, z) := by
  rw [ch_of_le ⟨Nat.zero_le _, Nat.zero_le _⟩, prof]
  congr 2; ext c; rw [mem_filter, mem_box]
  constructor
  · rintro ⟨a, b, d⟩; exact ⟨a, ⟨(hP.pos c a).1, (hP.key c a).1⟩, b, d⟩
  · rintro ⟨a, -, b, d⟩; exact ⟨a, b, d⟩

/-- "A profile starts with `f_k(0) = 0`, and it grows by `0` or `1` from `z-1` to `z`." -/
theorem isProf_prof (hP : IsPts (m * M) Y P) (k : ℕ) : IsProf Y (prof M P k) := by
  classical
  refine ⟨?_, fun z _ => ⟨len_mono fun c hc => ?_, ?_⟩⟩
  · have : P.filter (fun c => c.1 ≤ k * M ∧ c.2 ≤ 0) = ∅ := by
      ext c; simp only [mem_filter, notMem_empty, iff_false]; rintro ⟨a, -, b⟩; have := (hP.key c a).1; omega
    rw [prof, this, len_empty]
  · rw [mem_filter] at hc ⊢; exact ⟨hc.1, hc.2.1, hc.2.2.trans (Nat.le_succ z)⟩
  · by_cases hk : ∃ c ∈ P, c.2 = z + 1
    · obtain ⟨c, hc, he⟩ := hk
      refine (len_mono (B := insert c (P.filter fun c => c.1 ≤ k * M ∧ c.2 ≤ z)) fun d hd => ?_).trans (len_insert_le _ _)
      rw [mem_filter] at hd
      by_cases e : d = c
      · rw [e]; exact mem_insert_self _ _
      · have h3 : d.2 ≠ z + 1 := fun h' => e (hP.inj_key d hd.1 c hc (h'.trans he.symm))
        exact mem_insert_of_mem (mem_filter.2 ⟨hd.1, hd.2.1, by omega⟩)
    · push Not at hk
      refine (len_mono fun d hd => ?_).trans (Nat.le_succ _)
      rw [mem_filter] at hd ⊢
      have := hk d hd.1; exact ⟨hd.1, hd.2.1, by omega⟩

/-- The transfer of block `k`, in the coordinates of the whole array. -/
theorem T_blk {k x z : ℕ} (hk : 1 ≤ k) (h : x ≤ z) :
    T M (blk M P k) x z = len (P.filter fun c => (k-1) * M < c.1 ∧ c.1 ≤ k * M ∧ x < c.2 ∧ c.2 ≤ z) := by
  classical
  have hkM : k * M = (k-1) * M + M := by obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩; simp [Nat.succ_mul]
  rw [T_eq_len h]
  have e : box (blk M P k) (0, x) (M, z) =
      (P.filter fun c => (k-1) * M < c.1 ∧ c.1 ≤ k * M ∧ x < c.2 ∧ c.2 ≤ z).image fun c => (c.1 - (k-1) * M, c.2) := by
    ext d; simp only [mem_box, blk, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨c, ⟨a, b1, b2⟩, rfl⟩, h1, h2⟩; exact ⟨c, ⟨a, b1, b2, h1.2, h2.2⟩, rfl⟩
    · rintro ⟨c, ⟨a, b1, b2, b3, b4⟩, rfl⟩
      exact ⟨⟨c, ⟨a, b1, b2⟩, rfl⟩, ⟨by dsimp; omega, b3⟩, by dsimp; omega, b4⟩
  rw [e, len_image]
  · intro a ha b hb; rw [mem_filter] at ha hb; unfold SLt; dsimp; omega
  · intro a ha b hb hab
    simp only [coe_filter, Set.mem_setOf_eq] at ha hb
    have h1 := congrArg Prod.fst hab; have h2 := congrArg Prod.snd hab; dsimp at h1 h2
    exact Prod.ext (by omega) h2

theorem isPts_blk (hP : IsPts (m * M) Y P) {k : ℕ} (hk : 1 ≤ k) : IsPts M Y (blk M P k) := by
  have hkM : k * M = (k-1) * M + M := by obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩; simp [Nat.succ_mul]
  constructor <;> simp only [blk, mem_image, mem_filter]
  · rintro d ⟨c, ⟨a, b1, b2⟩, rfl⟩; dsimp; omega
  · rintro d ⟨c, ⟨a, b1, b2⟩, rfl⟩; exact hP.key c a
  · rintro d ⟨c, ⟨a, b1, b2⟩, rfl⟩ d' ⟨c', ⟨a', b1', b2'⟩, rfl⟩ h
    dsimp at h; rw [hP.inj_pos c a c' a' (by omega)]
  · rintro d ⟨c, ⟨a, b1, b2⟩, rfl⟩ d' ⟨c', ⟨a', b1', b2'⟩, rfl⟩ h
    dsimp at h; rw [hP.inj_key c a c' a' h]

end RangeLIS.PaperText.Cube

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube

/-- **Equation (profile)** (§"The chain of blocks"): `f_k(z) = max_{0 ≤ x ≤ z} (f_{k-1}(x) + T_k(x,z))`. The set `P` of points has positions in
`1, …, mM` (`m` blocks). Difference: none. The text refers to `lem:transfer`(b); the proof here splits a longest chain directly. -/
theorem eq_profile {M Y m : ℕ} {P : Finset (ℕ × ℕ)} (hP : IsPts (m * M) Y P) {k : ℕ} (hk : 1 ≤ k) (z : ℕ) :
    (prof M P k z : ℤ) = fo M (blk M P k) (prof M P (k-1)) z := by
  classical
  apply le_antisymm
  · obtain ⟨B, hB, hb, hl⟩ := exists_len (P.filter fun c => c.1 ≤ k * M ∧ c.2 ≤ z)
    have hBm : ∀ c ∈ B, c ∈ P ∧ c.1 ≤ k * M ∧ c.2 ≤ z := fun c hc => mem_filter.1 (hB hc)
    set B1 := B.filter (fun c => c.1 ≤ (k-1) * M) with hB1
    set B2 := B.filter (fun c => ¬ c.1 ≤ (k-1) * M) with hB2
    have e : #B1 + #B2 = #B := card_filter_add_card_filter_not (s := B) (fun c => c.1 ≤ (k-1) * M)
    obtain ⟨x, hxz, h1, h2⟩ : ∃ x ≤ z, (∀ c ∈ B1, c.2 ≤ x) ∧ ∀ c ∈ B2, x < c.2 := by
      rcases B1.eq_empty_or_nonempty with he | he
      · exact ⟨0, Nat.zero_le _, by simp [he], fun c hc => (hP.key c (hBm c (mem_filter.1 hc).1).1).1⟩
      · obtain ⟨a, ha, h3⟩ := (hb.mono (filter_subset _ _)).exists_max he
        have h4 := mem_filter.1 ha
        refine ⟨a.2, (hBm a h4.1).2.2, fun c hc => (h3 c hc).elim (fun e => by rw [e]) fun h => h.2.le, fun c hc => ?_⟩
        have h5 := mem_filter.1 hc
        rcases hb a h4.1 c h5.1 (fun e => h5.2 (e ▸ h4.2)) with h6 | h6
        · exact h6.2
        · exact absurd (h6.1.le.trans h4.2) h5.2
    refine le_trans ?_ (le_fo hxz)
    rw [T_blk hk hxz]
    have c1 : #B1 ≤ prof M P (k-1) x := card_le_len (hb.mono (filter_subset _ _)) fun c hc => by
      have h5 := mem_filter.1 hc; exact mem_filter.2 ⟨(hBm c h5.1).1, h5.2, h1 c hc⟩
    have c2 : #B2 ≤ len (P.filter fun c => (k-1) * M < c.1 ∧ c.1 ≤ k * M ∧ x < c.2 ∧ c.2 ≤ z) :=
      card_le_len (hb.mono (filter_subset _ _)) fun c hc => by
        have h5 := mem_filter.1 hc; have h6 := hBm c h5.1; exact mem_filter.2 ⟨h6.1, not_le.1 h5.2, h6.2.1, h2 c hc, h6.2.2⟩
    rw [prof, ← hl, ← e]; push_cast; exact_mod_cast Nat.add_le_add c1 c2
  · refine fo_le fun x hx => ?_
    rw [T_blk hk hx]
    have hle : (k-1) * M ≤ k * M := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h1 := len_add_le (A := P.filter fun c => c.1 ≤ (k-1) * M ∧ c.2 ≤ x)
      (B := P.filter fun c => (k-1) * M < c.1 ∧ c.1 ≤ k * M ∧ x < c.2 ∧ c.2 ≤ z) fun a ha b hb => by
        rw [mem_filter] at ha hb; exact ⟨by omega, by omega⟩
    have h2 : (P.filter fun c => c.1 ≤ (k-1) * M ∧ c.2 ≤ x) ∪ (P.filter fun c => (k-1) * M < c.1 ∧ c.1 ≤ k * M ∧ x < c.2 ∧ c.2 ≤ z) ⊆
        P.filter fun c => c.1 ≤ k * M ∧ c.2 ≤ z := fun c hc => by
      rcases mem_union.1 hc with hc | hc <;> rw [mem_filter] at hc ⊢
      · exact ⟨hc.1, hc.2.1.trans hle, hc.2.2.trans hx⟩
      · exact ⟨hc.1, hc.2.2.1, hc.2.2.2.2⟩
    exact_mod_cast h1.trans (len_mono h2)

/-- **`lem:profile-interval`** (§"The chain of blocks"): "An event does not change the profiles before its block. At every boundary `k` behind it there
is an interval `I_k`, possibly empty, with `f_k↑ = f_k↓ + [· ∈ I_k]`. If `I_k = ∅`, then `I_{k+1} = ∅`." The event is at the point `c` in block
`k₀`. "Behind" includes the boundary `k₀`, the right end of its own block. Difference: none. The proof uses `gain_dir` (`COnePoint.lean`) at every
boundary at once, and equation (profile) for the last claim. -/
theorem lem_profile_interval {M Y m : ℕ} {P : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (hc : c ∉ P) (hP : IsPts (m * M) Y (insert c P))
    {k0 : ℕ} (hk1 : (k0-1) * M < c.1) (hk2 : c.1 ≤ k0 * M) :
    (∀ k < k0, ∀ z, prof M (insert c P) k z = prof M P k z) ∧
    ∃ I : ℕ → Set ℕ, (∀ k, k0 ≤ k → k ≤ m → (I k).OrdConnected ∧ I k ⊆ Set.Iic Y ∧
        ∀ z ≤ Y, (z ∈ I k → prof M (insert c P) k z = prof M P k z + 1) ∧ (z ∉ I k → prof M (insert c P) k z = prof M P k z)) ∧
      ∀ k, k0 ≤ k → k + 1 ≤ m → I k = ∅ → I (k+1) = ∅ := by
  classical
  have hP0 : IsPts (m * M) Y P := hP.mono (subset_insert _ _)
  refine ⟨fun k hk z => ?_, fun k => {z | z ≤ Y ∧ prof M (insert c P) k z ≠ prof M P k z}, fun k hk hkm => ⟨⟨?_⟩, fun z hz => hz.1, fun z hz => ?_⟩, ?_⟩
  · have h1 : k * M ≤ (k0-1) * M := Nat.mul_le_mul_right _ (by omega)
    unfold prof; rw [filter_insert, ite_eq_right]; omega
  · rintro z0 ⟨-, g0⟩ z1 ⟨h1, g1⟩ z ⟨a, b⟩
    refine ⟨b.trans h1, fun g => ?_⟩
    have hkM : k * M ≤ m * M := Nat.mul_le_mul_right _ hkm
    have e : ∀ z, prof M (insert c P) k z = prof M P k z ↔ ch (insert c P) (0, 0) (k * M, z) = ch P (0, 0) (k * M, z) := fun z => by
      rw [← prof_eq_ch hP, ← prof_eq_ch hP0]; exact_mod_cast Iff.rfl
    rw [Ne, e] at g0 g1; rw [e] at g
    have hc0 : c ≤ (k * M, z0) := by
      by_contra h; exact g0 (ch_insert_of_not fun h' => h h'.2)
    have hc1 : SLt (0, 0) c := ⟨(hP.pos c (mem_insert_self _ _)).1, (hP.key c (mem_insert_self _ _)).1⟩
    rcases gain_dir hc hP (u := (0, 0)) (v := (k * M, z)) ⟨Nat.zero_le _, Nat.zero_le _⟩ ⟨hkM, b.trans h1⟩ hc1 (hc0.trans ⟨le_rfl, a⟩) g with h | h
    · exact g0 (h _ _ ⟨Nat.zero_le _, Nat.zero_le _⟩ ⟨hkM, a.trans (b.trans h1)⟩ le_rfl le_rfl le_rfl a)
    · exact g1 (h _ _ ⟨Nat.zero_le _, Nat.zero_le _⟩ ⟨hkM, h1⟩ le_rfl le_rfl le_rfl b)
  · have h1 := ch_insert_le (P := P) (c := c) (0, 0) (k * M, z)
    rw [← prof_eq_ch hP, ← prof_eq_ch hP0] at h1
    simp only [Set.mem_setOf_eq, hz, true_and, ne_eq, not_not]
    exact ⟨fun h => by omega, id⟩
  · intro k hk hkm hI
    have hI' : ∀ z ≤ Y, prof M (insert c P) k z = prof M P k z := fun z hz => by
      by_contra h
      have : z ∈ ({z | z ≤ Y ∧ prof M (insert c P) k z ≠ prof M P k z} : Set ℕ) := ⟨hz, h⟩
      exact (Set.ext_iff.1 hI z).1 this
    have hb : blk M (insert c P) (k+1) = blk M P (k+1) := by
      have h1 : k0 * M ≤ k * M := Nat.mul_le_mul_right _ hk
      unfold blk; rw [filter_insert, ite_eq_right]; dsimp; omega
    ext z; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, ne_eq, not_not]
    intro hz
    have h1 := eq_profile hP (k := k+1) (by omega) z
    have h2 := eq_profile hP0 (k := k+1) (by omega) z
    rw [hb] at h1
    rw [Nat.add_sub_cancel] at h1 h2
    have h3 : fo M (blk M P (k+1)) (prof M (insert c P) k) z = fo M (blk M P (k+1)) (prof M P k) z :=
      fo_congr fun x hx => by rw [hI' x (hx.trans hz)]
    rw [h3, ← h2] at h1; exact_mod_cast h1

end RangeLIS.PaperText
