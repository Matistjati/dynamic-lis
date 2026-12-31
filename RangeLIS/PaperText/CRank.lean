import RangeLIS.PaperText.CWindows

/-! # §"Windows, layers and sampling": ranks, the numbers `P_D`, and one pair `(x,z)` of `thm:sampling` -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

variable {S M Y D Q : ℕ} {P P0 A : Finset (ℕ × ℕ)}

/-! ## Ranks -/

theorem exists_rank {c : ℕ × ℕ} (hc : c ∈ A) : ∃ B ⊆ A, IsCh B ∧ c ∈ B ∧ (∀ b ∈ B, b = c ∨ SLt b c) ∧ #B = rank A c := by
  classical
  have hne : (A.powerset.filter fun B => IsCh B ∧ c ∈ B ∧ ∀ b ∈ B, b = c ∨ SLt b c).Nonempty := ⟨{c}, by
    simp only [mem_filter, mem_powerset, singleton_subset_iff, hc, true_and, mem_singleton, true_or, forall_eq, and_true]
    exact fun a ha b hb hab => absurd ((mem_singleton.1 ha).trans (mem_singleton.1 hb).symm) hab⟩
  obtain ⟨B, hB, h⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  simp only [mem_filter, mem_powerset] at hB
  exact ⟨B, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2, h.symm⟩

theorem card_le_rank {B : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (h1 : B ⊆ A) (h2 : IsCh B) (h3 : c ∈ B) (h4 : ∀ b ∈ B, b = c ∨ SLt b c) :
    #B ≤ rank A c :=
  Finset.le_sup (f := Finset.card) (mem_filter.2 ⟨mem_powerset.2 h1, h2, h3, h4⟩)

/-- "The ranks are between `1` and `800 D`": between `1` and the length. -/
theorem rank_bounds {c : ℕ × ℕ} (hc : c ∈ A) : 1 ≤ rank A c ∧ rank A c ≤ len A := by
  obtain ⟨B, h1, h2, h3, -, h5⟩ := exists_rank hc
  exact ⟨h5 ▸ card_pos.2 ⟨c, h3⟩, h5 ▸ card_le_len h2 h1⟩

theorem rank_lt {b c : ℕ × ℕ} (hb : b ∈ A) (hc : c ∈ A) (h : SLt b c) : rank A b < rank A c := by
  classical
  obtain ⟨B, h1, h2, h3, h4, h5⟩ := exists_rank hb
  have h6 : ∀ a ∈ B, SLt a c := fun a ha => (h4 a ha).elim (fun e => e ▸ h) fun h' => h'.trans h
  have h7 : c ∉ B := fun h' => SLt.irrefl c (h6 c h')
  have h8 : #(insert c B) ≤ rank A c := card_le_rank (insert_subset hc h1) (fun a ha d hd had => by
      rcases mem_insert.1 ha with ea | ha' <;> rcases mem_insert.1 hd with ed | hd'
      · exact absurd (ea.trans ed.symm) had
      · exact Or.inr (ea ▸ h6 d hd')
      · exact Or.inl (ed ▸ h6 a ha')
      · exact h2 a ha' d hd' had) (mem_insert_self _ _) (fun a ha => (mem_insert.1 ha).imp id (h6 a))
  rw [card_insert_of_notMem h7] at h8; omega

/-- "Two points of the same rank are not comparable. So the points of one rank form an antichain: when we sort them by increasing key, their
positions decrease." -/
theorem rank_antichain (hP : IsPts M Y A) {b c : ℕ × ℕ} (hb : b ∈ A) (hc : c ∈ A) (h : rank A b = rank A c) (hlt : b.2 < c.2) : c.1 < b.1 := by
  by_contra h'
  have h1 : b.1 ≠ c.1 := fun e => by rw [hP.inj_pos b hb c hc e] at hlt; omega
  have := rank_lt hb hc ⟨by omega, hlt⟩; omega

/-! ## The numbers `P_D` -/

/-- "Let `P_D` be the power of two in `[800 D, 1600 D)`." -/
theorem PD_bounds (hD : 1 ≤ D) : 800 * D ≤ PD D ∧ PD D < 1600 * D := by
  refine ⟨Nat.le_pow_clog (by omega) _, ?_⟩
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by omega) (x := 800 * D) (by omega)
  have h1 : 0 < Nat.clog 2 (800 * D) := Nat.clog_pos (by omega) (by omega)
  unfold PD
  obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 (800 * D) = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h1).symm⟩
  rw [hk] at h ⊢; simp only [Nat.pred_succ] at h; rw [pow_succ]; omega

/-- `P_D` divides the number `2^bits` of the values of a random number: "which is uniform in `{1,…,P_D}`". -/
theorem PD_dvd (hDM : D ≤ M) : PD D ∣ 2 ^ bits M :=
  pow_dvd_pow 2 (Nat.clog_mono_right 2 (by omega))

/-- Every residue is taken equally often. -/
theorem card_mod (m k : ℕ) (R : Finset ℕ) (hR : ∀ r ∈ R, r < m) : #((range (m * k)).filter fun x => x % m ∈ R) = k * #R := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (range (m * (k+1))).filter (fun x => x % m ∈ R) = ((range (m * k)).filter fun x => x % m ∈ R) ∪ R.image (· + m * k) := by
      ext x; simp only [mem_filter, mem_range, mem_union, mem_image]
      have e : m * (k+1) = m * k + m := by ring
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h3 : x < m * k
        · exact Or.inl ⟨h3, h2⟩
        · refine Or.inr ⟨x - m * k, ?_, by omega⟩
          have h4 : (x - m * k + m * k) % m = (x - m * k) % m := Nat.add_mul_mod_self_left _ _ _
          rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (show x - m * k < m by omega)] at h4
          rwa [h4] at h2
      · rintro (⟨h1, h2⟩ | ⟨r, h1, rfl⟩)
        · exact ⟨by omega, h2⟩
        · have h3 := hR r h1
          exact ⟨by omega, by rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]⟩
    rw [h, card_union_of_disjoint, ih, card_image_of_injective _ (add_left_injective _)]
    · ring
    · rw [disjoint_left]; intro x h1 h2
      simp only [mem_filter, mem_range, mem_image] at h1 h2
      obtain ⟨r, -, rfl⟩ := h2; omega

/-! ## One pair of columns -/

/-- The condition of the definition of "covered" for one pair `(x,z)`. -/
def PairCov (S M Y : ℕ) (P0 : Finset (ℕ × ℕ)) (χ : Fin Q → ℕ) (P : Finset (ℕ × ℕ)) (x z : ℕ) : Prop :=
  ∃ D, IsScale S M D ∧ ∃ W ∈ windows M Y P0 D, W.1 ≤ x ∧ z ≤ W.2 ∧
    (D = S ∨ (2 * S ≤ D ∧ ∃ q, ∃ p ∈ layer P0 W D (χ q), x < p.2 ∧ p.2 ≤ z ∧ ch P (0, x) p + ch P p (M, z) = T M P x z))

/-- "By (win:fit) there is a short window." -/
theorem pairCov_short (hS : 1 ≤ S) (hSM : S ≤ M) (hY : 1 ≤ Y) (hP0 : IsPts M Y P0) (χ : Fin Q → ℕ) {x z : ℕ} (hxz : x < z) (hz : z ≤ Y)
    (h : T M P0 x z < 400 * S) : PairCov S M Y P0 χ P x z := by
  have hD : IsScale S M S := ⟨0, by simp, hSM⟩
  obtain ⟨W, hW, h1, h2⟩ := (lem_windows hS hY hP0 hD).2.2 x z hxz hz h
  exact ⟨S, hD, W, hW, h1, h2, Or.inl rfl⟩

/-- "As `P₀` and `P` differ in at most `S` points, `|Λ - T₀(x,z)| ≤ S`" (one direction, for any two sets). -/
theorem T_diff {k x z : ℕ} (h : #(P \ P0) ≤ k) (hxz : x ≤ z) : T M P x z ≤ T M P0 x z + k := by
  classical
  rw [T_eq_len hxz, T_eq_len hxz]
  have h1 : box P (0, x) (M, z) ⊆ box P0 (0, x) (M, z) ∪ (P \ P0) := fun c hc => by
    have := mem_box.1 hc
    by_cases h2 : c ∈ P0
    · exact mem_union_left _ (mem_box.2 ⟨h2, this.2⟩)
    · exact mem_union_right _ (mem_sdiff.2 ⟨this.1, h2⟩)
  have h2 := (len_mono h1).trans (len_union_le _ _)
  have h3 := len_le_card (P \ P0)
  exact_mod_cast h2.trans (by omega)

/-- "A point `p` of the chain satisfies (covered)." -/
theorem chain_point {B : Finset (ℕ × ℕ)} {x z : ℕ} (hB : B ⊆ box P (0, x) (M, z)) (hc : IsCh B) (hl : (#B : ℤ) = T M P x z)
    {p : ℕ × ℕ} (hp : p ∈ B) : ch P (0, x) p + ch P p (M, z) = T M P x z := by
  classical
  have h := mem_box.1 (hB hp)
  apply le_antisymm (ch_add_le h.2.1.le h.2.2)
  change T M P x z ≤ _
  rw [← hl, ch_of_le h.2.1.le, ch_of_le h.2.2]
  have e : #(B.filter (· ≤ p)) + #(B.filter fun c => ¬ c ≤ p) = #B := card_filter_add_card_filter_not (s := B) (· ≤ p)
  have h1 : #(B.filter (· ≤ p)) ≤ len (box P (0, x) p) := card_le_len (hc.mono (filter_subset _ _)) fun b hb => by
    have h2 := mem_filter.1 hb; have h3 := mem_box.1 (hB h2.1); exact mem_box.2 ⟨h3.1, h3.2.1, h2.2⟩
  have h2 : #(B.filter fun c => ¬ c ≤ p) ≤ len (box P p (M, z)) := card_le_len (hc.mono (filter_subset _ _)) fun b hb => by
    have h2 := mem_filter.1 hb; have h3 := mem_box.1 (hB h2.1)
    refine mem_box.2 ⟨h3.1, ?_, h3.2.2⟩
    rcases hc b h2.1 p hp (fun e => h2.2 e.le) with h4 | h4
    · exact absurd h4.le h2.2
    · exact h4
  rw [← e]; push_cast; exact_mod_cast Nat.add_le_add h1 h2

/-- The main step of the proof of `thm:sampling`: for a pair `(x,z)` there is a short window, or there are a scale `D ≥ 2S`, a window and more than
`50 D` ranks in `{1,…,800 D}`, such that a random number that gives one of these ranks covers the pair. -/
theorem good_ranks (hS : 2 ≤ S) (hM : M = S ^ 2) (hY : 1 ≤ Y) (hP0 : IsPts M Y P0) (hP : IsPts M Y P) (h1 : #(P \ P0) ≤ S)
    (h2 : #(P0 \ P) ≤ S) {x z : ℕ} (hxz : x < z) (hz : z ≤ Y) :
    (∀ {Q : ℕ} (χ : Fin Q → ℕ), PairCov S M Y P0 χ P x z) ∨
    ∃ D, 1 ≤ D ∧ D ≤ M ∧ ∃ G : Finset ℕ, 50 * D < #G ∧ (∀ r ∈ G, 1 ≤ r ∧ r ≤ 800 * D) ∧
      ∀ {Q : ℕ} (χ : Fin Q → ℕ), (∃ q, 1 + χ q % PD D ∈ G) → PairCov S M Y P0 χ P x z := by
  classical
  have hSM : 2 * S ≤ M := by rw [hM, pow_two]; exact Nat.mul_le_mul_right _ hS
  have d1 := T_diff (M := M) h1 hxz.le; have d2 := T_diff (M := M) h2 hxz.le
  by_cases hL : T M P x z ≤ 104 * S
  · exact Or.inl fun χ => pairCov_short (by omega) (by omega) hY hP0 χ hxz hz (by omega)
  right
  -- "let `D` be the largest scale with `52 D < Λ`"
  let i := Nat.findGreatest (fun i => S * 2 ^ i ≤ M ∧ 52 * ((S * 2 ^ i : ℕ) : ℤ) < T M P x z) M
  have hi : S * 2 ^ i ≤ M ∧ 52 * ((S * 2 ^ i : ℕ) : ℤ) < T M P x z :=
    Nat.findGreatest_spec (P := fun i => S * 2 ^ i ≤ M ∧ 52 * ((S * 2 ^ i : ℕ) : ℤ) < T M P x z) (m := 1) (by omega)
      ⟨by omega, by push_cast; omega⟩
  have hi1 : 1 ≤ i := Nat.le_findGreatest (by omega) ⟨by omega, by push_cast; omega⟩
  have hTM : T M P x z ≤ M := (T_le_card hxz.le).trans (by exact_mod_cast (card_le_card (filter_subset _ _)).trans (card_pts hP))
  have hiM : i < M := by
    have h3 : i < 2 ^ i := Nat.lt_two_pow_self
    have h4 : 1 * 2 ^ i ≤ S * 2 ^ i := Nat.mul_le_mul_right _ (by omega)
    omega
  have hmax : ¬ (S * 2 ^ (i+1) ≤ M ∧ 52 * ((S * 2 ^ (i+1) : ℕ) : ℤ) < T M P x z) :=
    Nat.findGreatest_is_greatest (P := fun i => S * 2 ^ i ≤ M ∧ 52 * ((S * 2 ^ i : ℕ) : ℤ) < T M P x z) (Nat.lt_succ_self i) hiM
  obtain ⟨D, hD⟩ : ∃ D, D = S * 2 ^ i := ⟨_, rfl⟩
  have hD2 : 2 * S ≤ D := by
    have : S * 2 ^ 1 ≤ S * 2 ^ i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hi1)
    omega
  have hi' : S * 2 ^ (i+1) = 2 * D := by rw [hD, pow_succ]; ring
  rw [hi'] at hmax
  rw [← hD] at hi
  have hL2 : T M P x z ≤ 104 * D := by
    by_contra h3; exact hmax ⟨by omega, by push_cast; omega⟩
  have hsc : IsScale S M D := ⟨i, hD, hi.1⟩
  have hD1 : 1 ≤ D := by omega
  have hw := lem_windows (by omega) hY hP0 hsc
  obtain ⟨W, hW, hWx, hWz⟩ := hw.2.2 x z hxz hz (by omega)
  -- a longest chain, and its points that are in `P₀`
  obtain ⟨B, hB, hc, hl⟩ := exists_len (box P (0, x) (M, z))
  have hl' : (#B : ℤ) = T M P x z := by rw [T_eq_len hxz.le, hl]
  set A := inWin P0 W with hA
  have hBm : ∀ b ∈ B, b ∈ P ∧ x < b.2 ∧ b.2 ≤ z := fun b hb => by have := mem_box.1 (hB hb); exact ⟨this.1, this.2.1.2, this.2.2.2⟩
  have hBA : ∀ b ∈ B.filter (· ∈ P0), b ∈ A := fun b hb => by
    have h3 := mem_filter.1 hb; have h4 := hBm b h3.1; exact mem_filter.2 ⟨h3.2, by omega, by omega⟩
  have hB0 : #B ≤ #(B.filter (· ∈ P0)) + S := by
    have h3 : B ⊆ B.filter (· ∈ P0) ∪ (P \ P0) := fun b hb => by
      by_cases h4 : b ∈ P0
      · exact mem_union_left _ (mem_filter.2 ⟨hb, h4⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨(hBm b hb).1, h4⟩)
    exact (card_le_card h3).trans ((card_union_le _ _).trans (by omega))
  have hinj : Set.InjOn (rank A) (B.filter (· ∈ P0) : Finset (ℕ × ℕ)) := fun a ha b hb hab => by
    by_contra h3
    rcases hc a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 h3 with h4 | h4
    · have := rank_lt (hBA a ha) (hBA b hb) h4; omega
    · have := rank_lt (hBA b hb) (hBA a ha) h4; omega
  set R := (B.filter (· ∈ P0)).image (rank A) with hR
  have hRc : #R = #(B.filter (· ∈ P0)) := card_image_of_injOn hinj
  -- "A rank with more than `m_W/D` points is dropped; there are fewer than `D` such ranks."
  set Bd := R.filter fun r => #A < #(A.filter fun c => rank A c = r) * D with hBd
  have hBdc : #Bd < D := by
    by_contra h3
    have h4 : ∑ r ∈ Bd, #(A.filter fun c => rank A c = r) ≤ #A := by
      rw [← card_biUnion fun r _ s _ hrs => disjoint_left.2 fun c h5 h6 => hrs ((mem_filter.1 h5).2.symm.trans (mem_filter.1 h6).2)]
      exact card_le_card (biUnion_subset.2 fun r _ => filter_subset _ _)
    have h5 : #Bd * (#A + 1) ≤ ∑ r ∈ Bd, #(A.filter fun c => rank A c = r) * D := by
      rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum fun r hr => (mem_filter.1 hr).2
    rw [← sum_mul] at h5
    have h6 : D * (#A + 1) ≤ #A * D := (Nat.mul_le_mul_right _ (not_lt.1 h3)).trans (h5.trans (Nat.mul_le_mul_right _ h4))
    rw [mul_add, mul_one, mul_comm] at h6; omega
  refine ⟨D, hD1, hi.1, R.filter fun r => ¬ #A < #(A.filter fun c => rank A c = r) * D, ?_, fun r hr => ?_, fun χ ⟨q, hq⟩ => ?_⟩
  · have h3 : #Bd + #(R.filter fun r => ¬ #A < #(A.filter fun c => rank A c = r) * D) = #R := card_filter_add_card_filter_not _
    omega
  · obtain ⟨b, hb, rfl⟩ := mem_image.1 (mem_filter.1 hr).1
    have h3 := rank_bounds (hBA b hb)
    exact ⟨h3.1, h3.2.trans (hw.1 W hW)⟩
  · obtain ⟨h3, h4⟩ := mem_filter.1 hq
    obtain ⟨p, hp, h5⟩ := mem_image.1 h3
    have h6 := mem_filter.1 hp
    refine ⟨D, hsc, W, hW, hWx, hWz, Or.inr ⟨hD2, q, p, ?_, (hBm p h6.1).2.1, (hBm p h6.1).2.2, chain_point hB hc hl' h6.1⟩⟩
    unfold layer ranked
    rw [ite_eq_right h4]
    exact mem_filter.2 ⟨hBA p hp, h5⟩

end RangeLIS.PaperText.Cube
