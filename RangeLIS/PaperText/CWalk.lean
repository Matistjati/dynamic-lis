import RangeLIS.PaperText.CPeak

/-! # §"Finding the interval of change": `lem:walk`, and the interval that `Local` returns -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

variable {Q : ℕ} {C : View Q} {c : ℕ × ℕ}

theorem mem_allPiv {S M Y : ℕ} {P0 : Finset (ℕ × ℕ)} {χ : Fin Q → ℕ} {v : Piv Q} : v ∈ allPiv S M Y P0 χ ↔
    IsScale S M v.1 ∧ 2 * S ≤ v.1 ∧ v.2.1 ∈ windows M Y P0 v.1 ∧ v.2.2.2 ∈ layer P0 v.2.1 v.1 (χ v.2.2.1) := by
  classical
  obtain ⟨D, W, q, p⟩ := v
  simp only [allPiv, mem_biUnion, mem_filter, mem_scales, mem_image, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨D', ⟨h1, h2⟩, W', hW, q', p', hp, rfl, rfl, rfl, rfl⟩; exact ⟨h1, h2, hW, hp⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨D, ⟨h1, h2⟩, W, h3, q, p, h4, rfl, rfl, rfl, rfl⟩

/-- What one round of the walk does at a column `q ≥ k*`: it stops, or it treats a best pivot up to `q'`, or it takes a short window. -/
theorem round_spec (h : IsPair C c) {q : ℕ} (hq : q ≤ C.Y) (hk : c.2 ≤ q) :
    (c.2 ≤ lam C.M C.P C.K C.f q ∧ walkRound (C.add c) C c.2 q = none) ∨
    (lam C.M C.P C.K C.f q < c.2 ∧ ∃ v : Piv Q, v ∈ allPiv C.S C.M C.Y C.P0 C.χ ∧ v.2.1.2 ≤ C.Y ∧ q ≤ v.2.1.2 ∧ v.2.2.2.2 ≤ q ∧
      sndVal C.M C.P C.K C.f v.2.1 q v.2.2.2 = fo C.M C.P C.f q ∧
      walkRound (C.add c) C c.2 q = some ({q, walkEnd C v q} ∪ walkI (C.add c) C v q (walkEnd C v q), walkEnd C v q + 1)) ∨
    (lam C.M C.P C.K C.f q < c.2 ∧ ∃ W ∈ windows C.M C.Y C.P0 C.S, W.1 ≤ lam C.M C.P C.K C.f q ∧ q ≤ W.2 ∧
      walkRound (C.add c) C c.2 q = some (∅, W.2 + 1)) := by
  classical
  obtain ⟨-, p2, -, p4, p5⟩ := probe_spec h.dn h.covDn hq
  by_cases h1 : c.2 ≤ (probe C q).lo
  · left; rw [p2] at h1; exact ⟨h1, by unfold walkRound; rw [p2, ite_eq_left h1]⟩
  right
  have h1' := h1; rw [p2, not_le] at h1'
  rcases hv : (probe C q).piv with _ | v
  · right
    refine ⟨h1', ?_⟩
    have l := lam_spec (M := C.M) h.dn.K h.dn.f hq
    obtain ⟨W0, hW0, a1, a2⟩ := p4 hv _ (by omega) l.1
    have hne : ((windows C.M C.Y C.P0 C.S).filter fun W => q ≤ W.2).Nonempty := ⟨W0, mem_filter.2 ⟨hW0, a2⟩⟩
    have hs := (Finset.exists_min_image _ (fun W : ℕ × ℕ => W.1) hne).choose_spec
    have hd : walkShort C q = (Finset.exists_min_image _ (fun W : ℕ × ℕ => W.1) hne).choose.2 := by unfold walkShort; rw [dite_eq_left hne]
    generalize (Finset.exists_min_image _ (fun W : ℕ × ℕ => W.1) hne).choose = W at *
    refine ⟨W, (mem_filter.1 hs.1).1, (hs.2 W0 (mem_filter.2 ⟨hW0, a2⟩)).trans a1, (mem_filter.1 hs.1).2, ?_⟩
    unfold walkRound; rw [ite_eq_right h1, hv, hd]
  · left
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := p5 v hv
    refine ⟨h1', v, mem_allPiv.2 ⟨b1, b2, b3, b6⟩, (windows_basic h.dn.P0 (b1.pos h.dn.hS).1 h.dn.hY b3).2.1, b5, b7, b8, ?_⟩
    unfold walkRound; rw [ite_eq_right h1, hv]

open Classical in
/-- The pivots that are best at some column from `q` on, and the short windows that end at `q` or later. Every round takes one of them away for ever. -/
noncomputable def left (C : View Q) (q : ℕ) : ℕ :=
  #((allPiv C.S C.M C.Y C.P0 C.χ).filter fun v => ∃ y, q ≤ y ∧ y ≤ v.2.1.2 ∧ v.2.2.2.2 ≤ y ∧ sndVal C.M C.P C.K C.f v.2.1 y v.2.2.2 = fo C.M C.P C.f y) +
  #((windows C.M C.Y C.P0 C.S).filter fun W => q ≤ W.2) + 1

/-- "So every pivot is treated once. After a round without pivot, `q` is behind the window that was taken. There is at most one more round." -/
theorem walkLen_le (h : IsPair C c) : ∀ n q, c.2 ≤ q → walkLen (C.add c) C c.2 n q ≤ left C q := by
  classical
  intro n; induction n with
  | zero => intro q _; exact Nat.zero_le _
  | succ n ih =>
    intro q hk
    unfold walkLen
    by_cases hq : C.Y < q
    · rw [ite_eq_left hq]; exact Nat.zero_le _
    rw [ite_eq_right hq]
    push Not at hq
    have mono : ∀ q', q ≤ q' →
        ((allPiv C.S C.M C.Y C.P0 C.χ).filter fun v => ∃ y, q' ≤ y ∧ y ≤ v.2.1.2 ∧ v.2.2.2.2 ≤ y ∧ sndVal C.M C.P C.K C.f v.2.1 y v.2.2.2 = fo C.M C.P C.f y) ⊆
        ((allPiv C.S C.M C.Y C.P0 C.χ).filter fun v => ∃ y, q ≤ y ∧ y ≤ v.2.1.2 ∧ v.2.2.2.2 ≤ y ∧ sndVal C.M C.P C.K C.f v.2.1 y v.2.2.2 = fo C.M C.P C.f y) ∧
        ((windows C.M C.Y C.P0 C.S).filter fun W => q' ≤ W.2) ⊆ ((windows C.M C.Y C.P0 C.S).filter fun W => q ≤ W.2) := fun q' hqq =>
      ⟨monotone_filter_right _ fun v _ ⟨y, a, b⟩ => ⟨y, hqq.trans a, b⟩, monotone_filter_right _ fun W _ a => hqq.trans a⟩
    rcases round_spec h hq hk with ⟨-, e⟩ | ⟨-, v, hv, h1, h2, h3, h4, e⟩ | ⟨-, W, hW, h1, h2, e⟩
    · rw [e]; unfold left; dsimp only; omega
    · rw [e]
      have hv' := mem_allPiv.1 hv
      obtain ⟨w1, w2, w3, w4⟩ := walkEnd_spec h.dn h.covDn h1 h2 hv'.2.2.2 h3 h4
      have i := ih (walkEnd C v q + 1) (by omega)
      have m := mono (walkEnd C v q + 1) (by omega)
      have lt := card_lt_card ((ssubset_iff_of_subset m.1).2 ⟨v, mem_filter.2 ⟨hv, q, le_rfl, h2, h3, h4⟩, fun hc => by
        obtain ⟨-, y, a1, a2, a3, a4⟩ := mem_filter.1 hc; exact w4 y (by omega) a2 a4⟩)
      have le := card_le_card m.2
      unfold left at i ⊢; dsimp only; omega
    · rw [e]
      have i := ih (W.2 + 1) (by omega)
      have m := mono (W.2 + 1) (by omega)
      have lt := card_lt_card ((ssubset_iff_of_subset m.2).2 ⟨W, mem_filter.2 ⟨hW, h2⟩, fun hc => by have := (mem_filter.1 hc).2; omega⟩)
      have le := card_le_card m.1
      unfold left at i ⊢; dsimp only; omega

/-- "We follow the walk until it stops or a round treats an interval of columns that contains `z`": or until the allowed number of rounds is used up. -/
theorem walk_finds (h : IsPair C c) {z : ℕ} (hz : z ≤ C.Y) (hJ : InJ C c z) : ∀ n q, c.2 ≤ q → q ≤ z →
    (∃ t, (IsBandTest (C.add c) C c.2 t ∨ t ∈ walk (C.add c) C c.2 n q) ∧ InJ C c t) ∨ walkLen (C.add c) C c.2 (n+1) q = n + 1 := by
  classical
  have hcz := hJ.ge
  have hj := lem_J (M := C.M) h.uK h.dn.f hz hcz
  have hup := (hj.1.1 hJ _ (lam_spec (M := C.M) h.uK h.dn.f hz).1).1
  have hlam := (hj.2 hJ).2
  intro n; induction n with
  | zero =>
    intro q hk hqz
    right
    unfold walkLen; rw [ite_eq_right (by omega : ¬ C.Y < q)]
    rcases walkRound (C.add c) C c.2 q with _ | ⟨t, q'⟩ <;> simp [walkLen]
  | succ n ih =>
    intro q hk hqz
    have hqY : ¬ C.Y < q := by omega
    have hm := ((lem_rows h.dn.P h.dn.K h.dn.f).2 q z hqz hz).1
    -- the next round
    have next : ∀ t q', walkRound (C.add c) C c.2 q = some (t, q') → q ≤ q' → q' ≤ z →
        (∃ t, (IsBandTest (C.add c) C c.2 t ∨ t ∈ walk (C.add c) C c.2 (n+1) q) ∧ InJ C c t) ∨ walkLen (C.add c) C c.2 (n+1+1) q = n + 1 + 1 := by
      intro t q' e h1 h2
      rcases ih q' (hk.trans h1) h2 with ⟨s, h3, h4⟩ | h3
      · refine Or.inl ⟨s, h3.imp id fun h5 => ?_, h4⟩
        unfold walk; rw [ite_eq_right hqY, e]; exact mem_union_right _ h5
      · right; unfold walkLen; rw [ite_eq_right hqY, e]; dsimp only; rw [h3]; omega
    rcases round_spec h (by omega) hk with ⟨h1, -⟩ | ⟨-, v, hv, h1, h2, h3, h4, e⟩ | ⟨-, W, hW, h1, h2, e⟩
    · omega
    · have hv' := mem_allPiv.1 hv
      obtain ⟨w1, w2, w3, w4⟩ := walkEnd_spec h.dn h.covDn h1 h2 hv'.2.2.2 h3 h4
      by_cases hzq : z ≤ walkEnd C v q
      · obtain ⟨t, h5, h6⟩ := pivot_round h h1 hv'.2.2.2 h3 w2 w3 hqz hzq hJ
        refine Or.inl ⟨t, Or.inr ?_, h6⟩
        unfold walk; rw [ite_eq_right hqY, e]; exact mem_union_left _ h5
      · exact next _ _ e (by omega) (by omega)
    · by_cases hzq : z ≤ W.2
      · obtain ⟨s, h5, -, h6⟩ := lem_bands h hW ⟨z, hzq, hJ, h1.trans (hm.trans hlam)⟩
        exact Or.inl ⟨s, Or.inl ⟨W, hW, h5⟩, h6⟩
      · exact next _ _ e (by omega) (by omega)

theorem left_le_cap (q : ℕ) : left C q ≤ cap C := by
  classical
  unfold left cap
  have h1 := card_le_card (filter_subset (fun v : Piv Q => ∃ y, q ≤ y ∧ y ≤ v.2.1.2 ∧ v.2.2.2.2 ≤ y ∧
    sndVal C.M C.P C.K C.f v.2.1 y v.2.2.2 = fo C.M C.P C.f y) (allPiv C.S C.M C.Y C.P0 C.χ))
  have h2 := card_le_card (filter_subset (fun W : ℕ × ℕ => q ≤ W.2) (windows C.M C.Y C.P0 C.S))
  omega

/-- All tested columns are at most `Y`. -/
theorem walk_le (h : IsPair C c) : ∀ n q, c.2 ≤ q → ∀ t ∈ walk (C.add c) C c.2 n q, t ≤ C.Y := by
  classical
  intro n; induction n with
  | zero => intro q _ t ht; simp [walk] at ht
  | succ n ih =>
    intro q hk t ht
    unfold walk at ht
    by_cases hq : C.Y < q
    · rw [ite_eq_left hq] at ht; simp at ht
    rw [ite_eq_right hq] at ht
    rcases round_spec h (not_lt.1 hq) hk with ⟨-, e⟩ | ⟨-, v, hv, h1, h2, h3, h4, e⟩ | ⟨-, W, hW, h1, h2, e⟩ <;> rw [e] at ht
    · simp at ht
    · obtain ⟨w1, w2, -, -⟩ := walkEnd_spec h.dn h.covDn h1 h2 (mem_allPiv.1 hv).2.2.2 h3 h4
      rcases mem_union.1 ht with ht | ht
      · rcases mem_union.1 ht with ht | ht
        · simp only [mem_insert, mem_singleton] at ht; omega
        · have := (mem_Icc.1 (mem_filter.1 ht).1).2; omega
      · exact ih _ (by omega) t ht
    · simp only [empty_union] at ht; exact ih _ (by omega) t ht

end RangeLIS.PaperText.Cube

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube

/-- **`lem:walk`** (§"Finding the interval of change"): "If `J ≠ ∅`, then a test in a band or in the walk finds an element of `J`. The walk has at most
`r+g+1` rounds, where `r` is the number of all pivots of the copy and `g` the number of short windows." `cap C = r+g+1`. A pivot is counted once for
each layer that it belongs to. The bound for the rounds holds without the cap in line 2 of the procedure (`n` is any cap). Both states are covered
(`IsPair`), as the text says at the beginning of §"Local events". `probe` is one fixed choice among the results that the text allows (any best pivot);
the proof uses only `probe_spec`, which holds for each of them. Difference: none. -/
theorem lem_walk {Q : ℕ} {C : View Q} {c : ℕ × ℕ} (h : IsPair C c) :
    ((∃ z ≤ C.Y, InJ C c z) →
      ∃ z ≤ C.Y, (IsBandTest (C.add c) C c.2 z ∨ z ∈ walk (C.add c) C c.2 (cap C) c.2) ∧ InJ C c z) ∧
    ∀ n, walkLen (C.add c) C c.2 n c.2 ≤ cap C := by
  have hl : ∀ n, walkLen (C.add c) C c.2 n c.2 ≤ cap C := fun n => (walkLen_le h n _ le_rfl).trans (left_le_cap _)
  refine ⟨fun ⟨z, hz, hJ⟩ => ?_, hl⟩
  rcases walk_finds h hz hJ (cap C) c.2 le_rfl hJ.ge with ⟨t, h1, h2⟩ | h1
  · refine ⟨t, ?_, h1, h2⟩
    rcases h1 with ⟨W, hW, -, -, s0, s1, hb, h3⟩ | h1
    · exact h3.1.2.1.trans (hb.hi.trans (windows_basic h.dn.P0 h.dn.hS h.dn.hY hW).2.1)
    · exact walk_le h _ _ le_rfl t h1
  · have := hl (cap C + 1); omega

namespace Cube

/-- **The interval that `Local` returns** (§"Finding the interval of change"): "For a single `z` we can test whether `z ∈ J` by a probe in each state. If we
know one element of `J`, we find both ends by binary search." -/
theorem local_spec {Q : ℕ} {C : View Q} {c : ℕ × ℕ} (h : IsPair C c) :
    (∀ a b, localI (C.add c) C c.2 = some (a, b) → a ≤ b ∧ b ≤ C.Y) ∧ ∀ z ≤ C.Y, InI (localI (C.add c) C c.2) z ↔ InJ C c z := by
  classical
  have hv : ∀ z ≤ C.Y, ((probe C z).val < (probe (C.add c) z).val ↔ InJ C c z) := fun z hz => by rw [h.dnVal hz, h.upVal hz]; rfl
  have hle : ∀ z, IsBandTest (C.add c) C c.2 z ∨ z ∈ walk (C.add c) C c.2 (cap C) c.2 → z ≤ C.Y := by
    rintro z (⟨W, hW, -, -, s0, s1, hb, h3⟩ | h1)
    · exact h3.1.2.1.trans (hb.hi.trans (windows_basic h.dn.P0 h.dn.hS h.dn.hY hW).2.1)
    · exact walk_le h _ _ le_rfl z h1
  by_cases hex : ∃ z, (IsBandTest (C.add c) C c.2 z ∨ z ∈ walk (C.add c) C c.2 (cap C) c.2) ∧ (probe C z).val < (probe (C.add c) z).val
  · have hd : localI (C.add c) C c.2 = some (bs (fun z => (probe C z).val < (probe (C.add c) z).val) (lgY C.Y) 0 hex.choose,
        bs (fun z => ¬ (probe C z).val < (probe (C.add c) z).val) (lgY C.Y) (hex.choose + 1) (C.Y + 1) - 1) := by
      unfold localI; rw [dite_eq_left hex]
    have hs := hex.choose_spec
    generalize hex.choose = m at hd hs
    have hmY := hle m hs.1
    have hmJ := (hv m hmY).1 hs.2
    obtain ⟨a1, a2, a3, a4⟩ := bs_spec (fun z => (probe C z).val < (probe (C.add c) z).val) (lgY C.Y) 0 m (Nat.zero_le _) (lgY_enough _ (by omega))
      fun a b _ hab hb h1 => (hv b (by omega)).2 (h.J_interval ((hv a (by omega)).1 h1) hmJ hab hb.le hmY)
    obtain ⟨b1, b2, b3, b4⟩ := bs_spec (fun z => ¬ (probe C z).val < (probe (C.add c) z).val) (lgY C.Y) (m+1) (C.Y+1) (by omega) (lgY_enough _ le_rfl)
      fun a b ha hab hb h1 h2 => h1 ((hv a (by omega)).2 (h.J_interval hmJ ((hv b (by omega)).1 h2) (by omega) hab (by omega)))
    rw [hd]
    generalize bs (fun z => (probe C z).val < (probe (C.add c) z).val) (lgY C.Y) 0 m = a at *
    generalize bs (fun z => ¬ (probe C z).val < (probe (C.add c) z).val) (lgY C.Y) (m+1) (C.Y+1) = b at *
    have haJ : InJ C c a := by
      rcases a2.eq_or_lt with e | e
      · rw [e]; exact hmJ
      · exact (hv a (by omega)).1 (a4 e)
    refine ⟨fun a' b' e => ?_, fun z hz => ⟨?_, fun hJ => ⟨a, b - 1, rfl, ?_, ?_⟩⟩⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at e; omega
    · rintro ⟨a', b', e, h1, h2⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      by_cases h3 : z ≤ m
      · exact h.J_interval haJ hmJ (by omega) h3 hmY
      · have := b3 z (by omega) (by omega); exact (hv z hz).1 (not_not.1 this)
    · by_contra h1; exact a3 z (Nat.zero_le _) (not_le.1 h1) ((hv z hz).2 hJ)
    · by_contra h1
      have h2 := b4 (by omega)
      exact h2 ((hv b (by omega)).2 (h.J_interval hmJ hJ (by omega) (by omega) hz))
  · have hd : localI (C.add c) C c.2 = none := by unfold localI; rw [dite_eq_right hex]
    rw [hd]
    refine ⟨fun a b e => by simp at e, fun z hz => ⟨fun ⟨a, b, e, _⟩ => by simp at e, fun hJ => ?_⟩⟩
    obtain ⟨t, ht, h1, h2⟩ := (lem_walk h).1 ⟨z, hz, hJ⟩
    exact absurd ⟨t, h1, (hv t ht).2 h2⟩ hex

end Cube

end RangeLIS.PaperText
