module

public import RangeLIS.Corridor.CertFinal

/-!
# Certificates, part 4: `certStmt` and `certWStmt`

The two certificate statements of `Corridor/Contracts.lean`.
-/

@[expose] public section

namespace RangeLIS.Corridor

open Cert Finset

/-- **`CertStmt`.** -/
theorem certStmt : CertStmt := by
  intro k A A₀ C C₀ b p p' q q' c hA hJ hJ₀ hb hp hp' hq hq' hle hc c1 c2 hor
  obtain ⟨e, he⟩ := agree_of_const fun t ht => (hc t ht).1
  obtain ⟨f, hf⟩ := agree_of_const fun t ht => (hc t ht).2
  have D : Data k A A₀ C C₀ b p p' q q' e f := ⟨hA, hJ, hJ₀, hp, hp', hq, hq', hle, he, hf⟩
  by_cases hm : ∀ t ≤ k, Meet p p' q q' t
  · intro x z h0 h1 h2 h3 h
    rw [← c1]
    exact (meet_eq D hm h0 h1 h2 h3 h).trans (meet_eq D hm le_rfl hb.1 le_rfl hb.2.1 hb.2.2.1).symm
  obtain ⟨c3, c4⟩ := hor.resolve_left hm
  obtain ⟨τ, hτ, hmτ, hd⟩ := first_apart hle hm
  obtain ⟨σ, hσ, hmσ, hd'⟩ := last_apart hle hm
  have hxz : b.x1 ≤ b.z0 :=
    apartStmt k b p p' q q' hp.1 hp'.1 hq.1 hq'.1 hle ⟨τ, hτ, by have := hle τ hτ; omega⟩
  -- constant along the first and along the last start
  have hend : ∀ x, b.x0 ≤ x → x ≤ b.x1 → C x b.z0 - C₀ x b.z0 = c → C x b.z1 - C₀ x b.z1 = c →
      ∀ z, b.z0 ≤ z → z ≤ b.z1 → C x z - C₀ x z = c := by
    intro x h0 h1 g0 g1 z h2 h3
    rcases hd' with hd' | hd'
    · have i1 := end_mono D hxz hσ hd' hmσ h0 h1 le_rfl h2 h3
      have i2 := end_mono D hxz hσ hd' hmσ h0 h1 h2 h3 le_rfl
      linarith
    · have hmσ' := fun t ht hlt => meet_symm (hmσ t ht hlt)
      have i1 := end_mono (data_symm D) hxz hσ hd' hmσ' h0 h1 le_rfl h2 h3
      have i2 := end_mono (data_symm D) hxz hσ hd' hmσ' h0 h1 h2 h3 le_rfl
      linarith
  intro x z h0 h1 h2 h3 _
  have g0 := hend b.x0 le_rfl hb.1 c1 c3 z h2 h3
  have g1 := hend b.x1 hb.1 le_rfl c4 c2 z h2 h3
  change C x z - C₀ x z = c
  rcases hd with hd | hd
  · have i1 := start_mono D hxz hτ hd hmτ le_rfl h0 h1 h2 h3
    have i2 := start_mono D hxz hτ hd hmτ h0 h1 le_rfl h2 h3
    linarith
  · have hmτ' := fun t ht => meet_symm (hmτ t ht)
    have i1 := start_mono (data_symm D) hxz hτ hd hmτ' le_rfl h0 h1 h2 h3
    have i2 := start_mono (data_symm D) hxz hτ hd hmτ' h0 h1 le_rfl h2 h3
    linarith

namespace Cert

/-! ### Weighted ends -/

variable {k : ℕ} {A A₀ : ℕ → ℕ → ℕ → ℤ} {C C₀ : ℕ → ℕ → ℤ} {β : ℕ → ℤ} {b : Box} {p p' q q' : ℕ → ℕ} {e f : ℕ → ℤ}

/-- The hypotheses of `CertWStmt` apart from the end values, with named child constants. -/
structure DataW (k : ℕ) (A A₀ : ℕ → ℕ → ℕ → ℤ) (C C₀ : ℕ → ℕ → ℤ) (β : ℕ → ℤ) (b : Box) (p p' q q' : ℕ → ℕ)
    (e f : ℕ → ℤ) : Prop where
  tr : ∀ t < k, IsTransfer (A t) ∧ IsTransfer (A₀ t)
  j : Joins A k C
  j₀ : Joins A₀ k C₀
  op : IsOptW A k C β b p b.x0
  op' : IsOptW A k C β b p' b.x1
  oq : IsOptW A₀ k C₀ β b q b.x0
  oq' : IsOptW A₀ k C₀ β b q' b.x1
  le : ∀ t ≤ k, p t ≤ p' t ∧ q t ≤ q' t
  ae : Agree A A₀ k p p' e
  af : Agree A A₀ k q q' f

theorem dataW_symm (D : DataW k A A₀ C C₀ β b p p' q q' e f) :
    DataW k A₀ A C₀ C β b q q' p p' (fun t => -f t) (fun t => -e t) :=
  ⟨fun t ht => (D.tr t ht).symm, D.j₀, D.j, D.oq, D.oq', D.op, D.op', fun t ht => (D.le t ht).symm, agree_symm D.af,
    agree_symm D.ae⟩

theorem cur_betweenW (D : DataW k A A₀ C C₀ β b p p' q q' e f) {x : ℕ} (h0 : b.x0 ≤ x) (h1 : x ≤ b.x1) :
    ∃ r, IsOptW A k C β b r x ∧ Btw k p r p' :=
  exists_betweenW (fun t ht => (D.tr t ht).1) D.j D.op D.op' (fun t ht => (D.le t ht).1) h0 h1

theorem meetW_le (D : DataW k A A₀ C C₀ β b p p' q q' e f) {x : ℕ} (h0 : b.x0 ≤ x) (h1 : x ≤ b.x1) :
    gain C β b x ≤ gain C₀ β b x + ∑ t ∈ range k, e t := by
  obtain ⟨r, hr, hb⟩ := cur_betweenW D h0 h1
  have g1 := sum_agree hr.1.1 hb D.ae (range k) fun t ht => mem_range.1 ht
  have g2 := val_le_gain (b := b) (β := β) D.j₀ hr.1.1 ((le_max_right _ _).trans hr.2.1) hr.2.2.1
  have g3 := optW_val hr
  unfold pathVal at g2 g3
  linarith

theorem meetW_eq (D : DataW k A A₀ C C₀ β b p p' q q' e f) (hm : ∀ t ≤ k, Meet p p' q q' t) {x : ℕ} (h0 : b.x0 ≤ x)
    (h1 : x ≤ b.x1) : gain C β b x - gain C₀ β b x = ∑ t ∈ range k, e t := by
  have g1 := meetW_le D h0 h1
  have g2 := meetW_le (dataW_symm D) h0 h1
  rw [sum_neg_distrib, ← sum_const_eq D.op.1.1 D.oq.1.1 D.ae D.af hm] at g2
  linarith

/-- The exchange keeps the terminal weights, and both ends stay admissible: the new end of the old path is at least the old path's
height at the crossing, which is above the later start. -/
theorem startW_mono (D : DataW k A A₀ C C₀ β b p p' q q' e f) {τ : ℕ} (hτ : τ ≤ k) (hd : p' τ < q τ)
    (hm : ∀ t < τ, Meet p p' q q' t) {x x' : ℕ} (h0 : b.x0 ≤ x) (hx : x ≤ x') (h1 : x' ≤ b.x1) :
    gain C β b x' - gain C₀ β b x' ≤ gain C β b x - gain C₀ β b x := by
  obtain ⟨r, hr, hrb⟩ := cur_betweenW D (h0.trans hx) h1
  obtain ⟨s, hs, hsb⟩ := cur_betweenW (dataW_symm D) h0 (hx.trans h1)
  obtain ⟨r', s', hr', hs', -, -, hv⟩ :=
    exchange_start D.tr D.ae D.af D.op.1.1 D.oq.1.1 hr.1.1 hs.1.1 hrb hsb hτ hd hm hx
  have g1 := val_le_gain (b := b) (β := β) D.j hr' ((le_max_right _ _).trans hr.2.1) hr.2.2.1
  have g2 := val_le_gain (b := b) (β := β) D.j₀ hs' ((le_max_right _ _).trans hs.2.1) hs.2.2.1
  have g3 := optW_val hr
  have g4 := optW_val hs
  linarith

end Cert

/-- **`CertWStmt`.** -/
theorem certWStmt : CertWStmt := by
  intro k A A₀ C C₀ β b p p' q q' c hA hJ hJ₀ hb hp hp' hq hq' hle hc c1 c2 x h0 h1
  obtain ⟨e, he⟩ := agree_of_const fun t ht => (hc t ht).1
  obtain ⟨f, hf⟩ := agree_of_const fun t ht => (hc t ht).2
  have D : DataW k A A₀ C C₀ β b p p' q q' e f := ⟨hA, hJ, hJ₀, hp, hp', hq, hq', hle, he, hf⟩
  by_cases hm : ∀ t ≤ k, Meet p p' q q' t
  · rw [← c1]
    exact (meetW_eq D hm h0 h1).trans (meetW_eq D hm le_rfl hb.1).symm
  obtain ⟨τ, hτ, hmτ, hd⟩ := first_apart hle hm
  rcases hd with hd | hd
  · have i1 := startW_mono D hτ hd hmτ le_rfl h0 h1
    have i2 := startW_mono D hτ hd hmτ h0 h1 le_rfl
    linarith
  · have hmτ' := fun t ht => meet_symm (hmτ t ht)
    have i1 := startW_mono (dataW_symm D) hτ hd hmτ' le_rfl h0 h1
    have i2 := startW_mono (dataW_symm D) hτ hd hmτ' h0 h1 le_rfl
    linarith

end RangeLIS.Corridor
