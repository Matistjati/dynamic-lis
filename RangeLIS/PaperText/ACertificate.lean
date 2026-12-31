import RangeLIS.PaperText.ABridge

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Section 14 of paper 1, first half: `lem:between`, `lem:meet`, `lem:apart-feasible`

The setting is in `ADefsCert.lean`. The library has the same argument for functions that behave like transfers
(`RangeLIS/Corridor/CertBasic.lean`, `CertExchange.lean`, `CertFinal.lean`, `CertStmts.lean`).
-/

namespace RangeLIS.PaperText
open Finset

variable {W W₀ : ℕ → List ℕ} {k : ℕ} {x₀ x₁ z₀ z₁ : ℕ} {ω : ℕ → ℤ} {p p' q q' : ℕ → ℕ} {c c₀ : ℕ → ℤ}

/-! ### The setting in the words of the library -/

theorem CertLine.agree (h : CertLine W W₀ k p p' c) :
    Corridor.Cert.Agree (trs W) (trs W₀) k p p' fun t => c (t + 1) := fun t ht a b h1 h2 h3 h4 h5 => by
  have := h t ht a b h1 h2 h3 h4 h5
  rwa [transfer_eq_T, transfer_eq_T] at this

theorem meet_iff {t : ℕ} (h1 : p t ≤ p' t) (h2 : q t ≤ q' t) :
    Meet p p' q q' t ↔ Corridor.Cert.Meet p p' q q' t := by
  unfold Meet Corridor.Cert.Meet
  constructor
  · rintro ⟨h, h3, h4⟩; omega
  · intro h; exact ⟨max (p t) (q t), by omega, by omega⟩

/-- Where the corridors are apart, one of them is lower. -/
theorem apart_iff {t : ℕ} (h1 : p t ≤ p' t) (h2 : q t ≤ q' t) :
    Apart p p' q q' t ↔ p' t < q t ∨ q' t < p t := by
  rw [Apart, meet_iff h1 h2]; unfold Corridor.Cert.Meet; omega

theorem PairsCase.data (hk : 1 ≤ k) (H : PairsCase W W₀ k x₀ x₁ z₀ z₁ p p' q q')
    (hc : Certified W W₀ k p p' q q' c c₀) :
    Corridor.Cert.Data k (trs W) (trs W₀) (Corridor.T (concatW W k)) (Corridor.T (concatW W₀ k)) (bx x₀ x₁ z₀ z₁)
      p p' q q' (fun t => c (t + 1)) fun t => c₀ (t + 1) :=
  ⟨fun t _ => ⟨trs_isTransfer W t, trs_isTransfer W₀ t⟩, joins_concatW W hk, joins_concatW W₀ hk, isOptPath_iff.1 H.hp,
    isOptPath_iff.1 H.hp', isOptPath_iff.1 H.hq, isOptPath_iff.1 H.hq', fun t ht => ⟨H.hpp' t ht, H.hqq' t ht⟩,
    hc.present.agree, hc.snapshot.agree⟩

theorem WeightsCase.data (hk : 1 ≤ k) (H : WeightsCase W W₀ k x₀ x₁ z₀ z₁ ω p p' q q')
    (hc : Certified W W₀ k p p' q q' c c₀) :
    Corridor.Cert.DataW k (trs W) (trs W₀) (Corridor.T (concatW W k)) (Corridor.T (concatW W₀ k)) ω
      (bx x₀ x₁ z₀ z₁) p p' q q' (fun t => c (t + 1)) fun t => c₀ (t + 1) :=
  ⟨fun t _ => ⟨trs_isTransfer W t, trs_isTransfer W₀ t⟩, joins_concatW W hk, joins_concatW W₀ hk,
    (optW_iff hk x₀ x₁ H.hZ (H.hX.trans H.hXZ)).1 H.hp, (optW_iff hk x₀ x₁ H.hZ H.hXZ).1 H.hp',
    (optW_iff hk x₀ x₁ H.hZ (H.hX.trans H.hXZ)).1 H.hq, (optW_iff hk x₀ x₁ H.hZ H.hXZ).1 H.hq',
    fun t ht => ⟨H.hpp' t ht, H.hqq' t ht⟩, hc.present.agree, hc.snapshot.agree⟩

/-- Exchanging the present and the snapshot. "The present and the snapshot have symmetric roles." -/
theorem PairsCase.symm (H : PairsCase W W₀ k x₀ x₁ z₀ z₁ p p' q q') :
    PairsCase W₀ W k x₀ x₁ z₀ z₁ q q' p p' :=
  ⟨H.hX, H.hZ, H.h₀, H.h₁, H.hq, H.hq', H.hp, H.hp', H.hqq', H.hpp'⟩

theorem WeightsCase.symm (H : WeightsCase W W₀ k x₀ x₁ z₀ z₁ ω p p' q q') :
    WeightsCase W₀ W k x₀ x₁ z₀ z₁ ω q q' p p' :=
  ⟨H.hX, H.hZ, H.hXZ, H.hq, H.hq', H.hp, H.hp', H.hqq', H.hpp'⟩

/-- "exchanging them changes the sign of `g - g⁰`, and `(c_t, c⁰_t)` becomes `(-c⁰_t, -c_t)`" -/
theorem Certified.symm (hc : Certified W W₀ k p p' q q' c c₀) :
    Certified W₀ W k q q' p p' (fun t => -c₀ t) fun t => -c t :=
  ⟨fun t ht a b h1 h2 h3 h4 h5 => by have := hc.snapshot t ht a b h1 h2 h3 h4 h5; linarith,
    fun t ht a b h1 h2 h3 h4 h5 => by have := hc.present t ht a b h1 h2 h3 h4 h5; linarith⟩

theorem Meet.symm {t : ℕ} (h : Meet p p' q q' t) : Meet q q' p p' t := by
  obtain ⟨h, h1, h2⟩ := h; exact ⟨h, h2, h1⟩

/-! ### `lem:between` -/

theorem between_weights_aux (hk : 1 ≤ k) (hz : z₀ ≤ z₁) (hx : x₁ ≤ z₁) (hp : OptW W k z₀ z₁ ω x₀ p)
    (hp' : OptW W k z₀ z₁ ω x₁ p') (hpp : PathLE k p p') {x : ℕ} (h1 : x₀ ≤ x) (h2 : x ≤ x₁) :
    ∃ π, IsPath k π x (π k) ∧ z₀ ≤ π k ∧ π k ≤ z₁ ∧
      pathVal W k π + ω (π k) = gain (concatW W k) z₀ z₁ ω x ∧ PathLE k p π ∧ PathLE k π p' := by
  obtain ⟨r, hr, hb⟩ := Corridor.Cert.exists_betweenW (b := bx x₀ x₁ z₀ z₁)
    (fun t _ => trs_isTransfer W t) (joins_concatW W hk)
    ((optW_iff hk x₀ x₁ hz (h1.trans (h2.trans hx))).1 hp) ((optW_iff hk x₀ x₁ hz hx).1 hp') hpp h1 h2
  refine ⟨r, isPath_iff.2 hr.1.1, (le_max_right _ _).trans hr.2.1, hr.2.2.1, ?_, fun t ht => (hb t ht).1,
    fun t ht => (hb t ht).2⟩
  rw [pathVal_eq, Corridor.Cert.optW_val hr, gain_eq _ ω x₀ x₁ hz (h2.trans hx)]

/-- **`lem:between`, case "Weights"** (Section "Certificates"). "For every `x ∈ X` for which `g(x)` is defined,
there is a path `π` in the present with the start `x`, an allowed end, the value `g(x)`, and `p ≤ π ≤ p'`. In the
same way there is a path `ρ` in the snapshot with the value `g⁰(x)` and `q ≤ ρ ≤ q'`."
Difference: none. In this case `g(x)` is defined for all `x ∈ X`. That the four paths are certified is not assumed,
as in the text. From the library: `Corridor.Cert.exists_betweenW`. -/
theorem lem_between_weights (hk : 1 ≤ k) (hW : IsWord (concatW W k)) (hW₀ : IsWord (concatW W₀ k))
    (H : WeightsCase W W₀ k x₀ x₁ z₀ z₁ ω p p' q q') (x : ℕ) (h1 : x₀ ≤ x) (h2 : x ≤ x₁) :
    (∃ π, IsPath k π x (π k) ∧ z₀ ≤ π k ∧ π k ≤ z₁ ∧ pathVal W k π + ω (π k) = gain (concatW W k) z₀ z₁ ω x ∧
      PathLE k p π ∧ PathLE k π p') ∧
    ∃ ρ, IsPath k ρ x (ρ k) ∧ z₀ ≤ ρ k ∧ ρ k ≤ z₁ ∧ pathVal W₀ k ρ + ω (ρ k) = gain (concatW W₀ k) z₀ z₁ ω x ∧
      PathLE k q ρ ∧ PathLE k ρ q' :=
  ⟨between_weights_aux hk H.hZ H.hXZ H.hp H.hp' H.hpp' h1 h2,
    between_weights_aux hk H.hZ H.hXZ H.hq H.hq' H.hqq' h1 h2⟩

/-- **`lem:between`, case "Pairs"**. The same sentence; here one end `z ∈ Z` is fixed, `g(x) = C(x,z)` is defined for
the `x ∈ X` with `x ≤ z`, and `g(x)` is the value of an optimal path from `x` to `z`.
Difference: none. From the library: `Corridor.Cert.exists_between`. -/
theorem lem_between_pairs (hk : 1 ≤ k) (hW : IsWord (concatW W k)) (hW₀ : IsWord (concatW W₀ k))
    (H : PairsCase W W₀ k x₀ x₁ z₀ z₁ p p' q q') (x z : ℕ) (h1 : x₀ ≤ x) (h2 : x ≤ x₁) (h3 : z₀ ≤ z)
    (h4 : z ≤ z₁) (h5 : x ≤ z) :
    (∃ π, IsOptPath W k x z π ∧ PathLE k p π ∧ PathLE k π p') ∧
    ∃ ρ, IsOptPath W₀ k x z ρ ∧ PathLE k q ρ ∧ PathLE k ρ q' := by
  obtain ⟨r, hr, hb⟩ := Corridor.Cert.exists_between (fun t _ => trs_isTransfer W t) (joins_concatW W hk)
    (isOptPath_iff.1 H.hp) (isOptPath_iff.1 H.hp') H.hpp' h1 h2 h3 h4 h5
  obtain ⟨s, hs, hb'⟩ := Corridor.Cert.exists_between (fun t _ => trs_isTransfer W₀ t) (joins_concatW W₀ hk)
    (isOptPath_iff.1 H.hq) (isOptPath_iff.1 H.hq') H.hqq' h1 h2 h3 h4 h5
  exact ⟨⟨r, isOptPath_iff.2 hr, fun t ht => (hb t ht).1, fun t ht => (hb t ht).2⟩,
    s, isOptPath_iff.2 hs, fun t ht => (hb' t ht).1, fun t ht => (hb' t ht).2⟩

/-! ### `lem:meet` -/

/-- The first sentence of `lem:meet` for any two paths `p`, `q`. -/
theorem meet_const {x z x' z' : ℕ} (hp : IsPath k p x z) (hq : IsPath k q x' z') (hpp : PathLE k p p')
    (hqq : PathLE k q q') (hc : Certified W W₀ k p p' q q' c c₀) (η : ℕ) (hη : η ≤ k)
    (hm : ∀ t ≤ η, Meet p p' q q' t) (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ η) : c t = c₀ t := by
  have hm' : ∀ s ≤ η, Corridor.Cert.Meet p p' q q' s := fun s hs =>
    (meet_iff (hpp s (hs.trans hη)) (hqq s (hs.trans hη))).1 (hm s hs)
  have := Corridor.Cert.const_eq (isPath_iff.1 hp) (isPath_iff.1 hq) hc.present.agree hc.snapshot.agree
    (t := t - 1) (by omega) (hm' _ (by omega)) (hm' _ (by omega))
  simpa [Nat.sub_add_cancel h1] using this

theorem sum_shift (c : ℕ → ℤ) (k : ℕ) : ∑ t ∈ range k, c (t + 1) = ∑ t ∈ Icc 1 k, c t := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

/-- **`lem:meet`, case "Pairs"** (Section "Corridors that always meet"). "Suppose that the paths are certified and that
the corridors meet at the cuts `0,…,η`. Then `c_t = c⁰_t` for `1 ≤ t ≤ η`. If they meet at all cuts, then
`g - g⁰ = ∑_t c_t` wherever `g` is defined. So in the case of pairs `Δ = ∑_t c_t` on the box `X × Z`."
Difference: none. From the library: `Corridor.Cert.const_eq` and `meet_eq`. -/
theorem lem_meet_pairs (hk : 1 ≤ k) (hW : IsWord (concatW W k)) (hW₀ : IsWord (concatW W₀ k))
    (H : PairsCase W W₀ k x₀ x₁ z₀ z₁ p p' q q') (hc : Certified W W₀ k p p' q q' c c₀) :
    (∀ η ≤ k, (∀ t ≤ η, Meet p p' q q' t) → ∀ t, 1 ≤ t → t ≤ η → c t = c₀ t) ∧
    ((∀ t ≤ k, Meet p p' q q' t) → ∀ x z, x₀ ≤ x → x ≤ x₁ → z₀ ≤ z → z ≤ z₁ → x ≤ z →
      Δ W W₀ k x z = ∑ t ∈ Icc 1 k, c t) := by
  refine ⟨fun η hη hm t h1 h2 => meet_const H.hp.1 H.hq.1 H.hpp' H.hqq' hc η hη hm t h1 h2,
    fun hm x z h1 h2 h3 h4 h5 => ?_⟩
  have := Corridor.Cert.meet_eq (H.data hk hc)
    (fun t ht => (meet_iff (H.hpp' t ht) (H.hqq' t ht)).1 (hm t ht)) h1 h2 h3 h4 h5
  rw [Δ, transfer_eq_T, transfer_eq_T, this, sum_shift]

/-- **`lem:meet`, case "Weights"**. The same sentences for `g - g⁰` with weights. Difference: none. From the library:
`Corridor.Cert.const_eq` and `meetW_eq`. -/
theorem lem_meet_weights (hk : 1 ≤ k) (hW : IsWord (concatW W k)) (hW₀ : IsWord (concatW W₀ k))
    (H : WeightsCase W W₀ k x₀ x₁ z₀ z₁ ω p p' q q') (hc : Certified W W₀ k p p' q q' c c₀) :
    (∀ η ≤ k, (∀ t ≤ η, Meet p p' q q' t) → ∀ t, 1 ≤ t → t ≤ η → c t = c₀ t) ∧
    ((∀ t ≤ k, Meet p p' q q' t) → ∀ x, x₀ ≤ x → x ≤ x₁ →
      gain (concatW W k) z₀ z₁ ω x - gain (concatW W₀ k) z₀ z₁ ω x = ∑ t ∈ Icc 1 k, c t) := by
  refine ⟨fun η hη hm t h1 h2 => meet_const H.hp.1.1 H.hq.1.1 H.hpp' H.hqq' hc η hη hm t h1 h2,
    fun hm x h1 h2 => ?_⟩
  have := Corridor.Cert.meetW_eq (H.data hk hc)
    (fun t ht => (meet_iff (H.hpp' t ht) (H.hqq' t ht)).1 (hm t ht)) h1 h2
  rw [gain_eq _ ω x₀ x₁ H.hZ (h2.trans H.hXZ), gain_eq _ ω x₀ x₁ H.hZ (h2.trans H.hXZ), this, sum_shift]

/-! ### `lem:apart-feasible` -/

/-- **`lem:apart-feasible`** (Section "Corridors that are apart"). "In the case of pairs, if the corridors are apart at some
cut, then `x₁ ≤ z₀`. So all pairs of the box are feasible." Difference: none. From the library: `Corridor.apartStmt`. -/
theorem lem_apart_feasible (H : PairsCase W W₀ k x₀ x₁ z₀ z₁ p p' q q') (t : ℕ) (ht : t ≤ k)
    (ha : Apart p p' q q' t) : x₁ ≤ z₀ ∧ ∀ x z, x ≤ x₁ → z₀ ≤ z → x ≤ z := by
  have h : x₁ ≤ z₀ := Corridor.apartStmt k (bx x₀ x₁ z₀ z₁) p p' q q' (isPath_iff.1 H.hp.1) (isPath_iff.1 H.hp'.1)
    (isPath_iff.1 H.hq.1) (isPath_iff.1 H.hq'.1) (fun s hs => ⟨H.hpp' s hs, H.hqq' s hs⟩)
    ⟨t, ht, by have := H.hpp' t ht; have := H.hqq' t ht; have := (apart_iff ‹_› ‹_›).1 ha; omega⟩
  exact ⟨h, fun x z h1 h2 => h1.trans (h.trans h2)⟩

end RangeLIS.PaperText
