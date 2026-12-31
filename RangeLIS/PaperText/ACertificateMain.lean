import RangeLIS.PaperText.ACertificate

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Section 14 of paper 1, second half: `lem:exchange` and `thm:certificate`

The proof of the theorem is the one of the text: `lem:meet` if the corridors meet at all cuts, and `lem:exchange`, in both
directions, if they are apart at some cut.
-/

namespace RangeLIS.PaperText
open Finset

variable {W W₀ : ℕ → List ℕ} {k : ℕ} {x₀ x₁ z₀ z₁ : ℕ} {ω : ℕ → ℤ} {p p' q q' : ℕ → ℕ} {c c₀ : ℕ → ℤ}

/-! ### The steps of the proof of `lem:exchange` -/

/-- "The child of the crossing" in the proof of `lem:exchange`, for the transfers `T` of `w` and `T⁰` of `w₀`. With
`ρ_η = a ≤ θ ≤ b = π_η ≤ u = π_{η+1} < v = ρ_{η+1}`, `(a,v)`, `(θ,v)` in the box of the snapshot and `(θ,u)`, `(b,u)` in the
box of the present: "The sum of the two lines is `T(ρ_η, π_{η+1}) - T(π_η, π_{η+1}) ≥ T⁰(ρ_η, ρ_{η+1}) - T⁰(π_η, ρ_{η+1})`." -/
theorem exchange_crossing_child (w w₀ : List ℕ) {a θ b u v : ℕ} {e e₀ : ℤ} (h1 : a ≤ θ) (h2 : θ ≤ b) (h3 : b ≤ u)
    (h4 : u < v) (s1 : (transfer w a v : ℤ) - transfer w₀ a v = e₀) (s2 : (transfer w θ v : ℤ) - transfer w₀ θ v = e₀)
    (p1 : (transfer w θ u : ℤ) - transfer w₀ θ u = e) (p2 : (transfer w b u : ℤ) - transfer w₀ b u = e) :
    (transfer w₀ a v : ℤ) - transfer w₀ b v ≤ (transfer w a u : ℤ) - transfer w b u := by
  simp only [transfer_eq_T] at *
  have := Corridor.Cert.cross_start (Corridor.isTransfer_T w) (Corridor.isTransfer_T w₀) h1 h2 h3 h4.le s1 s2 p1 p2
  omega

/-- **(eq:exchange)**: two paths that cross. Let `π` lie between `p` and `p'` with the start `x'` and the end `z'`, and let `ρ`
lie between `q` and `q'` with the start `x ≤ x'` and the end `z`. Then there are paths `π̃` from `x` to `z'` and `ρ̃` from `x'`
to `z` with `val(π̃) - val(π) ≥ val⁰(ρ) - val⁰(ρ̃)`. From the library: `Corridor.Cert.exchange_start`. -/
theorem eq_exchange {xp zp xq zq x x' z z' : ℕ} (hp : IsPath k p xp zp) (hq : IsPath k q xq zq) (hpp : PathLE k p p')
    (hqq : PathLE k q q') (hc : Certified W W₀ k p p' q q' c c₀) {η' : ℕ} (hη : η' ≤ k)
    (hm : ∀ t < η', Meet p p' q q' t) (hd : p' η' < q η') {π ρ : ℕ → ℕ} (hπ : IsPath k π x' z')
    (hρ : IsPath k ρ x z) (h1 : PathLE k p π) (h2 : PathLE k π p') (h3 : PathLE k q ρ) (h4 : PathLE k ρ q')
    (hx : x ≤ x') :
    ∃ π' ρ', IsPath k π' x z' ∧ IsPath k ρ' x' z ∧
      pathVal W₀ k ρ - pathVal W₀ k ρ' ≤ pathVal W k π' - pathVal W k π := by
  obtain ⟨r', s', g1, g2, -, -, g3⟩ := Corridor.Cert.exchange_start (A := trs W) (A₀ := trs W₀)
    (fun t _ => ⟨trs_isTransfer W t, trs_isTransfer W₀ t⟩) hc.present.agree hc.snapshot.agree (isPath_iff.1 hp)
    (isPath_iff.1 hq) (isPath_iff.1 hπ) (isPath_iff.1 hρ) (fun t ht => ⟨h1 t ht, h2 t ht⟩) (fun t ht => ⟨h3 t ht, h4 t ht⟩)
    hη hd (fun t ht => (meet_iff (hpp t (by omega)) (hqq t (by omega))).1 (hm t ht)) hx
  refine ⟨r', s', isPath_iff.2 g1, isPath_iff.2 g2, ?_⟩
  simp only [pathVal_eq]
  omega

/-! ### `lem:exchange` -/

theorem exchange_weights_aux (hk : 1 ≤ k) (H : WeightsCase W W₀ k x₀ x₁ z₀ z₁ ω p p' q q')
    (hc : Certified W W₀ k p p' q q' c c₀) {η' : ℕ} (hη : η' ≤ k) (hm : ∀ t < η', Meet p p' q q' t)
    (hd : p' η' < q η') {x x' : ℕ} (h1 : x₀ ≤ x) (h2 : x ≤ x') (h3 : x' ≤ x₁) :
    gain (concatW W k) z₀ z₁ ω x' - gain (concatW W₀ k) z₀ z₁ ω x' ≤
      gain (concatW W k) z₀ z₁ ω x - gain (concatW W₀ k) z₀ z₁ ω x := by
  have := Corridor.Cert.startW_mono (H.data hk hc) hη hd
    (fun t ht => (meet_iff (H.hpp' t (by omega)) (H.hqq' t (by omega))).1 (hm t ht)) h1 h2 h3
  have h4 := H.hXZ
  rwa [gain_eq _ ω x₀ x₁ H.hZ (h3.trans h4), gain_eq _ ω x₀ x₁ H.hZ (h3.trans h4),
    gain_eq _ ω x₀ x₁ H.hZ ((h2.trans h3).trans h4), gain_eq _ ω x₀ x₁ H.hZ ((h2.trans h3).trans h4)]

/-- **`lem:exchange`, case "Weights"** (Section "Corridors that are apart"). "Let the paths be certified, and let `η'` be the
first cut where the corridors are apart. If the present is the lower one there, that is, `p'_{η'} < q_{η'}`, then `g - g⁰` does
not increase on `X`. If the snapshot is the lower one, that is, `q'_{η'} < p_{η'}`, then `g - g⁰` does not decrease on `X`."
Difference: none. From the library: `Corridor.Cert.startW_mono`. -/
theorem lem_exchange_weights (hk : 1 ≤ k) (hW : IsWord (concatW W k)) (hW₀ : IsWord (concatW W₀ k))
    (H : WeightsCase W W₀ k x₀ x₁ z₀ z₁ ω p p' q q') (hc : Certified W W₀ k p p' q q' c c₀) (η' : ℕ) (hη : η' ≤ k)
    (hm : ∀ t < η', Meet p p' q q' t) (ha : Apart p p' q q' η') :
    (p' η' < q η' → ∀ x x', x₀ ≤ x → x ≤ x' → x' ≤ x₁ →
      gain (concatW W k) z₀ z₁ ω x' - gain (concatW W₀ k) z₀ z₁ ω x' ≤
      gain (concatW W k) z₀ z₁ ω x - gain (concatW W₀ k) z₀ z₁ ω x) ∧
    (q' η' < p η' → ∀ x x', x₀ ≤ x → x ≤ x' → x' ≤ x₁ →
      gain (concatW W k) z₀ z₁ ω x - gain (concatW W₀ k) z₀ z₁ ω x ≤
      gain (concatW W k) z₀ z₁ ω x' - gain (concatW W₀ k) z₀ z₁ ω x') := by
  refine ⟨fun hd x x' h1 h2 h3 => exchange_weights_aux hk H hc hη hm hd h1 h2 h3, fun hd x x' h1 h2 h3 => ?_⟩
  have := exchange_weights_aux hk H.symm hc.symm hη (fun t ht => (hm t ht).symm) hd h1 h2 h3
  omega

theorem exchange_pairs_aux (hk : 1 ≤ k) (H : PairsCase W W₀ k x₀ x₁ z₀ z₁ p p' q q')
    (hc : Certified W W₀ k p p' q q' c c₀) {η' : ℕ} (hη : η' ≤ k) (hm : ∀ t < η', Meet p p' q q' t)
    (hd : p' η' < q η') {x x' z : ℕ} (h1 : x₀ ≤ x) (h2 : x ≤ x') (h3 : x' ≤ x₁) (h4 : z₀ ≤ z) (h5 : z ≤ z₁) :
    Δ W W₀ k x' z ≤ Δ W W₀ k x z := by
  have hf := (lem_apart_feasible H η' hη ((apart_iff (H.hpp' _ hη) (H.hqq' _ hη)).2 (Or.inl hd))).1
  have := Corridor.Cert.start_mono (H.data hk hc) hf hη hd
    (fun t ht => (meet_iff (H.hpp' t (by omega)) (H.hqq' t (by omega))).1 (hm t ht)) h1 h2 h3 h4 h5
  simpa only [Δ, transfer_eq_T] using this

/-- **`lem:exchange`, case "Pairs"**. The same sentences for `g(x) = C(x,z)` and `g⁰(x) = C⁰(x,z)`, so `g - g⁰ = Δ(·,z)`, for
each `z ∈ Z`. By `lem:apart-feasible`, `g` is defined on all of `X`. Difference: none. From the library:
`Corridor.Cert.start_mono`. -/
theorem lem_exchange_pairs (hk : 1 ≤ k) (hW : IsWord (concatW W k)) (hW₀ : IsWord (concatW W₀ k))
    (H : PairsCase W W₀ k x₀ x₁ z₀ z₁ p p' q q') (hc : Certified W W₀ k p p' q q' c c₀) (η' : ℕ) (hη : η' ≤ k)
    (hm : ∀ t < η', Meet p p' q q' t) (ha : Apart p p' q q' η') (z : ℕ) (h3 : z₀ ≤ z) (h4 : z ≤ z₁) :
    (p' η' < q η' → ∀ x x', x₀ ≤ x → x ≤ x' → x' ≤ x₁ → Δ W W₀ k x' z ≤ Δ W W₀ k x z) ∧
    (q' η' < p η' → ∀ x x', x₀ ≤ x → x ≤ x' → x' ≤ x₁ → Δ W W₀ k x z ≤ Δ W W₀ k x' z) := by
  refine ⟨fun hd x x' h1 h2 h5 => exchange_pairs_aux hk H hc hη hm hd h1 h2 h5 h3 h4, fun hd x x' h1 h2 h5 => ?_⟩
  have := exchange_pairs_aux hk H.symm hc.symm hη (fun t ht => (hm t ht).symm) hd h1 h2 h5 h3 h4
  simp only [Δ] at *
  omega

/-- "We apply the lemma also in the backward direction … It says that `Δ(x,·)` is monotone on `Z` for every `x ∈ X`." Here
`η'` is the *last* cut where the corridors are apart. From the library: `Corridor.Cert.end_mono`, which has a direct proof
instead of the reversal. -/
theorem exchange_pairs_backward (hk : 1 ≤ k) (H : PairsCase W W₀ k x₀ x₁ z₀ z₁ p p' q q')
    (hc : Certified W W₀ k p p' q q' c c₀) {η' : ℕ} (hη : η' ≤ k) (hm : ∀ t ≤ k, η' < t → Meet p p' q q' t)
    {x : ℕ} (h1 : x₀ ≤ x) (h2 : x ≤ x₁) :
    (p' η' < q η' → ∀ z z', z₀ ≤ z → z ≤ z' → z' ≤ z₁ → Δ W W₀ k x z' ≤ Δ W W₀ k x z) ∧
    (q' η' < p η' → ∀ z z', z₀ ≤ z → z ≤ z' → z' ≤ z₁ → Δ W W₀ k x z ≤ Δ W W₀ k x z') := by
  constructor
  · intro hd z z' h3 h4 h5
    have hf := (lem_apart_feasible H η' hη ((apart_iff (H.hpp' _ hη) (H.hqq' _ hη)).2 (Or.inl hd))).1
    have := Corridor.Cert.end_mono (H.data hk hc) hf hη hd
      (fun t ht h => (meet_iff (H.hpp' t ht) (H.hqq' t ht)).1 (hm t ht h)) h1 h2 h3 h4 h5
    simpa only [Δ, transfer_eq_T] using this
  · intro hd z z' h3 h4 h5
    have hf := (lem_apart_feasible H η' hη ((apart_iff (H.hpp' _ hη) (H.hqq' _ hη)).2 (Or.inr hd))).1
    have := Corridor.Cert.end_mono (H.symm.data hk hc.symm) hf hη hd
      (fun t ht h => (meet_iff (H.hqq' t ht) (H.hpp' t ht)).1 (hm t ht h).symm) h1 h2 h3 h4 h5
    simp only [← transfer_eq_T] at this
    simp only [Δ]
    omega

/-! ### `thm:certificate` -/

/-- There is a first cut where the corridors are apart, or they meet at all cuts. -/
theorem first_apart (h : ¬ ∀ t ≤ k, Meet p p' q q' t) : ∃ η' ≤ k, (∀ t < η', Meet p p' q q' t) ∧ Apart p p' q q' η' := by
  classical
  have hex : ∃ t, t ≤ k ∧ Apart p p' q q' t := by
    by_contra h'
    exact h fun t ht => by_contra fun h2 => h' ⟨t, ht, h2⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, fun t ht => ?_, (Nat.find_spec hex).2⟩
  by_contra h2
  exact Nat.find_min hex ht ⟨ht.le.trans (Nat.find_spec hex).1, h2⟩

/-- **`thm:certificate`, part (a)** (Section "The certificate"). "Let the four paths be certified. *(Weights)* If `g - g⁰` has
the same value `c` at `x₀` and at `x₁`, then `g - g⁰ = c` on `X`." Difference: none. -/
theorem thm_certificate_a (hk : 1 ≤ k) (hW : IsWord (concatW W k)) (hW₀ : IsWord (concatW W₀ k))
    (H : WeightsCase W W₀ k x₀ x₁ z₀ z₁ ω p p' q q') (hc : ∃ c c₀, Certified W W₀ k p p' q q' c c₀) (C : ℤ)
    (h₀ : gain (concatW W k) z₀ z₁ ω x₀ - gain (concatW W₀ k) z₀ z₁ ω x₀ = C)
    (h₁ : gain (concatW W k) z₀ z₁ ω x₁ - gain (concatW W₀ k) z₀ z₁ ω x₁ = C) :
    ∀ x, x₀ ≤ x → x ≤ x₁ → gain (concatW W k) z₀ z₁ ω x - gain (concatW W₀ k) z₀ z₁ ω x = C := by
  obtain ⟨c, c₀, hc⟩ := hc
  intro x h1 h2
  by_cases hm : ∀ t ≤ k, Meet p p' q q' t
  · have h := (lem_meet_weights hk hW hW₀ H hc).2 hm
    rw [h x h1 h2, ← h x₀ le_rfl H.hX, h₀]
  · obtain ⟨η', hη, hm', ha⟩ := first_apart hm
    obtain ⟨e1, e2⟩ := lem_exchange_weights hk hW hW₀ H hc η' hη hm' ha
    rcases (apart_iff (H.hpp' _ hη) (H.hqq' _ hη)).1 ha with hd | hd
    · have := e1 hd x₀ x le_rfl h1 h2
      have := e1 hd x x₁ h1 h2 le_rfl
      omega
    · have := e2 hd x₀ x le_rfl h1 h2
      have := e2 hd x x₁ h1 h2 le_rfl
      omega

/-- **`thm:certificate`, part (b)**. "*(Pairs)* Suppose `Δ(x₀,z₀) = Δ(x₁,z₁) = c`. If the corridors are apart at some cut, suppose
also that `Δ(x₀,z₁) = Δ(x₁,z₀) = c`. Then `Δ = c` on the box `X × Z`." Difference: none. The proof here is from
`Corridor.certStmt`, which follows the text. -/
theorem thm_certificate_b (hk : 1 ≤ k) (hW : IsWord (concatW W k)) (hW₀ : IsWord (concatW W₀ k))
    (H : PairsCase W W₀ k x₀ x₁ z₀ z₁ p p' q q') (hc : ∃ c c₀, Certified W W₀ k p p' q q' c c₀) (C : ℤ)
    (h₀ : Δ W W₀ k x₀ z₀ = C) (h₁ : Δ W W₀ k x₁ z₁ = C)
    (h₂ : (∃ t ≤ k, Apart p p' q q' t) → Δ W W₀ k x₀ z₁ = C ∧ Δ W W₀ k x₁ z₀ = C) :
    ∀ x z, x₀ ≤ x → x ≤ x₁ → z₀ ≤ z → z ≤ z₁ → x ≤ z → Δ W W₀ k x z = C := by
  obtain ⟨c, c₀, hc⟩ := hc
  simp only [Δ, transfer_eq_T] at h₀ h₁ h₂ ⊢
  refine Corridor.certStmt k (trs W) (trs W₀) _ _ (bx x₀ x₁ z₀ z₁) p p' q q' C
    (fun t _ => ⟨trs_isTransfer W t, trs_isTransfer W₀ t⟩) (joins_concatW W hk) (joins_concatW W₀ hk)
    ⟨H.hX, H.hZ, H.h₀, H.h₁⟩ (isOptPath_iff.1 H.hp) (isOptPath_iff.1 H.hp') (isOptPath_iff.1 H.hq) (isOptPath_iff.1 H.hq')
    (fun t ht => ⟨H.hpp' t ht, H.hqq' t ht⟩)
    (fun t ht => ⟨⟨c (t + 1), hc.present.agree t ht⟩, c₀ (t + 1), hc.snapshot.agree t ht⟩) h₀ h₁ ?_
  by_cases hm : ∀ t ≤ k, Meet p p' q q' t
  · exact Or.inl fun t ht => (meet_iff (H.hpp' t ht) (H.hqq' t ht)).1 (hm t ht)
  · obtain ⟨η', hη, -, ha⟩ := first_apart hm
    exact Or.inr (h₂ ⟨η', hη, ha⟩)

end RangeLIS.PaperText
