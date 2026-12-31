module

public import RangeLIS.Corridor.CertExchange

/-!
# Certificates, part 3: `apartStmt`, `certStmt`, `certWStmt`

The three statements of "Part 3" of `Corridor/Contracts.lean`. If the two pairs of paths meet at every boundary, the difference
of the two versions is the sum of the child constants. Otherwise the first boundary where they are disjoint makes the difference
monotone in the start, and the last one makes it monotone in the end.
-/

@[expose] public section

namespace RangeLIS.Corridor.Cert

open Finset

variable {k : ℕ} {A A₀ : ℕ → ℕ → ℕ → ℤ} {C C₀ : ℕ → ℕ → ℤ} {β : ℕ → ℤ} {b : Box} {p p' q q' : ℕ → ℕ} {e f : ℕ → ℤ}

/-! ### The first and the last disjoint boundary -/

theorem meet_symm {t : ℕ} (h : Meet p p' q q' t) : Meet q q' p p' t := by
  unfold Meet at h ⊢
  omega

theorem side_of_not_meet {t : ℕ} (h1 : p t ≤ p' t) (h2 : q t ≤ q' t) (h : ¬ Meet p p' q q' t) : p' t < q t ∨ q' t < p t := by
  unfold Meet at h
  omega

theorem first_apart (hle : ∀ t ≤ k, p t ≤ p' t ∧ q t ≤ q' t) (h : ¬ ∀ t ≤ k, Meet p p' q q' t) :
    ∃ τ ≤ k, (∀ t < τ, Meet p p' q q' t) ∧ (p' τ < q τ ∨ q' τ < p τ) := by
  classical
  have hex : ∃ t, t ≤ k ∧ ¬ Meet p p' q q' t := by
    by_contra h'
    exact h fun t ht => by_contra fun h'' => h' ⟨t, ht, h''⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  refine ⟨_, h1, fun t ht => ?_, side_of_not_meet (hle _ h1).1 (hle _ h1).2 h2⟩
  by_contra h'
  exact Nat.find_min hex ht ⟨by omega, h'⟩

theorem last_apart (hle : ∀ t ≤ k, p t ≤ p' t ∧ q t ≤ q' t) (h : ¬ ∀ t ≤ k, Meet p p' q q' t) :
    ∃ τ ≤ k, (∀ t ≤ k, τ < t → Meet p p' q q' t) ∧ (p' τ < q τ ∨ q' τ < p τ) := by
  classical
  have hex : ∃ i, i ≤ k ∧ ¬ Meet p p' q q' (k - i) := by
    by_contra h'
    refine h fun t ht => by_contra fun h'' => h' ⟨k - t, by omega, ?_⟩
    rwa [show k - (k - t) = t by omega]
  obtain ⟨-, h2⟩ := Nat.find_spec hex
  refine ⟨k - Nat.find hex, Nat.sub_le _ _, fun t ht hlt => ?_,
    side_of_not_meet (hle _ (Nat.sub_le _ _)).1 (hle _ (Nat.sub_le _ _)).2 h2⟩
  by_contra h'
  refine Nat.find_min hex (m := k - t) (by omega) ⟨by omega, ?_⟩
  rwa [show k - (k - t) = t by omega]

/-! ### Fixed ends -/

/-- The hypotheses of `CertStmt` apart from the corners, with named child constants. -/
structure Data (k : ℕ) (A A₀ : ℕ → ℕ → ℕ → ℤ) (C C₀ : ℕ → ℕ → ℤ) (b : Box) (p p' q q' : ℕ → ℕ) (e f : ℕ → ℤ) : Prop where
  tr : ∀ t < k, IsTransfer (A t) ∧ IsTransfer (A₀ t)
  j : Joins A k C
  j₀ : Joins A₀ k C₀
  op : IsOpt A k C p b.x0 b.z0
  op' : IsOpt A k C p' b.x1 b.z1
  oq : IsOpt A₀ k C₀ q b.x0 b.z0
  oq' : IsOpt A₀ k C₀ q' b.x1 b.z1
  le : ∀ t ≤ k, p t ≤ p' t ∧ q t ≤ q' t
  ae : Agree A A₀ k p p' e
  af : Agree A A₀ k q q' f

theorem data_symm (D : Data k A A₀ C C₀ b p p' q q' e f) :
    Data k A₀ A C₀ C b q q' p p' (fun t => -f t) (fun t => -e t) :=
  ⟨fun t ht => (D.tr t ht).symm, D.j₀, D.j, D.oq, D.oq', D.op, D.op', fun t ht => (D.le t ht).symm, agree_symm D.af,
    agree_symm D.ae⟩

theorem cur_between (D : Data k A A₀ C C₀ b p p' q q' e f) {x z : ℕ} (h0 : b.x0 ≤ x) (h1 : x ≤ b.x1) (h2 : b.z0 ≤ z)
    (h3 : z ≤ b.z1) (h : x ≤ z) : ∃ r, IsOpt A k C r x z ∧ Btw k p r p' :=
  exists_between (fun t ht => (D.tr t ht).1) D.j D.op D.op' (fun t ht => (D.le t ht).1) h0 h1 h2 h3 h

/-- One half of the meeting case: the present value is at most the old one plus the constants. -/
theorem meet_le (D : Data k A A₀ C C₀ b p p' q q' e f) {x z : ℕ} (h0 : b.x0 ≤ x) (h1 : x ≤ b.x1)
    (h2 : b.z0 ≤ z) (h3 : z ≤ b.z1) (h : x ≤ z) : C x z ≤ C₀ x z + ∑ t ∈ range k, e t := by
  obtain ⟨r, hr, hb⟩ := cur_between D h0 h1 h2 h3 h
  have g1 := sum_agree hr.1 hb D.ae (range k) fun t ht => mem_range.1 ht
  have g2 := (D.j₀ x z h).1 r hr.1
  have g3 := hr.2
  unfold pathVal at g2 g3
  linarith

theorem sum_const_eq {x z x' z' : ℕ} (hp : IsPath k p x z) (hq : IsPath k q x' z') (he : Agree A A₀ k p p' e)
    (hf : Agree A A₀ k q q' f) (hm : ∀ t ≤ k, Meet p p' q q' t) : ∑ t ∈ range k, e t = ∑ t ∈ range k, f t :=
  sum_congr rfl fun t ht => by
    have ht := mem_range.1 ht
    exact const_eq hp hq he hf ht (hm t ht.le) (hm (t + 1) ht)

theorem meet_eq (D : Data k A A₀ C C₀ b p p' q q' e f) (hm : ∀ t ≤ k, Meet p p' q q' t) {x z : ℕ} (h0 : b.x0 ≤ x)
    (h1 : x ≤ b.x1) (h2 : b.z0 ≤ z) (h3 : z ≤ b.z1) (h : x ≤ z) : C x z - C₀ x z = ∑ t ∈ range k, e t := by
  have g1 := meet_le D h0 h1 h2 h3 h
  have g2 := meet_le (data_symm D) h0 h1 h2 h3 h
  rw [sum_neg_distrib, ← sum_const_eq D.op.1 D.oq.1 D.ae D.af hm] at g2
  linarith

/-- If the current interval is the lower one at the first disjoint boundary, the difference does not increase with the start. -/
theorem start_mono (D : Data k A A₀ C C₀ b p p' q q' e f) (hxz : b.x1 ≤ b.z0) {τ : ℕ} (hτ : τ ≤ k) (hd : p' τ < q τ)
    (hm : ∀ t < τ, Meet p p' q q' t) {x x' z : ℕ} (h0 : b.x0 ≤ x) (hx : x ≤ x') (h1 : x' ≤ b.x1) (h2 : b.z0 ≤ z)
    (h3 : z ≤ b.z1) : C x' z - C₀ x' z ≤ C x z - C₀ x z := by
  obtain ⟨r, hr, hrb⟩ := cur_between D (h0.trans hx) h1 h2 h3 (by omega)
  obtain ⟨s, hs, hsb⟩ := cur_between (data_symm D) h0 (hx.trans h1) h2 h3 (by omega)
  obtain ⟨r', s', hr', hs', -, -, hv⟩ :=
    exchange_start D.tr D.ae D.af D.op.1 D.oq.1 hr.1 hs.1 hrb hsb hτ hd hm hx
  have g1 := (D.j x z (by omega)).1 r' hr'
  have g2 := (D.j₀ x' z (by omega)).1 s' hs'
  have g3 := hr.2
  have g4 := hs.2
  linarith

/-- If the current interval is the lower one at the last disjoint boundary, the difference does not increase with the end. -/
theorem end_mono (D : Data k A A₀ C C₀ b p p' q q' e f) (hxz : b.x1 ≤ b.z0) {τ : ℕ} (hτ : τ ≤ k) (hd : p' τ < q τ)
    (hm : ∀ t ≤ k, τ < t → Meet p p' q q' t) {x z z' : ℕ} (h0 : b.x0 ≤ x) (h1 : x ≤ b.x1) (h2 : b.z0 ≤ z) (hz : z ≤ z')
    (h3 : z' ≤ b.z1) : C x z' - C₀ x z' ≤ C x z - C₀ x z := by
  obtain ⟨r, hr, hrb⟩ := cur_between D h0 h1 (h2.trans hz) h3 (by omega)
  obtain ⟨s, hs, hsb⟩ := cur_between (data_symm D) h0 h1 h2 (hz.trans h3) (by omega)
  obtain ⟨r', s', hr', hs', hv⟩ := exchange_end D.tr D.ae D.af D.op.1 D.oq.1 hr.1 hs.1 hrb hsb hτ hd hm hz
  have g1 := (D.j x z (by omega)).1 r' hr'
  have g2 := (D.j₀ x z' (by omega)).1 s' hs'
  have g3 := hr.2
  have g4 := hs.2
  linarith

end RangeLIS.Corridor.Cert

namespace RangeLIS.Corridor

open Cert Finset

/-- **`ApartStmt`.** -/
theorem apartStmt : ApartStmt := by
  rintro k b p p' q q' hp hp' hq hq' hle ⟨t, ht, h⟩
  have h1 := hle t ht
  have g1 := path_mono hp' (Nat.zero_le t) ht
  have g2 := path_mono hq' (Nat.zero_le t) ht
  have g3 := path_mono hp ht le_rfl
  have g4 := path_mono hq ht le_rfl
  rw [hp'.1] at g1
  rw [hq'.1] at g2
  rw [hp.2.1] at g3
  rw [hq.2.1] at g4
  omega

end RangeLIS.Corridor
