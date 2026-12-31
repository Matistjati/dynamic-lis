import RangeLIS.PaperText.DPsiNode

/-!
# Appendix "The matrix of a strip under one change", *Update of a node*: correctness

* `update_upper`: the maximum over the keys `k ≥ k₀` is `C(s,k₀)+D(k₀,t)+Ψ(s,t)`, with lists of length `q ≤ Λ`;
* `update_halves`, `update_turn`: the maximum in (node) is the larger one of the maxima over `k ≥ k₀` and `k ≤ k*`, and
  "the second becomes the first if we turn everything by 180 degrees";
* `update_outside`, `update_child_a`, `update_child_b`: where the old matrix or a child is read.
-/

namespace RangeLIS.PaperText

open Legs

variable {M Y : ℕ} {P A : Finset Pair} {Γ Γ' : Staircase M Y} {d : ℤ} {c : Pair}

namespace Legs

/-- "As `D(k,t)` does not increase with `k`". -/
theorem DD_anti {t k k' : ℕ} (h : k ≤ k') : DD P Γ' d k' t ≤ DD P Γ' d k t :=
  ch_anti_start ⟨le_rfl, by simp only; omega⟩

/-- `E_j(t) = D(k₀,t)-D(k_j,t)` has the properties of `Loss`: "By (kernel) …, `E_j-E_i = D(k_i,·)-D(k_j,·)` does not
increase with `t` for `i < j`".  (We use the Monge property for all pairs, which is the same.) -/
theorem loss_DD (hP : PointSet M Y P) {s₀ sh k₀ q : ℕ} {kk lam : ℕ → ℕ}
    (h : Growth (CC P Γ d) s₀ sh k₀ Y q kk lam) {t₀ t₁ : ℕ} (htN : t₁ ≤ M + Y) :
    Loss (fun j t => DD P Γ' d k₀ t - DD P Γ' d (kk j) t) q t₀ t₁ := by
  have hB : InjPos (right P d) := InjPos.mono hP.injPos (Finset.filter_subset _ _)
  refine ⟨fun t => by simp only [h.zero, sub_self], fun j hj t _ _ => ?_, fun i j hij hj t t' _ h2 h3 => ?_⟩
  · have := DD_anti (P := P) (Γ' := Γ') (d := d) (t := t) (h.incr j hj).le
    omega
  · have hk := h.lt hij hj
    have := ch_monge hB (p := ((0 : ℤ), (kk i : ℤ))) (u := ((0 : ℤ), (kk j : ℤ))) (q := Γ' t) (v := Γ' t')
      ⟨le_rfl, by simp only; omega⟩ (Γ'.nw h2 (h3.trans htN))
    unfold DD
    omega

end Legs

/-- *Update*, lines 2 and 3 of the procedure, for the keys `k ≥ k₀`.  `P` are the points of the node after the change,
`Λ` bounds their length, `ŝ` is the last row, `(Γ(ŝ))₂ ≤ k₀`.  There are `q ≤ Λ`, `k₀ < k₁ < … < k_q`, `λ_j` and `δ_j`
such that for all rows `s ∈ [s₀,ŝ]` and all columns `t ∈ [t₀,t₁]`
`max_{k₀≤k≤Y}(C(s,k)+D(k,t)) = C(s,k₀)+D(k₀,t)+max_{0≤j≤q}(#{i ≤ j : λ_i ≤ s}-#{i ≤ j : δ_i > t})`. -/
theorem update_upper (hP : PointSet M Y P) {Λ : ℕ} (hΛ : len P ≤ Λ) {s₀ sh k₀ t₀ t₁ : ℕ} (hs : s₀ ≤ sh)
    (hsN : sh ≤ M + Y) (hk : k₀ ≤ Y) (hkey : (Γ sh).2 ≤ k₀) (htt : t₀ ≤ t₁) (htN : t₁ ≤ M + Y) :
    ∃ (q : ℕ) (kk lam δ : ℕ → ℕ), q ≤ Λ ∧ Growth (CC P Γ d) s₀ sh k₀ Y q kk lam ∧
      (∀ j, 1 ≤ j → j ≤ q → t₀ ≤ δ j ∧ δ j ≤ t₁ + 1) ∧
      ∀ s t, s₀ ≤ s → s ≤ sh → t₀ ≤ t → t ≤ t₁ → ∀ x : ℤ,
        IsMax (Finset.range (q + 1)) (psiRow lam δ s t) x →
          IsMax (Finset.Icc k₀ Y) (fun k => CC P Γ d s k + DD P Γ' d k t) (CC P Γ d s k₀ + DD P Γ' d k₀ t + x) := by
  obtain ⟨q, kk, lam, h⟩ := exists_growth (Γ := Γ) (d := d) hP hs hsN hk hkey
  obtain ⟨δ, h1, h2⟩ := update_psi h (loss_DD (Γ' := Γ') hP h htN) htt
    fun t _ _ k k' _ h3 _ => DD_anti h3
  refine ⟨q, kk, lam, δ, h.few hs ?_ fun k _ => ?_, h, h1, h2⟩
  · exact ch_nonneg ⟨(Γ.vert hsN).2.1, hkey⟩
  · refine ch_le_len.trans (Nat.cast_le.mpr ((len_mono ?_).trans hΛ))
    exact Finset.filter_subset _ _

/-- "So let `u₁ < d < v₁`. … As `u₂ ≤ k₀ < v₂`, the maximum in (node) is the larger one of the maxima over `k ≥ k₀` and
over `k ≤ k*`", where `k* = k₀+1`.  Together with `eq_node_c`: this is the new entry `ch_κ(Γ(s),Γ'(t))`. -/
theorem update_halves (hP : PointSet M Y P) {s t k₀ : ℕ} (hsN : s ≤ M + Y) (htN : t ≤ M + Y) (hk : k₀ + 1 ≤ Y)
    (h1 : (Γ s).1 ≤ d) (h2 : d ≤ (Γ' t).1) {x x' : ℤ}
    (hx : IsMax (Finset.Icc k₀ Y) (fun k => CC P Γ d s k + DD P Γ' d k t) x)
    (hx' : IsMax (Finset.Icc 0 (k₀ + 1)) (fun k => CC P Γ d s k + DD P Γ' d k t) x') :
    ch P (Γ s) (Γ' t) = max x x' := by
  have main := eq_node_c (M := M) (Y := Y) hP.injPos (Γ.vert hsN) (Γ'.vert htN) h1 h2
  change IsMax (Finset.range (Y + 1)) (fun k => CC P Γ d s k + DD P Γ' d k t) _ at main
  obtain ⟨a, k, hk1, e⟩ := main
  apply le_antisymm
  · rw [← e, Finset.mem_range] at *
    by_cases hc : k₀ ≤ k
    · exact (hx.1 k (Finset.mem_Icc.mpr ⟨hc, by omega⟩)).trans (le_max_left _ _)
    · exact (hx'.1 k (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)).trans (le_max_right _ _)
  · obtain ⟨k₁, b1, e1⟩ := hx.2
    obtain ⟨k₂, b2, e2⟩ := hx'.2
    rw [Finset.mem_Icc] at b1 b2
    rw [max_le_iff, ← e1, ← e2]
    exact ⟨a k₁ (Finset.mem_range.mpr (by omega)), a k₂ (Finset.mem_range.mpr (by omega))⟩

/-- "The second becomes the first if we turn everything by 180 degrees: a key `k` becomes `Y-k`, the point `c` gets the
key `Y+1-k*`, and `k₀` becomes `Y-k*`."  The turned points of the second child are the first child for `M-d`, and the
other way round; the sum for `k ≤ k*` is the sum for the key `Y-k ≥ Y-k*` with the turned start `v` and end `u`. -/
theorem update_turn (hd : 0 ≤ d ∧ d ≤ M) (u v : Pair) :
    (left (P.image (turnPt M Y)) (M - d) = (right P d).image (turnPt M Y) ∧
      right (P.image (turnPt M Y)) (M - d) = (left P d).image (turnPt M Y)) ∧
    (∀ k : ℤ, ch (left P d) u ((M : ℤ), k) + ch (right P d) ((0 : ℤ), k) v =
      ch (left (P.image (turnPt M Y)) (M - d)) (turnV M Y v) ((M : ℤ), Y - k) +
        ch (right (P.image (turnPt M Y)) (M - d)) ((0 : ℤ), Y - k) (turnV M Y u)) ∧
    ∀ c : Pair, (turnPt M Y c).2 - 1 = Y - c.2 ∧ (u ≺ c ∧ c ≤ v → turnV M Y v ≺ turnPt M Y c ∧ turnPt M Y c ≤ turnV M Y u) := by
  have e1 : left (P.image (turnPt M Y)) (M - d) = (right P d).image (turnPt M Y) := by
    unfold left right
    rw [Finset.filter_image]
    congr 1
    apply Finset.filter_congr
    intro x _
    unfold turnPt; simp only; omega
  have e2 : right (P.image (turnPt M Y)) (M - d) = (left P d).image (turnPt M Y) := by
    unfold left right
    rw [Finset.filter_image]
    congr 1
    apply Finset.filter_congr
    intro x _
    unfold turnPt; simp only; omega
  refine ⟨⟨e1, e2⟩, fun k => ?_, fun c => ⟨by simp only [turnPt]; ring, ?_⟩⟩
  · have h1 := ch_turn (M := M) (Y := Y) (left P d) u ((M : ℤ), k)
    have h2 := ch_turn (M := M) (Y := Y) (right P d) ((0 : ℤ), k) v
    rw [e1, e2, ← h1, ← h2]
    simp only [turnV, sub_self, sub_zero]
    ring
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by simp only [turnV, turnPt]; omega, by simp only [turnV, turnPt]; omega⟩,
      by simp only [turnV, turnPt]; omega, by simp only [turnV, turnPt]; omega⟩

/-- "Outside `[s₀,s₁]×[t₀,t₁]` we read the old matrix." -/
theorem update_outside {s t : ℕ} (h : ¬ (Γ s ≺ c ∧ c ≤ Γ' t)) : KM (insert c A) Γ Γ' s t = KM A Γ Γ' s t :=
  not_gain fun g => h (Gain.dom g)

/-- "If `v₁ ≤ d` or `u₁ ≥ d`, we read the new matrix of a child." -/
theorem update_child {s t : ℕ} :
    ((Γ' t).1 ≤ d → KM P Γ Γ' s t = KM (left P d) Γ Γ' s t) ∧
    (d ≤ (Γ s).1 → KM P Γ Γ' s t = KM (right P d) Γ Γ' s t) :=
  ⟨fun h => eq_node_a h, fun h => eq_node_b h⟩

/-- "The rows `s ∈ [s₀,s₁]` with `u₁ < d` form an interval", and in it `u₂ ≤ k₀ = k*-1`. -/
theorem update_rows {s s' s'' : ℕ} (h : s ≤ s') (h' : s' ≤ s'') (hN : s'' ≤ M + Y) (h1 : Γ s ≺ c ∧ (Γ s).1 < d)
    (h2 : Γ s'' ≺ c) : (Γ s' ≺ c ∧ (Γ s').1 < d) ∧ (Γ s').2 ≤ c.2 - 1 := by
  have a := Γ.nw h (h'.trans hN); have b := Γ.nw h' hN
  have c1 := h1.1.1; have c2 := h2.2; have a1 := a.1; have b2 := b.2
  have := h1.2
  exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩

end RangeLIS.PaperText
