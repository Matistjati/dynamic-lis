import RangeLIS.PaperText.DSwitch

/-!
# `lem:switches` (c): how a switch moves when a point `c` appears in strip `ν` or disappears

`P` is the set of points without `c`.  The hypothesis `hj` is the text's "neither the step of `Γ` through `j*` nor the
one through `k*` is inside `κ`".
-/

namespace RangeLIS.PaperText

open Legs

variable {M Y r : ℕ} {p : Fin r → Pair} {Γ : ℕ → Staircase M Y} {P : Finset Pair} {ν s₁ m s₂ : ℕ} {c : Pair}

/-- The points of the strip do not change the first summand, and the second one changes only by a `Gain`. -/
theorem val_insert (hcs : c ∈ strip p Γ (insert c P) ν) (i : Fin r) {s t : ℕ} (hs : s ≤ M + Y)
    (h : ¬ Gain (strip p Γ P ν) c (Γ (ν - 1) s) (Γ ν t)) :
    val p Γ (insert c P) ν i t s = val p Γ P ν i t s := by
  have h1 : ¬ Under (Γ (ν - 1)) c := (Finset.mem_filter.mp hcs).2.2.1
  unfold val KK KM
  rw [dd_insert h1 i hs, strip_insert hcs, not_gain h]

/-- **lem:switches (c)**, first claim: "If no `π(ξ)` with `ξ` inside `κ` changes, then `θ_κ` stays the same."
Difference: the assumption about the steps through `j*` and `k*` is not needed for this claim. -/
theorem lem_switches_c1 (hcs : c ∈ strip p Γ (insert c P) ν) {πu πd : ℕ → ℕ}
    (hu : IsKernel (strip p Γ (insert c P) ν) (Γ (ν - 1)) (Γ ν) πu)
    (hd : IsKernel (strip p Γ P ν) (Γ (ν - 1)) (Γ ν) πd) (h1 : s₁ ≤ m) (h2 : m < s₂) (h3 : s₂ ≤ M + Y)
    (hn : ∀ ξ, s₁ < ξ → ξ ≤ s₂ → πu ξ = πd ξ) (i : Fin r) :
    th p Γ (insert c P) ν s₁ m s₂ i = th p Γ P ν s₁ m s₂ i := by
  have hpast : ¬ Under (Γ (ν - 1)) c := (Finset.mem_filter.mp hcs).2.2.1
  unfold th
  apply theta_congr
  intro t ht
  have key : ∀ s, s₁ < s → s ≤ s₂ → val p Γ (insert c P) ν i t s - val p Γ (insert c P) ν i t (s - 1) =
      val p Γ P ν i t s - val p Γ P ν i t (s - 1) := by
    intro s hs hs'
    have e1 := hu.step (ξ := s) (t := t) (by omega) (by omega) ht.1
    have e2 := hd.step (ξ := s) (t := t) (by omega) (by omega) ht.1
    rw [hn s hs hs'] at e1
    unfold val KK
    rw [dd_insert hpast i (by omega), dd_insert hpast i (by omega)]
    omega
  exact ⟨ahead_congr key h1 h2, ahead_congr (fun s hs hs' => (key s hs hs').symm) h1 h2⟩

/-- **lem:switches (c)**, second claim, first half: "Otherwise `[t₀,t₁] ⊆ J_κ`".  Also all rows `s` of `κ` have
`Γ(s) < c`, as the proof says. -/
theorem lem_switches_c2 (hP : PointSet M Y (insert c P)) (hcs : c ∈ strip p Γ (insert c P) ν) {πu πd : ℕ → ℕ}
    (hu : IsKernel (strip p Γ (insert c P) ν) (Γ (ν - 1)) (Γ ν) πu)
    (hd : IsKernel (strip p Γ P ν) (Γ (ν - 1)) (Γ ν) πd) {t₀ t₁ : ℕ}
    (ht : ∀ t ≤ M + Y, c ≤ Γ ν t ↔ t₀ ≤ t ∧ t ≤ t₁) (htN : t₁ ≤ M + Y) (h3 : s₂ ≤ M + Y)
    (hj : ∀ ξ, s₁ < ξ → ξ ≤ s₂ → ¬ WestAt (Γ (ν - 1)) ξ c.1 ∧ ¬ NorthAt (Γ (ν - 1)) ξ c.2)
    (hn : ∃ ξ, s₁ < ξ ∧ ξ ≤ s₂ ∧ πu ξ ≠ πd ξ) :
    (∀ s, s₁ ≤ s → s ≤ s₂ → Γ (ν - 1) s ≺ c) ∧ ∀ t, t₀ ≤ t → t ≤ t₁ → InJ (Γ (ν - 1)) (Γ ν) s₁ s₂ t := by
  have hpast : ¬ Under (Γ (ν - 1)) c := (Finset.mem_filter.mp hcs).2.2.1
  have hcc : c ∈ insert c P := Finset.mem_insert_self _ _
  rw [strip_insert hcs] at hu
  obtain ⟨a, b, w, n, hab, e⟩ := rows_box (Γ (ν - 1)) (hP.pos c hcc) (hP.key c hcc) hpast
  obtain ⟨ξ, k1, k2, k3⟩ := hn
  have hb := strip_change_box hu hd e ht (ξ := ξ) (by omega) (by omega) k3
  have ha1 : ¬ (s₁ < a ∧ a ≤ s₂) := fun h => (hj a h.1 h.2).1 w
  have hb1 : ¬ (s₁ < b + 1 ∧ b + 1 ≤ s₂) := fun h => (hj (b + 1) h.1 h.2).2 n
  have hall : ∀ s, s₁ ≤ s → s ≤ s₂ → Γ (ν - 1) s ≺ c := fun s hs hs' => (e s (by omega)).mpr (by omega)
  refine ⟨hall, fun t h0 h1 => ⟨by omega, fun s hs hs' => ?_⟩⟩
  have l1 := hall s hs hs'
  have l2 := (ht t (by omega)).mpr ⟨h0, h1⟩
  exact ⟨l1.1.le.trans l2.1, l1.2.le.trans l2.2⟩

/-- **lem:switches (c)**, second claim, second half: "only those `θ_κ(i)` can change that are in `[t₀,t₁+1]`, or that
are `∞` if `t₁` is the last element of `J_κ`.  They have such a value again after the change": if `θ_κ(i)` differs
between the two states, then in *each* of them (`P'` is one of the two) it is in `[t₀,t₁+1]`, or it is `∞` and no
element of `J_κ` is behind `t₁`.  Difference: none. -/
theorem lem_switches_c3 (hc : c ∉ P) (hP : PointSet M Y (insert c P)) (hcs : c ∈ strip p Γ (insert c P) ν)
    {t₀ t₁ : ℕ} (ht : ∀ t ≤ M + Y, c ≤ Γ ν t ↔ t₀ ≤ t ∧ t ≤ t₁) (htt : t₀ ≤ t₁) (h3 : s₂ ≤ M + Y)
    (h1 : s₁ ≤ m) (h2 : m < s₂)
    (hJ : ∀ t, t₀ ≤ t → t ≤ t₁ → InJ (Γ (ν - 1)) (Γ ν) s₁ s₂ t) (i : Fin r)
    (hne : th p Γ (insert c P) ν s₁ m s₂ i ≠ th p Γ P ν s₁ m s₂ i) (P' : Finset Pair)
    (hP' : P' = P ∨ P' = insert c P) :
    ((t₀ : ℕ∞) ≤ th p Γ P' ν s₁ m s₂ i ∧ th p Γ P' ν s₁ m s₂ i ≤ (t₁ + 1 : ℕ)) ∨
      (th p Γ P' ν s₁ m s₂ i = ⊤ ∧ ∀ t, InJ (Γ (ν - 1)) (Γ ν) s₁ s₂ t → t ≤ t₁) := by
  have hPl : PointSet M Y P := hP.mono (Finset.subset_insert _ _)
  -- outside `[t₀,t₁]` the same half is ahead in both states
  have out : ∀ t, InJ (Γ (ν - 1)) (Γ ν) s₁ s₂ t → ¬ (t₀ ≤ t ∧ t ≤ t₁) →
      (Ahead (val p Γ (insert c P) ν i t) s₁ m s₂ ↔ Ahead (val p Γ P ν i t) s₁ m s₂) := by
    intro t hJt hout
    have e : ∀ s, s₁ ≤ s → s ≤ s₂ → val p Γ (insert c P) ν i t s = val p Γ P ν i t s := fun s _ hs =>
      val_insert hcs i (by omega) fun g => hout ((ht t hJt.1).mp g.dom.2)
    constructor
    · exact ahead_congr (fun s hs hs' => by rw [e s (by omega) hs', e (s - 1) (by omega) (by omega)]) h1 h2
    · exact ahead_congr (fun s hs hs' => by rw [e s (by omega) hs', e (s - 1) (by omega) (by omega)]) h1 h2
  -- so the two states play the same role
  have main : ∀ Q Q' : Finset Pair, PointSet M Y Q → PointSet M Y Q' →
      (∀ t, InJ (Γ (ν - 1)) (Γ ν) s₁ s₂ t → ¬ (t₀ ≤ t ∧ t ≤ t₁) →
        (Ahead (val p Γ Q ν i t) s₁ m s₂ ↔ Ahead (val p Γ Q' ν i t) s₁ m s₂)) →
      th p Γ Q ν s₁ m s₂ i ≠ th p Γ Q' ν s₁ m s₂ i →
      ((t₀ : ℕ∞) ≤ th p Γ Q ν s₁ m s₂ i ∧ th p Γ Q ν s₁ m s₂ i ≤ (t₁ + 1 : ℕ)) ∨
        (th p Γ Q ν s₁ m s₂ i = ⊤ ∧ ∀ t, InJ (Γ (ν - 1)) (Γ ν) s₁ s₂ t → t ≤ t₁) := by
    intro Q Q' hQ hQ' hout hne
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨c1, c2⟩ := hcon
    apply hne
    have hJ0 := hJ t₀ le_rfl htt
    have hJ1 := hJ t₁ htt le_rfl
    rcases theta_cases (Γ (ν - 1)) (Γ ν) (val p Γ Q ν i) s₁ m s₂ with ⟨e, no⟩ | ⟨t, e, hJt, ha, hmin⟩
    · -- `∞`, and `J_κ` goes on behind `t₁`: not ahead at `t₁+1`
      have : ∃ t, InJ (Γ (ν - 1)) (Γ ν) s₁ s₂ t ∧ t₁ < t := by
        by_contra h'
        push Not at h'
        exact c2 ⟨e, h'⟩
      obtain ⟨t, hJt, hlt⟩ := this
      have hJn : InJ (Γ (ν - 1)) (Γ ν) s₁ s₂ (t₁ + 1) := hJ1.convex hJt (by omega) hlt
      apply theta_congr
      intro u hu
      refine iff_of_false (no u hu) fun h' => ?_
      by_cases hin : t₀ ≤ u ∧ u ≤ t₁
      · exact no _ hJn ((hout _ hJn (by omega)).mpr
          (ahead_col hQ' i h3 (show u ≤ t₁ + 1 by omega) hJn.1 h'))
      · exact no u hu ((hout u hu hin).mpr h')
    · have e' : th p Γ Q ν s₁ m s₂ i = t := e
      rw [e'] at c1
      have c1' : t < t₀ ∨ t₁ + 1 < t := by
        by_contra h'
        push Not at h'
        exact c1 ⟨Nat.cast_le.mpr h'.1, Nat.cast_le.mpr h'.2⟩
      apply theta_congr
      intro u hu
      by_cases hin : t₀ ≤ u ∧ u ≤ t₁
      · rcases c1' with h' | h'
        · -- ahead before `t₀`: ahead in both states
          have a1 := (hout t hJt (by omega)).mp ha
          exact iff_of_true (ahead_col hQ i h3 (by omega) hu.1 ha) (ahead_col hQ' i h3 (by omega) hu.1 a1)
        · -- not ahead at `t₁+1`: not ahead in both states
          have hJn : InJ (Γ (ν - 1)) (Γ ν) s₁ s₂ (t₁ + 1) := hJ1.convex hJt (by omega) (by omega)
          have no : ¬ Ahead (val p Γ Q ν i (t₁ + 1)) s₁ m s₂ := fun h'' => by
            have := hmin _ hJn h''; omega
          have no' : ¬ Ahead (val p Γ Q' ν i (t₁ + 1)) s₁ m s₂ := fun h'' =>
            no ((hout _ hJn (by omega)).mpr h'')
          exact iff_of_false (fun h'' => no (ahead_col hQ i h3 (by omega) hJn.1 h''))
            (fun h'' => no' (ahead_col hQ' i h3 (by omega) hJn.1 h''))
      · exact hout u hu hin
  rcases hP' with rfl | rfl
  · exact main _ _ hPl hP (fun t a b => (out t a b).symm) (Ne.symm hne)
  · exact main _ _ hP hPl out hne

end RangeLIS.PaperText
