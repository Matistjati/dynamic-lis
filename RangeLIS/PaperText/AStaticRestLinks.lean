import RangeLIS.PaperText.AStaticRest

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Appendix C of paper 1, "One link for many sources", part 2: following the links

`link P We So d u`: the link of `u` with its length, where `d = true` means west and `d = false` south. `link_spec`: one step. `follow_links`: the links
for the source `i` lead from `u` to `p_i`, and `σ_i(u)` is the sum of their lengths.
-/

namespace RangeLIS.PaperText

open Classical in
/-- "For a point `u` the link is `u-(1,1)` for all `i`, with the length `1`; the other links have length `0`": they are `W(u)` or `Σ(u)`. -/
noncomputable def link (P : Finset Pt) (We So : Pt → Option Pt) (d : Bool) (u : Pt) : Pt × ℕ :=
  if u ∈ P then (u - (1, 1), 1) else if d then ((We u).getD u, 0) else ((So u).getD u, 0)

namespace Setup

variable {P piv : Finset Pt} {T : STree} {r : ℕ} {p : ℕ → Pt} {We So : Pt → Option Pt} (D : Setup P piv T r p We So)
include D

theorem grid {i : ℕ} (hi : i < r) {u : Pt} (hu : u ∈ V P piv T) (h : p i ≤ u) :
    (u ∈ P → sig P (p i) u = sig P (p i) (u - (1, 1)) + 1) ∧
    (u ≠ p i → u ∉ P → sig P (p i) u = max (sigO P (p i) (We u)) (sigO P (p i) (So u))) := by
  have := (lem_grid D.points D.search D.even D.odd (fun a ha b hb hab => by
    obtain ⟨j, hj, rfl⟩ := (D.mem_piv a).1 ha
    obtain ⟨j', hj', rfl⟩ := (D.mem_piv b).1 hb
    rw [D.anti hj hj' hab]) D.pos (p i) ((D.mem_piv _).2 ⟨i, hi, rfl⟩)).1 u hu h
  exact ⟨this.2.1, fun h1 h2 => this.2.2 h1 h2 _ _ (D.west u) (D.south u)⟩

/-- One link. For a source `i` with `p_i ≤ u`, `u ≠ p_i`, and the direction that `i` prefers (`d` is only used if `u` is no point), the link leads to a vertex
of `V` that is again `≥ p_i`, with a smaller sum of the coordinates, and `σ_i(u)` is the score there plus the length of the link. -/
theorem link_spec {i : ℕ} (hi : i < r) {u : Pt} (hu : u ∈ V P piv T) (h : p i ≤ u) (hne : u ≠ p i) {d : Bool}
    (hd : u ∉ P → (d = true ↔ Pref P p We So u i)) :
    (link P We So d u).1 ∈ V P piv T ∧ p i ≤ (link P We So d u).1 ∧ (link P We So d u).1.1 + (link P We So d u).1.2 < u.1 + u.2 ∧
      ch P (p i) u = ch P (p i) (link P We So d u).1 + (link P We So d u).2 := by
  obtain ⟨g1, g2⟩ := D.grid hi hu h
  have hpi := D.odd (p i) ((D.mem_piv _).2 ⟨i, hi, rfl⟩)
  have h' : (p i).1 ≤ u.1 ∧ (p i).2 ≤ u.2 := h
  by_cases hP : u ∈ P
  · have h1 := D.even u hP
    have h4 : p i ≤ u - (1, 1) := by
      obtain ⟨⟨a, ha⟩, b, hb⟩ := h1
      obtain ⟨⟨a', ha'⟩, b', hb'⟩ := hpi
      exact show (p i).1 ≤ u.1 - 1 ∧ (p i).2 ≤ u.2 - 1 by omega
    have e : link P We So d u = (u - (1, 1), 1) := by simp [link, hP]
    rw [e]
    refine ⟨terminal_mem_V D.search D.pos (Or.inr (Or.inr ⟨u, hP, rfl⟩)), h4, ?_, ch_point P hP h4⟩
    change u.1 - 1 + (u.2 - 1) < _
    omega
  · have g := g2 hne hP
    rw [sig_eq h] at g
    by_cases hw : Pref P p We So u i
    · obtain ⟨w, ew, h1, h2⟩ := hw
      have e : link P We So d u = (w, 0) := by simp [link, hP, (hd hP).2 ⟨w, ew, h1, h2⟩, ew]
      have w' := D.west u
      rw [ew] at w' g
      rw [e]
      refine ⟨w'.1, h1, ?_, ?_⟩
      · have := w'.2.1; have := w'.2.2.1; change w.1 + w.2 < _; omega
      · rw [max_eq_left (by simpa only [sigO] using h2)] at g
        simp only [sigO] at g
        rw [sig_eq h1, WithBot.coe_inj] at g
        simpa using g
    · have hdf : d = false := by
        cases d with
        | false => rfl
        | true => exact absurd ((hd hP).1 rfl) hw
      have s' := D.south u
      have hlt : sigO P (p i) (We u) < sigO P (p i) (So u) ∨ sigO P (p i) (We u) = ⊥ := by
        cases ew : We u with
        | none => exact Or.inr rfl
        | some w =>
          by_cases h1 : p i ≤ w
          · exact Or.inl (not_le.1 fun h2 => hw ⟨w, ew, h1, by simpa only [sigO] using h2⟩)
          · exact Or.inr (by simp only [sigO, sig]; rw [ite_eq_right h1])
      have g' : ((ch P (p i) u : ℤ) : WithBot ℤ) = sigO P (p i) (So u) := by
        rcases hlt with h1 | h1
        · rw [g, max_eq_right h1.le]
        · rw [g, h1, max_eq_right bot_le]
      cases es : So u with
      | none => rw [es] at g'; exact absurd g' WithBot.coe_ne_bot
      | some s =>
        have e : link P We So d u = (s, 0) := by simp [link, hP, hdf, es]
        rw [es] at s' g'
        rw [e]
        have h1 : p i ≤ s := by
          by_contra h1
          simp only [sigO, sig] at g'
          rw [ite_eq_right h1] at g'
          exact absurd g' WithBot.coe_ne_bot
        refine ⟨s'.1, h1, ?_, ?_⟩
        · have := s'.2.1; have := s'.2.2.1; change s.1 + s.2 < _; omega
        · simp only [sigO] at g'
          rw [sig_eq h1, WithBot.coe_inj] at g'
          simpa using g'

/-- **Following the links.** "If we follow the links for `i` from `u ≥ p_i`, we stay at vertices `≥ p_i` and end at a pivot. As the pivots form an antichain, this
is `p_i`. So `σ_i(u)` is the sum of the lengths." The walk is `v 0 = u, v 1, …, v k`; `γ` is as in `exists_gamma`. Difference: none. -/
theorem follow_links {γ : Pt → ℕ} (hγ : ∀ u, ∀ i < r, p i ≤ u → (γ u ≤ i ↔ Pref P p We So u i)) {i : ℕ} (hi : i < r) (u : Pt) (hu : u ∈ V P piv T)
    (h : p i ≤ u) : ∃ (k : ℕ) (v : ℕ → Pt), v 0 = u ∧ v k = p i ∧
      (∀ t < k, v (t + 1) = (link P We So (decide (γ (v t) ≤ i)) (v t)).1) ∧ (∀ t ≤ k, v t ∈ V P piv T ∧ p i ≤ v t) ∧ (∀ t < k, v t ∉ piv) ∧
      ch P (p i) u = ∑ t ∈ Finset.range k, ((link P We So (decide (γ (v t) ≤ i)) (v t)).2 : ℤ) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, u.1 + u.2 - ((p i).1 + (p i).2) < n := ⟨(u.1 + u.2 - ((p i).1 + (p i).2)).toNat + 1, by omega⟩
  induction n generalizing u with
  | zero => have h' : (p i).1 ≤ u.1 ∧ (p i).2 ≤ u.2 := h; push_cast at hn; omega
  | succ n ih =>
    by_cases hne : u = p i
    · exact ⟨0, fun _ => u, rfl, hne, by simp, fun t _ => ⟨hu, h⟩, by simp, by rw [hne, ch_self]; simp⟩
    · obtain ⟨a1, a2, a3, a4⟩ := D.link_spec hi hu h hne (d := decide (γ u ≤ i)) fun _ => by rw [decide_eq_true_eq]; exact hγ u i hi h
      obtain ⟨k, v, b1, b2, b3, b4, b5, b6⟩ := ih _ a1 a2 (by push_cast at hn; omega)
      refine ⟨k + 1, fun t => if t = 0 then u else v (t - 1), rfl, by simpa using b2, ?_, ?_, ?_, ?_⟩
      · rintro (_ | t) ht
        · simpa using b1
        · simpa using b3 t (by omega)
      · rintro (_ | t) ht
        · exact ⟨hu, h⟩
        · simpa using b4 t (by omega)
      · rintro (_ | t) ht
        · simp only [ite_true]
          intro hp
          obtain ⟨j, hj, e⟩ := (D.mem_piv u).1 hp
          exact hne (by rw [← e, D.anti hi hj (e ▸ h)])
        · simpa using b5 t (by omega)
      · rw [Finset.sum_range_succ']
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, ite_true]
        rw [a4, b6]

end Setup

end RangeLIS.PaperText
