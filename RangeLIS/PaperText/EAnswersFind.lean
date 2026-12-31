import RangeLIS.PaperText.EAnswersDefs
import RangeLIS.PaperText.FAnswers

/-!
# `E*.lean`, part 35: the search for a term is right, the best offer, leaves, and the routes of the outer level are routes
-/

namespace RangeLIS.PaperText.Below
open Finset

namespace Whole

variable {P P₀ : Finset Pt} {a b x z : ℤ} {Pm V Q : ℕ} {χ : Fin Q → ℕ}

/-- **lem:terms (d), the search**: it finds the term of the pair. -/
theorem find_spec : ∀ (k : ℕ) (α β : ℤ), (β - α).toNat ≤ k → α ≤ x → x ≤ z → z ≤ β →
    find P₀ a b Pm V k α β x z ∈ termsAux P₀ a b Pm V k α β ∧ (find P₀ a b Pm V k α β x z).Mem P₀ a b V x z
  | 0, α, β, hk, h1, h2, h3 => by
    simp only [find, termsAux, mem_singleton, Term.Mem, Term.rows, Term.ends, mem_Icc, true_and]; omega
  | k + 1, α, β, hk, h1, h2, h3 => by
    unfold find termsAux
    by_cases hc : (btw P₀ (a, α) (b, β)).card ≤ Pm
    · rw [ite_eq_left hc, ite_eq_left hc]
      simp only [mem_singleton, Term.Mem, Term.rows, Term.ends, mem_Icc, true_and]; omega
    rw [ite_eq_right hc, ite_eq_right hc]
    have hm := mid_bounds (split_lt hc)
    by_cases c1 : z < mid α β
    · rw [ite_eq_left c1]
      obtain ⟨m1, m2⟩ := find_spec k α (mid α β - 1) (by omega) h1 h2 (by omega)
      exact ⟨by rw [mem_union, mem_union]; exact .inr (.inl m1), m2⟩
    rw [ite_eq_right c1]
    by_cases c2 : mid α β ≤ x
    · rw [ite_eq_left c2]
      obtain ⟨m1, m2⟩ := find_spec k (mid α β) β (by omega) c2 h2 h3
      exact ⟨by rw [mem_union, mem_union]; exact .inr (.inr m1), m2⟩
    rw [ite_eq_right c2]
    by_cases sm : tr P₀ a b x (mid α β) < 256 * V ∧ tr P₀ a b (mid α β) z < 256 * V
    · rw [ite_eq_left sm]
      refine ⟨by simp, ?_⟩
      simp only [Term.Mem, Term.rows, Term.ends, mem_filter, mem_Ico, mem_Icc]
      exact ⟨⟨by omega, sm.1⟩, ⟨by omega, sm.2⟩, h2⟩
    · rw [ite_eq_right sm]
      refine ⟨?_, ?_⟩
      · rw [mem_union, mem_insert]
        exact .inl (.inr (mem_highs.2 ⟨x, z, h1, by omega, by omega, h3, sm, rfl⟩))
      · simp only [Term.Mem, Term.rows, Term.ends, mem_filter, mem_Ico, mem_Icc, and_true]
        exact ⟨by omega, by omega, h2⟩

/-- **lem:terms (a)**: "In a leaf there are at most `P` points at birth." -/
theorem leaf_points {α β : ℤ} : ∀ (k : ℕ) (α' β' : ℤ), (β' - α').toNat ≤ k → Term.leaf α β ∈ termsAux P₀ a b Pm V k α' β' → (btw P₀ (a, α) (b, β)).card ≤ Pm
  | 0, α', β', hk, h => by
    simp only [termsAux, mem_singleton, Term.leaf.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    by_contra hc
    have := split_lt hc
    omega
  | k + 1, α', β', hk, h => by
    unfold termsAux at h
    by_cases hc : (btw P₀ (a, α') (b, β')).card ≤ Pm
    · rw [ite_eq_left hc] at h
      simp only [mem_singleton, Term.leaf.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hc
    · rw [ite_eq_right hc] at h
      have hm := mid_bounds (split_lt hc)
      rw [mem_union, mem_union, mem_insert] at h
      rcases h with (h | h) | h | h
      · cases h
      · obtain ⟨_, _, -, -, -, -, -, e⟩ := mem_highs.1 h; cases e
      · exact leaf_points k _ _ (by omega) h
      · exact leaf_points k _ _ (by omega) h

/-- the loop over the pivots finds the greatest offer -/
theorem best_eq {L : Fin Q → Finset Pt} {f g : Fin Q → Pt → ℕ} {f' g' : Pt → ℕ} {T : ℕ}
    (h : IsGreatest {o : ℕ | ∃ q, ∃ p ∈ L q, x ≤ p.2 ∧ p.2 ≤ z ∧ o = f' p + g' p} T)
    (hf : ∀ q, ∀ p ∈ L q, x ≤ p.2 → p.2 ≤ z → f q p = f' p ∧ g q p = g' p) : best L f g x z = T := by
  unfold best
  apply le_antisymm
  · refine Finset.sup_le fun q _ => Finset.sup_le fun p hp => ?_
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hp
    obtain ⟨e1, e2⟩ := hf q p h1 h2 h3
    rw [e1, e2]
    exact h.2 ⟨q, p, h1, h2, h3, rfl⟩
  · obtain ⟨q, p, h1, h2, h3, e⟩ := h.1
    obtain ⟨e1, e2⟩ := hf q p h1 h2 h3
    rw [e, ← e1, ← e2]
    exact (Finset.le_sup (f := fun p => f q p + g q p) (mem_filter.2 ⟨h1, h2, h3⟩)).trans
      (Finset.le_sup (f := fun q => ((L q).filter fun p => x ≤ p.2 ∧ p.2 ≤ z).sup fun p => f q p + g q p) (mem_univ q))

/-! ### Leaves -/

namespace LeafSt
variable {g : Par} {α β : ℤ}

theorem step_P (st : LeafSt) (e : Ev) : (st.step g α β e).P = e.app st.P := by unfold step; split_ifs <;> rfl

/-- After the events `es` the small piece of the leaf was born at one of the dates, and it has had fewer than `S` events since then. -/
theorem run_spec (hS : 1 ≤ g.S) (es : List Ev) : ((start P₀).run g α β es).P = runEv P₀ es ∧ ∃ p q, es = p ++ q ∧
    ((start P₀).run g α β es).birth = runEv P₀ p ∧ inBox 0 g.X α β q = ((start P₀).run g α β es).age ∧ ((start P₀).run g α β es).age < g.S := by
  induction es using List.reverseRecOn with
  | nil => exact ⟨rfl, [], [], rfl, rfl, rfl, hS⟩
  | append_singleton es e ih =>
    obtain ⟨h1, p, q, h2, h3, h4, h5⟩ := ih
    have r : (start P₀).run g α β (es ++ [e]) = ((start P₀).run g α β es).step g α β e := by unfold run; rw [List.foldl_append]; rfl
    have hP : e.app ((start P₀).run g α β es).P = runEv P₀ (es ++ [e]) := by rw [h1, runEv_append]; rfl
    rw [r]
    refine ⟨by rw [step_P, hP], ?_⟩
    unfold step
    by_cases c : e.InBox 0 g.X α β
    · rw [ite_eq_left c]
      by_cases c' : ((start P₀).run g α β es).age + 1 = g.S
      · rw [ite_eq_left c']
        exact ⟨es ++ [e], [], by simp, hP, rfl, hS⟩
      · rw [ite_eq_right c']
        exact ⟨p, q ++ [e], by rw [h2, List.append_assoc], h3, by rw [RouteData.inBox_append, ite_eq_left c, h4], by simp only; omega⟩
    · rw [ite_eq_right c]
      exact ⟨p, q ++ [e], by rw [h2, List.append_assoc], h3, by rw [RouteData.inBox_append, ite_eq_right c, h4]; rfl, h5⟩

/-- **A query in a leaf is right.**  `p` are the events before the epoch and `q` those since its start; at the start the leaf has at most `S²` points, and `|q| ≤ S²`. -/
theorem read_right {n : ℕ} {es p q r : List Ev} (hP : OneEach P) (hr : OkRun P es) (hG : GoodHist χ g.X n P es) (he : es = p ++ q ++ r) (hS : 1 ≤ g.S)
    (h0 : 0 ≤ α) (hn : β ≤ n) (few : (btw (runEv P p) (0, α) (g.X, β)).card ≤ g.S ^ 2) (hq : q.length ≤ g.S ^ 2) (h1 : α ≤ x) (h2 : x ≤ z) (h3 : z ≤ β) :
    ((start (runEv P p)).run g α β q).read g α β χ x z = tr (runEv P (p ++ q)) 0 g.X x z := by
  obtain ⟨e1, q₁, q₂, e2, e3, e4, e5⟩ := run_spec (g := g) (α := α) (β := β) (P₀ := runEv P p) hS q
  set st := (start (runEv P p)).run g α β q
  have e1' : st.P = runEv P (p ++ q) := by rw [e1, runEv_append]
  have e3' : st.birth = runEv P (p ++ q₁) := by rw [e3, runEv_append]
  have le : q₁.length ≤ q.length := by rw [e2, List.length_append]; omega
  have few' := leaf_few (P := runEv P p) q₁ few (le.trans hq)
  rw [← runEv_append] at few'
  obtain ⟨η, ⟨⟨m1, m2⟩, m3⟩, m4⟩ := leaf_right (χ := χ) (S := g.S) hP hr hG (p := p ++ q₁) (q := q₂) (r := r) (by rw [he, e2]; simp) h0 hn hS few' (by omega) h1 h2 h3
  obtain ⟨f1, f2⟩ := find_spec (P₀ := st.birth) (a := 0) (b := g.X) (Pm := g.S) (V := g.S) (β - α).toNat α β le_rfl h1 h2 h3
  unfold read
  rw [e1']
  set ζ := find st.birth 0 g.X g.S g.S (β - α).toNat α β x z
  have hz : ζ = η := by
    refine m4 ζ ⟨⟨?_, ?_⟩, ?_⟩
    · change ζ ∈ terms (runEv P (p ++ q₁)) 0 g.X g.S g.S α β
      rw [← e3']; exact f1
    · change ζ.Mem (runEv P (p ++ q₁)) 0 g.X g.S x z
      rw [← e3']; exact f2
    · intro hh
      obtain ⟨-, k⟩ := (terms_unique (P₀ := runEv P (p ++ q₁)) (a := 0) (b := g.X) (Pm := g.S) (V := g.S) hS h1 h2 h3).choose_spec
      have k1 := k ζ ⟨by rw [← e3']; exact f1, by rw [← e3']; exact f2⟩
      have k2 := k η ⟨m1, m2⟩
      rw [k1.trans k2.symm] at hh ⊢
      exact m3 hh
  by_cases hh : ζ.isHigh = true
  · simp only [hh, ite_true]
    have m5 := m3 (hz ▸ hh)
    rw [← hz, List.append_assoc, ← e2] at m5
    refine best_eq (f' := fun p' => ch (runEv P (p ++ q)) (0, x) p') (g' := fun p' => ch (runEv P (p ++ q)) p' (g.X, z)) ?_ fun _ _ _ _ _ => ⟨rfl, rfl⟩
    have : piece g α β st = ⟨0, g.X, α, β, runEv P (p ++ q₁), g.S⟩ := by unfold piece; rw [e3']
    rw [this]; exact m5
  · simp only [hh]; rfl
end LeafSt

end Whole
end RangeLIS.PaperText.Below
