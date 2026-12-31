import RangeLIS.Curve.RCertify

/-!
# R3, runs: the requests of one depth, by subproblem

**Paper:** `lem:new-maxima`.

`groupT` puts the two ends of all intervals of one subproblem together, so that the requests of a depth are again a list of subproblems on ordered boxes.  `SpanRel`: two intervals of a list of one depth.  `Pairs`: the flat list of answers belongs to the ends of the intervals.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins)

variable {σ δ : Type}

/-- An earlier and a later interval of one depth: in the same subproblem, or in an earlier and a later one. -/
def SpanRel (t t' : Span σ) : Prop := (t.J = t'.J ∧ t.b ≤ t'.a) ∨ (t.J.Before t'.J ∧ t.J.id ≠ t'.J.id)

/-- An interval of columns of its subproblem. -/
def Span.In (t : Span σ) : Prop := t.J.r₀ ≤ t.J.r₁ ∧ t.J.c₀ ≤ t.a ∧ t.a ≤ t.b ∧ t.b ≤ t.J.c₁

/-- The answers `W` belong to the ends of the intervals, in order. -/
def Pairs (R : Job σ → ℤ → δ → Prop) : List (Span σ) → List δ → Prop
  | [], W => W = []
  | t :: L, w :: w' :: W => R t.J t.a w ∧ R t.J t.b w' ∧ Pairs R L W
  | _ :: _, _ => False

theorem flatT_spec : ∀ A : List (List δ), (flatT A).val = A.flatten ∧ (flatT A).cost = tot A + 2 * A.length + 1
  | [] => ⟨rfl, rfl⟩
  | B :: A => by
    obtain ⟨h1, h2⟩ := flatT_spec A
    refine ⟨by simp only [flatT, val_bind, val_appendL, h1, List.flatten_cons], ?_⟩
    simp only [flatT, cost_bind, cost_tick, cost_appendL, h2, tot, List.map_cons, List.sum_cons, List.length_cons]; omega

/-- What the groups are. -/
structure Groups (L : List (Span σ)) (G : List (Job σ × List ℤ)) : Prop where
  /-- the groups are subproblems in order -/
  ord : G.Pairwise fun x y => x.1.Before y.1
  job : ∀ g ∈ G, ∃ t ∈ L, t.J = g.1
  mem : ∀ g ∈ G, ∀ x ∈ g.2, ∃ t ∈ L, t.J = g.1 ∧ (x = t.a ∨ x = t.b)
  sorted : ∀ g ∈ G, g.2.Pairwise (· ≤ ·)
  len : G.length ≤ L.length
  asked : (G.map fun x => x.2.length).sum = 2 * L.length
  first : ∀ t ∈ L.head?, ∃ g ∈ G.head?, g.1 = t.J
  answers : ∀ (R : Job σ → ℤ → δ → Prop) (As : List (List δ)), List.Forall₂ (fun g A => List.Forall₂ (R g.1) g.2 A) G As → Pairs R L As.flatten

theorem groupT_spec : ∀ L : List (Span σ), L.Pairwise SpanRel → (∀ t ∈ L, t.In) → Groups (δ := δ) L (groupT L).val ∧ (groupT L).cost = L.length + 1
  | [], _, _ => by
    refine ⟨⟨List.Pairwise.nil, ?_, ?_, ?_, le_rfl, rfl, ?_, ?_⟩, rfl⟩ <;> simp [groupT, Pairs]
  | t :: L, h, hin => by
    rw [List.pairwise_cons] at h
    have t0 := hin t List.mem_cons_self
    have hinL := fun u hu => hin u (List.mem_cons_of_mem t hu)
    obtain ⟨g, c⟩ := groupT_spec L h.2 hinL
    revert g c
    simp only [groupT, val_bind, cost_bind, cost_tick]
    generalize groupT L = G
    obtain ⟨G, cG⟩ := G
    intro g c
    simp only at g c
    subst c
    cases G with
    | nil =>
      have : L = [] := List.eq_nil_of_length_eq_zero (by have := g.asked; simpa using this)
      subst this
      refine ⟨⟨List.pairwise_singleton _ _, ?_, ?_, ?_, le_rfl, rfl, ?_, ?_⟩, rfl⟩
      · intro g hg; obtain rfl := List.mem_singleton.1 hg; exact ⟨t, by simp, rfl⟩
      · intro g hg x hx; obtain rfl := List.mem_singleton.1 hg
        exact ⟨t, by simp, rfl, by simpa using hx⟩
      · intro g hg; obtain rfl := List.mem_singleton.1 hg; simpa using t0.2.2.1
      · intro u hu; obtain rfl := by simpa using hu
        exact ⟨_, rfl, rfl⟩
      · intro R As hA
        match As, hA with
        | [_], .cons (.cons h1 (.cons h2 .nil)) .nil => exact ⟨h1, h2, rfl⟩
    | cons g₀ G =>
      -- the first group belongs to the next interval
      obtain ⟨u, L', rfl⟩ : ∃ u L', L = u :: L' := by
        cases L with
        | nil => have := g.len; simp at this
        | cons u L' => exact ⟨u, L', rfl⟩
      have hu : g₀.1 = u.J := by obtain ⟨g', h1, h2⟩ := g.first u rfl; obtain rfl := Option.some.inj h1; exact h2
      have rel := h.1 u List.mem_cons_self
      have ord := List.pairwise_cons.1 g.ord
      by_cases same : t.J.id = g₀.1.id
      · have e : t.J = u.J := by
          rcases rel with r | r
          · exact r.1
          · exact absurd (same.trans (congrArg Job.id hu)) r.2
        have e' : t.J = g₀.1 := e.trans hu.symm
        simp only [ite_eq_left same, val_pure, cost_pure]
        refine ⟨⟨List.pairwise_cons.2 ⟨fun y hy => by simp only [e']; exact ord.1 y hy, ord.2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by simp only [List.length_cons]; omega⟩
        · intro g' hg'
          rcases List.mem_cons.1 hg' with rfl | hg'
          · exact ⟨t, by simp, rfl⟩
          · obtain ⟨v, hv, h'⟩ := g.job g' (List.mem_cons_of_mem _ hg')
            exact ⟨v, List.mem_cons_of_mem _ hv, h'⟩
        · intro g' hg' x hx
          rcases List.mem_cons.1 hg' with rfl | hg'
          · simp only [List.mem_cons] at hx
            rcases hx with rfl | rfl | hx
            · exact ⟨t, by simp, rfl, Or.inl rfl⟩
            · exact ⟨t, by simp, rfl, Or.inr rfl⟩
            · obtain ⟨v, hv, h', h''⟩ := g.mem g₀ List.mem_cons_self x hx
              exact ⟨v, List.mem_cons_of_mem _ hv, h'.trans e'.symm, h''⟩
          · obtain ⟨v, hv, h'⟩ := g.mem g' (List.mem_cons_of_mem _ hg') x hx
            exact ⟨v, List.mem_cons_of_mem _ hv, h'⟩
        · intro g' hg'
          rcases List.mem_cons.1 hg' with rfl | hg'
          · have low : ∀ x ∈ g₀.2, t.b ≤ x := fun x hx => by
              obtain ⟨v, hv, h', h''⟩ := g.mem g₀ List.mem_cons_self x hx
              have v0 := hinL v hv
              rcases h.1 v hv with r | r
              · unfold Span.In at v0; rcases h'' with rfl | rfl <;> omega
              · exact absurd (congrArg Job.id (e'.trans h'.symm)) r.2
            have ab := t0.2.2.1
            refine List.pairwise_cons.2 ⟨fun x hx => ?_, List.pairwise_cons.2 ⟨low, g.sorted g₀ List.mem_cons_self⟩⟩
            rcases List.mem_cons.1 hx with rfl | hx
            · exact ab
            · exact ab.trans (low x hx)
          · exact g.sorted g' (List.mem_cons_of_mem _ hg')
        · have := g.len; simp only [List.length_cons] at this ⊢; omega
        · have := g.asked; simp only [List.map_cons, List.sum_cons, List.length_cons] at this ⊢; omega
        · intro v hv; obtain rfl := by simpa using hv
          exact ⟨_, rfl, rfl⟩
        · intro R As hA
          match As, hA with
          | (a :: a' :: A) :: As, .cons (.cons h1 (.cons h2 h3)) h4 =>
            exact ⟨h1, h2, g.answers R (A :: As) (.cons (by rw [← e']; exact h3) h4)⟩
      · have bef : t.J.Before u.J := by
          rcases rel with r | r
          · exact absurd ((congrArg Job.id r.1).trans (congrArg Job.id hu).symm) same
          · exact r.1
        have u0 := hinL u List.mem_cons_self
        simp only [ite_eq_right same, val_pure, cost_pure]
        refine ⟨⟨List.pairwise_cons.2 ⟨fun y hy => ?_, g.ord⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by simp only [List.length_cons]; omega⟩
        · rcases List.mem_cons.1 hy with rfl | hy
          · rw [hu]; exact bef
          · have := ord.1 y hy
            rw [hu] at this
            unfold Job.Before at *; unfold Span.In at u0
            show t.J.r₁ ≤ y.1.r₀ ∧ t.J.c₁ ≤ y.1.c₀
            omega
        · intro g' hg'
          rcases List.mem_cons.1 hg' with rfl | hg'
          · exact ⟨t, by simp, rfl⟩
          · obtain ⟨v, hv, h'⟩ := g.job g' hg'
            exact ⟨v, List.mem_cons_of_mem _ hv, h'⟩
        · intro g' hg' x hx
          rcases List.mem_cons.1 hg' with rfl | hg'
          · exact ⟨t, by simp, rfl, by simpa using hx⟩
          · obtain ⟨v, hv, h'⟩ := g.mem g' hg' x hx
            exact ⟨v, List.mem_cons_of_mem _ hv, h'⟩
        · intro g' hg'
          rcases List.mem_cons.1 hg' with rfl | hg'
          · simpa using t0.2.2.1
          · exact g.sorted g' hg'
        · have := g.len; simp only [List.length_cons] at this ⊢; omega
        · have := g.asked; simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil] at this ⊢; omega
        · intro v hv; obtain rfl := by simpa using hv
          exact ⟨_, rfl, rfl⟩
        · intro R As hA
          match As, hA with
          | _ :: As, .cons (.cons h1 (.cons h2 .nil)) h4 => exact ⟨h1, h2, g.answers R As h4⟩

end RangeLIS.Curve
