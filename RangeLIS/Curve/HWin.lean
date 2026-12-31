import RangeLIS.Curve.HRounds

/-!
# Letter H, proofs 13: the least site and the first contacts at the middle request (H2, "It is therefore `x`"), and the count of the layers that are lost

**Paper:** `thm:ordered-maxima`, `sec:halving`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.Steps
open RangeLIS.BelowHalf.Meet (Rising Mat)

variable {ι σ : Type} {G : Group ι} {E : Reads ι σ} {I : ι → σ → (ℤ → ℤ) → Prop} {F : ℕ} {pr t L : ℕ}

section

variable (h : G.Ok t) {c : ι} (hc : c ∈ G.vis) {i x : ℤ} (hx : G.Win i x)
include h hc hx

/-- If there is a contact, there is a first one. -/
theorem first_contact (hp : ∃ p, G.Contact c i x p) : ∃ p, G.First c i x p := by
  classical
  obtain ⟨p, p1, p2, p3⟩ := hp
  have ne : ((Finset.Icc (G.box c).p0 (G.box c).p1).filter fun p => (G.leg c).A x p + (G.leg c).C p (G.j i) = G.T x (G.j i)).Nonempty := ⟨p, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨p1, p2⟩, p3⟩⟩
  have m := Finset.min'_mem _ ne
  obtain ⟨m1, m2⟩ := Finset.mem_filter.1 m
  exact ⟨_, ⟨(Finset.mem_Icc.1 m1).1, (Finset.mem_Icc.1 m1).2, m2⟩, fun q hq => Finset.min'_le _ _ (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hq.1, hq.2.1⟩, hq.2.2⟩)⟩

variable {J : Job ι σ} (hJ : JobOk G I J) (ec : J.ask.c = c) (ei : J.ask.i = i)
include hJ ec ei

/-- A pair with a contact attains the target. -/
theorem real_of_contact {p : ℤ} (hp : G.Contact c i x p) (s1 : J.ask.s0 ≤ x) (s2 : x ≤ J.ask.s1) (p1 : J.ask.lo ≤ p) (p2 : p ≤ J.ask.hi) : Real G J p = G.O i := by
  subst ec ei
  refine le_antisymm (real_le h hJ p1 p2) ?_
  have a := le_mx (f := fun x => G.f J.ask.i x + (G.leg J.ask.c).A x p) s1 s2
  have b := hx.1.eq
  have e := hp.2.2
  unfold Real Group.B Group.O
  unfold Group.goal at b ⊢
  omega

/-- The least site of a score with the target value is a winning site, and the pivot is a contact of it. -/
theorem site_of_real {p y : ℤ} (p1 : J.ask.lo ≤ p) (p2 : p ≤ J.ask.hi) (r : Real G J p = G.O i) (hy : First J.ask.s0 J.ask.s1 (fun x => G.f i x + (G.leg c).A x p) y) :
    x ≤ y ∧ G.goal i y = G.O i ∧ G.Contact c i y p ∧ G.In c i y := by
  subst ec ei
  obtain ⟨X1, X2, X3⟩ := h.cellX J.ask.c hc
  obtain ⟨S1, S2, S3⟩ := hJ.sites
  obtain ⟨P1, P2, P3⟩ := hJ.pivots
  obtain ⟨-, -, z1, z2⟩ := h.req hc hJ.req
  have y1 := S1.trans hy.1.1.1
  have y2 := hy.1.1.2.trans S3
  have a := h.below J.ask.c hc J.ask.i y p ⟨y1, y2, z1, z2⟩ (P1.trans p1) (p2.trans P3)
  have b := le_mx (f := G.goal J.ask.i) (X1.trans y1) (y2.trans X3)
  have d := hy.1.eq
  unfold Real Group.B at r
  unfold Group.O at r ⊢
  unfold Group.goal at b r ⊢
  have e : G.f J.ask.i y + G.T y (G.j J.ask.i) = mx G.d G.e fun x => G.f J.ask.i x + G.T x (G.j J.ask.i) := by omega
  exact ⟨hx.2 y (best_iff.2 ⟨⟨X1.trans y1, y2.trans X3⟩, e⟩), e, ⟨P1.trans p1, p2.trans P3, by omega⟩, y1, y2, z1, z2⟩

/-- **The site is the least winner** when the layer has a contact there: exchange. -/
theorem site_eq {p y p₀ : ℤ} (p1 : J.ask.lo ≤ p) (p2 : p ≤ J.ask.hi) (r : Real G J p = G.O i) (hy : First J.ask.s0 J.ask.s1 (fun x => G.f i x + (G.leg c).A x p) y)
    (hp : G.Contact c i x p₀) (s1 : J.ask.s0 ≤ x) (s2 : x ≤ J.ask.s1) (le : p ≤ p₀) : y = x := by
  obtain ⟨a1, a2, a3, a4⟩ := site_of_real h hc hx hJ ec ei p1 p2 r hy
  subst ec ei
  obtain ⟨S1, S2, S3⟩ := hJ.sites
  obtain ⟨-, -, z1, z2⟩ := h.req hc hJ.req
  have e := Rising.use (h.first J.ask.c hc).1 (S1.trans s1) a1 a4.2.1 a3.1 le hp.2.1
  have b1 := h.below J.ask.c hc J.ask.i x p ⟨S1.trans s1, s2.trans S3, z1, z2⟩ a3.1 a3.2.1
  have b2 := h.below J.ask.c hc J.ask.i y p₀ a4 hp.1 hp.2.1
  have e1 := hp.2.2
  have e2 := a3.2.2
  have o := hx.1.eq
  refine le_antisymm (hy.2 x (best_iff.2 ⟨⟨s1, s2⟩, ?_⟩)) a1
  have d := hy.1.eq
  unfold Group.O at a2
  unfold Group.goal at a2 o
  omega

end

/-! ### Counting -/

open Classical in
/-- **"Each solved pair excludes at most `η` of the layers."**  `S`: the solved pairs. -/
theorem few_lost {D miss : ℕ} (h : G.Ok t) (hD : G.Dense D miss) {c : ι} (hc : c ∈ G.vis) : ∀ S : List (ℤ × ℤ), (∀ s ∈ S, 0 ≤ s.1 ∧ s.1 < G.b ∧ G.Win s.1 s.2) →
    (G.vis.filter fun c' => G.cell c' = G.cell c ∧ ¬∀ s ∈ S, G.In c' s.1 s.2 → ∃ p, G.Contact c' s.1 s.2 p).length ≤ S.length * miss
  | [], _ => by
    have : (G.vis.filter fun c' => G.cell c' = G.cell c ∧ ¬∀ s ∈ ([] : List (ℤ × ℤ)), G.In c' s.1 s.2 → ∃ p, G.Contact c' s.1 s.2 p) = [] := List.filter_eq_nil_iff.2 fun a _ => by simp
    rw [this]; simp
  | s :: S, H => by
    have ih := few_lost h hD hc S fun s' m => H s' (List.mem_cons_of_mem _ m)
    obtain ⟨s0, s1, s2⟩ := H s List.mem_cons_self
    have one : (G.vis.filter fun c' => G.cell c' = G.cell c ∧ (G.In c' s.1 s.2 ∧ ¬∃ p, G.Contact c' s.1 s.2 p)).length ≤ miss := by
      by_cases k : G.In c s.1 s.2
      · refine le_trans (List.Sublist.length_le ?_) (hD.few s.1 s.2 s0 s1 s2 c hc k)
        exact List.monotone_filter_right _ fun a => by simp only [decide_eq_true_eq]; exact fun q => ⟨q.1, q.2.2⟩
      · have : (G.vis.filter fun c' => G.cell c' = G.cell c ∧ (G.In c' s.1 s.2 ∧ ¬∃ p, G.Contact c' s.1 s.2 p)) = [] := List.filter_eq_nil_iff.2 fun a ha => by
          simp only [decide_eq_true_eq]
          rintro ⟨q1, q2, -⟩
          obtain ⟨e1, e2, e3, e4⟩ := h.same a ha c hc q1
          unfold Group.In at k q2
          rw [e1, e2, e3, e4] at q2
          exact k q2
        rw [this]; exact Nat.zero_le _
    have two : ∀ l : List ι, (l.filter fun c' => G.cell c' = G.cell c ∧ ¬∀ s' ∈ s :: S, G.In c' s'.1 s'.2 → ∃ p, G.Contact c' s'.1 s'.2 p).length ≤ (l.filter fun c' => G.cell c' = G.cell c ∧ (G.In c' s.1 s.2 ∧ ¬∃ p, G.Contact c' s.1 s.2 p)).length +
        (l.filter fun c' => G.cell c' = G.cell c ∧ ¬∀ s ∈ S, G.In c' s.1 s.2 → ∃ p, G.Contact c' s.1 s.2 p).length := fun l => by
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.filter_cons]
        by_cases q : G.cell a = G.cell c ∧ ¬∀ s' ∈ s :: S, G.In a s'.1 s'.2 → ∃ p, G.Contact a s'.1 s'.2 p
        · have : (G.cell a = G.cell c ∧ (G.In a s.1 s.2 ∧ ¬∃ p, G.Contact a s.1 s.2 p)) ∨ (G.cell a = G.cell c ∧ ¬∀ s ∈ S, G.In a s.1 s.2 → ∃ p, G.Contact a s.1 s.2 p) := by
            by_contra k
            rw [not_or] at k
            refine q.2 fun s' m f => ?_
            rcases List.mem_cons.1 m with rfl | m
            · by_contra u; exact k.1 ⟨q.1, f, u⟩
            · by_contra u; exact k.2 ⟨q.1, fun v => u (v s' m f)⟩
          rw [if_pos (decide_eq_true q)]
          rcases this with k | k
          · rw [if_pos (decide_eq_true k)]
            split_ifs <;> (try simp only [List.length_cons]) <;> omega
          · rw [if_pos (decide_eq_true k)]
            split_ifs <;> (try simp only [List.length_cons]) <;> omega
        · rw [if_neg (by simpa using q)]
          split_ifs <;> (try simp only [List.length_cons]) <;> omega
    rw [List.length_cons, Nat.succ_mul]
    have := two G.vis
    omega

open Classical in
/-- A layer of the cell that has a contact at every solved pair. -/
theorem some_kept {D miss : ℕ} (h : G.Ok t) (hD : G.Dense D miss) {c : ι} (hc : c ∈ G.vis) (S : List (ℤ × ℤ)) (hS : S.length ≤ D + 1) (H : ∀ s ∈ S, 0 ≤ s.1 ∧ s.1 < G.b ∧ G.Win s.1 s.2) :
    ∃ c' ∈ G.vis, G.cell c' = G.cell c ∧ ∀ s ∈ S, G.In c' s.1 s.2 → ∃ p, G.Contact c' s.1 s.2 p := by
  by_contra k
  have a := few_lost h hD hc S H
  have b := hD.many c hc
  have e : (G.vis.filter fun c' => G.cell c' = G.cell c ∧ ¬∀ s ∈ S, G.In c' s.1 s.2 → ∃ p, G.Contact c' s.1 s.2 p) = G.vis.filter fun c' => G.cell c' = G.cell c := by
    refine List.filter_congr fun c' hc' => ?_
    by_cases q : G.cell c' = G.cell c
    · have : ¬∀ s ∈ S, G.In c' s.1 s.2 → ∃ p, G.Contact c' s.1 s.2 p := fun f => k ⟨c', hc', q, f⟩
      simp only [q, this, not_false_eq_true, and_self]
    · simp only [q, false_and]
  rw [e] at a
  have := Nat.mul_le_mul_right miss hS
  omega

end RangeLIS.Curve.High
