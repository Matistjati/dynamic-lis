import RangeLIS.Curve.ESelPTrees
import RangeLIS.Curve.ESelPEnds
import RangeLIS.CubeOuter.CutTails

/-!
# E2: the question

**Paper:** `lem:pick`.

* **`part_spec`**: one part, on both trees, with the scores of now.
* `parts_spec`: all parts between the sorted boundaries; `enum_spec`: "For `r ≤ D` use direct enumeration".
* **`selAsk`**: the question, `≲ 1 + min(D, r)`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Rates

open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.BelowHalf.Ord (PMat Best Win offer)
open RangeLIS.BelowHalf.Sel (Tree Src Frame Half IsBest within loOf half_ask movedCost)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {g : Geo} {h : ℤ → ℤ} {A C A₀ C₀ : Mat} {R : Legs} {n κ ℓ : ℕ} {m x j a b e f : ℤ}

/-! ### One part -/

theorem largest_of_best {A : PMat} {x : ℤ} {o : Option ℤ} (h : IsBest A x o) : Largest (A.ok x) (A.val x) o := by
  rcases o with _ | v
  · exact h
  · obtain ⟨z, ⟨h1, h2⟩, h3⟩ := h
    exact ⟨⟨z, h1, h3⟩, fun p hp => h3 ▸ h2 p hp⟩

theorem Largest.flip {E : ℤ → Prop} {f : ℤ → ℤ} {o : Option ℤ} (h : Largest E f o) : Largest (fun k => E (-k)) (fun k => f (-k)) o := by
  rcases o with _ | v
  · exact fun p => h (-p)
  · obtain ⟨⟨p, h1, h2⟩, h3⟩ := h
    exact ⟨⟨-p, by simpa using h1, by simpa using h2⟩, fun q hq => h3 (-q) hq⟩

/-- The pivots of `a … b` that are eligible for `(x, j)`. -/
def Elig (g : Geo) (h : ℤ → ℤ) (x j a b k : ℤ) : Prop := (a ≤ k ∧ k ≤ b) ∧ (1 ≤ k ∧ k ≤ g.r) ∧ x ≤ h k ∧ h k ≤ j

/-- **One part**: "read its current value and compare these values".  `A₀`, `C₀` are the scores of the last build. -/
theorem part_spec {s : Selector} (G : g.Ok h) (H₀ : Scores g h A₀ C₀ ℓ) (H : Scores g h A C ℓ) (hn : Room g n) (hB : Built g h A₀ C₀ n s.m s.low s.up) (hR : R.Reads g h A C κ)
    (x1 : g.x0 ≤ x) (x2 : x ≤ g.x1) (j1 : g.z0 ≤ j) (j2 : j ≤ g.z1)
    (hs : ∀ k, a ≤ k → k ≤ b → ((legA g h A₀).ok x k → A x k = A₀ x k + e) ∧ ((legC g h C₀).ok k j → C k j = C₀ k j + f)) :
    Largest (Elig g h x j a b) (fun k => A x k + C k j) (partT R g s x j a b).val ∧ (partT R g s x j a b).cost ≤ 2 * (1 + movedCost n (rc n κ)) := by
  obtain ⟨⟨⟨m0, m1⟩, m2⟩, hl, hu⟩ := hB
  have hm : Cut g h s.m := ⟨⟨m0, m1⟩, m2⟩
  have gz := G.Z; have gx := G.X
  have low : Largest (fun k => (a ≤ k ∧ k ≤ b) ∧ (1 ≤ k ∧ k ≤ s.m) ∧ x ≤ h k) (fun k => A x k + C k j) (bestO (lowSrc R g s.m) (lowFrame g s.m) s.low x j a b).val ∧
      (bestO (lowSrc R g s.m) (lowFrame g s.m) s.low x j a b).cost ≤ 1 + movedCost n (rc n κ) := by
    rcases hl with ⟨e1, e2⟩ | ⟨T, e1, e2, hT⟩
    · rw [e1]; exact ⟨fun k hk => by have := hk.2.1; omega, by simp [bestO]⟩
    · rw [e1]
      obtain ⟨u, v⟩ := half_ask (low_half G hm H₀) (low_half G hm H) (low_fits G hn e2 m1) hT (low_reads G hm hn.r hR) (i := x) (x := j) (a := a) (b := b) (e := e) (f := f) x1 x2 j2
        (fun k k1 k2 o => (hs k k1 k2).1 ⟨o.1, ⟨o.2.1.1, o.2.1.2.trans m1⟩, of_decide_eq_true o.2.2⟩)
        (fun k k1 k2 o => (hs k k1 k2).2 ⟨⟨o.1.1, o.1.2.trans m1⟩, o.2, by have := (m2 k o.1.1 (o.1.2.trans m1)).1 o.1.2; omega⟩)
      refine ⟨(largest_of_best u).congr fun k => ?_, by simp only [bestO, Steps.cost_bind, Steps.cost_tick]; omega⟩
      simp only [within, PMat.only, offer, lowF, lowM, lowE, decide_eq_true_eq, true_and]
      constructor
      · rintro ⟨k1, ⟨-, k2, k3⟩, -⟩; exact ⟨k1, k2, k3⟩
      · rintro ⟨k1, k2, k3⟩; exact ⟨k1, ⟨⟨x1, x2⟩, k2, k3⟩, k2, j1, j2⟩
  have up : Largest (fun k => (a ≤ k ∧ k ≤ b) ∧ (s.m + 1 ≤ k ∧ k ≤ g.r) ∧ h k ≤ j) (fun k => A x k + C k j) (bestO (upSrc R g s.m) (upFrame g s.m) s.up (-j) (-x) (-b) (-a)).val ∧
      (bestO (upSrc R g s.m) (upFrame g s.m) s.up (-j) (-x) (-b) (-a)).cost ≤ 1 + movedCost n (rc n κ) := by
    rcases hu with ⟨e1, e2⟩ | ⟨T, e1, e2, hT⟩
    · rw [e1]; exact ⟨fun k hk => by have := hk.2.1; omega, by simp [bestO]⟩
    · rw [e1]
      obtain ⟨u, v⟩ := half_ask (up_half G hm H₀) (up_half G hm H) (up_fits G hn e2 m0) hT (up_reads G hm hn.r hR) (i := -j) (x := -x) (a := -b) (b := -a) (e := f) (f := e)
        (show -g.z1 ≤ -j by omega) (show -j ≤ -g.z0 by omega) (show -x ≤ -g.x0 by omega)
        (fun k k1 k2 o => by
          simp only [upF, upE, decide_eq_true_eq] at o ⊢
          exact (hs (-k) (by omega) (by omega)).2 (by simp only [neg_neg] at o ⊢; exact ⟨⟨by omega, by omega⟩, ⟨j1, j2⟩, o.2.2⟩) |> fun q => by rw [neg_neg]; exact q)
        (fun k k1 k2 o => by
          simp only [upM] at o ⊢
          have := (m2 (-k) (by omega) (by omega)).2.mt (by omega)
          have q := (hs (-k) (by omega) (by omega)).1 ⟨⟨x1, x2⟩, ⟨by omega, by omega⟩, by omega⟩
          rw [neg_neg]; exact q)
      refine ⟨?_, by simp only [bestO, Steps.cost_bind, Steps.cost_tick]; omega⟩
      have w := (largest_of_best u).flip
      have ev : (fun k => (within (offer (upF g h C s.m) (upM g A s.m) (-j)) (-b) (-a)).val (-x) (-k)) = fun k => A x k + C k j := by
        funext k; simp only [within, PMat.only, offer, upF, upM, neg_neg]; ring
      rw [ev] at w
      refine w.congr fun k => ?_
      simp only [within, PMat.only, offer, upF, upM, upE, decide_eq_true_eq, true_and, neg_neg]
      constructor
      · rintro ⟨k1, ⟨-, k2, k3⟩, -⟩; exact ⟨by omega, by omega, k3⟩
      · rintro ⟨k1, k2, k3⟩; exact ⟨by omega, ⟨by omega, by omega, k3⟩, by omega, by omega⟩
  simp only [partT, Steps.val_bind, Steps.cost_bind, Steps.val_pure, Steps.cost_pure]
  refine ⟨(low.1.max up.1).congr fun k => ?_, by have := low.2; have := up.2; omega⟩
  unfold Elig
  constructor
  · rintro (⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩)
    · have := (m2 k k2.1 (k2.2.trans m1)).1 k2.2
      exact ⟨k1, ⟨k2.1, k2.2.trans m1⟩, k3, by omega⟩
    · have := (m2 k (by omega) k2.2).2.mt (by omega)
      exact ⟨k1, ⟨by omega, k2.2⟩, by omega, k3⟩
  · rintro ⟨k1, k2, k3, k4⟩
    rcases le_or_gt k s.m with c | c
    · exact Or.inl ⟨k1, ⟨k2.1, c⟩, k3⟩
    · exact Or.inr ⟨k1, ⟨by omega, k2.2⟩, k4⟩

/-! ### All parts -/

/-- The parts between the boundaries `L`, from `a` on; `cs` are all boundaries. -/
theorem parts_spec {s : Selector} {v : ℤ → ℤ} {K : ℕ} (cs : List ℤ)
    (hp : ∀ a b, 1 ≤ a → b ≤ g.r → (∀ c ∈ cs, c ≤ a ∨ b < c) → Largest (Elig g h x j a b) v (partT R g s x j a b).val ∧ (partT R g s x j a b).cost ≤ K) :
    ∀ (L : List ℤ) (a : ℤ), 1 ≤ a → L.Pairwise (· ≤ ·) → (∀ c ∈ cs, c ≤ a ∨ g.r < c ∨ c ∈ L) →
      Largest (Elig g h x j a g.r) v (partsT R g s x j a L).val ∧ (partsT R g s x j a L).cost ≤ (K + 1) * (L.length + 1)
  | [], a, ha, _, hc => by
    obtain ⟨u, w⟩ := hp a g.r ha le_rfl fun c hc' => by simpa using hc c hc'
    simp only [partsT, Steps.val_bind, Steps.cost_bind, Steps.cost_tick, List.length_nil]
    exact ⟨u, by omega⟩
  | b :: L, a, ha, hL, hc => by
    obtain ⟨l1, l2⟩ := List.pairwise_cons.1 hL
    simp only [partsT, Steps.val_bind, Steps.cost_bind, Steps.cost_tick, Steps.val_ite, Steps.cost_ite, List.length_cons]
    rw [Nat.mul_succ]
    split_ifs with c
    · obtain ⟨u, w⟩ := hp a (b - 1) ha (by omega) fun d hd => by
        rcases hc d hd with h1 | h1 | h1
        · exact Or.inl h1
        · right; omega
        · rcases List.mem_cons.1 h1 with rfl | h1
          · right; omega
          · right; have := l1 d h1; omega
      obtain ⟨u', w'⟩ := parts_spec cs hp L b (by omega) l2 fun d hd => by
        rcases hc d hd with h1 | h1 | h1
        · left; omega
        · exact Or.inr (Or.inl h1)
        · rcases List.mem_cons.1 h1 with rfl | h1
          · exact Or.inl le_rfl
          · exact Or.inr (Or.inr h1)
      simp only [Steps.val_bind, Steps.cost_bind, Steps.val_pure, Steps.cost_pure]
      refine ⟨(u.max u').congr fun k => ?_, by omega⟩
      unfold Elig
      constructor
      · rintro (⟨k1, k2⟩ | ⟨k1, k2⟩) <;> exact ⟨by omega, k2⟩
      · rintro ⟨k1, k2⟩
        rcases lt_or_ge k b with q | q
        · exact Or.inl ⟨by omega, k2⟩
        · exact Or.inr ⟨by omega, k2⟩
    · obtain ⟨u', w'⟩ := parts_spec cs hp L a ha l2 fun d hd => by
        rcases hc d hd with h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · rcases List.mem_cons.1 h1 with rfl | h1
          · rcases le_or_gt d a with q | q
            · exact Or.inl q
            · right; left; by_contra q'; exact c ⟨q, by omega⟩
          · exact Or.inr (Or.inr h1)
      exact ⟨u', by omega⟩

end RangeLIS.Curve.Rates
