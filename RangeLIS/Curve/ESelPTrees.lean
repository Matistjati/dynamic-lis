import RangeLIS.Curve.ESelPHalf
import RangeLIS.Curve.EProofQuery
import RangeLIS.Curve.ESelDefs

/-!
# E2: the two trees of a layer

**Paper:** `lem:pick`.

* `low_half`, `up_half`: both lists are a `Half` ("all three orders are reversed" in the second one), `low_reads`, `up_reads`: with the readers of the text.
* **`selBuild`**: the build of both trees.
* **`part_spec`**: one part of a question, on both trees, with the scores of now.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Rates

open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.BelowHalf.Ord (PMat Best Win offer)
open RangeLIS.BelowHalf.Sel (Tree Src Frame Half IsBest within loOf half_build half_ask movedCost)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (first last last_iff last_range first_congr first_cost_le last_cost_le Cheap Up Down)

variable {g : Geo} {h : ℤ → ℤ} {A C A₀ C₀ : Mat} {R : Legs} {n κ ℓ : ℕ} {m x j a b e f : ℤ}

/-! ### The lists -/

def lowE (h : ℤ → ℤ) : ℤ → ℤ → Bool := fun x k => decide (x ≤ h k)
def lowF (g : Geo) (h : ℤ → ℤ) (A : Mat) (m : ℤ) : PMat := ⟨fun x k => (g.x0 ≤ x ∧ x ≤ g.x1) ∧ (1 ≤ k ∧ k ≤ m) ∧ lowE h x k = true, A⟩
def lowM (g : Geo) (C : Mat) (m : ℤ) : PMat := ⟨fun k j => (1 ≤ k ∧ k ≤ m) ∧ g.z0 ≤ j ∧ j ≤ g.z1, C⟩

def upE (h : ℤ → ℤ) : ℤ → ℤ → Bool := fun i k => decide (h (-k) ≤ -i)
def upF (g : Geo) (h : ℤ → ℤ) (C : Mat) (m : ℤ) : PMat := ⟨fun i k => (-g.z1 ≤ i ∧ i ≤ -g.z0) ∧ (-g.r ≤ k ∧ k ≤ -(m + 1)) ∧ upE h i k = true, fun i k => C (-k) (-i)⟩
def upM (g : Geo) (A : Mat) (m : ℤ) : PMat := ⟨fun k i => (-g.r ≤ k ∧ k ≤ -(m + 1)) ∧ -g.x1 ≤ i ∧ i ≤ -g.x0, fun k i => A (-i) (-k)⟩

/-- "Split into the following two lists": `m` is the number of pivots below `μ`. -/
def Cut (g : Geo) (h : ℤ → ℤ) (m : ℤ) : Prop := (0 ≤ m ∧ m ≤ g.r) ∧ ∀ k, 1 ≤ k → k ≤ g.r → (k ≤ m ↔ h k < g.mu)

theorem Geo.Ok.le (G : g.Ok h) {k k' : ℤ} (h1 : 1 ≤ k) (h2 : k ≤ k') (h3 : k' ≤ g.r) : h k ≤ h k' := by
  rcases h2.eq_or_lt with rfl | h2
  · exact le_rfl
  · exact (G.up k k' h1 h2 h3).le

theorem low_half (G : g.Ok h) (hm : Cut g h m) (H : Scores g h A C ℓ) : Half (lowFrame g m) g.z0 (lowE h) (lowF g h A m) (lowM g C m) ℓ := by
  obtain ⟨⟨m0, m1⟩, m2⟩ := hm
  have gz := G.Z; have gx := G.X
  have okC : ∀ k j, (1 ≤ k ∧ k ≤ m) ∧ g.z0 ≤ j ∧ j ≤ g.z1 → (legC g h C).ok k j := fun k j ⟨a, b⟩ => ⟨⟨a.1, a.2.trans m1⟩, b, by have := (m2 k a.1 (a.2.trans m1)).1 a.2; omega⟩
  refine ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun x z w h1 h2 h3 h4 => ?_, fun x x' z h1 h2 => ?_, fun x t k l h1 h2 h3 h4 => ?_, fun k l i t h1 h2 h3 h4 => ?_, fun k j o => H.lenC k j (okC k j o), gz.2⟩
  · simp only [lowE, decide_eq_true_eq, lowFrame] at *; exact h4.trans (G.le h1 h2 (h3.trans m1))
  · simp only [lowE, decide_eq_true_eq] at *; exact h1.trans h2
  · simp only [lowF, lowE, decide_eq_true_eq] at h3 h4 ⊢
    obtain ⟨⟨a1, a2⟩, a3⟩ := H.incA h1 h2 (show (legA g h A).ok x l from ⟨h3.1, ⟨by omega, by omega⟩, h3.2.2⟩) (show (legA g h A).ok t k from ⟨h4.1, ⟨by omega, by omega⟩, h4.2.2⟩)
    exact ⟨⟨⟨a1.1, by omega, a1.2.2⟩, a2.1, by omega, a2.2.2⟩, a3⟩
  · exact ⟨⟨⟨h3.1, h4.2⟩, h4.1, h3.2⟩, (H.incC h1 h2 (okC _ _ h3) (okC _ _ h4)).2⟩

theorem up_half (G : g.Ok h) (hm : Cut g h m) (H : Scores g h A C ℓ) : Half (upFrame g m) (-g.x1) (upE h) (upF g h C m) (upM g A m) ℓ := by
  obtain ⟨⟨m0, m1⟩, m2⟩ := hm
  have gz := G.Z; have gx := G.X
  have okA : ∀ k i, (-g.r ≤ k ∧ k ≤ -(m + 1)) ∧ -g.x1 ≤ i ∧ i ≤ -g.x0 → (legA g h A).ok (-i) (-k) := fun k i ⟨a, b⟩ =>
    ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by have := (m2 (-k) (by omega) (by omega)).2.mt (by omega); omega⟩
  refine ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun i z w h1 h2 h3 h4 => ?_, fun i i' z h1 h2 => ?_, fun i t k l h1 h2 h3 h4 => ?_, fun k l i t h1 h2 h3 h4 => ?_, fun k i o => H.lenA _ _ (okA k i o),
    show -g.x1 ≤ -g.x0 by omega⟩
  · simp only [upE, decide_eq_true_eq, upFrame] at *; exact (G.le (k := -w) (k' := -z) (by omega) (by omega) (by omega)).trans h4
  · simp only [upE, decide_eq_true_eq] at *; omega
  · simp only [upF, upE, decide_eq_true_eq] at h3 h4 ⊢
    obtain ⟨⟨a1, a2⟩, a3⟩ := H.incC (show -l ≤ -k by omega) (show -t ≤ -i by omega) (show (legC g h C).ok (-l) (-i) from ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, h3.2.2⟩)
      (show (legC g h C).ok (-k) (-t) from ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, h4.2.2⟩)
    exact ⟨⟨⟨h3.1, h4.2.1, a2.2.2⟩, h4.1, h3.2.1, a1.2.2⟩, by simp only [legC] at a3; omega⟩
  · refine ⟨⟨⟨h3.1, h4.2⟩, h4.1, h3.2⟩, ?_⟩
    have := (H.incA (show -t ≤ -i by omega) (show -l ≤ -k by omega) (okA k t h3) (okA l i h4)).2
    simp only [upM, legA] at this ⊢; omega

/-! ### The readers -/

/-- One reading, with the search for the first pivot. -/
def rc (n κ : ℕ) : ℕ := κ + (lg n * (κ + 1) + 1)

theorem low_reads (G : g.Ok h) (hm : Cut g h m) (hr : g.r ≤ n) (H : R.Reads g h A C κ) : (lowSrc R g m).Reads (rc n κ) (lowFrame g m) (lowF g h A m) (lowM g C m) (loOf (lowFrame g m) (lowE h)) fun _ => g.z0 := by
  obtain ⟨⟨m0, m1⟩, m2⟩ := hm
  have gz := G.Z
  unfold rc
  refine ⟨fun x k o => ?_, fun k j o => ?_, fun x x1 x2 => ⟨?_, ?_⟩, fun _ _ _ => ⟨rfl, Nat.zero_le _⟩⟩
  · obtain ⟨u, v⟩ := H.A x k ⟨o.1, ⟨o.2.1.1, o.2.1.2.trans m1⟩, of_decide_eq_true o.2.2⟩
    exact ⟨u, by show (R.A x k).cost ≤ _; omega⟩
  · obtain ⟨u, v⟩ := H.C k j ⟨⟨o.1.1, o.1.2.trans m1⟩, o.2, by have := (m2 k o.1.1 (o.1.2.trans m1)).1 o.1.2; have := o.2.1; omega⟩
    exact ⟨u, by show (R.C k j).cost ≤ _; omega⟩
  · have e : ∀ k, 1 ≤ k → k ≤ m → (do let t ← R.h k; return decide (x ≤ t) : Steps Bool).val = (return lowE h x k : Steps Bool).val := fun k k1 k2 => by
      simp only [Steps.val_bind, Steps.val_pure, (H.ht k k1 (k2.trans m1)).1, lowE]
    refine first_congr (fun k l k1 kl l2 hk => ?_) e
    rw [e k k1 (kl.trans l2)] at hk; rw [e l (k1.trans kl) l2]
    simp only [Steps.val_pure, lowE, decide_eq_true_eq] at hk ⊢
    exact hk.trans (G.le k1 kl (l2.trans m1))
  · refine (first_cost_le (N := n) (κ := κ) (by omega) fun k k1 k2 => ?_).trans (Nat.le_add_left _ _)
    simp only [Steps.cost_bind, Steps.cost_pure, Nat.add_zero]; exact (H.ht k k1 (k2.trans m1)).2

theorem up_reads (G : g.Ok h) (hm : Cut g h m) (hr : g.r ≤ n) (H : R.Reads g h A C κ) : (upSrc R g m).Reads (rc n κ) (upFrame g m) (upF g h C m) (upM g A m) (loOf (upFrame g m) (upE h)) fun _ => -g.x1 := by
  obtain ⟨⟨m0, m1⟩, m2⟩ := hm
  have gz := G.Z; have gx := G.X
  unfold rc
  refine ⟨fun i k o => ?_, fun k i o => ?_, fun i i1 i2 => ⟨?_, ?_⟩, fun _ _ _ => ⟨rfl, Nat.zero_le _⟩⟩
  · simp only [upF, upE, decide_eq_true_eq] at o
    obtain ⟨u, v⟩ := H.C (-k) (-i) ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, o.2.2⟩
    exact ⟨u, by show (R.C (-k) (-i)).cost ≤ _; omega⟩
  · simp only [upM] at o
    obtain ⟨u, v⟩ := H.A (-i) (-k) ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by have := (m2 (-k) (by omega) (by omega)).2.mt (by omega); omega⟩
    exact ⟨u, by show (R.A (-i) (-k)).cost ≤ _; omega⟩
  · have e : ∀ k, -g.r ≤ k → k ≤ -(m + 1) → (do let t ← R.h (-k); return decide (t ≤ -i) : Steps Bool).val = (return upE h i k : Steps Bool).val := fun k k1 k2 => by
      simp only [Steps.val_bind, Steps.val_pure, (H.ht (-k) (by omega) (by omega)).1, upE]
    refine first_congr (fun k l k1 kl l2 hk => ?_) e
    rw [e k k1 (kl.trans l2)] at hk; rw [e l (k1.trans kl) l2]
    simp only [Steps.val_pure, upE, decide_eq_true_eq] at hk ⊢
    exact (G.le (k := -l) (k' := -k) (by omega) (by omega) (by omega)).trans hk
  · refine (first_cost_le (N := n) (κ := κ) (by omega) fun k k1 k2 => ?_).trans (Nat.le_add_left _ _)
    simp only [Steps.cost_bind, Steps.cost_pure, Nat.add_zero]; exact (H.ht (-k) (by omega) (by omega)).2

/-! ### The build -/

/-- The sizes of a layer. -/
structure Room (g : Geo) (n : ℕ) : Prop where
  X : g.x1 - g.x0 ≤ n
  Z : g.z1 - g.z0 ≤ n
  r : g.r ≤ n

/-- Both trees are right for the scores `A`, `C`. -/
structure Built (g : Geo) (h : ℤ → ℤ) (A C : Mat) (n : ℕ) (m : ℤ) (p q : Option Tree) : Prop where
  cut : Cut g h m
  low : (p = none ∧ m < 1) ∨ ∃ T, p = some T ∧ 1 ≤ m ∧ Half.Tree (lowFrame g m) g.z0 (lowE h) (lowF g h A m) (lowM g C m) n T
  up : (q = none ∧ g.r < m + 1) ∨ ∃ T, q = some T ∧ m + 1 ≤ g.r ∧ Half.Tree (upFrame g m) (-g.x1) (upE h) (upF g h C m) (upM g A m) n T

theorem low_fits (G : g.Ok h) (hR : Room g n) (h1 : 1 ≤ m) (h2 : m ≤ g.r) : Half.Fits (lowFrame g m) g.z0 n := by
  have := hR.X; have := hR.Z; have := hR.r
  exact ⟨by simp only [lowFrame]; omega, h1, by simp only [lowFrame]; omega, by simp only [lowFrame]; omega⟩

theorem up_fits (G : g.Ok h) (hR : Room g n) (h1 : m + 1 ≤ g.r) (h2 : 0 ≤ m) : Half.Fits (upFrame g m) (-g.x1) n := by
  have := hR.X; have := hR.Z; have := hR.r
  exact ⟨by simp only [upFrame]; omega, by simp only [upFrame]; omega, by simp only [upFrame]; omega, by simp only [upFrame]; omega⟩

/-- **The build**, `≲ 1 + r + ℓ`. -/
def selBuild : {P : Price // ∀ (n κ D ℓ : ℕ) (g : Geo) (h : ℤ → ℤ) (A C : Mat) (R : Legs), g.Ok h → Scores g h A C ℓ → R.Reads g h A C κ → Room g n →
    (buildT D R g).cost ≤ P.unit n κ * (1 + g.r.toNat + ℓ) ∧ (¬ g.r ≤ D → let s := (buildT D R g).val; Built g h A C n s.m s.low s.up ∧ s.log = [] ∧ s.k = 0)} := by
  obtain ⟨Q, hQ⟩ := half_build
  obtain ⟨P, hP⟩ : Cheap fun n κ => 2 * Q.unit n (κ + (lg n * (κ + 1) + 1)) + (lg n * (κ + 1) + 1) + 3 := by cheap
  have hP' : ∀ n κ, 2 * Q.unit n (rc n κ) + (lg n * (κ + 1) + 1) + 3 ≤ P.unit n κ := hP
  refine ⟨P, fun n κ D ℓ g h A C R G H hR hn => ?_⟩
  have hP'' := hP' n κ
  have pos : 1 ≤ 1 + g.r.toNat + ℓ := by omega
  have big := Nat.mul_le_mul_right (1 + g.r.toNat + ℓ) hP''
  unfold buildT
  simp only [Steps.val_bind, Steps.cost_bind, Steps.cost_tick, Steps.val_ite, Steps.cost_ite]
  by_cases c : g.r ≤ D
  · simp only [if_pos c, Steps.cost_pure]; exact ⟨by nlinarith, fun hc => absurd c hc⟩
  simp only [if_neg c]
  have hd : Down 1 g.r fun k => do let t ← R.h k; return decide (t < g.mu) := fun k l k1 kl l2 hl => by
    simp only [Steps.val_bind, Steps.val_pure, decide_eq_true_eq, (hR.ht l (by omega) l2).1, (hR.ht k k1 (by omega)).1] at hl ⊢
    exact (G.le k1 kl l2).trans_lt hl
  have lc := last_cost_le (N := n) (κ := κ) (lo := 1) (hi := g.r) (p := fun k => do let t ← R.h k; return decide (t < g.mu)) (by have := hn.r; omega) fun k k1 k2 => by
    simpa using (hR.ht k k1 k2).2
  have lr := last_range (fun k => do let t ← R.h k; return decide (t < g.mu)) (show (1 : ℤ) ≤ g.r + 1 by omega)
  have li := fun k (k1 : (1 : ℤ) ≤ k) (k2 : k ≤ g.r) => last_iff hd k1 k2
  simp only [Steps.val_bind, Steps.val_pure, decide_eq_true_eq] at li
  generalize (last 1 g.r fun k => do let t ← R.h k; return decide (t < g.mu)) = m at *
  have hm : Cut g h m.val := ⟨by omega, fun k k1 k2 => by rw [← li k k1 k2, (hR.ht k k1 k2).1]⟩
  have low : (lowT R g m.val).cost ≤ 1 + Q.unit n (rc n κ) * (1 + g.r.toNat + ℓ) ∧ (((lowT R g m.val).val = none ∧ m.val < 1) ∨
      ∃ T, (lowT R g m.val).val = some T ∧ 1 ≤ m.val ∧ Half.Tree (lowFrame g m.val) g.z0 (lowE h) (lowF g h A m.val) (lowM g C m.val) n T) := by
    unfold lowT
    simp only [Steps.val_bind, Steps.cost_bind, Steps.cost_tick, Steps.val_ite, Steps.cost_ite]
    split_ifs with c1
    · obtain ⟨t1, t2⟩ := hQ n (rc n κ) _ _ _ _ _ _ ℓ (low_half G hm H) (low_fits G hn c1 (by omega)) (low_reads G hm hn.r hR)
      refine ⟨?_, Or.inr ⟨_, rfl, c1, t1⟩⟩
      have : Q.unit n (rc n κ) * (1 + ((lowFrame g m.val).s1 - (lowFrame g m.val).s0).toNat + ℓ) ≤ Q.unit n (rc n κ) * (1 + g.r.toNat + ℓ) :=
        Nat.mul_le_mul_left _ (by simp only [lowFrame]; omega)
      simp only [Steps.cost_bind, Steps.cost_pure, Nat.add_zero] at t2 ⊢
      exact Nat.add_le_add_left (t2.trans this) 1
    · exact ⟨by simp, Or.inl ⟨rfl, by omega⟩⟩
  have up : (upT R g m.val).cost ≤ 1 + Q.unit n (rc n κ) * (1 + g.r.toNat + ℓ) ∧ (((upT R g m.val).val = none ∧ g.r < m.val + 1) ∨
      ∃ T, (upT R g m.val).val = some T ∧ m.val + 1 ≤ g.r ∧ Half.Tree (upFrame g m.val) (-g.x1) (upE h) (upF g h C m.val) (upM g A m.val) n T) := by
    unfold upT
    simp only [Steps.val_bind, Steps.cost_bind, Steps.cost_tick, Steps.val_ite, Steps.cost_ite]
    split_ifs with c1
    · obtain ⟨t1, t2⟩ := hQ n (rc n κ) _ _ _ _ _ _ ℓ (up_half G hm H) (up_fits G hn c1 (by omega)) (up_reads G hm hn.r hR)
      refine ⟨?_, Or.inr ⟨_, rfl, c1, t1⟩⟩
      have : Q.unit n (rc n κ) * (1 + ((upFrame g m.val).s1 - (upFrame g m.val).s0).toNat + ℓ) ≤ Q.unit n (rc n κ) * (1 + g.r.toNat + ℓ) :=
        Nat.mul_le_mul_left _ (by simp only [upFrame]; omega)
      simp only [Steps.cost_bind, Steps.cost_pure, Nat.add_zero] at t2 ⊢
      exact Nat.add_le_add_left (t2.trans this) 1
    · exact ⟨by simp, Or.inl ⟨rfl, by omega⟩⟩
  simp only [Steps.val_pure, Steps.cost_pure]
  refine ⟨?_, fun _ => ⟨⟨hm, low.2, up.2⟩, by trivial, by trivial⟩⟩
  have a1 := low.1; have a2 := up.1
  have a3 := Nat.le_mul_of_pos_right (lg n * (κ + 1) + 1 + 3) pos
  nlinarith

end RangeLIS.Curve.Rates
