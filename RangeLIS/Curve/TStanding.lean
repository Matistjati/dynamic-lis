import RangeLIS.Curve.TBack
import RangeLIS.Curve.TEdge

/-!
# T2: the layers of a high cell from its four ends

**Paper:** `lem:adoptions`, `lem:edges`.

* `OneStep.cut`, `Masks.cut`, `Path.cut`, `Screen.Good.cut`: a smaller rectangle ("Restrict to pivots below or at the terminal").
* `Standing.start_good`, `Standing.end_good`: every layer of `Standing`, seen from a fixed start or (turned) from a fixed terminal, is an `Edge.Good`.
* `Standing.start_gets`, `Standing.end_gets`: "By coverage more than half the layers give exactly …": where the layer has a contact, its restricted maximum is the raw score.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Mat Shape Rising)
open DynLIS.CubeOuter (Price lg)

/-! ### A smaller rectangle -/

section cut
variable {r₀ r₁ c₀ c₁ a b c d : ℤ} (i1 : r₀ ≤ a) (i2 : b ≤ r₁) (i3 : c₀ ≤ c) (i4 : d ≤ c₁)
include i1 i2 i3 i4

theorem feas_cut {p j : ℤ} (h : (full a b c d).Feas p j) : (full r₀ r₁ c₀ c₁).Feas p j := feas_full.2 (by have := feas_full.1 h; omega)

theorem OneStep.cut {M M' : Mat} (h : OneStep (full r₀ r₁ c₀ c₁) M M') : OneStep (full a b c d) M M' := by
  obtain ⟨A, hA, e, he, h⟩ := h.cases
  have es : BelowHalf.Dual.sign (decide (e = 1)) = e := by rcases he with rfl | rfl <;> decide
  refine .of (A := fun p j => (full a b c d).Feas p j ∧ A p j) (fun s t j k z x h1 h2 h3 h4 h5 h6 => ⟨feas_full.2 ?_, hA _ _ _ _ _ _ h1.2 h2.2 h3 h4 h5 h6⟩) (fun p j a => a.1) (decide (e = 1)) fun p j f => ?_
  · have a1 := feas_full.1 h1.1
    have a2 := feas_full.1 h2.1
    omega
  · have := h p j (feas_cut i1 i2 i3 i4 f)
    rw [es]
    exact ⟨fun a => this.1 a.2, fun a => this.2 fun c => a ⟨f, c⟩⟩

theorem Masks.cut {k : ℕ} {D : Mat} (h : Masks (full r₀ r₁ c₀ c₁) k D) : Masks (full a b c d) k D := by
  induction h with
  | zero h => exact .zero fun p j f => h p j (feas_cut i1 i2 i3 i4 f)
  | step _ s ih => exact .step ih (s.cut i1 i2 i3 i4)

theorem rising_cut {M : Mat} (h : Rising (full r₀ r₁ c₀ c₁) M) : Rising (full a b c d) M :=
  rising_full.2 fun u v x y h1 h2 h3 h4 h5 h6 => rising_full.1 h u v x y (by omega) h2 (by omega) (by omega) h5 (by omega)

theorem Path.cut {k : ℕ} {M M' : Mat} (h : Path (full r₀ r₁ c₀ c₁) k M M') : Path (full a b c d) k M M' := by
  induction h with
  | refl h => exact .refl (rising_cut i1 i2 i3 i4 h)
  | step _ s r ih => exact .step ih (s.cut i1 i2 i3 i4) (rising_cut i1 i2 i3 i4 r)

/-- Fewer rows and columns, greater prices. -/
theorem Screen.Good.cut {Q : Screen} {D : Mat} {κ κ' φ ρ ρ' : ℕ} (h : Q.Good (full r₀ r₁ c₀ c₁) D κ φ ρ) (hκ : κ ≤ κ') (hρ : ρ ≤ ρ') : Q.Good (full a b c d) D κ' φ ρ' := by
  constructor
  · intro L hL ho
    obtain ⟨a1, a2⟩ := h.points L (fun x hx => feas_cut i1 i2 i3 i4 (hL x hx)) ho
    exact ⟨a1, a2.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hκ) hρ)⟩
  · intro L hL ho
    obtain ⟨a1, a2, a3⟩ := h.test L (fun b hb => ⟨(hL b hb).1, fun p j hp => feas_cut i1 i2 i3 i4 ((hL b hb).2 p j hp)⟩) ho
    exact ⟨a1, a2, a3.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hκ) hρ)⟩

end cut

/-- (10) for two dates in order. -/
theorem AcrossGood.at {P₁ : Price} (h₁ : AcrossGood P₁) {n κ φ Pa H now : ℕ} {r₀ r₁ c₀ c₁ : ℤ} {E : Adopted} {M : ℕ → Mat} {ev at_ : ℕ → ℕ} (hr : r₀ ≤ r₁ ∧ r₁ - r₀ ≤ n) (hc : c₀ ≤ c₁ ∧ c₁ - c₀ ≤ n)
    (h : E.Good (full r₀ r₁ c₀ c₁) M ev at_ now κ φ Pa H) {v s : ℕ} (hv : at_ 0 ≤ v) (hvs : v ≤ s) (hs : s ≤ now) :
    (E.screen v s).Good (full r₀ r₁ c₀ c₁) (fun p j => M s p j - M v p j) (P₁.unit n κ) ((φ + 2) * evs ev v s) (P₁.unit n κ * (Pa + evs ev v s)) := by
  have := h₁ n κ φ Pa H now r₀ r₁ c₀ c₁ E M ev at_ hr.1 hr.2 hc.1 hc.2 h v s hv (hvs.trans hs) (hv.trans hvs) hs
  rwa [Adopted.between, if_pos hvs, min_eq_left hvs, max_eq_right hvs] at this

/-! ### A layer from its ends -/

variable {z : Box} {E : List StandLayer} {T : ℕ → Mat} {A C : StandLayer → ℕ → Mat} {ht : StandLayer → ℤ → ℤ} {ev : ℕ → ℕ} {at_ : StandLayer → ℕ → ℕ} {birth now n κ φ Pa H η : ℕ} {Λ : ℤ}

theorem Standing.ends_in (h : Standing z E T A C ht ev at_ birth now n κ φ Pa H η Λ) (s : Bool) : (z.r₁ ≤ ends z false s ∧ ends z false s ≤ z.r₂) ∧ z.c₁ ≤ ends z true s ∧ ends z true s ≤ z.c₂ := by
  have := h.some
  cases s <;> simp only [ends, Bool.false_eq_true, if_true, if_false] <;> omega

/-- The date of the latest adoption at or before `u`. -/
def lastOf (at_ : StandLayer → ℕ → ℕ) (l : StandLayer) (u : ℕ) : ℕ := at_ l (l.A.find u).val

theorem Standing.last (h : Standing z E T A C ht ev at_ birth now n κ φ Pa H η Λ) {l : StandLayer} (hl : l ∈ E) {u : ℕ} (hu : birth ≤ u) (hu' : u ≤ now) :
    ((l.lastT u).val = lastOf at_ l u ∧ (l.lastT u).cost ≤ 2 * κ) ∧ (birth ≤ lastOf at_ l u ∧ lastOf at_ l u ≤ u) ∧ evs ev (lastOf at_ l u) u ≤ H := by
  obtain ⟨e, a, -⟩ := h.legs l hl
  obtain ⟨f1, f2, f3⟩ := a.find u (e ▸ hu) hu'
  obtain ⟨d1, d2⟩ := a.date _ (f1.trans hu')
  refine ⟨⟨?_, ?_⟩, ⟨e ▸ a.dates.monotone (Nat.zero_le _), f1⟩, a.short _ u f1 f2.le hu'⟩
  · simp only [StandLayer.lastT, val_bind, d1]; rfl
  · simp only [StandLayer.lastT, cost_bind]; omega

/-- **From a fixed start.** -/
theorem Standing.start_good {P₁ : Price} (h₁ : AcrossGood P₁) (h : Standing z E T A C ht ev at_ birth now n κ φ Pa H η Λ) {l : StandLayer} (hl : l ∈ E) (s : Bool) (hr : l.end_ false s ≤ l.p₁) :
    (l.fromStart z s).Good (fun u p => A l u (ends z false s) p) (C l) ev (lastOf at_ l) birth now n (5 * P₁.unit n κ + 2 * κ + 20) (φ + 2) Pa H := by
  obtain ⟨-, z1, z2, z3, z4⟩ := h.some
  obtain ⟨⟨-, x2, x3⟩, x4, x5, x6⟩ := h.axes l hl
  obtain ⟨e, a, c⟩ := h.legs l hl
  obtain ⟨⟨o1, o2⟩, -⟩ := h.ends_in s
  have b1 := (h.bounds l hl s).1
  have x1 : l.p₀ ≤ l.p₁ := b1.trans hr
  have le1 : P₁.unit n κ ≤ 5 * P₁.unit n κ + 2 * κ + 20 := by omega
  refine ⟨⟨⟨hr, by show l.p₁ - l.end_ false s ≤ n; omega, lt_of_le_of_lt (by show l.p₁ - l.end_ false s ≤ l.p₁ - l.p₀; omega) x3⟩, ⟨z2, z4, x5⟩, x6⟩, fun u hu hu' => ?_, a.allow, fun u hu hu' => ?_, fun u hu hu' p p1 p2 => ?_, fun u hu hu' p j f => ?_, fun v t hv hvt ht => ?_, fun v t hv hvt ht => ?_⟩
  · obtain ⟨⟨f1, f2⟩, f3, f4⟩ := h.last hl hu hu'
    exact ⟨⟨f1, f2.trans (by omega)⟩, f3, f4⟩
  · obtain ⟨g1, g2⟩ := h.trees l hl s _ ((h.last hl hu hu').2.1.2.trans hu') _ (Or.inl rfl)
    exact ⟨g1, g2.trans (by omega)⟩
  · obtain ⟨g1, g2⟩ := (h.reads l hl _ ((h.last hl hu hu').2.1.2.trans hu')).1 (ends z false s) p (feas_full.2 ⟨⟨o1, o2⟩, b1.trans p1, p2⟩)
    exact ⟨g1, g2.trans (by omega)⟩
  · obtain ⟨g1, g2⟩ := (h.reads l hl _ ((h.last hl hu hu').2.1.2.trans hu')).2 p j (feas_cut b1 le_rfl le_rfl le_rfl f)
    exact ⟨g1, g2.trans (by omega)⟩
  · refine ⟨((h₁.at ⟨z1, z3⟩ ⟨x1, x2⟩ a (e ▸ hv) hvt ht).cut o1 o2 b1 le_rfl le1 (Nat.mul_le_mul_right _ le1)).congr fun p j f => ?_, ((a.path v t (e ▸ hv) hvt ht).masks.cut o1 o2 b1 le_rfl).congr fun p j f => ?_⟩ <;>
    · obtain ⟨⟨f1, f2⟩, -⟩ := feas_full.1 f
      obtain rfl := le_antisymm f2 f1; rfl
  · exact ⟨(h₁.at ⟨x1, x2⟩ ⟨z2, z4⟩ c (e ▸ hv) hvt ht).cut b1 le_rfl le_rfl le_rfl le1 (Nat.mul_le_mul_right _ le1), (c.path v t (e ▸ hv) hvt ht).cut b1 le_rfl le_rfl le_rfl⟩

/-- **From a fixed terminal**, turned: the pivots `-p`, the starts `-x`. -/
theorem Standing.end_good {P₁ : Price} (h₁ : AcrossGood P₁) (h : Standing z E T A C ht ev at_ birth now n κ φ Pa H η Λ) {l : StandLayer} (hl : l ∈ E) (s : Bool) (hr : l.p₀ ≤ l.end_ true s) :
    (l.fromEnd z s).Good (fun u q => C l u (-q) (ends z true s)) (fun u => back (A l u)) ev (lastOf at_ l) birth now n (5 * P₁.unit n κ + 2 * κ + 20) (φ + 2) Pa H := by
  obtain ⟨-, z1, z2, z3, z4⟩ := h.some
  obtain ⟨⟨-, x2, x3⟩, x4, x5, x6⟩ := h.axes l hl
  obtain ⟨e, a, c⟩ := h.legs l hl
  obtain ⟨-, o1, o2⟩ := h.ends_in s
  have b1 := (h.bounds l hl s).2
  have x1 : l.p₀ ≤ l.p₁ := hr.trans b1
  have le1 : P₁.unit n κ ≤ 5 * P₁.unit n κ + 2 * κ + 20 := by omega
  have le2 : 5 * P₁.unit n κ + 20 ≤ 5 * P₁.unit n κ + 2 * κ + 20 := by omega
  have r1 : -l.p₀ - -l.end_ true s ≤ l.p₁ - l.p₀ := by omega
  have r2 : -z.r₁ - -z.r₂ = z.r₂ - z.r₁ := by ring
  refine ⟨⟨⟨neg_le_neg hr, r1.trans x2, lt_of_le_of_lt r1 x3⟩, ⟨neg_le_neg z1, r2.le.trans z3, lt_of_le_of_lt r2.le x4⟩, x6⟩, fun u hu hu' => ?_, a.allow, fun u hu hu' => ?_, fun u hu hu' p p1 p2 => ?_, fun u hu hu' p j f => ?_, fun v t hv hvt ht => ?_, fun v t hv hvt ht => ?_⟩
  · obtain ⟨⟨f1, f2⟩, f3, f4⟩ := h.last hl hu hu'
    exact ⟨⟨f1, f2.trans (by omega)⟩, f3, f4⟩
  · obtain ⟨g1, g2⟩ := h.trees l hl s _ ((h.last hl hu hu').2.1.2.trans hu') _ (Or.inr rfl)
    exact ⟨g1, g2.trans (by omega)⟩
  · have p1' : -l.end_ true s ≤ p := p1
    have p2' : p ≤ -l.p₀ := p2
    obtain ⟨g1, g2⟩ := (h.reads l hl _ ((h.last hl hu hu').2.1.2.trans hu')).2 (-p) (ends z true s) (feas_full.2 (by omega))
    exact ⟨g1, g2.trans (by omega)⟩
  · have f' : (-l.end_ true s ≤ p ∧ p ≤ -l.p₀) ∧ -z.r₂ ≤ j ∧ j ≤ -z.r₁ := feas_full.1 f
    obtain ⟨g1, g2⟩ := (h.reads l hl _ ((h.last hl hu hu').2.1.2.trans hu')).1 (-j) (-p) (feas_full.2 (by omega))
    exact ⟨g1, g2.trans (by omega)⟩
  · refine ⟨((back_good _ _ _ _ _ _ _ _ _ (h₁.at ⟨x1, x2⟩ ⟨z2, z4⟩ c (e ▸ hv) hvt ht)).cut (neg_le_neg o2) (neg_le_neg o1) (neg_le_neg b1) le_rfl le2 (Nat.mul_le_mul_right _ le1)).congr fun p j f => ?_,
      ((back_masks (c.path v t (e ▸ hv) hvt ht).masks).cut (neg_le_neg o2) (neg_le_neg o1) (neg_le_neg b1) le_rfl).congr fun p j f => ?_⟩ <;>
    · obtain ⟨⟨f1, f2⟩, -⟩ := feas_full.1 f
      obtain rfl := le_antisymm f2 f1
      simp only [back, neg_neg]
  · exact ⟨(back_good _ _ _ _ _ _ _ _ _ (h₁.at ⟨z1, z3⟩ ⟨x1, x2⟩ a (e ▸ hv) hvt ht)).cut (neg_le_neg b1) le_rfl le_rfl le_rfl le2 (Nat.mul_le_mul_right _ le1), (back_path (a.path v t (e ▸ hv) hvt ht)).cut (neg_le_neg b1) le_rfl le_rfl le_rfl⟩

/-! ### The votes -/

/-- The layer has a contact for the pair. -/
def HasContact (T : ℕ → Mat) (A C : StandLayer → ℕ → Mat) (ht : StandLayer → ℤ → ℤ) (l : StandLayer) (s : ℕ) (x j : ℤ) : Prop :=
  ∃ p, (l.p₀ ≤ p ∧ p ≤ l.p₁) ∧ (x ≤ ht l p ∧ ht l p ≤ j) ∧ A l s x p + C l s p j = T s x j

theorem Standing.start_gets (h : Standing z E T A C ht ev at_ birth now n κ φ Pa H η Λ) {l : StandLayer} (hl : l ∈ E) (s : Bool) {u : ℕ} {j : ℤ} (hu : birth ≤ u) (hu' : u ≤ now) (hj : z.c₁ ≤ j ∧ j ≤ z.c₂)
    (hc : HasContact T A C ht l u (ends z false s) j) : (l.fromStart z s).Gets (fun p => A l u (ends z false s) p) (C l u) j (T u (ends z false s) j) := by
  have b1 := (h.bounds l hl s).1
  have has : z.Has (ends z false s) j := ⟨(h.ends_in s).1, hj⟩
  obtain ⟨p, p1, p2, p3⟩ := hc
  refine ⟨⟨p, ⟨(h.first l hl s p p1.1 p1.2).1.1 p2.1, p1.2⟩, p3.symm⟩, ?_⟩
  rintro _ ⟨q, ⟨q1, q2⟩, rfl⟩
  exact (h.offer l hl u _ j q hu hu' has (b1.trans q1) q2).1

theorem Standing.end_gets (h : Standing z E T A C ht ev at_ birth now n κ φ Pa H η Λ) {l : StandLayer} (hl : l ∈ E) (s : Bool) {u : ℕ} {y : ℤ} (hu : birth ≤ u) (hu' : u ≤ now) (hy : z.r₁ ≤ -y ∧ -y ≤ z.r₂)
    (hc : HasContact T A C ht l u (-y) (ends z true s)) : (l.fromEnd z s).Gets (fun q => C l u (-q) (ends z true s)) (back (A l u)) y (T u (-y) (ends z true s)) := by
  have b1 := (h.bounds l hl s).2
  have has : z.Has (-y) (ends z true s) := ⟨hy, (h.ends_in s).2⟩
  obtain ⟨p, p1, p2, p3⟩ := hc
  refine ⟨⟨-p, ⟨neg_le_neg ((h.first l hl s p p1.1 p1.2).2.1 p2.2), neg_le_neg p1.1⟩, ?_⟩, ?_⟩
  · simp only [back, neg_neg]; rw [← p3, add_comm]
  · rintro _ ⟨q, ⟨q1, q2⟩, rfl⟩
    have q1' : -l.end_ true s ≤ q := q1
    have q2' : q ≤ -l.p₀ := q2
    have := (h.offer l hl u (-y) _ (-q) hu hu' has (by omega) (by omega)).1
    simp only [back]; rwa [add_comm]

end RangeLIS.Curve
