import RangeLIS.Curve.RJAsk

/-!
# R2, one node of the repair: marked pivots, then marked names

**Paper:** `lem:joint`.

Text: "Find the first name `i₀` choosing right there; the target threshold satisfies `F(i) ≥ p + 1` for `i < i₀`, `F(i) ≤ p` for `i ≥ i₀`. Each clamp of the nonincreasing `F` needs at most one constant overwrite on each side found by bisection. … Finally overwrite the marked rows by the independently found values, without further order tests."

`D i p` is the new decision, which grows in `i` and in `p` (both settled families are ordered).

* `clampT_spec`: one marked pivot `p`: `F(i)` becomes `min (F i) p` where the right half wins and `max (F i) (p + 1)` elsewhere.
* `Agree`: `F` does not increase and tells the new decision for all names without a mark, at a set of pivots.  `clampsT_spec`: the clamps keep every agreement and add their own pivots, although the marked names may still be wrong.
* `rowsOverT_spec`: the marked names.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Store (Cold Vec VecGood)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (first first_iff first_range first_cost_le Up)

variable {X : Slab} {n κ₀ τ : ℕ} {P : Price} {C₀ : Cold} {fc : ℤ → ℤ} {t : ℤ → ℤ → Steps Bool} {D : ℤ → ℤ → Prop}

/-- What a node knows about its tests: `D` is the new decision. -/
structure NameTests (X : Slab) (t : ℤ → ℤ → Steps Bool) (D : ℤ → ℤ → Prop) (τ : ℕ) : Prop where
  val : ∀ i p, X.i₀ ≤ i → i ≤ X.i₁ → X.p₀ ≤ p → p ≤ X.p₁ → ((t i p).val = true ↔ D i p)
  cost : ∀ i p, X.i₀ ≤ i → i ≤ X.i₁ → X.p₀ ≤ p → p ≤ X.p₁ → (t i p).cost ≤ τ
  name : ∀ i i' p, X.i₀ ≤ i → i ≤ i' → i' ≤ X.i₁ → X.p₀ ≤ p → p ≤ X.p₁ → D i p → D i' p
  pivot : ∀ i p p', X.i₀ ≤ i → i ≤ X.i₁ → X.p₀ ≤ p → p ≤ p' → p' ≤ X.p₁ → D i p → D i p'

/-- The price of one marked line. -/
def lineC (P : Price) (n κ₀ τ : ℕ) : ℕ := lg n * (τ + 1) + lg n * (P.unit n κ₀ + 1) + 2 * P.unit n κ₀ + 3

theorem clampT_spec (hP : VecGood Vec.Is P) (hX : X.Good n) (hC : C₀.Reads κ₀ X.i₀ X.i₁ fc) (ht : NameTests X t D τ) {v : Vec} {F : ℤ → ℤ} (hv : Vec.Is False fc X.i₀ X.i₁ v F)
    (hF : ∀ i i', X.i₀ ≤ i → i ≤ i' → i' ≤ X.i₁ → F i' ≤ F i) {p : ℤ} (hp : X.p₀ ≤ p ∧ p ≤ X.p₁) :
    ∃ F', Vec.Is False fc X.i₀ X.i₁ (clampT C₀ X t v p).val F' ∧ (∀ i, X.i₀ ≤ i → i ≤ X.i₁ → (D i p → F' i = min (F i) p) ∧ (¬ D i p → F' i = max (F i) (p + 1))) ∧
      (clampT C₀ X t v p).cost + 1 ≤ lineC P n κ₀ τ := by
  have G := fun (w : Vec) (H : ℤ → ℤ) (h : Vec.Is False fc X.i₀ X.i₁ w H) => (hP n κ₀ _ _ C₀ fc hX.names.1 hX.names.2 hC).2 False w H (fun h => h.elim) h
  set a := first X.i₀ X.i₁ fun i => t i p with ha
  set e := first X.i₀ X.i₁ fun i => do let r ← v.get C₀ i; return decide (r ≤ p) with he
  have up1 : Up X.i₀ X.i₁ fun i => t i p := fun i j h1 h2 h3 h4 => (ht.val j p (h1.trans h2) h3 hp.1 hp.2).2 (ht.name i j p h1 h2 h3 hp.1 hp.2 ((ht.val i p h1 (h2.trans h3) hp.1 hp.2).1 h4))
  have ev : ∀ i, X.i₀ ≤ i → i ≤ X.i₁ → ((do let r ← v.get C₀ i; return decide (r ≤ p) : Steps Bool).val = true ↔ F i ≤ p) := fun i h1 h2 => by
    simp only [val_bind, val_pure, ((G v F hv).1 i h1 h2).1, decide_eq_true_eq]
  have up2 : Up X.i₀ X.i₁ fun i => do let r ← v.get C₀ i; return decide (r ≤ p) := fun i j h1 h2 h3 h4 => (ev j (h1.trans h2) h3).2 ((hF i j h1 h2 h3).trans ((ev i h1 (h2.trans h3)).1 h4))
  have a1 : ∀ i, X.i₀ ≤ i → i ≤ X.i₁ → (D i p ↔ a.val ≤ i) := fun i h1 h2 => (ht.val i p h1 h2 hp.1 hp.2).symm.trans (first_iff up1 h1 h2)
  have e1 : ∀ i, X.i₀ ≤ i → i ≤ X.i₁ → (F i ≤ p ↔ e.val ≤ i) := fun i h1 h2 => (ev i h1 h2).symm.trans (first_iff up2 h1 h2)
  have s1 := (G v F hv).2.2.1 e.val (a.val - 1) (p + 1)
  have s2 := (G _ _ s1.1).2.2.1 a.val (e.val - 1) p
  have hn := hX.names
  have ca : a.cost ≤ lg n * (τ + 1) + 1 := first_cost_le (by omega) fun i h1 h2 => ht.cost i p h1 h2 hp.1 hp.2
  have ce : e.cost ≤ lg n * (P.unit n κ₀ + 1) + 1 := first_cost_le (by omega) fun i h1 h2 => by
    simp only [cost_bind, cost_pure, add_zero]; exact ((G v F hv).1 i h1 h2).2
  refine ⟨_, s2.1, fun i h1 h2 => ?_, ?_⟩
  · have := a1 i h1 h2; have := e1 i h1 h2
    constructor
    · intro c
      have := (a1 i h1 h2).1 c
      beta_reduce; split_ifs <;> omega
    · intro c
      have : ¬ a.val ≤ i := fun k => c ((a1 i h1 h2).2 k)
      beta_reduce; split_ifs <;> omega
  · have := s1.2; have := s2.2
    simp only [clampT, cost_bind, val_bind, ← ha, ← he]
    unfold lineC; omega

/-- `F` does not increase, has values in the range, and tells the decision for the names outside `N` at the pivots in `Q`. -/
structure Agree (X : Slab) (D : ℤ → ℤ → Prop) (N Q : ℤ → Prop) (F : ℤ → ℤ) : Prop where
  down : ∀ i i', X.i₀ ≤ i → i ≤ i' → i' ≤ X.i₁ → F i' ≤ F i
  range : ∀ i, X.i₀ ≤ i → i ≤ X.i₁ → X.p₀ ≤ F i ∧ F i ≤ X.p₁ + 1
  tell : ∀ i p, X.i₀ ≤ i → i ≤ X.i₁ → ¬ N i → X.p₀ ≤ p → p ≤ X.p₁ → Q p → (F i ≤ p ↔ D i p)

theorem clampsT_spec (hP : VecGood Vec.Is P) (hX : X.Good n) (hC : C₀.Reads κ₀ X.i₀ X.i₁ fc) (ht : NameTests X t D τ) (N : ℤ → Prop) :
    ∀ (V : List Shift) (v : Vec) (F : ℤ → ℤ) (Q : ℤ → Prop), Vec.Is False fc X.i₀ X.i₁ v F → Agree X D N Q F → (∀ u ∈ V, X.p₀ ≤ u.1 ∧ u.1 ≤ X.p₁) →
      ∃ F', Vec.Is False fc X.i₀ X.i₁ (clampsT C₀ X t v V).val F' ∧ Agree X D N (fun p => Q p ∨ ∃ u ∈ V, u.1 = p) F' ∧ (clampsT C₀ X t v V).cost ≤ lineC P n κ₀ τ * V.length + 1
  | [], v, F, Q, h, a, _ => ⟨F, h, ⟨a.down, a.range, fun i p h1 h2 h3 h4 h5 h6 => a.tell i p h1 h2 h3 h4 h5 (h6.resolve_right fun ⟨u, hu, _⟩ => absurd hu List.not_mem_nil)⟩, by simp [clampsT]⟩
  | u :: V, v, F, Q, h, a, hV => by
    have hp := hV u List.mem_cons_self
    obtain ⟨F₁, b1, b2, b3⟩ := clampT_spec hP hX hC ht h a.down hp
    have a' : Agree X D N (fun p => Q p ∨ p = u.1) F₁ := by
      refine ⟨fun i i' h1 h2 h3 => ?_, fun i h1 h2 => ?_, fun i p h1 h2 h3 h4 h5 h6 => ?_⟩
      · have := a.down i i' h1 h2 h3
        have c1 := b2 i h1 (h2.trans h3); have c2 := b2 i' (h1.trans h2) h3
        by_cases d : D i u.1
        · rw [c1.1 d, c2.1 (ht.name i i' _ h1 h2 h3 hp.1 hp.2 d)]; omega
        · rw [c1.2 d]
          by_cases d' : D i' u.1
          · rw [c2.1 d']; omega
          · rw [c2.2 d']; omega
      · have := a.range i h1 h2
        have c := b2 i h1 h2
        by_cases d : D i u.1
        · rw [c.1 d]; omega
        · rw [c.2 d]; omega
      · have c := b2 i h1 h2
        have old := fun q : Q p => a.tell i p h1 h2 h3 h4 h5 q
        by_cases d : D i u.1
        · rw [c.1 d]
          by_cases e : u.1 ≤ p
          · exact ⟨fun _ => ht.pivot i _ p h1 h2 hp.1 e h5 d, fun _ => by omega⟩
          · have := old (h6.resolve_right (by omega))
            rw [← this]; omega
        · rw [c.2 d]
          by_cases e : p ≤ u.1
          · exact ⟨fun k => by omega, fun k => absurd (ht.pivot i p _ h1 h2 h4 e hp.2 k) d⟩
          · have := old (h6.resolve_right (by omega))
            rw [← this]; omega
    obtain ⟨F', c1, c2, c3⟩ := clampsT_spec hP hX hC ht N V _ F₁ _ b1 a' fun w hw => hV w (List.mem_cons_of_mem _ hw)
    refine ⟨F', c1, ⟨c2.down, c2.range, fun i p h1 h2 h3 h4 h5 h6 => c2.tell i p h1 h2 h3 h4 h5 ?_⟩, ?_⟩
    · rcases h6 with h6 | ⟨w, hw, e⟩
      · exact .inl (.inl h6)
      · rcases List.mem_cons.1 hw with rfl | hw
        · exact .inl (.inr e.symm)
        · exact .inr ⟨w, hw, e⟩
    · simp only [clampsT, cost_bind, cost_tick, List.length_cons]
      have : lineC P n κ₀ τ * (V.length + 1) = lineC P n κ₀ τ * V.length + lineC P n κ₀ τ := by ring
      omega

theorem rowsOverT_spec (hP : VecGood Vec.Is P) (hX : X.Good n) (hC : C₀.Reads κ₀ X.i₀ X.i₁ fc) (ht : NameTests X t D τ) :
    ∀ (U : List Shift) (v : Vec) (F : ℤ → ℤ), Vec.Is False fc X.i₀ X.i₁ v F → (∀ u ∈ U, X.i₀ ≤ u.1 ∧ u.1 ≤ X.i₁) →
      ∃ F', Vec.Is False fc X.i₀ X.i₁ (rowsOverT C₀ X t v U).val F' ∧
        (∀ i, X.i₀ ≤ i → i ≤ X.i₁ → (F' i = F i ∧ ∀ u ∈ U, u.1 ≠ i) ∨ (X.p₀ ≤ F' i ∧ F' i ≤ X.p₁ + 1) ∧ ∀ p, X.p₀ ≤ p → p ≤ X.p₁ → (F' i ≤ p ↔ D i p)) ∧
        (rowsOverT C₀ X t v U).cost ≤ lineC P n κ₀ τ * U.length + 1
  | [], v, F, h, _ => ⟨F, h, fun i _ _ => .inl ⟨rfl, fun u hu => absurd hu List.not_mem_nil⟩, by simp [rowsOverT]⟩
  | u :: U, v, F, h, hU => by
    have hu := hU u List.mem_cons_self
    set a := first X.p₀ X.p₁ fun p => t u.1 p with ha
    have hp := hX.pivots
    have up1 : Up X.p₀ X.p₁ fun p => t u.1 p := fun p q h1 h2 h3 h4 => (ht.val _ q hu.1 hu.2 (h1.trans h2) h3).2 (ht.pivot _ p q hu.1 hu.2 h1 h2 h3 ((ht.val _ p hu.1 hu.2 h1 (h2.trans h3)).1 h4))
    have ra := first_range (fun p => t u.1 p) (lo := X.p₀) (hi := X.p₁) (by omega)
    have ca : a.cost ≤ lg n * (τ + 1) + 1 := first_cost_le (by omega) fun p h1 h2 => ht.cost _ p hu.1 hu.2 h1 h2
    have s := ((hP n κ₀ _ _ C₀ fc hX.names.1 hX.names.2 hC).2 False v F (fun h => h.elim) h).2.2.1 u.1 u.1 a.val
    obtain ⟨F', c1, c2, c3⟩ := rowsOverT_spec hP hX hC ht U _ _ s.1 fun w hw => hU w (List.mem_cons_of_mem _ hw)
    refine ⟨F', c1, fun i h1 h2 => ?_, ?_⟩
    · rcases c2 i h1 h2 with ⟨e, k⟩ | k
      · by_cases c : i = u.1
        · subst c
          rw [if_pos ⟨le_rfl, le_rfl⟩] at e
          exact .inr ⟨by rw [e]; exact ra, fun p p1 p2 => by rw [e]; exact (first_iff up1 p1 p2).symm.trans (ht.val _ p h1 h2 p1 p2)⟩
        · refine .inl ⟨e.trans (if_neg (by omega)), fun w hw => ?_⟩
          rcases List.mem_cons.1 hw with rfl | hw
          · exact fun q => c q.symm
          · exact k w hw
      · exact .inr k
    · have := s.2
      simp only [rowsOverT, rowT, val_bind, cost_bind, cost_tick, List.length_cons, ← ha]
      have : lineC P n κ₀ τ * (U.length + 1) = lineC P n κ₀ τ * U.length + lineC P n κ₀ τ := by ring
      unfold lineC at *; omega

end RangeLIS.Curve
