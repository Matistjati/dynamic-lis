import RangeLIS.Curve.TLayersDefs

/-!
# T3: "The maximum over layers is exact by density and concatenation"

**Paper:** `lem:endpoints`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open DynLIS.CubeOuter (Price lg)

variable {x₀ x₁ z₀ z₁ : ℤ} {T : Mat} {κ n : ℕ}

/-- A screen of the clipped difference is one of the difference on the entries that exist. -/
theorem Leg.Good.screenA {l : Leg} (h : l.Good x₀ x₁ z₀ z₁ T κ n) : l.1.QA.Good (l.1.base.shapeA x₀ x₁) (fun x p => l.2.A' x p - l.2.A x p) κ l.2.φ l.2.ρ := by
  have key : ∀ x p, (l.1.base.shapeA x₀ x₁).Feas x p → (full x₀ x₁ l.1.base.p₀ l.1.base.p₁).Feas x p ∧ l.clipA x p = l.2.A' x p - l.2.A x p := by
    intro x p hf
    unfold Fixed.shapeA Shape.Feas Shape.Row at hf; dsimp only at hf
    obtain ⟨h1, h2, _⟩ := h.solver.lo x (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · unfold full Shape.Feas Shape.Row; dsimp only; omega
    · unfold Leg.clipA; rw [if_pos ((h2 p (by omega) (by omega)).2 (by omega))]
  refine ⟨fun L hL o => ?_, fun L hL o => ?_⟩
  · obtain ⟨h1, h2⟩ := h.testA.points L (fun x hx => (key _ _ (hL x hx)).1) o
    exact ⟨h1.trans (List.map_congr_left fun x hx => (key _ _ (hL x hx)).2), h2⟩
  · obtain ⟨h1, h2⟩ := h.testA.test L (fun b hb => ⟨(hL b hb).1, fun p j hp => (key _ _ ((hL b hb).2 p j hp)).1⟩) o
    exact ⟨(forall₂_left h1).imp fun b o h c hc p j hp => ((key _ _ ((hL b h.1).2 p j hp)).2).symm.trans (h.2 c hc p j hp), h2⟩

theorem Leg.Good.screenC {l : Leg} (h : l.Good x₀ x₁ z₀ z₁ T κ n) :
    l.1.QC.Good (l.1.base.shapeC l.2.ht z₀ z₁) (fun p j => l.2.C' p j - l.2.C p j) κ l.2.φ l.2.ρ := by
  have key : ∀ p j, (l.1.base.shapeC l.2.ht z₀ z₁).Feas p j → (full l.1.base.p₀ l.1.base.p₁ z₀ z₁).Feas p j ∧ l.clipC p j = l.2.C' p j - l.2.C p j := by
    intro p j hf
    unfold Fixed.shapeC Shape.Feas Shape.Row at hf; dsimp only at hf
    refine ⟨?_, ?_⟩
    · unfold full Shape.Feas Shape.Row; dsimp only; omega
    · unfold Leg.clipC; rw [if_pos (by omega)]
  refine ⟨fun L hL o => ?_, fun L hL o => ?_⟩
  · obtain ⟨h1, h2⟩ := h.testC.points L (fun x hx => (key _ _ (hL x hx)).1) o
    exact ⟨h1.trans (List.map_congr_left fun x hx => (key _ _ (hL x hx)).2), h2⟩
  · obtain ⟨h1, h2⟩ := h.testC.test L (fun b hb => ⟨(hL b hb).1, fun p j hp => (key _ _ ((hL b hb).2 p j hp)).1⟩) o
    exact ⟨(forall₂_left h1).imp fun b o h c hc p j hp => ((key _ _ ((hL b h.1).2 p j hp)).2).symm.trans (h.2 c hc p j hp), h2⟩

/-! ### The answers -/

/-- What `stackT` says about the pair `q`. -/
def Rowed (T : Mat) (E : List Leg) (q : ℤ × ℤ) (r : ℤ × List (Option (ℤ × ℤ))) : Prop :=
  List.Forall₂ (fun (l : Leg) o => First l.2.ht l.1.base.p₀ l.1.base.p₁ l.2.A' l.2.C' q o) E r.2 ∧ 0 ≤ r.1 ∧ (r.1 = 0 ∨ r.1 ≤ T q.1 q.2) ∧ ∀ a, some a ∈ r.2 → a.1 ≤ r.1

theorem tackT_spec {l : Leg} {E : List Leg} : ∀ {xs : List (ℤ × ℤ)} {A : List (Option (ℤ × ℤ))} {R : List (ℤ × List (Option (ℤ × ℤ)))}, (∀ q ∈ xs, ∀ p, l.May q.1 q.2 p → l.2.A' q.1 p + l.2.C' p q.2 ≤ T q.1 q.2) →
    List.Forall₂ (First l.2.ht l.1.base.p₀ l.1.base.p₁ l.2.A' l.2.C') xs A → List.Forall₂ (Rowed T E) xs R → List.Forall₂ (Rowed T (l :: E)) xs (tackT A R).val ∧ (tackT A R).cost ≤ xs.length + 1
  | [], _, _, _, .nil, .nil => by simp [tackT]
  | q :: xs, _, _, h, .cons (b := o) hA hAs, .cons (b := r) hR hRs => by
    obtain ⟨h1, h2⟩ := tackT_spec (fun q hq => h q (List.mem_cons_of_mem _ hq)) hAs hRs
    simp only [tackT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons]
    refine ⟨.cons ⟨.cons hA hR.1, ?_⟩ h1, by omega⟩
    obtain ⟨r1, r2, r3⟩ := hR.2
    cases o with
    | none => exact ⟨r1, r2, fun a ha => r3 a (by simpa using ha)⟩
    | some a =>
      have := h q List.mem_cons_self a.2 ⟨⟨hA.1.1, hA.1.2.1⟩, hA.1.2.2⟩
      rw [← hA.2.1] at this
      refine ⟨r1.trans (le_max_left _ _), ?_, fun b hb => ?_⟩
      · dsimp only; rcases max_choice r.1 a.1 with e | e <;> rw [e]
        · exact r2
        · exact Or.inr this
      · rcases List.mem_cons.1 hb with hb | hb
        · rw [Option.some.injEq] at hb; subst hb; exact le_max_right _ _
        · exact (r3 b hb).trans (le_max_left _ _)

/-- The flags and prices of the screens of all layers. -/
def loads (E : List Leg) : ℕ := (E.map fun l => l.2.φ + l.2.ρ).sum

theorem stackT_spec {xs : List (ℤ × ℤ)} (hx : ∀ q ∈ xs, x₀ ≤ q.1 ∧ q.1 ≤ x₁ ∧ z₀ ≤ q.2 ∧ q.2 ≤ z₁) (ho : OrderedPts xs) (hn : xs.length ≤ n) : ∀ E : List Leg, (∀ l ∈ E, l.Good x₀ x₁ z₀ z₁ T κ n) →
    List.Forall₂ (Rowed T E) xs (stackT xs (E.map Prod.fst)).val ∧ (stackT xs (E.map Prod.fst)).cost ≤ 332 * ((κ + 1) * lg n * lg n * ((xs.length + 1) * (E.length + 1) + 2 * loads E))
  | [], _ => by
    refine ⟨?_, ?_⟩
    · simp only [List.map_nil, stackT, val_mapL]
      rw [List.forall₂_map_right_iff, List.forall₂_same]
      exact fun q _ => ⟨.nil, le_rfl, Or.inl rfl, fun a ha => by simp at ha⟩
    · have hz := lg_one_le n
      have : (κ + 1) * 1 * 1 ≤ (κ + 1) * lg n * lg n := Nat.mul_le_mul (Nat.mul_le_mul_left _ hz) hz
      have := Nat.mul_le_mul_right (xs.length + 1) (show 1 ≤ (κ + 1) * lg n * lg n by omega)
      simp only [List.map_nil, stackT, cost_mapL, List.length_nil, loads, List.sum_nil, mul_zero, add_zero, zero_add, mul_one]; omega
  | l :: E, hE => by
    obtain ⟨h1, h2⟩ := stackT_spec hx ho hn E fun e he => hE e (List.mem_cons_of_mem _ he)
    have hl := hE l List.mem_cons_self
    obtain ⟨a1, a2⟩ := at_good hl.solver hl.screenA hl.screenC hl.risesA hl.risesC xs hx ho hn
    obtain ⟨t1, t2⟩ := tackT_spec (fun q hq p hp => hl.offer q.1 q.2 p (hx q hq).1 (hx q hq).2.1 (hx q hq).2.2.1 (hx q hq).2.2.2 hp) a1 h1
    simp only [List.map_cons, stackT, val_bind, cost_bind]
    refine ⟨t1, ?_⟩
    have hz := lg_one_le n
    set V := (κ + 1) * lg n * lg n with hV
    have b0 : 1 ≤ V := by
      have : (κ + 1) * 1 * 1 ≤ (κ + 1) * lg n * lg n := Nat.mul_le_mul (Nat.mul_le_mul_left _ hz) hz
      omega
    have b1 : (⟨330, 2⟩ : Price).unit n κ = 330 * V := by unfold Price.unit; rw [hV]; ring
    rw [b1] at a2
    have b2 := Nat.mul_le_mul_right (xs.length + 1) b0
    have b3 : loads (l :: E) = l.2.φ + l.2.ρ + loads E := by unfold loads; rw [List.map_cons, List.sum_cons]
    rw [b3, List.length_cons]
    have b4 : 332 * (V * ((xs.length + 1) * (E.length + 1 + 1) + 2 * (l.2.φ + l.2.ρ + loads E))) =
        332 * (V * ((xs.length + 1) * (E.length + 1) + 2 * loads E)) + 332 * (V * (xs.length + 1)) + 332 * (V * (2 * (l.2.φ + l.2.ρ))) := by ring
    have b5 : 330 * V * (xs.length + l.2.φ + l.2.φ + l.2.ρ + l.2.ρ + 1) = 330 * (V * (xs.length + 1)) + 330 * (V * (2 * (l.2.φ + l.2.ρ))) := by ring
    omega

/-- **T3, all layers**: "The maximum over layers is exact by density and concatenation.  Keep the first contact of every attaining layer at each queried pair." -/
theorem layers_good {xs : List (ℤ × ℤ)} (hx : ∀ q ∈ xs, x₀ ≤ q.1 ∧ q.1 ≤ x₁ ∧ z₀ ≤ q.2 ∧ q.2 ≤ z₁) (ho : OrderedPts xs) (hn : xs.length ≤ n) {E : List Leg} (hE : ∀ l ∈ E, l.Good x₀ x₁ z₀ z₁ T κ n)
    (h0 : ∀ q ∈ xs, 0 ≤ T q.1 q.2 ∧ (T q.1 q.2 = 0 ∨ ∃ l ∈ E, ∃ p, l.Hit T q.1 q.2 p)) : let r := layersT (E.map Prod.fst) xs
    List.Forall₂ (fun q r => r.1 = T q.1 q.2 ∧ List.Forall₂ (fun l o => Contact l T q.1 q.2 o) E r.2) xs r.val ∧ r.cost ≤ 334 * ((κ + 1) * lg n * lg n * ((xs.length + 1) * (E.length + 1) + 2 * loads E)) := by
  intro r
  obtain ⟨h1, h2⟩ := stackT_spec hx ho hn E hE
  have hlen : ∀ a ∈ (stackT xs (E.map Prod.fst)).val, a.2.length = E.length := fun a ha => by
    obtain ⟨q, _, h⟩ := forall₂_mem_right h1 a ha
    exact h.1.length_eq.symm
  have hc := cost_traverseL_le (fun r : ℤ × List (Option (ℤ × ℤ)) => (do let c ← mapL (attained r.1) r.2; return (r.1, c) : Steps (ℤ × List (Option ℤ)))) (stackT xs (E.map Prod.fst)).val (E.length + 1)
    (fun a ha => by simp only [cost_bind, cost_mapL, cost_pure, hlen a ha]; omega)
  have hv : r.val = (stackT xs (E.map Prod.fst)).val.map fun a => (a.1, a.2.map (attained a.1)) := by simp only [r, layersT, val_bind, val_traverseL, val_mapL, val_pure]
  rw [hv, List.forall₂_map_right_iff]
  refine ⟨(forall₂_left h1).imp fun q a h => ?_, ?_⟩
  · obtain ⟨hq, k1, k2, k3, k4⟩ := h
    obtain ⟨t1, t2⟩ := h0 q hq
    have e : a.1 = T q.1 q.2 := by
      refine le_antisymm (by rcases k3 with k | k <;> omega) ?_
      rcases t2 with t | ⟨l, hl, p, hp, hv⟩
      · omega
      · obtain ⟨o, ho, h⟩ : ∃ o ∈ a.2, First l.2.ht l.1.base.p₀ l.1.base.p₁ l.2.A' l.2.C' q o := forall₂_mem_left k1 l hl
        cases o with
        | none => exact absurd ⟨hp.2.1, hp.2.2⟩ (h p hp.1.1 hp.1.2)
        | some b =>
          have := h.2.2.1 p hp.1.1 hp.1.2 hp.2.1 hp.2.2
          have := k4 b ho
          omega
    refine ⟨e, ?_⟩
    rw [List.forall₂_map_right_iff]
    refine (forall₂_left k1).imp fun l o h => ?_
    obtain ⟨hl, h⟩ := h
    have off := fun p => (hE l hl).offer q.1 q.2 p (hx q hq).1 (hx q hq).2.1 (hx q hq).2.2.1 (hx q hq).2.2.2
    cases o with
    | none => exact fun p hp => h p hp.1.1.1 hp.1.1.2 hp.1.2
    | some b =>
      obtain ⟨m1, m2, m3, m4⟩ := h
      have hb := off b.2 ⟨⟨m1.1, m1.2.1⟩, m1.2.2⟩
      unfold attained
      rw [Option.bind_some, e]
      split_ifs with hc
      · refine ⟨⟨⟨⟨m1.1, m1.2.1⟩, m1.2.2⟩, by rw [← m2]; exact hc⟩, fun p hp => ?_⟩
        by_contra hlt
        have := m4 p hp.1.1.1 (not_le.1 hlt) hp.1.2.1 hp.1.2.2
        have := hp.2
        omega
      · intro p hp
        have := m3 p hp.1.1.1 hp.1.1.2 hp.1.2.1 hp.1.2.2
        have := hp.2
        omega
  · have hrl : (stackT xs (E.map Prod.fst)).val.length = xs.length := h1.length_eq.symm
    have hcc : r.cost = (stackT xs (E.map Prod.fst)).cost + (traverseL (fun r : ℤ × List (Option (ℤ × ℤ)) => (do let c ← mapL (attained r.1) r.2; return (r.1, c) : Steps (ℤ × List (Option ℤ)))) (stackT xs (E.map Prod.fst)).val).cost := by
      simp only [r, layersT, cost_bind]
    rw [hrl] at hc
    rw [hcc]
    have hz := lg_one_le n
    set V := (κ + 1) * lg n * lg n with hV
    have b0 : 1 ≤ V := by
      have : (κ + 1) * 1 * 1 ≤ (κ + 1) * lg n * lg n := Nat.mul_le_mul (Nat.mul_le_mul_left _ hz) hz
      omega
    set S := (xs.length + 1) * (E.length + 1) + 2 * loads E with hS
    have b1 := Nat.mul_le_mul_right S b0
    have b2 : (E.length + 1 + 1) * xs.length + 1 ≤ 2 * S := by rw [hS]; nlinarith
    omega

end RangeLIS.Curve
