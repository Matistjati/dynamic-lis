import RangeLIS.Curve.OTermStatements
import RangeLIS.Curve.RJLine

/-!
# O3, step 1: the first tree of a term (proof of `OneReads`)

**Paper:** `lem:opening`.

"With zero site weights, inclusion gives a direct initial restricted optimizer … with both ties" (`zeroPick_good`), then R2 (`jointGood`) for one name with private changes.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.BelowHalf (Dual.sign)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top)
open RangeLIS.BelowHalf.Store (Cold Vec VecGood vecGood)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)
open DynLIS.CubeBlock (K3.first K3.last)

variable {X : Slab} {A : Mat} {a : Entry} {n κ : ℕ}

/-- The columns of a slab with one name. -/
theorem Drops.feas (hs : X.p₀ ≤ X.p₁) {x p : ℤ} : X.right.Feas x p ↔ (X.x₀ ≤ x ∧ x ≤ X.x₁) ∧ X.p₀ ≤ p ∧ p ≤ X.p₁ := feas_full

/-- **"With zero site weights, inclusion gives a direct initial restricted optimizer by comparing with its best first site, with both ties."** -/
theorem zeroPick_good (hX : X.Good n) (h : Drops a X A κ) : (zeroPick a).Good X (fun _ _ => 0) A (κ + (lg n + 4) * (κ + 3)) := by
  rintro i p s t ⟨-, hp, hs, hst, ht⟩
  have hf : ∀ x, s ≤ x → x ≤ t → X.right.Feas x p := fun x h1 h2 => feas_full.2 ⟨⟨hs.trans h1, h2.trans ht⟩, hp⟩
  have down : ∀ x y, s ≤ x → x ≤ y → y ≤ t → A y p ≤ A x p := fun x y h1 h2 h3 => h.anti x y p (hf x h1 (h2.trans h3)) (hf y (h1.trans h2) h3) h2
  have r := fun x h1 h2 => h.reads x p (hf x h1 h2)
  have us := r s le_rfl hst
  have dn : DynLIS.CubeBlock.K3.Down s t (fun x => (do let v ← a x p; return decide (v = (a s p).val) : Steps Bool)) := fun x y h1 h2 h3 hy => by
    simp only [val_bind, val_pure, decide_eq_true_eq] at hy ⊢
    rw [(r y (h1.trans h2) h3).1, us.1] at hy
    rw [(r x h1 (h2.trans h3)).1, us.1]
    exact le_antisymm (down s x le_rfl h1 (h2.trans h3)) (hy ▸ down x y h1 h2 h3)
  have lr := DynLIS.CubeBlock.K3.last_range (fun x => (do let v ← a x p; return decide (v = (a s p).val) : Steps Bool)) (show s ≤ t + 1 by omega)
  have li := fun x h1 h2 => DynLIS.CubeBlock.K3.last_iff (i := x) dn h1 h2
  have hn : t - s ≤ n := by have := hX.sites; omega
  have lc := DynLIS.CubeBlock.K3.last_cost_le (κ := κ) (N := n) (p := fun x => (do let v ← a x p; return decide (v = (a s p).val) : Steps Bool)) (lo := s) (hi := t) hn fun x h1 h2 => by
    simpa only [cost_bind, cost_pure, add_zero] using (r x h1 h2).2
  set w := K3.last s t fun x => (do let v ← a x p; return decide (v = (a s p).val) : Steps Bool) with hw
  have hs0 : s ≤ w.val := (li s le_rfl hst).1 (by simp)
  have hA : ∀ x, s ≤ x → x ≤ t → (x ≤ w.val ↔ A x p = A s p) := fun x h1 h2 => by
    have := li x h1 h2
    simp only [val_bind, val_pure, decide_eq_true_eq] at this
    rw [(r x h1 h2).1, us.1] at this
    exact this.symm
  have e : (zeroPick a i p s t).val = (s, w.val) := rfl
  have c : (zeroPick a i p s t).cost = (a s p).cost + (w.cost + 0) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    exact ⟨⟨⟨le_rfl, hst⟩, fun y h1 h2 => by have := down s y le_rfl h1 h2; simpa using this⟩, fun x hx => hx.1.1⟩
  · rw [e]
    refine ⟨⟨⟨hs0, lr.2⟩, fun y h1 h2 => ?_⟩, fun x hx => (hA x hx.1.1 hx.1.2).2 (le_antisymm (down s x le_rfl hx.1.1 hx.1.2) ?_)⟩
    · have := down s y le_rfl h1 h2
      have := (hA w.val hs0 lr.2).1 le_rfl
      simp only [zero_add]; omega
    · have := hx.2 s le_rfl hst
      simpa using this
  · rw [c]
    have := us.2
    calc _ ≤ κ + (lg n * (κ + 1) + 1 + 0) := Nat.add_le_add this (Nat.add_le_add_right lc _)
      _ ≤ _ := by
        have : lg n * (κ + 1) ≤ lg n * (κ + 3) := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.add_mul]; omega

/-- **All restricted questions to the first tree, with both ties, at every version, and its unit shifts**, each for a power of the logarithm. -/
noncomputable def oneReads : {P // OneReads P} := by
  apply Classical.indefiniteDescription
  obtain ⟨P₁, h₁⟩ := vecGood
  obtain ⟨P₂, h₂⟩ := jointGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => P₂.unit n (κ + (lg n + 4) * (κ + 3) + P₁.unit n 0) * 2 + P₁.unit n 0 := by cheap
  refine ⟨P, fun n κ a X A hX hD => ?_⟩
  have hn := hP n κ
  beta_reduce at hn
  set κ₃ := κ + (lg n + 4) * (κ + 3) + P₁.unit n 0 with e₃
  obtain ⟨i0, i1⟩ := hD.one
  have hC : (zeroPick a).Good X (fun _ _ => 0) A κ₃ := (zeroPick_good hX hD).mono (by omega)
  have flat : ∀ w : ℤ → ℤ, Rising X.left fun _ => w := fun w => rising_full.2 fun u v a b _ _ _ _ _ _ => by omega
  have K := h₂ n κ₃ X (zeroPick a) (fun _ _ => 0) A hX hC (flat _) hD.rising
  have rA : a.Reads X.right A κ₃ := hD.reads.mono (by omega)
  have hs := hX.sites
  have V := h₁ n 0 X.x₀ X.x₁ zeroCold _ hs.1 hs.2.1 zero_reads
  have rW : ∀ (s : Vec × Sw) (w : ℤ → ℤ), Vec.Is False (fun _ => 0) X.x₀ X.x₁ s.1 w → (weightT s).Reads X.left (fun _ => w) κ₃ := fun s w hv i x k => by
    have b := (V.2 False s.1 w (fun h => h.elim) hv).1 x (feas_full.1 k).2.1 (feas_full.1 k).2.2
    exact ⟨b.1, b.2.trans (by omega)⟩
  refine ⟨⟨V.1.1 False, fun _ _ _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩, ?_, ?_⟩
  · have := V.1.2
    simp only [lineStart, cost_bind, cost_pure]; omega
  · rintro s w ⟨w1, w3⟩
    have J := K.2 s.2 (fun _ => w) A (weightT s) a w3 (flat w) hD.rising (rW s w w1) rA
    refine ⟨fun p s₀ s₁ ha => ?_, fun up v v' => ?_⟩
    · obtain ⟨a1, a2, a3, a4⟩ := J.1 0 p s₀ s₁ ha
      exact ⟨a1, a2, a3, a4.trans (by omega)⟩
    · have b := (V.2 False s.1 w (fun h => h.elim) w1).2.1 v v' (if up then 1 else -1)
      have e : Dual.sign up = if up then 1 else -1 := rfl
      have b' : Vec.Is False (fun _ => 0) X.x₀ X.x₁ (s.1.add zeroCold v v' (if up then 1 else -1)).val fun x => if v ≤ x ∧ x ≤ v' then w x + Dual.sign up else w x := by rw [e]; exact b.1
      have j := J.2 (fun _ x => if v ≤ x ∧ x ≤ v' then w x + Dual.sign up else w x) A (weightT ((s.1.add zeroCold v v' (if up then 1 else -1)).val, s.2)) a [(0, v, v', if up then 1 else -1)] []
        (fun u hu => by obtain rfl := List.mem_singleton.1 hu; exact ⟨i0.le, i1.ge⟩) (fun u hu => absurd hu List.not_mem_nil) (flat _) hD.rising (rW _ _ b') rA (fun i' x k => by
          have k' := (feas_full.1 k).1
          obtain rfl : i' = 0 := by omega
          simp only [nameLine, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, true_and, e]; split_ifs <;> omega) (fun x p _ => by simp only [nameLine, List.map_nil, List.sum_nil, add_zero])
      refine ⟨⟨b', j.1⟩, ?_⟩
      have a2 := j.2; have b2 := b.2
      simp only [List.length_cons, List.length_nil] at a2
      show ((oneSolver a X).shift s up v v').cost ≤ _
      have c : ((oneSolver a X).shift s up v v').cost = (s.1.add zeroCold v v' (if up then 1 else -1)).cost + ((jointSetT (zeroPick a) X (weightT ((s.1.add zeroCold v v' (if up then 1 else -1)).val, s.2)) a s.2 [(0, v, v', if up then 1 else -1)] []).cost + 0) := rfl
      omega

end RangeLIS.Curve.Low
