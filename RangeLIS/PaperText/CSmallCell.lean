import RangeLIS.PaperText.CSmall

/-!
# Cell `0` of the array is never read

`cube_stored_small` has a hypothesis on cell `0`, because the array is a part of the state and a position begins with `1`.  **`cell0`** proves that the program does not read this cell, and `cell0_needed` that the hypothesis cannot be dropped all the same.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Sizes

open RangeLIS.PaperText RangeLIS.PaperText.Cube Steps

/-- The same array, but for cell `0`. -/
def Agree (a a' : Array (Option ℤ)) : Prop := a.size = a'.size ∧ ∀ h, 1 ≤ h → a[h]! = a'[h]!

theorem Agree.write {a a' : Array (Option ℤ)} (g : Agree a a') (h : ℕ) (v : Option ℤ) : Agree (writeA a h v).val (writeA a' h v).val := by
  refine ⟨by simp [g.1], fun i hi => ?_⟩
  have e := g.2 i hi
  simp only [val_writeA, getElem!_def, Array.getElem?_setIfInBounds] at e ⊢
  rw [g.1]
  split_ifs <;> first | rfl | exact e

theorem ptsL_congr {n U o : ℕ} {a a' : Array (Option ℤ)} (g : Agree a a') : ∀ m i, 1 ≤ i → ptsL n U a o m i = ptsL n U a' o m i
  | 0, _, _ => rfl
  | m + 1, i, hi => by rw [ptsL, ptsL, ptsL_congr g m (i + 1) (by omega), g.2 (o + i) (by omega)]

variable {c : Par} {hS : 1 ≤ c.S} {Q : ℕ}

theorem build_congr {a a' : Array (Option ℤ)} (g : Agree a a') (χ : Fin Q → ℕ) (k : ℕ) (t : (cubeDict c).δ) : (cubeBuilder c hS Q).build χ a k t = (cubeBuilder c hS Q).build χ a' k t := by
  unfold cubeBuilder Planner.builder planner
  dsimp only
  unfold planP
  rw [ptsL_congr g _ _ le_rfl]

theorem addT_congr {a a' : Array (Option ℤ)} (g : Agree a a') : ∀ m h (t : (cubeDict c).δ), addT c (cubeDict c) a m h t = addT c (cubeDict c) a' m h t
  | 0, _, _ => rfl
  | m + 1, h, t => by
    rw [addT, addT, g.2 (h + 1) (by omega)]
    congr 1; funext _; congr 1; funext t'; exact addT_congr g m (h + 1) t'

theorem initL_congr {a a' : Array (Option ℤ)} (g : Agree a a') (χ : Fin Q → ℕ) : ∀ m k tl cp, initL (cubeBuilder c hS Q) χ a m k tl cp = initL (cubeBuilder c hS Q) χ a' m k tl cp
  | 0, _, _, _ => rfl
  | m + 1, k, tl, cp => by
    rw [initL, initL, build_congr g]
    simp only [addT_congr g, initL_congr g χ m]

/-- The same trees and the same blocks, with arrays that agree but for cell `0`. -/
structure Alike (T T' : TSt c Q (cubeScores c hS) (cubeDict c)) : Prop where
  A : Agree T.A T'.A
  tl : T.tl = T'.tl
  cp : T.cp = T'.cp

theorem init_alike {a a' : Array (Option ℤ)} (g : Agree a a') (χ : Fin Q → ℕ) : Alike (initT (cubeBuilder c hS Q) χ a).val (initT (cubeBuilder c hS Q) χ a').val ∧
    (initT (cubeBuilder c hS Q) χ a).cost = (initT (cubeBuilder c hS Q) χ a').cost := by
  unfold initT
  refine ⟨⟨g, ?_, ?_⟩, ?_⟩ <;> simp only [val_bind, cost_bind, val_pure, cost_pure, initL_congr g]

theorem event_alike {T T' : TSt c Q (cubeScores c hS) (cubeDict c)} (g : Alike T T') (χ : Fin Q → ℕ) (N h : ℕ) (hh : 1 ≤ h) (v : Option ℤ) (up : Bool) :
    Alike (eventT (cubeScores c hS) (cubeDict c) (cubeBuilder c hS Q) χ N h v up T).val (eventT (cubeScores c hS) (cubeDict c) (cubeBuilder c hS Q) χ N h v up T').val ∧
    (eventT (cubeScores c hS) (cubeDict c) (cubeBuilder c hS Q) χ N h v up T).cost = (eventT (cubeScores c hS) (cubeDict c) (cubeBuilder c hS Q) χ N h v up T').cost := by
  obtain ⟨A, tl, cp⟩ := T
  obtain ⟨A', tl', cp'⟩ := T'
  obtain ⟨g1, g2, g3⟩ := g
  dsimp only at g1 g2 g3
  subst g2; subst g3
  have w := g1.write h v
  unfold eventT
  simp only [val_bind, cost_bind, g1.2 h hh, val_ite, cost_ite, val_pure, cost_pure, build_congr w, cost_writeA]
  refine ⟨?_, trivial⟩
  split_ifs <;> exact ⟨w, rfl, rfl⟩

theorem assign_alike {T T' : TSt c Q (cubeScores c hS) (cubeDict c)} (g : Alike T T') (χ : Fin Q → ℕ) (N : ℕ) (x : ℕ × ℤ) (hx : 1 ≤ x.1) :
    Alike (assignT (cubeBuilder c hS Q) χ N x T).val.1 (assignT (cubeBuilder c hS Q) χ N x T').val.1 ∧ (assignT (cubeBuilder c hS Q) χ N x T).val.2 = (assignT (cubeBuilder c hS Q) χ N x T').val.2 ∧
    (assignT (cubeBuilder c hS Q) χ N x T).cost = (assignT (cubeBuilder c hS Q) χ N x T').cost := by
  unfold assignT
  have e := g.A.2 x.1 hx
  have key : ∀ {T1 T1' : TSt c Q (cubeScores c hS) (cubeDict c)}, Alike T1 T1' → _ := fun h => event_alike h χ N x.1 hx (some x.2) true
  simp only [val_bind, cost_bind, val_pure, cost_pure, e, val_ite, cost_ite]
  split_ifs with h
  · obtain ⟨p, q⟩ := event_alike g χ N x.1 hx none false
    obtain ⟨p', q'⟩ := key p
    exact ⟨p', by rw [p'.tl], by rw [q, q', p'.tl]⟩
  · obtain ⟨p', q'⟩ := key g
    exact ⟨p', by rw [p'.tl], by rw [q', p'.tl]⟩

theorem run_alike {T T' : TSt c Q (cubeScores c hS) (cubeDict c)} (g : Alike T T') (χ : Fin Q → ℕ) (N : ℕ) {adv : List ℕ → ℕ × ℤ} (hadv : ∀ r, 1 ≤ (adv r).1) : ∀ t,
    Alike (textRun (cubeBuilder c hS Q) χ N T adv t).val.1 (textRun (cubeBuilder c hS Q) χ N T' adv t).val.1 ∧ (textRun (cubeBuilder c hS Q) χ N T adv t).val.2 = (textRun (cubeBuilder c hS Q) χ N T' adv t).val.2 ∧
      (textRun (cubeBuilder c hS Q) χ N T adv t).cost = (textRun (cubeBuilder c hS Q) χ N T' adv t).cost
  | 0 => ⟨g, rfl, rfl⟩
  | t + 1 => by
    obtain ⟨j1, j2, j3⟩ := run_alike g χ N hadv t
    rw [textRun, textRun]
    simp only [val_bind, cost_bind, val_pure, cost_pure]
    generalize textRun (cubeBuilder c hS Q) χ N T adv t = u at j1 j2 j3 ⊢
    generalize textRun (cubeBuilder c hS Q) χ N T' adv t = u' at j1 j2 j3 ⊢
    rw [j2, j3]
    obtain ⟨k1, k2, k3⟩ := assign_alike j1 χ N (adv u'.val.2) (hadv _)
    exact ⟨k1, by rw [k2], by rw [k3]⟩

/-- **Cell `0` is never read**: two inputs that differ only there have the same steps of preprocessing and of the run, the same random numbers, the same reports, the same trees and the same blocks, for every outcome of the random bits and after every number `t` of assignments to positions from `1` on.
The arrays of the two states agree but for cell `0`. -/
theorem cell0 {a a' : Array (Option ℤ)} (g : Agree a a') (ω : Coins c.M Q) {adv : List ℕ → ℕ × ℤ} (hadv : ∀ r, 1 ≤ (adv r).1) (t : ℕ) :
    (cubePre c hS Q ω a).cost = (cubePre c hS Q ω a').cost ∧ (cubePre c hS Q ω a).val.1 = (cubePre c hS Q ω a').val.1 ∧
    (cubeRun c hS Q (cubePre c hS Q ω a).val adv t).cost = (cubeRun c hS Q (cubePre c hS Q ω a').val adv t).cost ∧
    (cubeRun c hS Q (cubePre c hS Q ω a).val adv t).val.2 = (cubeRun c hS Q (cubePre c hS Q ω a').val adv t).val.2 ∧
    Alike (cubeRun c hS Q (cubePre c hS Q ω a).val adv t).val.1 (cubeRun c hS Q (cubePre c hS Q ω a').val adv t).val.1 := by
  have i := init_alike (hS := hS) g (rndOf Q (drawS ω (bits c.M)).val)
  unfold cubeRun cubePre
  simp only [val_bind, cost_bind, val_pure, cost_pure]
  have r := run_alike i.1 (rndOf Q (drawS ω (bits c.M)).val) (4 * c.S * Q + c.S + 2) hadv t
  exact ⟨by rw [i.2], trivial, r.2.2, r.2.1, r.1⟩

/-- **The hypothesis on cell `0` in `cube_stored_small` is needed**: a large value there is still in the state after preprocessing. -/
theorem cell0_needed {B : ℕ} {a : Array (Option ℤ)} {v : ℤ} (h : a[0]? = some (some v)) (big : (B : ℤ) < |v|) (ω : Coins c.M Q) (adv : List ℕ → ℕ × ℤ) :
    ¬ Sizes.state B c hS Q ((cubePre c hS Q ω a).val.1, (cubeRun c hS Q (cubePre c hS Q ω a).val adv 0).val.1) := fun g => by
  have := g.2.1 0 v h
  omega

end RangeLIS.PaperText.Cube.Sizes
