import RangeLIS.Curve.ESelPParts
import RangeLIS.Curve.EStatements

/-!
# E2, (36): the selector

**Paper:** `lem:pick`.

* `enum_spec`: "For `r ≤ D` use direct enumeration and omit both trees and all maps"; `ask_spec`: the question with at most `D - 1` pending maps.
* `Live`: the state after `t` events: right trees for the scores of the last build, and the maps of the events since then.
* **`Proved.selectorGood`**.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Rates

open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.BelowHalf.Sel (Tree movedCost)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {g : Geo} {h : ℤ → ℤ} {A C A₀ C₀ : Mat} {R : Legs} {n κ ℓ D : ℕ} {m x j a b e f : ℤ}

/-! ### The question -/

theorem enum_spec (hR : R.Reads g h A C κ) (x1 : g.x0 ≤ x) (x2 : x ≤ g.x1) (j1 : g.z0 ≤ j) (j2 : j ≤ g.z1) : ∀ (i : ℕ) (k : ℤ), 1 ≤ k → k + i ≤ g.r + 1 →
    Largest (fun p => (k ≤ p ∧ p < k + i) ∧ x ≤ h p ∧ h p ≤ j) (fun p => A x p + C p j) (enumT R x j i k).val ∧ (enumT R x j i k).cost ≤ (3 * κ + 1) * i + 1
  | 0, k, _, _ => by
    simp only [enumT, Steps.val_bind, Steps.val_pure, Steps.cost_bind, Steps.cost_tick, Steps.cost_pure]
    exact ⟨fun p hp => by have := hp.1; omega, by omega⟩
  | i + 1, k, k1, k2 => by
    obtain ⟨u, w⟩ := enum_spec hR x1 x2 j1 j2 i (k + 1) (by omega) (by push_cast at k2 ⊢; omega)
    obtain ⟨h1, h2⟩ := hR.ht k k1 (by push_cast at k2; omega)
    simp only [enumT, Steps.val_bind, Steps.val_pure, Steps.cost_bind, Steps.cost_tick, Steps.cost_pure, Steps.val_ite, Steps.cost_ite, h1]
    rw [Nat.mul_succ]
    split_ifs with c
    · obtain ⟨a1, a2⟩ := hR.A x k ⟨⟨x1, x2⟩, ⟨k1, by push_cast at k2; omega⟩, c.1⟩
      obtain ⟨c1, c2⟩ := hR.C k j ⟨⟨k1, by push_cast at k2; omega⟩, ⟨j1, j2⟩, c.2⟩
      simp only [Steps.val_bind, Steps.val_pure, Steps.cost_bind, Steps.cost_pure, a1, c1]
      refine ⟨((single_largest (f := fun p => A x p + C p j) k).max u).congr fun p => ?_, by omega⟩
      push_cast
      constructor
      · rintro (rfl | ⟨p1, p2⟩)
        · exact ⟨by omega, c⟩
        · exact ⟨by omega, p2⟩
      · rintro ⟨p1, p2⟩
        rcases p1.1.eq_or_lt with q | q
        · exact Or.inl q.symm
        · exact Or.inr ⟨by omega, p2⟩
    · refine ⟨?_, by omega⟩
      change Largest _ _ (enumT R x j i (k + 1)).val
      refine u.congr fun p => ?_
      push_cast
      constructor
      · rintro ⟨p1, p2⟩; exact ⟨by omega, p2⟩
      · rintro ⟨p1, p2⟩
        rcases p1.1.eq_or_lt with q | q
        · exact absurd (q ▸ p2) c
        · exact ⟨by omega, p2⟩

/-- The state: right trees for the scores of the last build `A₀`, `C₀`, and the maps of the `s.k` events since then. -/
structure Live (D : ℕ) (g : Geo) (h : ℤ → ℤ) (A C : ℕ → Mat) (n t : ℕ) (s : Selector) : Prop where
  ex : ∃ t₀, Built g h (A t₀) (C t₀) n s.m s.low s.up ∧ Pend g h (A t₀) (C t₀) (A t) (C t) s.log
  len : s.log.length = s.k
  k : s.k = t % D

/-- The price of a question for each unit of `1 + min(D, r)`. -/
def askCost (n κ : ℕ) : ℕ := (3 * κ + 1) + (4 * (lg n + 1) + 1) + 48 * lg (4 * n) + 4 * (2 * (1 + movedCost n (rc n κ)) + 1) + 12

/-- **The question.** -/
theorem ask_spec {A C : ℕ → Mat} {t : ℕ} {s : Selector} (hD : 1 ≤ D) (hDn : D ≤ n) (G : g.Ok h) (H : ∀ t, Scores g h (A t) (C t) ℓ) (hn : Room g n) (hs : ¬ g.r ≤ D → Live D g h A C n t s)
    (hR : R.Reads g h (A t) (C t) κ) (x1 : g.x0 ≤ x) (x2 : x ≤ g.x1) (j1 : g.z0 ≤ j) (j2 : j ≤ g.z1) :
    Largest (fun k => (1 ≤ k ∧ k ≤ g.r) ∧ x ≤ h k ∧ h k ≤ j) (fun k => A t x k + C t k j) (s.askT D R g x j).val ∧ (s.askT D R g x j).cost ≤ askCost n κ * (1 + min D g.r.toNat) := by
  unfold Selector.askT askCost
  simp only [Steps.val_bind, Steps.cost_bind, Steps.cost_tick, Steps.val_ite, Steps.cost_ite]
  by_cases c : g.r ≤ D
  · simp only [if_pos c]
    rw [min_eq_right (by omega)]
    by_cases c0 : 0 ≤ g.r
    · obtain ⟨u, w⟩ := enum_spec hR x1 x2 j1 j2 g.r.toNat 1 le_rfl (by omega)
      refine ⟨u.congr fun p => and_congr_left fun _ => by omega, ?_⟩
      generalize g.r.toNat = r at *
      nlinarith [Nat.zero_le ((4 * (lg n + 1) + 1 + 48 * lg (4 * n) + 4 * (2 * (1 + movedCost n (rc n κ)) + 1)) * (1 + r))]
    · rw [show g.r.toNat = 0 by omega]
      simp only [enumT, Steps.val_bind, Steps.val_pure, Steps.cost_bind, Steps.cost_tick, Steps.cost_pure]
      exact ⟨fun p hp => by have := hp.1; omega, by omega⟩
  simp only [if_neg c]
  rw [min_eq_left (by omega)]
  obtain ⟨⟨t₀, hB, hP⟩, l1, l2⟩ := hs c
  have lD : s.log.length < D := by rw [l1, l2]; exact Nat.mod_lt _ hD
  obtain ⟨z1, z2⟩ := cutsT_size hn.r x j s.log
  generalize hcs : cutsT g.r x j s.log = cs at *
  have key : ∀ a b, 1 ≤ a → b ≤ g.r → (∀ c ∈ cs.val, c ≤ a ∨ b < c) → Largest (Elig g h x j a b) (fun k => A t x k + C t k j) (partT R g s x j a b).val ∧
      (partT R g s x j a b).cost ≤ 2 * (1 + movedCost n (rc n κ)) := fun a b h1 h2 h3 => by
    obtain ⟨e, f, hs⟩ := hP x j a b x1 x2 j1 j2 h1 h2 (by rw [hcs]; exact h3)
    exact part_spec G (H t₀) (H t) hn hB hR x1 x2 j1 j2 hs
  have srt := KP.msort_pairwise (fun a b : ℤ => decide (a ≤ b)) (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega) (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    cs.val.length cs.val le_rfl
  have prm := msort_perm (fun a b : ℤ => decide (a ≤ b)) cs.val.length cs.val
  have sc := Charges.msortS_cost (fun a b : ℤ => decide (a ≤ b)) cs.val.length cs.val
  have ss := DynLIS.CubeOuter.O2.msort_steps (N := 4 * n) (fun a b : ℤ => decide (a ≤ b)) cs.val.length cs.val (by omega)
  simp only [Steps.lenL, Charges.msortS_val] at *
  generalize (msort (fun a b : ℤ => decide (a ≤ b)) cs.val.length cs.val).1 = L at *
  obtain ⟨u, w⟩ := parts_spec cs.val key L 1 le_rfl (srt.imp fun q => of_decide_eq_true q) fun d hd => Or.inr (Or.inr (prm.mem_iff.2 hd))
  refine ⟨u.congr fun k => ⟨fun q => q.2, fun q => ⟨q.1, q⟩⟩, ?_⟩
  rw [prm.length_eq, z1] at w
  rw [z1] at ss sc ⊢
  generalize s.log.length = l at *
  generalize 2 * (1 + movedCost n (rc n κ)) + 1 = K at *
  have b1 : (4 * (lg n + 1) + 1) * l ≤ (4 * (lg n + 1) + 1) * D := Nat.mul_le_mul_left _ lD.le
  have b2 : 4 * lg (4 * n) * (4 * l) ≤ 16 * lg (4 * n) * D := by nlinarith [Nat.mul_le_mul_left (lg (4 * n)) lD.le]
  have b3 : K * (4 * l + 1) ≤ 4 * K * D := by nlinarith [Nat.mul_le_mul_left K lD]
  have b4 : ((3 * κ + 1) + (4 * (lg n + 1) + 1) + 48 * lg (4 * n) + 4 * K + 12) * (1 + D) = ((3 * κ + 1) + (4 * (lg n + 1) + 1) + 48 * lg (4 * n) + 4 * K + 12) + (3 * κ + 1) * D +
      (4 * (lg n + 1) + 1) * D + 3 * (16 * lg (4 * n) * D) + 4 * K * D + 12 * D := by ring
  rw [b4]; omega

/-! ### The events -/

theorem mod_step {t D : ℕ} (hD : 1 ≤ D) : (D ≤ t % D + 1 → (t + 1) % D = 0 ∧ (t + 1) / D = t / D + 1) ∧ (¬ D ≤ t % D + 1 → (t + 1) % D = t % D + 1 ∧ (t + 1) / D = t / D) := by
  have h1 := Nat.div_add_mod t D
  have h2 := Nat.mod_lt t hD
  constructor
  · intro h
    have e : t + 1 = D * (t / D + 1) := by rw [Nat.mul_succ]; omega
    refine ⟨by rw [e]; exact Nat.mul_mod_right _ _, ?_⟩
    conv_lhs => rw [e]
    exact Nat.mul_div_cancel_left _ hD
  · intro h
    have e : t + 1 = (t % D + 1) + D * (t / D) := by omega
    constructor
    · conv_lhs => rw [e]
      rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)
    · conv_lhs => rw [e]
      rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt (by omega), Nat.zero_add]

namespace Proved

/-- **(36).** -/
def selectorGood : {P // SelectorGood P} := by
  obtain ⟨Q, hQ⟩ := selBuild
  obtain ⟨P, hP⟩ : Cheap fun n κ => (Q.unit n κ + 13) + ((3 * κ + 1) + (4 * (lg n + 1) + 1) + 48 * lg (4 * n) + 4 * (2 * (1 + ((κ + (lg n * (κ + 1) + 1)) + (lg n * ((κ + (lg n * (κ + 1) + 1)) + 1) + 1) +
      (2 * (κ + (lg n * (κ + 1) + 1)) + 1) * (2 * (lg n + 1) * (lg n * (lg n + 2) + 4)))) + 1) + 12) := by
    have : Cheap fun n _ => lg (4 * n) := Cheap.lg_mul 4
    cheap
  have hP' : ∀ n κ, (Q.unit n κ + 13) + askCost n κ ≤ P.unit n κ := hP
  refine ⟨P, fun n κ D ℓ g h A C a c R hD G H hR hE nx nz nr nD => ?_⟩
  have hP'' := hP' n κ
  have hn : Room g n := ⟨nx, nz, nr⟩
  have build := fun t => hQ n κ D ℓ g h (A t) (C t) (R t) G (H t) (hR t) hn
  -- the state, and the price of one event
  have live : ∀ t, ¬ g.r ≤ D → Live D g h A C n t (runT D R g a c t).val := by
    intro t c0
    induction t with
    | zero =>
      obtain ⟨b1, b2, b3⟩ := (build 0).2 c0
      refine ⟨⟨0, b1, ?_⟩, ?_, ?_⟩
      · show Pend _ _ _ _ _ _ (buildT D (R 0) g).val.log
        rw [b2]; exact pend_nil _ _ _ _
      · show (buildT D (R 0) g).val.log.length = (buildT D (R 0) g).val.k
        rw [b2, b3]; rfl
      · show (buildT D (R 0) g).val.k = _
        rw [b3, Nat.zero_mod]
    | succ t ih =>
      obtain ⟨⟨t₀, i1, i2⟩, i3, i4⟩ := ih
      show Live D g h A C n (t + 1) (eventT D (R (t + 1)) g (runT D R g a c t).val (a t) (c t)).val
      generalize (runT D R g a c t).val = s at *
      unfold eventT
      simp only [Steps.val_bind, Steps.val_ite, if_neg c0]
      split_ifs with c1
      · rw [i4] at c1
        obtain ⟨b1, b2, b3⟩ := (build (t + 1)).2 c0
        exact ⟨⟨t + 1, b1, by rw [b2]; exact pend_nil _ _ _ _⟩, by rw [b2, b3]; rfl, by rw [b3, ((mod_step hD).1 c1).1]⟩
      · rw [i4] at c1
        exact ⟨⟨t₀, i1, pend_push i2 (hE t)⟩, by simp only [Steps.val_pure, List.length_cons, i3], by simp only [Steps.val_pure, i4]; exact ((mod_step hD).2 c1).1.symm⟩
  have event : ∀ t, (runT D R g a c (t + 1)).cost ≤ P.unit n κ * (1 + g.r.toNat) + ((t + 1) / D - t / D) * (P.unit n κ * (1 + g.r.toNat + ℓ)) := fun t => by
    show (eventT D (R (t + 1)) g (runT D R g a c t).val (a t) (c t)).cost ≤ _
    have lv := live t
    generalize (runT D R g a c t).val = s at *
    obtain ⟨s1, s2⟩ := (hE t).size
    have e1 := endsT_cost g.x0 g.x1 (a t)
    have e2 := endsT_cost g.z0 g.z1 (c t)
    have base : 13 * (1 + g.r.toNat) ≤ P.unit n κ * (1 + g.r.toNat) := Nat.mul_le_mul_right _ (by omega)
    unfold eventT
    simp only [Steps.cost_bind, Steps.cost_ite, Steps.cost_tick, Steps.cost_pure]
    split_ifs with c0 c1
    · omega
    · rw [(lv c0).k] at c1
      rw [((mod_step hD).1 c1).2, Nat.add_sub_cancel_left, Nat.one_mul]
      have := (build (t + 1)).1.trans (Nat.mul_le_mul_right _ (show Q.unit n κ ≤ P.unit n κ by omega))
      omega
    · omega
  refine ⟨(build 0).1.trans (Nat.mul_le_mul_right _ (by omega)), fun m => ?_, fun t x j x1 x2 j1 j2 => ?_⟩
  · induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      refine (Nat.add_le_add ih (event m)).trans (le_of_eq ?_)
      have mono : m / D ≤ (m + 1) / D := Nat.div_le_div_right (Nat.le_succ m)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le mono
      rw [hd, Nat.add_sub_cancel_left]; ring
  · obtain ⟨u, w⟩ := ask_spec hD nD G H hn (live t) (hR t) x1 x2 j1 j2
    exact ⟨u, w.trans (Nat.mul_le_mul_right _ (by omega))⟩

end Proved

end RangeLIS.Curve.Rates
