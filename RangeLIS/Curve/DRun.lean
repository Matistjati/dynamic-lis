import RangeLIS.Curve.DAll

/-!
# Letter D: "the actual transcript is the fixed true one" (end of B3)

**Paper:** `lem:dense`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Sample

open Finset RangeLIS.PaperText.Below

variable {Op Ans : Type} {W : World Op Ans} {adv : List Ans → Op}

theorem play_snoc (ops : List Op) (o : Op) : W.play (ops ++ [o]) = (W.next (W.play ops).1 o, (W.play ops).2 ++ W.evs (W.play ops).1 o) := by
  unfold World.play; rw [List.foldl_append]; rfl

/-- The true history, once with the adversary and once as a list of operations. -/
theorem play_true : ∀ s, W.play (trueOps W adv s) = ((W.hist adv s).1, W.events adv s)
  | 0 => rfl
  | s + 1 => by
    have ih := play_true s
    rw [trueOps, play_snoc, ih]; rfl

theorem events_prefix : ∀ {s t : ℕ}, s ≤ t → ∃ r, W.events adv t = W.events adv s ++ r
  | s, t, h => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction k with
    | zero => exact ⟨[], by simp⟩
    | succ k ih =>
      obtain ⟨r, hr⟩ := ih
      exact ⟨r ++ W.evs (W.hist adv (s + k)).1 (adv (W.hist adv (s + k)).2), by rw [← List.append_assoc, ← hr]; rfl⟩

/-- Density of a history gives density of its first part. -/
theorem AllDense.front {Q M L X n : ℕ} {P : Finset Pt} {es r : List Ev} {χ : Fin Q → ℕ} (h : AllDense M L X n P (es ++ r) χ) : AllDense M L X n P es χ := by
  intro u hu x j h1 h2 h3 loss
  have hd := hu.dates
  have t1 : ∀ d, d ≤ es.length → (es ++ r).take d = es.take d := fun d k => List.take_append_of_le_length k
  have p1 : ∀ d, d ≤ es.length → ptsAt X n P (es ++ r) u.g d = ptsAt X n P es u.g d := fun d k => by unfold ptsAt; rw [t1 d k]
  have p2 : evsAt X n (es ++ r) u.g u.d₀ u.d = evsAt X n es u.g u.d₀ u.d := by unfold evsAt; rw [t1 _ hd.2]
  have p3 : u.len X n P (es ++ r) = u.len X n P es := by unfold Use.len; rw [p1 _ (hd.1.trans hd.2)]
  have := h u ⟨⟨hd.1, hd.2.trans (by rw [List.length_append]; omega)⟩, hu.slab, hu.span, by rw [p3]; exact hu.pos, by rw [p2, p3]; exact hu.life⟩ x j h1 h2 h3
    (by rw [p1 _ (hd.1.trans hd.2), p3]; exact loss)
  rwa [p1 _ (hd.1.trans hd.2), p1 _ hd.2] at this

/-- **One outcome**: if the sample is dense on the true history, and the program is right on dense samples, then the run is the true history. -/
theorem run_true {Q M L X n t : ℕ} {χ : Fin Q → ℕ} {Ω : Type} {ω : Ω} {alg : Ω → List Op → Op → Ans} (h : AllDense M L X n (W.pts W.init) (W.events adv t) χ)
    (right : ∀ ops o, AllDense M L X n (W.pts W.init) (W.play (ops ++ [o])).2 χ → alg ω ops o = W.ans (W.play ops).1 o) :
    ∀ s ≤ t, runOf alg adv ω s = (trueOps W adv s, (W.hist adv s).2)
  | 0, _ => rfl
  | s + 1, hs => by
    have ih := run_true h right s (by omega)
    have d : AllDense M L X n (W.pts W.init) (W.play (trueOps W adv s ++ [adv (W.hist adv s).2])).2 χ := by
      have e : W.play (trueOps W adv s ++ [adv (W.hist adv s).2]) = _ := play_true (W := W) (adv := adv) (s + 1)
      obtain ⟨r, hr⟩ := events_prefix (W := W) (adv := adv) hs
      rw [e]
      rw [hr] at h
      exact h.front
    have a := right _ _ d
    rw [play_true] at a
    rw [runOf, ih]
    dsimp only
    rw [a]; rfl

/-- **"The actual transcript is the fixed true one."**  Let the program be right whenever the sample is dense on the events so far, those of the present operation included.
Then, with probability at least `1 - n^(-B)`, all answers in the run against the adversary are right, the operations are those of the true history, and the sample is dense on the events of this run. -/
theorem run_dense (B n X : ℕ) (hn : 1 ≤ n) (hX : X ≤ 12 * n) (W : World Op Ans) (hW : W.Ok X) (adv : List Ans → Op) (t : ℕ) (ht : t ≤ n ^ B)
    (alg : Omega (draws B n) (bits n) → List Op → Op → Ans)
    (right : ∀ χ ops o, AllDense (bins n) (bits n) X n (W.pts W.init) (W.play (ops ++ [o])).2 (num χ) → alg χ ops o = W.ans (W.play ops).1 o) :
    1 - (n : ℝ) ^ (-(B : ℝ)) ≤ Pr {χ : Omega (draws B n) (bits n) |
      (∀ s ≤ t, runOf alg adv χ s = (trueOps W adv s, (W.hist adv s).2)) ∧ AllDense (bins n) (bits n) X n (W.pts W.init) (W.play (runOf alg adv χ t).1).2 (num χ)} := by
  refine (all_dense B n X hn hX W hW adv t ht).trans (Pr_mono fun χ h => ?_)
  have k := run_true (ω := χ) (alg := alg) h (right χ)
  refine ⟨k, ?_⟩
  rw [k t le_rfl]
  change AllDense (bins n) (bits n) X n (W.pts W.init) (W.play (trueOps W adv t)).2 (num χ)
  rw [play_true]
  exact h

end RangeLIS.Curve.Sample
