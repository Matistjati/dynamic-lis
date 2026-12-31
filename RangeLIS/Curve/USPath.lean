import RangeLIS.Curve.TKitGood

/-!
# An ordinary term between two dates

**Paper:** `lem:joint`, `lem:layer-solvers`.

P1: the raw matrix of a term at its reference date and at a later one.  R3 asks for a sequence of signed masks through matrices of increasing differences (`Path`); here for the raw scores on the pairs `x ≤ j` of a box, one mask for each event in the span (`flat_path`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open RangeLIS.BelowHalf.Meet (Shape Mat Rising Boxed)
open RangeLIS.PaperText.Below (OneEach)
open RangeLIS.Curve.Ind

variable {B : ℕ} {W : Truth} {I : Ind.Place} {G : History} {w now : ℕ} {b : Box}

theorem half_feas {x j : ℤ} : (One.half b).Feas x j ↔ b.Has x j ∧ x ≤ j := by
  unfold Shape.Feas Shape.Row One.half Box.Has; simp only [max_le_iff]; omega

/-- The raw scores of the date `s` on the term, those of the date `t` elsewhere. -/
noncomputable def refOf (W : Truth) (I : Ind.Place) (b : Box) (s t : ℕ) : Mat := by
  classical exact fun x j => if (One.half b).Feas x j then I.score W s x j else I.score W t x j

theorem ref_on {s t : ℕ} {x j : ℤ} (h : (One.half b).Feas x j) : refOf W I b s t x j = I.score W s x j := if_pos h

theorem ref_self (t : ℕ) : refOf W I b t t = I.score W t := by funext x j; unfold refOf; split_ifs <;> rfl

/-- The pairs `x ≤ j` of a box have increasing differences at every date. -/
theorem half_rising (hW : W.Ok B) (hI : I.Ok W) (s t : ℕ) : Rising (One.half b) (refOf W I b s t) := by
  have one : OneEach (I.file W s) := (PaperText.Below.ptsAt_run hW.run hW.one I.g (le_refl s)).1
  intro u v j k h1 h2 h3 h4 h5
  have h5' : k < b.c₂ + 1 := h5
  have h1' : b.r₁ ≤ u ∧ u < b.r₂ + 1 := h1
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5⟩ := half_feas.1 h3
  have f : ∀ x y, (x = u ∨ x = v) → (y = j ∨ y = k) → (One.half b).Feas x y := fun x y hx hy => half_feas.2 ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩
  rw [ref_on (f u k (.inl rfl) (.inr rfl)), ref_on (f v j (.inr rfl) (.inl rfl)), ref_on (f u j (.inl rfl) (.inl rfl)), ref_on (f v k (.inr rfl) (.inr rfl))]
  have := PaperText.E.tr_monge (P := I.file W s) (fun c hc d hd e => one c hc d hd e) hI.slab.2.1 h2 a5 h4
  unfold Ind.Place.score
  exact_mod_cast this

/-- **One mask for each event in the span**, through matrices with increasing differences. -/
theorem flat_path (hW : W.Ok B) (hI : I.Ok W) (h : Shows W I G now) (hG : G.Good w) (hb : I.d ≤ b.r₁ ∧ b.c₂ ≤ I.e) {v t : ℕ} (h1 : I.D₀ ≤ v) (h2 : v ≤ t) (h3 : t ≤ now) :
    Path (One.half b) (evs (I.seen W b) v t) (refOf W I b v t) (I.score W t) := by
  suffices ∀ s, v ≤ s → s ≤ t → Path (One.half b) (evs (I.seen W b) v s) (refOf W I b v t) (refOf W I b s t) by
    have := this t h2 le_rfl
    rwa [ref_self] at this
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => intro _; unfold evs; rw [Finset.Ico_self]; exact .refl (half_rising hW hI v t)
  | succ s hs ih =>
    intro hst
    have P := ih (by omega)
    have e : evs (I.seen W b) v (s + 1) = evs (I.seen W b) v s + I.seen W b s := by unfold evs; exact Finset.sum_Ico_succ_top hs _
    have e1 : I.seen W b s = G.count b (I.loc W s) (I.loc W (s + 1)) := by
      rw [← h.count_evs hb (h1.trans hs) (Nat.le_succ s) (hst.trans h3)]; simp [evs]
    have own : I.loc W (s + 1) = I.loc W s ∨ I.loc W (s + 1) = I.loc W s + 1 := by
      have a1 : I.loc W (s + 1) = I.loc W s + (I.own W s (s + 1)).length := Ind.Place.loc_add (h1.trans hs) (Nat.le_succ s)
      have a2 := Ind.Place.own_one (W := W) (I := I) s
      omega
    have raw : ∀ r, v ≤ r → r ≤ t → ∀ x j, (One.half b).Feas x j → I.score W r x j = G.T (I.loc W r) x j := fun r r1 r2 x j f => by
      obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5⟩ := half_feas.1 f
      exact h.raw (h1.trans r1) (r2.trans h3) ⟨by omega, a5, by omega⟩
    -- nothing happens on the term
    have calm : (∀ x j, (One.half b).Feas x j → G.T (I.loc W (s + 1)) x j = G.T (I.loc W s) x j) → refOf W I b (s + 1) t = refOf W I b s t := fun k => by
      funext x j
      by_cases f : (One.half b).Feas x j
      · rw [ref_on f, ref_on f, raw _ (by omega) hst x j f, raw _ hs (by omega) x j f, k x j f]
      · unfold refOf; rw [if_neg f, if_neg f]
    rcases own with c | c
    · have z : I.seen W b s = 0 := by
        rw [e1, c]; exact Nat.le_zero.1 ((G.count_le b _ _).trans (by omega))
      rw [e, z, calm fun x j _ => by rw [c]]; exact P
    · obtain ⟨A, hA, inside, σ, hσ, step⟩ := hG.event (I.loc W s)
      by_cases k : b.Sees (G.y (I.loc W s + 1))
      · have z : I.seen W b s = 1 := by
          have a1 : I.seen W b s ≤ 1 := by rw [e1, c]; exact (G.count_le b _ _).trans (by omega)
          have a2 : 0 < I.seen W b s := by rw [e1, c]; exact G.count_pos.2 ⟨_, Finset.mem_Ico.2 ⟨le_rfl, Nat.lt_succ_self _⟩, k⟩
          omega
        rw [e, z]
        have box : Boxed fun x j => A x j ∧ (One.half b).Feas x j := fun p q j k' z x a1 a2 b1 b2 b3 b4 => by
          have m := hA p q j k' z x a1.1 a2.1 b1 b2 b3 b4
          have l := inside z x m
          have f1 := half_feas.1 a1.2
          have f2 := half_feas.1 a2.2
          unfold Box.Has at f1 f2
          exact ⟨m, half_feas.2 ⟨⟨by omega, by omega⟩, by omega⟩⟩
        refine P.step ?_ (half_rising hW hI (s + 1) t)
        have d : ∀ x j, (One.half b).Feas x j → refOf W I b (s + 1) t x j = G.T (I.loc W s + 1) x j ∧ refOf W I b s t x j = G.T (I.loc W s) x j := fun x j f => by
          rw [ref_on f, ref_on f, raw _ (by omega) hst x j f, raw _ hs (by omega) x j f, c]; exact ⟨rfl, rfl⟩
        rcases hσ with rfl | rfl
        · refine OneStep.of box (fun _ _ a => a.2) true fun x j f => ⟨fun a => ?_, fun a => ?_⟩
          · rw [(d x j f).1, (d x j f).2, (step x j).1 a.1]; rfl
          · rw [(d x j f).1, (d x j f).2, (step x j).2 fun m => a ⟨m, f⟩]
        · refine OneStep.of box (fun _ _ a => a.2) false fun x j f => ⟨fun a => ?_, fun a => ?_⟩
          · rw [(d x j f).1, (d x j f).2, (step x j).1 a.1]; rfl
          · rw [(d x j f).1, (d x j f).2, (step x j).2 fun m => a ⟨m, f⟩]
      · have z : I.seen W b s = 0 := by
          by_contra m
          rw [e1, c] at m
          obtain ⟨r, r1, r2⟩ := G.count_pos.1 (Nat.pos_of_ne_zero m)
          rw [Finset.mem_Ico] at r1
          rw [show r = I.loc W s by omega] at r2
          exact k r2
        rw [e, z, calm fun x j f => by
          rw [c]
          refine (step x j).2 fun m => k ?_
          have l := inside x j m
          have f1 := half_feas.1 f
          unfold Box.Has at f1
          exact ⟨by omega, by omega⟩]
        exact P

/-- A screen of the zero-extended difference is one for a term from its reference. -/
theorem half_screen {Q : Screen} {s t : ℕ} {κ φ ρ κ' φ' ρ' : ℕ} (h : Q.Good (boxS b) (onF (fun x j => x ≤ j) fun x j => I.score W t x j - I.score W s x j) κ φ ρ) (h1 : κ ≤ κ') (h2 : φ ≤ φ') (h3 : ρ ≤ ρ') :
    Q.Good (One.half b) (fun x j => I.score W t x j - refOf W I b s t x j) κ' φ' ρ' := by
  have sub : ∀ x j, (One.half b).Feas x j → (boxS b).Feas x j := fun x j f => feas_full.2 (half_feas.1 f).1
  have val : ∀ x j, (One.half b).Feas x j → onF (fun x j => x ≤ j) (fun x j => I.score W t x j - I.score W s x j) x j = I.score W t x j - refOf W I b s t x j := fun x j f => by
    unfold onF; rw [if_pos (half_feas.1 f).2, ref_on f]
  constructor
  · intro L hL ho
    obtain ⟨a, c⟩ := h.points L (fun x hx => sub _ _ (hL x hx)) ho
    exact ⟨a.trans (List.map_congr_left fun x hx => val _ _ (hL x hx)), c.trans (Nat.add_le_add (Nat.mul_le_mul_right _ h1) h3)⟩
  · intro L hL ho
    obtain ⟨a, c, d⟩ := h.test L (fun x hx => ⟨(hL x hx).1, fun p j k => sub p j ((hL x hx).2 p j k)⟩) ho
    refine ⟨?_, c.trans h2, d.trans (Nat.add_le_add (Nat.mul_le_mul_right _ h1) h3)⟩
    rw [List.forall₂_iff_get] at a ⊢
    refine ⟨a.1, fun i i1 i2 c hc p j k => ?_⟩
    rw [← val p j ((hL _ (List.get_mem L ⟨i, i1⟩)).2 p j k)]
    exact a.2 i i1 i2 c hc p j k

end RangeLIS.Curve.Quest
