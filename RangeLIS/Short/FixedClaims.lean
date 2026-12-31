import RangeLIS.Short.FixedDated

/-!
# lem:fixed, part 8: the claims of the common part

**`dated_ok`**: a right body gives the claims of the contract, with the exponent of direct reads that does not depend on the body.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Fixed

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L pow_mono six_le)
open RangeLIS.BelowHalf.Meet (Mat)

variable {W : Truth} {r : Life} {leg : Bool} {X : Body} {k : ℕ}

/-- The scores of the birth at the eastern border. -/
theorem base_reads {b : ℕ} {G : Given} {ω : ℕ} (hW : W.Ok b) (g : Right leg W G) (h : ∀ c i z, G.I.a ≤ c → c ≤ G.I.b → (shapeOf leg G).Feas i z → Has leg G c i →
    (((sceneT leg G (ptsOf W G.I G.I.D₀)).val.1 c) i z).val = cutOf leg W G G.I.D₀ c i z ∧ ((sceneT leg G (ptsOf W G.I G.I.D₀)).val.1 c i z).cost ≤ ω) :
    ((baseOf leg W G).read G.I.b).Reads (shapeOf leg G) (matOf leg W G G.I.D₀) ω := fun i z f => h G.I.b i z g.place.slab.2.1 le_rfl f fun hl => by
  subst hl
  have f' := feas_full.1 f
  exact (g.srcs.inside f'.1.1 f'.1.2).1.2

/-- The price of a command. -/
theorem dated_price (h : r.Right W) {b : ℕ} (hW : W.Ok b) (o : Once r) (g : Right leg W r.G) {i : ℕ} {D : ℕ} {c : Cmd} (e : r.cs[i]? = some (D, c)) :
    r.sprice (dated leg X) i = match (generalizing := false) c with
      | .event _ => 1 + bprice leg X W r i
      | .finish => ((baseOf leg W r.G).freshT leg (logAt W r i)).cost
      | .renew => 0 := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := play_dated (X := X) h hW o g i (List.getElem?_eq_some_iff.1 e).1.le
  unfold Life.sprice bprice
  rw [e]
  change ((r.splay (dated leg X) i).act leg D c).cost = _
  cases c with
  | event v =>
    simp only [DSt.act, cost_bind, cost_tick, cost_pure, Nat.add_zero, h1, h2, h3]; rfl
  | finish => simp only [DSt.act, cost_bind, cost_pure, Nat.add_zero, h1, h2]; rfl
  | renew => rfl

theorem dated_ok (b : ℕ) : ∃ a, ∀ (leg : Bool) (X : Body) (n H K Kb K' ω : ℕ) (P : Truth → Life → Prop), 2 ≤ n → BodyOk leg X ⟨b, n, H⟩ K Kb P → L n ^ a ≤ ω → 1 ≤ K → K ≤ K' → Kb + 3 * L n ^ a ≤ K' →
    SideClaims ⟨b, n, H⟩ ω K' (dated leg X) (fun W r => Once r ∧ Right leg W r.G ∧ P W r) massOf (fun _ _ => 0) massOf (shapeOf leg) (matOf leg) (fun r => r.G.N.g) (fun r => r.G.N.g ^ 2) := by
  obtain ⟨a₁, h₁⟩ := base_ok
  obtain ⟨a₂, h₂⟩ := fresh_ok b
  obtain ⟨a₃, h₃⟩ := scene_ok
  refine ⟨a₁ + a₂ + a₃, fun leg X n H K Kb K' ω P hn B hω K1 hK hKb => ?_⟩
  have up : ∀ x, x ≤ a₁ + a₂ + a₃ → L n ^ x ≤ L n ^ (a₁ + a₂ + a₃) := fun x hx => pow_mono _ hx
  have o1 := L_one n (a₁ + a₂ + a₃)
  refine ⟨fun W r hr ⟨o, g, p⟩ => ?_, fun W r hr ⟨o, g, p⟩ k hk => ?_, fun W r hr ⟨o, g, p⟩ k hk => ?_⟩
  · -- the birth
    have hW : W.n = n := hr.size
    obtain ⟨e, c⟩ := h₁ hr.truth g hr.right.list
    have c' := B.birth W r hr o g p
    rw [hW] at c
    have ec : ((dated leg X).birth r.G).cost = (baseT leg r.G).cost + (X.birth (baseOf leg W r.G)).cost := by
      simp only [dated, cost_bind, cost_pure, Nat.add_zero, e]
    rw [ec]
    change _ ≤ K' * massOf r
    change _ ≤ _ * massOf r at c
    have := Nat.mul_le_mul_right (massOf r) hKb
    have := Nat.mul_le_mul_right (massOf r) (up a₁ (by omega))
    rw [Nat.add_mul, Nat.mul_assoc] at *
    omega
  · -- the commands
    have hW : W.n = n := hr.size
    have S1 : 1 ≤ r.G.N.S := by
      have := hr.nums.2.bins
      have h1 : 1 ≤ Curve.Sample.bins n * r.G.N.g ^ 2 := Nat.mul_pos (by
        unfold Curve.Sample.bins; have := (Curve.Sample.bits_pos n).resolve_right (by omega); positivity) (Nat.pow_pos (by have : 16 ≤ r.G.N.g := hr.nums.2.g16; omega))
      exact h1.trans this
    have main : ∀ k ≤ r.cs.length, ∑ i ∈ Finset.range k, r.sprice (dated leg X) i ≤ ∑ i ∈ Finset.range k, bprice leg X W r i + r.events k + r.finishes k * (L n ^ a₂ * (massOf r + r.events k)) := fun k => by
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have ih := ih (by omega)
        have e : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem (by omega)
        generalize r.cs[k] = c at e
        obtain ⟨D, c⟩ := c
        rw [Finset.sum_range_succ, Finset.sum_range_succ, dated_price hr.right hr.truth o g e, finishes_succ e, Life.events_succ e]
        cases c with
        | event v =>
          simp only [Cmd.event?, Cmd.isFinish, Option.isSome_some, if_true, Bool.false_eq_true, if_false, Nat.add_zero]
          have : r.finishes k * (L n ^ a₂ * (massOf r + r.events k)) ≤ r.finishes k * (L n ^ a₂ * (massOf r + (r.events k + 1))) := by gcongr; omega
          omega
        | finish =>
          have q := hr.right.calm_step e rfl
          have f0 := (hr.right.finish k D e).1
          rw [once_saved o, Place.own_split (hr.right.dates k).1.1 (hr.right.le_succ e), q, List.append_nil] at f0
          have c1 := (h₂ hr.truth g hr.right.list (hr.right.dates k).1.1 f0).1
          rw [hW, ← hr.right.count k] at c1
          simp only [Cmd.event?, Cmd.isFinish, Option.isSome_none, if_true, Bool.false_eq_true, if_false, Nat.add_zero, Nat.add_mul, Nat.one_mul]
          change ((baseOf leg W r.G).freshT leg (logAt W r k)).cost ≤ _ * (massOf r + r.events k) at c1
          omega
        | renew => exact (o _ (List.mem_of_getElem? e) rfl).elim
    have m := main k hk
    have b1 := B.run W r hr o g p k hk
    have f1 := (finishes_le hr.right o k hk).1
    unfold runB
    simp only [Nat.mul_zero, Nat.add_zero]
    have x1 : r.finishes k * (L n ^ a₂ * (massOf r + r.events k)) ≤ L n ^ (a₁ + a₂ + a₃) * (r.finishes k * massOf r) + L n ^ (a₁ + a₂ + a₃) * (r.events k * r.G.N.S) := by
      calc _ ≤ r.finishes k * (L n ^ (a₁ + a₂ + a₃) * (massOf r + r.events k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (up a₂ (by omega)))
        _ = L n ^ (a₁ + a₂ + a₃) * (r.finishes k * massOf r) + r.finishes k * (L n ^ (a₁ + a₂ + a₃) * r.events k) := by ring
        _ ≤ L n ^ (a₁ + a₂ + a₃) * (r.finishes k * massOf r) + 1 * (L n ^ (a₁ + a₂ + a₃) * (r.events k * r.G.N.S)) := by gcongr; exact Nat.le_mul_of_pos_right _ S1
        _ = _ := by ring
    have x2 : r.events k ≤ L n ^ (a₁ + a₂ + a₃) * (r.events k * r.G.N.S) := (Nat.le_mul_of_pos_right _ S1).trans (Nat.le_mul_of_pos_left _ o1)
    have x3 := Nat.mul_le_mul_right (r.events k * r.G.N.S) hKb
    have x4 := Nat.mul_le_mul_right (r.finishes k * massOf r) (show L n ^ (a₁ + a₂ + a₃) ≤ K' by omega)
    rw [Nat.mul_add]
    rw [Nat.add_mul, Nat.mul_assoc] at x3
    omega
  · -- the helper
    have hW : W.n = n := hr.size
    intro e
    have R := hr.right
    have sl := R.dates k
    obtain ⟨⟨p1, p2, p3⟩, p4, p5⟩ := play_dated (X := X) R hr.truth o g k hk
    have se : e = (logAt W r k).length := by simp only [e, logAt, once_saved o, List.length_reverse]
    have path : Low.Near (shapeOf leg r.G) e (matOf leg W r.G r.G.I.D₀) (matOf leg W r.G (r.date k)) := by
      have := mat_path hr.truth g sl.1.1
      simp only [e, once_saved o]; exact this
    have old : ((r.splay (dated leg X) k).B.read (r.splay (dated leg X) k).B.G.I.b).Reads (shapeOf leg r.G) (matOf leg W r.G r.G.I.D₀) ω := by
      rw [p1]
      exact base_reads hr.truth g fun c i z q1 q2 f q3 => by
        obtain ⟨u1, u2⟩ := (h₃ r.G.I.D₀ hr.truth g).2.1 c i z q1 q2 f q3
        rw [hW] at u2
        exact ⟨u1, u2.trans ((up a₃ (by omega)).trans hω)⟩
    change ((r.splay (dated leg X) k).side).Good _ _ _ _ _ _ _ _ _
    rw [once_saved o]
    by_cases f : r.fin k
    · have e1 : 1 ≤ e := by rw [se, logAt, List.length_reverse]; exact fin_pos R o hk f
      have fr := h₂ hr.truth g R.list sl.1.1 (fin_pos R o hk f)
      rw [hW] at fr
      obtain ⟨-, f1, f2, f3⟩ := fr
      have A : L n ^ a₂ ≤ ω := (up a₂ (by omega)).trans hω
      unfold DSt.side
      rw [p4 f]
      simp only [if_pos f]
      refine ⟨old, path, ?_, fun _ => Entry.Reads.mono f1 A, fun _ => Low.exact_congr f2 (fun _ _ _ => rfl) A⟩
      have se' : (r.G.I.own W r.G.I.D₀ (r.date k)).length = e := by rw [se, logAt, List.length_reverse]
      rw [se'] at f3
      exact Curve.Little.good_mono f3 (fun _ _ _ => rfl) A (Nat.mul_le_mul_right _ A) (Nat.mul_le_mul_right _ A)
    · unfold DSt.side
      rw [p5 f]
      simp only [if_neg f]
      refine ⟨old, path, ?_, fun q => (f q).elim, fun q => (f q).elim⟩
      change (if (r.splay (dated leg X) k).k = 0 then _ else _ : Screen).Good _ _ _ _ _
      rcases Nat.eq_zero_or_pos e with e0 | e1
      · rw [if_pos (by rw [p3, ← e0, se]; rfl)]
        have n0 : r.G.I.own W r.G.I.D₀ (r.date k) = [] := List.length_eq_zero_iff.1 (by rw [se, logAt, List.length_reverse] at e0; exact e0)
        refine Curve.Little.good_mono (zero_good (D := fun _ _ => 0) (fun _ _ => rfl) (show 1 ≤ K' by omega)) (fun i z _ => ?_) le_rfl (Nat.zero_le _) (Nat.zero_le _)
        have : matOf leg W r.G (r.date k) = matOf leg W r.G r.G.I.D₀ := by unfold matOf cutOf ptsOf; rw [pop_calm hr.truth sl.1.1 n0]
        rw [this]; ring
      · rw [if_neg (by rw [p3]; change ¬ (logAt W r k).length = 0; omega), p1, p2, p3]
        have s := B.screen W r hr o g p k hk f (by rw [← se]; exact e1)
        have q : (logAt W r k).length = e := se.symm
        change ((X.screen (baseOf leg W r.G) (bst leg X r k) (logAt W r k) (logAt W r k).length)).Good _ _ _ _ _
        rw [q] at s ⊢
        exact Curve.Little.good_mono s (fun _ _ _ => rfl) hK (by gcongr) (by gcongr)

end RangeLIS.Short.Fixed
