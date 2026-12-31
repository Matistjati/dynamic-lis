import RangeLIS.Short.GroupSum

/-!
# Short proof: lem:charge, in the form in which thm:calc adds the prices and flags

**Paper:** `lem:charge`: "The sum of `k_t` over all terms whose ends are asked is `≲ k`."  `thm:calc`: "The slabs are disjoint, so the flags and prices of all groups together are paid by `k`."

* `charge_sum`: the sum of `k_t = (patches of F^{f-1} that are mixed on N × Ξ) + (events that concern the term)` over the asked terms of one group is at most `7 ω² k`.
* `evts_slabs`: an event is in at most one slab, so `Σ_{1 ≤ f ≤ t} e_f ≤ k`; `evts_all`: with `e_0 = k` at most `2 k`.
* `groups_sum`: the numbers `groupN` of the times of the three lemmas, summed over all groups.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Curve (Box Ordered)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Short.Pass

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ}

open Classical in
/-- **lem:charge** for one group. -/
theorem charge_sum (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {Pt : ℕ → ℤ → ℤ → Prop} (H : Chain C W u D f Pt) {bs : List Box} (o : Ordered bs) (ne : ∀ b ∈ bs, b.r₁ ≤ b.r₂ ∧ b.c₁ ≤ b.c₂)
    {ι : Type} [Fintype ι] {P : ι → Placed} (T : Tree P ω ω) {lo hi : ι → ℤ} :
    ∑ t ∈ Finset.univ.filter (fun t => NameHull bs (P t).toTerm (lo t) (hi t)), (nFam (3 * (C.I.own W u D).length) Pt (P t).toTerm (lo t) (hi t) + seen W (C.slab C.I f) u D (P t).X₀ (P t).C₁) ≤ 7 * (ω * ω) * (C.I.own W u D).length := by
  obtain ⟨M, hM, -, -⟩ := H
  have few := fun v => con_few (C := C) (W := W) (u := u) (D := D) (f := f) T v
  have c1 := lem_charge T o ne (lo := lo) (hi := hi) (A := Pt) (m := 3 * (C.I.own W u D).length) (fun j hj => hM.boxed hj) (con := fun v t => con C W u D f (P t) v) few
  unfold charge at c1
  have cs : ∀ t, (Finset.univ.filter fun v => con C W u D f (P t) v).card = seen W (C.slab C.I f) u D (P t).X₀ (P t).C₁ := fun t => by
    rw [← con_card hf.1]
  simp only [cs] at c1
  rw [Finset.sum_add_distrib] at c1
  rw [Finset.sum_add_distrib]
  have k := Nat.mul_le_mul_left (ω * ω) (evts_le A hf)
  have e : ω * ω * C.evts W u D f + 2 * ω * ω * (3 * (C.I.own W u D).length) = ω * ω * C.evts W u D f + 6 * (ω * ω * (C.I.own W u D).length) := by ring
  have e' : 7 * (ω * ω) * (C.I.own W u D).length = 7 * (ω * ω * (C.I.own W u D).length) := by ring
  unfold nFam
  rw [e']; rw [e] at c1
  omega

/-- **The slabs are disjoint.** -/
theorem evts_slabs (A : At b n ω κ cφ cρ C W K X u D src) : ∀ c ≤ C.t, ∑ f ∈ Finset.range c, C.evts W u D (f + 1) ≤ (C.I.own W u D).length := by
  classical
  have key : ∀ c ≤ C.t, ∑ f ∈ Finset.range c, C.evts W u D (f + 1) ≤ (({C.I with a := C.cut 0, b := C.cut c} : Place).own W u D).length := fun c => by
    induction c with
    | zero => intro _; simp
    | succ c ih =>
      intro hc
      have ih := ih (by omega)
      have c0 := cuts_mono A 0 c (by omega) (by omega)
      have c1 := cuts_mono A c (c + 1) (by omega) hc
      rw [Finset.sum_range_succ]
      refine (Nat.add_le_add_right ih _).trans ?_
      show _ + ((C.slab C.I (c + 1)).own W u D).length ≤ _
      unfold Place.own
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      show List.countP _ (PaperText.Below.evsAt W.X W.n W.es C.I.g u D) + List.countP _ (PaperText.Below.evsAt W.X W.n W.es C.I.g u D) ≤ List.countP _ (PaperText.Below.evsAt W.X W.n W.es C.I.g u D)
      generalize PaperText.Below.evsAt W.X W.n W.es C.I.g u D = l
      induction l with
      | nil => simp
      | cons v l il =>
        simp only [List.countP_cons]
        have a : ¬ (v.InBox (C.cut 0) (C.cut c) C.I.d C.I.e ∧ v.InBox (C.cut (c + 1 - 1)) (C.cut (c + 1)) C.I.d C.I.e) := by
          unfold PaperText.Below.Ev.InBox; simp only [Nat.add_sub_cancel]; omega
        have a1 : v.InBox (C.cut 0) (C.cut c) C.I.d C.I.e → v.InBox (C.cut 0) (C.cut (c + 1)) C.I.d C.I.e := by unfold PaperText.Below.Ev.InBox; omega
        have a2 : v.InBox (C.cut (c + 1 - 1)) (C.cut (c + 1)) C.I.d C.I.e → v.InBox (C.cut 0) (C.cut (c + 1)) C.I.d C.I.e := by unfold PaperText.Below.Ev.InBox; simp only [Nat.add_sub_cancel]; omega
        have fin : ∀ {p q r : Prop} [Decidable p] [Decidable q] [Decidable r], ¬ (p ∧ q) → (p → r) → (q → r) → (if decide p = true then 1 else 0) + (if decide q = true then 1 else 0) ≤ if decide r = true then 1 else 0 := by
          intro p q r _ _ _ h1 h2 h3
          by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp_all
        have := fin a a1 a2
        exact le_trans (le_of_eq (Nat.add_add_add_comm _ _ _ _)) (Nat.add_le_add il this)
  intro c hc
  refine (Finset.sum_le_sum_of_subset (Finset.range_mono hc)).trans ((key C.t le_rfl).trans (le_of_eq ?_))
  rw [A.calc_.cuts.2.1.1, A.calc_.cuts.2.1.2]

/-- With the entries at the first cut: `Σ_{f ≤ t} e_f ≤ 2 k`. -/
theorem evts_all (A : At b n ω κ cφ cρ C W K X u D src) {c : ℕ} (hc : c ≤ C.t) : ∑ f ∈ Finset.range (c + 1), C.evts W u D f ≤ 2 * (C.I.own W u D).length := by
  rw [Finset.sum_range_succ']
  have := evts_slabs A c hc
  have e : C.evts W u D 0 = (C.I.own W u D).length := rfl
  omega

/-- **The sum of the times** of one operation in each group. -/
theorem groups_sum (A : At b n ω κ cφ cρ C W K X u D src) (l : ℕ → ℕ) : ∑ f ∈ Finset.range C.t, groupN κ cφ cρ (l f) (C.I.own W u D).length (C.evts W u D (f + 1)) ≤
    κ * (C.t * (1 + (C.I.own W u D).length) + ∑ f ∈ Finset.range C.t, l f + cφ * (C.I.own W u D).length) + cρ * (C.I.own W u D).length := by
  have s := evts_slabs A C.t le_rfl
  unfold groupN
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ ?_) (Nat.mul_le_mul_left _ s)
  have := Nat.mul_le_mul_left cφ s
  rw [Nat.mul_add]
  omega
end

end RangeLIS.Short.Grp
