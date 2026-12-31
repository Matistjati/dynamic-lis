import RangeLIS.Short.ContactsHit
import RangeLIS.Short.ContactsPatch

/-!
# Short proof, §12: the extended transfers and legs satisfy the assumptions of `Contacts*` and `Vote*`

**Paper:** `lem:steep` (a), (b), used in `lem:contacts`, `lem:group-points`, `lem:group-boxes`.

* `group_real`: sources up to the cut `a` and the extended transfer of the slab `(a,b]` are a group in the sense of `Group.Ok`.
* `layer_real`: any chain of pivots of the slab, with the extended legs, is a layer in the sense of `Layer.Ok` for every term whose sites are at most its ends.
* `path_count`: of `k` events only those that concern the term count for its legs: the assumptions `fst` and `snd` of `GroupStep.Changes`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Pass

open WaveLIS
open RangeLIS.Curve
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Boxed Edit)
open RangeLIS.BelowHalf.Ord (Northwest)
open RangeLIS.BelowHalf.Sel (Marks)

variable {Z : List WaveLIS.Point} {a b Ω : ℤ}

/-- The names `i₀ … i₁` are the sources `v i`, not east of the cut `a`; `F i` are the extended scores up to the cut `a`, `T_f` is the extended transfer of `(a,b]`. -/
theorem group_real (hZ : Sorted Z) (hn : (Z.map Prod.snd).Nodup) (hΩ : 1 ≤ Ω) (hab : a ≤ b) {i₀ i₁ h₀ h₁ : ℤ} {v : ℤ → WaveLIS.Point} (nw : Northwest (fun i => i₀ ≤ i ∧ i ≤ i₁) v) (hv : ∀ i, i₀ ≤ i → i ≤ i₁ → (v i).1 ≤ a) :
    (⟨i₀, i₁, h₀, h₁, fun i => source Z a Ω (v i), transfer Z a b Ω⟩ : Group).Ok where
  famF := ord_iff.2 ((steep_a_order hZ hn hΩ h₀ h₁ h₀ h₁ (le_refl a) (marks_ends (le_refl a) h₀ h₁)).2.2.2 i₀ i₁ v nw hv)
  ordT := ord_iff.2 (steep_a_order hZ hn hΩ h₀ h₁ h₀ h₁ hab (marks_ends hab h₀ h₁)).1

/-- The pivots `mk 1, …, mk W`, by increasing heights, with the extended legs. -/
theorem layer_real (hZ : Sorted Z) (hn : (Z.map Prod.snd).Nodup) {h₀ h₁ : ℤ} (hh : h₀ ≤ h₁) (hΩ : h₁ - h₀ < Ω) (hab : a ≤ b) {W : ℤ} {mk : ℤ → WaveLIS.Point} (hm : Marks a b 1 W mk) (hk : ∀ p, 1 ≤ p → p ≤ W → h₀ ≤ (mk p).2 ∧ (mk p).2 ≤ h₁)
    {t : Term} (ht : t.In h₀ h₁) (le : t.X₁ ≤ t.C₀) : (⟨W, legFirst Z a mk Ω, legSecond Z b mk Ω⟩ : Layer).Ok t (transfer Z a b Ω) := by
  obtain ⟨-, o1, o2, -⟩ := steep_a_order hZ hn (show 1 ≤ Ω by omega) t.X₀ t.X₁ t.C₀ t.C₁ hab hm
  refine ⟨ord_iff.2 o1, ord_iff.2 o2, fun x p z hx h1 h2 hz => ?_⟩
  exact (steep_b hZ hn hΩ (hm.1 p h1 h2) (hk p h1 h2) (ht.x₀.trans hx.1) (hx.2.trans (le.trans hz.1)) (hz.2.trans ht.c₁)).1

theorem edit_congr {S : Shape} {M N M' N' : Mat} {A : ℤ → ℤ → Prop} (e : Edit S M M' A) (h : ∀ p j, S.Feas p j → N p j = M p j) (h' : ∀ p j, S.Feas p j → N' p j = M' p j) : Edit S N N' A :=
  ⟨e.sub, e.box, fun p j k => by rw [h p j (e.sub p j k), h' p j (e.sub p j k)]; exact e.gain p j k, fun p j f k => by rw [h p j f, h' p j f]; exact e.same p j f k⟩

open Classical in
/-- **Only the events that concern the term count.**  The legs have the states `M 0, …, M k`; an event with `¬con v` does not change them on the term.  If at least one event concerns the term, then the legs change by as many patches as there are such events. -/
theorem path_count {r₀ r₁ c₀ c₁ : ℤ} {M : ℕ → Mat} {A : ℕ → ℤ → ℤ → Prop} {k : ℕ} (h : PatchSeq (full r₀ r₁ c₀ c₁) k M A) (con : ℕ → Prop) (same : ∀ v < k, ¬con v → ∀ p j, (full r₀ r₁ c₀ c₁).Feas p j → M (v + 1) p j = M v p j) (one : ∃ v < k, con v) :
    Curve.Path (full r₀ r₁ c₀ c₁) (Finset.univ.filter fun v : Fin k => con v).card (M 0) (M k) := by
  set S := full r₀ r₁ c₀ c₁
  have cg : ∀ {M N : Mat}, Rising S M → (∀ p j, S.Feas p j → N p j = M p j) → Rising S N := fun {M N} hM e => ord_iff.1 fun s t j l h1 h2 h3 h4 h5 h6 => by
    have f : ∀ p j, (r₀ ≤ p ∧ p ≤ r₁) → (c₀ ≤ j ∧ j ≤ c₁) → N p j = M p j := fun p j a b => e p j (feas_full.2 ⟨a, b⟩)
    rw [f s j (by omega) (by omega), f s l (by omega) (by omega), f t j (by omega) (by omega), f t l (by omega) (by omega)]
    exact ord_iff.2 hM s t j l h1 h2 h3 h4 h5 h6
  have fin : (Finset.univ.filter fun v : Fin k => con v).card = ((Finset.range k).filter con).card := by
    rw [Finset.card_filter, Finset.card_filter, ← Fin.sum_univ_eq_sum_range (fun v => if con v then 1 else 0) k]
  rw [fin]
  have main : ∀ n ≤ k, (((Finset.range n).filter con).card = 0 ∧ ∀ p j, S.Feas p j → M n p j = M 0 p j) ∨ (0 < ((Finset.range n).filter con).card ∧ ∀ N : Mat, (∀ p j, S.Feas p j → N p j = M n p j) → Curve.Path S ((Finset.range n).filter con).card (M 0) N) := fun n => by
    induction n with
    | zero => exact fun _ => Or.inl ⟨by simp, fun _ _ _ => rfl⟩
    | succ n ih =>
      intro hn
      have hlt : n < k := hn
      by_cases c : con n
      · have e : ((Finset.range (n + 1)).filter con).card = ((Finset.range n).filter con).card + 1 := by
          rw [Finset.range_add_one, Finset.filter_insert, if_pos c, Finset.card_insert_of_notMem (by simp)]
        refine Or.inr ⟨by omega, fun N hN => ?_⟩
        rw [e]
        have r := cg (h.rising (n + 1) hn) hN
        rcases ih hlt.le with ⟨z, eq⟩ | ⟨-, p⟩
        · rw [z]
          refine Curve.Path.step (Curve.Path.refl (h.rising 0 (Nat.zero_le _))) ⟨A n, ?_⟩ r
          exact (h.step n hlt).imp (fun s => edit_congr s (fun p j f => (eq p j f).symm) hN) fun s => edit_congr s hN fun p j f => (eq p j f).symm
        · refine Curve.Path.step (p (M n) fun _ _ _ => rfl) ⟨A n, ?_⟩ r
          exact (h.step n hlt).imp (fun s => edit_congr s (fun _ _ _ => rfl) hN) fun s => edit_congr s hN fun _ _ _ => rfl
      · have e : (Finset.range (n + 1)).filter con = (Finset.range n).filter con := by
          rw [Finset.range_add_one, Finset.filter_insert, if_neg c]
        rw [e]
        rcases ih hlt.le with ⟨z, eq⟩ | ⟨pos, p⟩
        · exact Or.inl ⟨z, fun p j f => (same n hlt c p j f).trans (eq p j f)⟩
        · exact Or.inr ⟨pos, fun N hN => p N fun q j f => (hN q j f).trans (same n hlt c q j f)⟩
  rcases main k le_rfl with ⟨z, -⟩ | ⟨-, p⟩
  · obtain ⟨v, hv, c⟩ := one
    have : v ∈ (Finset.range k).filter con := Finset.mem_filter.2 ⟨Finset.mem_range.2 hv, c⟩
    rw [Finset.card_eq_zero.1 z] at this
    exact absurd this (Finset.notMem_empty _)
  · exact p (M k) fun _ _ _ => rfl

end RangeLIS.Short.Pass
