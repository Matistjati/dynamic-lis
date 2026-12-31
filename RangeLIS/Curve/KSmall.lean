import RangeLIS.Curve.KSmallKit
import RangeLIS.Curve.KFromCell

/-!
# The part of the small triangles, from the lives and the contract

**Paper:** `lem:small`, `lem:small-lists`.

* `Triangle`, `GenAt.triangle`: the contract `SmallOk` at a small generation of the state: its terms in the kit of the group, (24), and its costs.
* `lifeCost_small`: the account `true` of a small triangle is its whole life, the account `false` is empty.
* **`small_from`**: `SmallPart` from `LivesPart` and `SmallOk`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {B : ℕ} {N : Num} {A A' : Maker} {W : Truth} {k D u v : ℕ} {g : Gen} {P : Plan} {shut : Bool} {K : ℕ}

/-- The plot of the region `P`, born at `u`, in the group at the place `I`. -/
abbrev plotIn (N : Num) (W : Truth) (I : Place) (P : Plan) (u : ℕ) : Plot := plotOf ⟨N, W.seed, bits W.n, I⟩ P u

/-- **What the contract gives for one small generation of the state.** -/
structure Triangle (W : Truth) (r : Script (composeMake T B N A A')) (k D : ℕ) (g : Gen) (P : Plan) (u v : ℕ) (shut : Bool) (K : ℕ) : Prop where
  terms : ∀ C ∈ g.terms, let Y := GroupSt.terms (r.play W.seed k)
    if Y.high C then HighTerm N K W r.I (meaning W r) (depthAt W r k) Y D g C else FlatTerm K W r.I (meaning W r) Y D g C ∧ Renews N K W r.I (meaning W r) Y D g C
  sum : let Y := GroupSt.terms (r.play W.seed k)
    (g.terms.map fun C => 1 + if Y.high C then ((Y.stand C).map fun l => (l.p₁ + 1 - l.p₀).toNat).sum else 0).sum * N.S ≤ K * (N.S + P.p)
  life : (T.small.at W r.I (plotIn N W r.I P u) v false).cost ≤ dueT N K W r.I (plotIn N W r.I P u) v
  close : shut = true → (T.small.at W r.I (plotIn N W r.I P u) v true).cost ≤ (T.small.at W r.I (plotIn N W r.I P u) v false).cost + K * (N.S + held ((meaning W r).recs (r.I.loc W v)) g.dom)

theorem sum_of_get {α β : Type} (f : α → ℕ) (h : β → ℕ) : ∀ (L : List α) (M : List β), L.length = M.length → (∀ (i : ℕ) (a : α) (b : β), L[i]? = some a → M[i]? = some b → f a = h b) → (L.map f).sum = (M.map h).sum
  | [], [], _, _ => rfl
  | a :: L, b :: M, e, H => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, H 0 a b rfl rfl, sum_of_get f h L M (by simpa using e) fun i => H (i + 1)]

theorem small_triangle (hS : SmallOk B T.small) : ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K₁ K : ℕ) (A A' : Maker) (W : Truth) (r : Script (composeMake T B st.N A A')) (k D : ℕ) (g : Gen) (P : Plan) (u v : ℕ) (shut : Bool),
    Big B b p st κ₀ K₁ K → W.Ok B → W.n = p.n → GenAt W r k D g P u v shut → g.dom.Small → (∀ C ∈ g.terms, (meaning W r).PC C = 0 ∧ (meaning W r).AC C = 0) → Triangle W r k D g P u v shut K := by
  obtain ⟨b, hS⟩ := hS
  refine ⟨b, fun p st κ₀ K₁ K A A' W r k D g P u v shut hB hW hn h hs hz => ?_⟩
  obtain ⟨t1, t2, t3⟩ := h.small (h.dom ▸ hs)
  obtain ⟨c1, c2, c3, c4, c5⟩ := hS p st κ₀ K₁ K W r.I (meaning W r) g (plotIn st.N W r.I P u) D v shut hB hW hn h.living hs h.dom t1 hz
  obtain ⟨-, -, c6⟩ := c1 t2
  have fx := h.fx.1
  have len : g.terms.length = (T.small.at W r.I (plotIn st.N W r.I P u) v shut).val.2.length := by
    rw [c2]; simpa using congrArg List.length t2
  -- the cell of a term
  have cell : ∀ (i : ℕ) (C : Term), g.terms[i]? = some C → ∃ c, (T.small.at W r.I (plotIn st.N W r.I P u) v shut).val.2[i]? = some c ∧ let k' := T.small.one c W.n (bits W.n); let Y := GroupSt.terms (r.play W.seed k)
      (Y.high C = k'.high C ∧ Y.stand C = k'.stand C) ∧ (k'.high C = true → HighAlike k' Y C) ∧ (k'.high C = false → FlatAlike k' Y C) := fun i C hi => by
    obtain ⟨c, a1, a2⟩ := t3 i C hi
    have q := small_kit _ c a2
    rw [fx] at q
    exact ⟨c, a1, q⟩
  refine ⟨fun C hC => ?_, ?_, c4, c5⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hC
    obtain ⟨c, a1, ⟨a2, -⟩, a3, a4⟩ := cell i C hi
    have q := (c6 i C c hi a1).1
    show if (GroupSt.terms (r.play W.seed k)).high C then _ else _
    rw [a2]
    by_cases hh : (T.small.one c W.n (bits W.n)).high C = true
    · rw [ite_eq_left hh] at q ⊢; exact HighTerm.alike (a3 hh) q
    · rw [ite_eq_right hh] at q ⊢
      have a4 := a4 (Bool.eq_false_iff.2 hh)
      exact ⟨FlatTerm.alike a4 q.1, Renews.alike a4 q.2⟩
  · refine le_trans (le_of_eq ?_) c3
    congr 1
    refine sum_of_get _ _ _ _ len fun i C c hi hc => ?_
    obtain ⟨c', a1, ⟨a2, a3⟩, -⟩ := cell i C hi
    obtain rfl : c' = c := Option.some.inj (a1.symm.trans hc)
    simp only [a2, a3]
    rcases c' with x | x <;> rfl

/-- The accounts of a small triangle. -/
theorem lifeCost_small {r : Script (composeMake T B N A A')} (h : GenAt W r k D g P u v shut) (hs : g.dom.Small) (b : Bool) (v' : ℕ) (sh : Bool) :
    lifeCost W r g b v' sh = if b then (T.small.at W r.I (plotIn N W r.I P u) v' sh).cost else 0 := by
  unfold lifeCost
  rw [h.born.1]
  simp only [h.fx.2]
  rw [ite_eq_left (h.dom ▸ hs : P.dom.Small)]; rfl

/-- The fields of `SmallGoal`, said with the state of the composition. -/
theorem small_facts (hS : SmallOk B T.small) (hL : LivesPart B T) : ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K₁ K' : ℕ) (A A' : Maker) (Z : Spec A) (Z' : Spec A') (W : Truth) (r : Script (composeMake T B st.N A A')),
    Big B b p st κ₀ K₁ K' → Setting B p st κ₀ ((sense T B).of st.N Z Z') W r → Frame (sense T B) st.N K₁ Z Z' W r → let M := meaning W r
    (∀ k D, r.Upto k D → ∀ s ≤ r.I.loc W D, ∀ g ∈ M.G.V s, g.dom.Small → ∃ P u v shut, Triangle W r k D g P u v shut K' ∧ P.p = held (M.recs g.birth) g.dom) ∧
    (∀ k D, r.Upto k D → ∀ g ∈ M.G.made (r.I.loc W D), g.dom.Small → ∀ b,
      (billOf W r).paid k g b ≤ K' * (st.N.S + held (M.recs g.birth) g.dom) + K' * st.N.S * M.G.count g.dom g.birth (M.G.last g (r.I.loc W D))) ∧
    ∀ g v, M.G.Ends g v → g.dom.Small → ∀ b, (billOf W r).ended g b ≤ K' * (st.N.S + held (M.recs v) g.dom) := by
  obtain ⟨b₁, hS⟩ := small_triangle hS
  obtain ⟨b₂, hL⟩ := hL
  refine ⟨b₁ + b₂ + 4, fun p st κ₀ K₁ K' A A' Z Z' W r hb hr hF => ?_⟩
  have L : Lived W r := hL p st κ₀ K₁ K' A A' Z Z' W r (hb.split (by omega : b₂ + 4 ≤ _)).choose_spec.2.1 hr trivial
  obtain ⟨K₀, hb₀, hb', num, K1⟩ := hb.split (by omega : b₁ + 4 ≤ _)
  have hK : 1 ≤ K₁ := (Nat.one_le_pow _ _ (by have := one_le_bits p.n; omega)).trans (hb.read.1.trans hb.read.2)
  have num' : 4 * K₀ ≤ K' := le_trans (by nlinarith [Nat.zero_le K₀]) num
  classical
  have rt : Script.Right (A := composeMake T B st.N A A') r ((sense T B).of st.N Z Z') W p.S κ₀ := hr.right
  have G : (meaning W r).G.Good K₁ := hF.good
  have Sh : Shows W r.I (meaning W r).G r.now := hF.shows
  -- a small generation of the state
  have tri : ∀ {k D s : ℕ} {g : Gen}, r.Upto k D → s ≤ r.I.loc W D → g ∈ (meaning W r).G.V s → g.dom.Small → ∃ P u v shut, GenAt W r k D g P u v shut ∧ Triangle W r k D g P u v shut K' ∧ Triangle W r k D g P u v shut K₀ := fun {k D s g} hu hs hg hS' => by
    obtain ⟨P, u, v, shut, h⟩ := L.at_ k D hu s hs g hg
    have z := (hF.kinds k D hu).small s g hg
    have use := fun K₂ (q : Big B b₁ p st κ₀ K₁ K₂) => hS p st κ₀ K₁ K₂ A A' W r k D g P u v shut q hr.truth.1 hr.truth.2 h hS' fun C hC => z C hC hS'
    exact ⟨P, u, v, shut, h, use _ hb', use _ hb₀⟩
  refine ⟨fun k D hu s hs g hg hS' => ?_, fun k D hu g hg hS' b => ?_, fun g v he hS' b => ?_⟩
  · obtain ⟨P, u, v, shut, h, x, -⟩ := tri hu hs hg hS'
    exact ⟨P, u, v, shut, x, h.living.recs.1⟩
  · -- birth and events: the account is read at the date of the last command
    obtain ⟨hu', le, el⟩ := upto_date rt hu
    obtain ⟨s, hs, hg⟩ := Finset.mem_biUnion.1 hg
    have hs : s ≤ r.I.loc W (dateOf r k) := by have := Finset.mem_range.1 hs; rw [el]; omega
    have hg := List.mem_toFinset.1 hg
    obtain ⟨P, u, v, shut, h, -, x⟩ := tri hu' hs hg hS'
    show 4 * lifeCost W r g b (r.I.until_ W (meaning W r).G g (dateOf r k)) false ≤ K' * (st.N.S + held ((meaning W r).recs g.birth) g.dom) + K' * st.N.S * (meaning W r).G.count g.dom g.birth ((meaning W r).G.last g (r.I.loc W D))
    rw [h.living.until_, lifeCost_small h hS', ← el]
    cases b with
    | false => exact Nat.zero_le _
    | true =>
      have c := h.living.count_le Sh G hu'.le.2.1 hu'.le.2.2 hs hg
      have q := x.life
      unfold dueT at q
      rw [h.living.recs.1] at q
      calc 4 * (T.small.at W r.I (plotIn st.N W r.I P u) v false).cost
          ≤ 4 * (K₀ * (st.N.S + held ((meaning W r).recs g.birth) g.dom) + K₀ * st.N.S * (meaning W r).G.count g.dom g.birth ((meaning W r).G.last g (r.I.loc W (dateOf r k)))) :=
            Nat.mul_le_mul_left 4 (q.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ c) _))
        _ = 4 * K₀ * (st.N.S + held ((meaning W r).recs g.birth) g.dom) + 4 * K₀ * st.N.S * (meaning W r).G.count g.dom g.birth ((meaning W r).G.last g (r.I.loc W (dateOf r k))) := by ring
        _ ≤ _ := by gcongr
  · -- the closing alone, in the last state
    have hu := upto_all rt
    have h0 := rt.span.1
    have hv : v ≤ r.I.loc W r.now := by
      by_contra q
      obtain ⟨a, rfl, a1, a2⟩ := he
      rw [(Sh.stopped a (by omega)).1] at a1
      exact a2 (by rw [(Sh.stopped (a + 1) (by omega)).1]; exact a1)
    obtain ⟨lv, out⟩ := ends_date G h0 he hv
    obtain ⟨a, ea, hg, -⟩ := id he
    obtain ⟨P, u, w, shut, h, -, x⟩ := tri hu (show a ≤ r.I.loc W r.now by omega) hg hS'
    have hsh : shut = true := by
      cases shut with
      | true => rfl
      | false => exact absurd (h.living.shut).1 out
    have ew : r.I.until_ W (meaning W r).G g r.now = w := h.living.until_
    rw [ew] at lv
    show 4 * (lifeCost W r g b (r.I.until_ W (meaning W r).G g r.now) true - lifeCost W r g b (r.I.until_ W (meaning W r).G g r.now) false) ≤ K' * (st.N.S + held ((meaning W r).recs v) g.dom)
    rw [ew, lifeCost_small h hS', lifeCost_small h hS']
    cases b with
    | false => exact Nat.zero_le _
    | true =>
      have q := x.close hsh
      rw [lv] at q
      simp only [ite_true]
      calc 4 * ((T.small.at W r.I (plotIn st.N W r.I P u) w true).cost - (T.small.at W r.I (plotIn st.N W r.I P u) w false).cost)
          ≤ 4 * (K₀ * (st.N.S + held ((meaning W r).recs v) g.dom)) := Nat.mul_le_mul_left 4 (Nat.sub_le_iff_le_add'.2 q)
        _ = 4 * K₀ * (st.N.S + held ((meaning W r).recs v) g.dom) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ num'

/-- **B4, B5 for the composed step.** -/
theorem small_from (B : ℕ) (T : Tools) : SmallFrom B T := by
  intro hL hS
  obtain ⟨b, h⟩ := small_facts hS hL
  refine ⟨b, fun p st κ₀ K₁ K' A A' Z Z' W r hb hr hF => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h p st κ₀ K₁ K' A A' Z Z' W r hb hr hF
  refine ⟨⟨fun k D hu s hs g hg C hC hS' => ?_, fun k D hu g hg b hS' => h2 k D hu g hg hS' b, fun g v he b hS' => h3 g v he hS' b, fun k D hu s hs g hg C hC hS' hf => ?_⟩, fun k D hu s hs g hg hS' => ?_⟩
  · obtain ⟨P, u, v, shut, x, -⟩ := h1 k D hu s hs g hg hS'
    have q := x.terms C hC
    by_cases hh : (GroupSt.terms (r.play W.seed k)).high C = true
    · exact (ite_eq_left hh).mpr ((ite_eq_left hh).mp q)
    · exact (ite_eq_right hh).mpr ((ite_eq_right hh).mp q).1
  · obtain ⟨P, u, v, shut, x, -⟩ := h1 k D hu s hs g hg hS'
    have q := x.terms C hC
    have hh : ¬ (GroupSt.terms (r.play W.seed k)).high C = true := Bool.eq_false_iff.1 hf
    exact ((ite_eq_right hh).mp q).2
  · obtain ⟨P, u, v, shut, x, e⟩ := h1 k D hu s hs g hg hS'
    have q := x.sum
    rw [e] at q
    exact q

end RangeLIS.Curve.Ind.Comp
