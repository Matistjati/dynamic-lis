import RangeLIS.Curve.UFFrHist
import RangeLIS.Curve.KSmallKit

/-!
# One term in two states of the group

**Paper:** `lem:regions`.

`gen_two`: the lives of a generation in an earlier and in a later state: either it is still in use in the first one, or both are the same.  `Two`: what the contracts `HighOk`, `LowOk`, `SmallOk` then say of one term in the two kits.  `two_of`: this holds for all terms.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Comp

open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {B : ℕ} {N : Num} {A A' : Maker} {W : Truth} {r : Script (composeMake T B N A A')} {S κ₀ K w k k' D D' s : ℕ} {g : Gen} {C : Term}

/-- The last date `v` of a life in the first state, and `v'` in the second. -/
def Goes (D v : ℕ) (shut : Bool) (v' : ℕ) (shut' : Bool) : Prop := (shut = false ∧ v = D ∧ v ≤ v') ∨ (shut' = shut ∧ v' = v)

theorem gen_two (L : Lived W r) (hG : (meaning W r).G.Good w) (hk : r.Upto k D) (hk' : r.Upto k' D') (hD : D ≤ D') (hs : s ≤ r.I.loc W D) (hg : g ∈ (meaning W r).G.V s) :
    ∃ P u v shut v' shut', GenAt W r k D g P u v shut ∧ GenAt W r k' D' g P u v' shut' ∧ Goes D v shut v' shut' := by
  have le := Place.loc_mono (W := W) hk.le.2.1 hD
  obtain ⟨P, u, v, shut, h⟩ := L.at_ k D hk s hs g hg
  obtain ⟨P', u', v', shut', h'⟩ := L.at_ k' D' hk' s (hs.trans le) g hg
  obtain ⟨rfl, rfl⟩ : P = P' ∧ u = u' := Prod.mk.inj (Option.some.inj (h.born.1.symm.trans h'.born.1))
  refine ⟨P, u, v, shut, v', shut', h, h', ?_⟩
  have e := h.living.until_
  have e' := h'.living.until_
  have x := h.living.shut
  have x' := h'.living.shut
  cases shut with
  | false =>
    left
    refine ⟨rfl, x.2, ?_⟩
    rw [x.2]
    cases shut' with
    | false => rw [x'.2]; exact hD
    | true =>
      obtain ⟨e₁, h1, h2, h3⟩ := hG.ends_exists le x.1 x'
      have q : r.I.until_ W (meaning W r).G g D' = r.I.date W e₁ := by
        unfold Place.until_; rw [if_neg x', hG.last_ends h1 h3]
      rw [← e', q]
      obtain ⟨d1, d2, d3⟩ := Place.date_spec (W := W) hk'.le.2.1 h3
      by_contra c
      have := Place.loc_mono (W := W) d1 (not_le.1 c).le
      omega
  | true =>
    right
    obtain ⟨e₁, h1, h2, h3⟩ := hG.ends_exists hs hg x
    have out : g ∉ (meaning W r).G.V (r.I.loc W D') := hG.ends_out h1 (h3.trans le)
    have s' : shut' = true := by
      cases shut' with
      | true => rfl
      | false => exact absurd x'.1 out
    refine ⟨s', ?_⟩
    rw [← e, ← e']
    unfold Place.until_; rw [if_neg x, if_neg out, hG.last_ends h1 h3, hG.last_ends h1 (h3.trans le)]

/-! ### Two kits -/

/-- **One term in two kits** `T₁`, `T₂`, read at the present dates `D ≤ D'`. -/
def Two (N : Num) (K : ℕ) (W : Truth) (I : Place) (M : Meaning) (T₁ T₂ : TermKit) (D D' : ℕ) (g : Gen) (C : Term) : Prop :=
  (T₁.high C = true ∧ T₂.high C = true ∧ HighTerm N K W I M (depthOf T₁ I W.es.length) T₁ D g C ∧ HighTerm N K W I M (depthOf T₂ I W.es.length) T₂ D' g C ∧ SameHigh T₁ T₂ C W.es.length D) ∨
  (T₁.high C = false ∧ T₂.high C = false ∧ ∀ t, I.Serving W M.G g D t → (T₂.last C t).val = (T₁.last C t).val)

theorem SameHigh.refl (T : TermKit) (C : Term) (E v : ℕ) : SameHigh T T C E v :=
  ⟨rfl, fun γ l l' h h' => by obtain rfl := Option.some.inj (h.symm.trans h'); exact ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩⟩

/-- `SameHigh` reads the layers and the pivots only. -/
theorem SameHigh.alike {T₁ T₂ T₁' T₂' : TermKit} {E v : ℕ} (h : SameHigh T₁ T₂ C E v) (a : T₁'.stand C = T₁.stand C ∧ T₁'.mark C = T₁.mark C) (a' : T₂'.stand C = T₂.stand C ∧ T₂'.mark C = T₂.mark C) : SameHigh T₁' T₂' C E v := by
  unfold SameHigh at h ⊢; rw [a.1, a.2, a'.1, a'.2]; exact h

/-- The layers and the last references that a kit has under a name that is not high, or has no cell. -/
theorem terms_flat (s : GroupSt T A A') (h : s.terms.high C = false) : s.terms.stand C = [] := by
  have e : s.hi C = none := by
    have : (s.hi C).isSome = false := h
    simpa using this
  show ((s.hi C).map _).getD [] = []
  rw [e]; rfl

variable {p : Par} {st : Stage}

/-- **All terms in any two states.** -/
theorem two_of (hS : SmallOk B T.small) (hH : HighOk B T.high) (hO : LowOk B T.low) : ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K₀ K₁ K w : ℕ) (A A' : Maker) (Z : Spec A) (Z' : Spec A') (W : Truth) (r : Script (composeMake T B st.N A A')),
    Big B b p st κ₀ K₁ K → K₀ ≤ K₁ → Kids B p st κ₀ K₀ Z Z' → Setting B p st κ₀ ((sense T B).of st.N Z Z') W r → Lived W r → (meaning W r).G.Good w →
    ∀ k k' D D', r.Upto k D → r.Upto k' D' → D ≤ D' → ∀ s ≤ r.I.loc W D, ∀ g ∈ (meaning W r).G.V s, ∀ C ∈ g.terms, Two st.N K W r.I (meaning W r) (GroupSt.terms (r.play W.seed k)) (GroupSt.terms (r.play W.seed k')) D D' g C := by
  obtain ⟨b₁, hS⟩ := hS
  obtain ⟨b₂, hH⟩ := hH
  obtain ⟨b₃, hO⟩ := hO
  refine ⟨b₁ + b₂ + b₃, fun p st κ₀ K₀ K₁ K w A A' Z Z' W r hB hK kids hs L hG k k' D D' hk hk' hD s hs' g hg C hC => ?_⟩
  have hr : Script.Right (A := composeMake T B st.N A A') r ((sense T B).of st.N Z Z') W p.S κ₀ := hs.right
  have le := Place.loc_mono (W := W) hk.le.2.1 hD
  obtain ⟨P, u, v, shut, v', shut', h, h', go⟩ := gen_two L hG hk hk' hD hs' hg
  have birth : r.I.date W g.birth = u := h.living.birth
  obtain ⟨i, hi, eC⟩ := List.getElem_of_mem hC
  have hC' : g.terms[i]? = some C := (List.getElem?_eq_getElem hi).trans (congrArg some eC)
  have serve : ∀ t, r.I.Serving W (meaning W r).G g D t → u ≤ t ∧ t ≤ v := fun t ht => ⟨birth ▸ ht.1, h.living.until_ ▸ ht.2⟩
  have uv : u ≤ v := h.living.dates.1.2
  by_cases hsm : g.dom.Small
  · -- a small triangle
    have hP : P.dom.Small := h.dom ▸ hsm
    obtain ⟨t1, t2, t3⟩ := h.small hP
    obtain ⟨-, -, t3'⟩ := h'.small hP
    obtain ⟨c, c1, c2⟩ := t3 i C hC'
    obtain ⟨c', c1', c2'⟩ := t3' i C hC'
    have zero : ∀ C ∈ g.terms, (meaning W r).PC C = 0 ∧ (meaning W r).AC C = 0 := fun C hC => by
      have ow : genOf (meaning₀ W r).G C = g := L.own s g hg C hC
      constructor
      · show (if (genOf (meaning₀ W r).G C).dom.Small then 0 else _) = 0; rw [ow, if_pos hsm]
      · show (if (genOf (meaning₀ W r).G C).dom.Small then 0 else _) = 0; rw [ow, if_pos hsm]
    have q := (hS p st κ₀ K₁ K W r.I (meaning W r) g _ D v shut (hB.lower (by omega)) hs.truth.1 hs.truth.2 h.living hsm h.dom t1 zero).1 t2
    have q' := (hS p st κ₀ K₁ K W r.I (meaning W r) g _ D' v' shut' (hB.lower (by omega)) hs.truth.1 hs.truth.2 h'.living hsm h.dom t1 zero).1 t2
    obtain ⟨a1, -⟩ := q.2.2 i C c hC' c1
    obtain ⟨a1', a2'⟩ := q'.2.2 i C c' hC' c1'
    obtain ⟨⟨m1, m2⟩, m3, m4⟩ := small_kit (r.play W.seed k) c c2
    obtain ⟨⟨m1', m2'⟩, m3', m4'⟩ := small_kit (r.play W.seed k') c' c2'
    simp only [h.fx.1] at m1 m2 m3 m4
    simp only [h'.fx.1] at m1' m2' m3' m4'
    -- the first cell is the state of the second life at the date `v`
    have rel : (T.small.one c W.n (bits W.n)).high C = (T.small.one c' W.n (bits W.n)).high C ∧ SameHigh (T.small.one c W.n (bits W.n)) (T.small.one c' W.n (bits W.n)) C W.es.length D ∧
        ((T.small.one c' W.n (bits W.n)).high C = false → ∀ t, u ≤ t → t ≤ v → ((T.small.one c' W.n (bits W.n)).last C t).val = ((T.small.one c W.n (bits W.n)).last C t).val) := by
      rcases go with ⟨rfl, rfl, g3⟩ | ⟨rfl, rfl⟩
      · obtain ⟨c₀, d1, d2, d3, d4⟩ := a2' v uv g3
        obtain rfl := Option.some.inj (d1.symm.trans c1)
        exact ⟨d2, d3, d4⟩
      · obtain rfl := Option.some.inj (c1.symm.trans c1')
        exact ⟨rfl, .refl _ _ _ _, fun _ _ _ _ => rfl⟩
    cases hh : (T.small.one c' W.n (bits W.n)).high C with
    | true =>
      have hh₁ := rel.1.trans hh
      rw [if_pos hh] at a1'
      rw [if_pos hh₁] at a1
      exact .inl ⟨m1.trans hh₁, m1'.trans hh, HighTerm.alike (m3 hh₁) a1, HighTerm.alike (m3' hh) a1', rel.2.1.alike ⟨m2, (m3 hh₁).mark⟩ ⟨m2', (m3' hh).mark⟩⟩
    | false =>
      have hh₁ := rel.1.trans hh
      refine .inr ⟨m1.trans hh₁, m1'.trans hh, fun t ht => ?_⟩
      rw [(m4 hh₁).last, (m4' hh).last]
      exact rel.2.2 hh t (serve t ht).1 (serve t ht).2
  · -- a large crossing
    obtain ⟨P₁, u₁, v₁, s₁, i₁, -, -, x⟩ := L.cells hr hk hs' hg hsm
    obtain ⟨P₂, u₂, v₂, s₂, i₂, -, -, x'⟩ := L.cells hr hk' (hs'.trans le) hg hsm
    have hP : ¬ P.dom.Small := h.dom ▸ hsm
    obtain ⟨c, c1, c2, c3, c4, c5⟩ := (h.large hP).2 i C hC'
    obtain ⟨c', c1', -, -, c4', c5'⟩ := (h'.large hP).2 i C hC'
    obtain rfl := Option.some.inj (c1.symm.trans c1')
    -- the rows of the table
    obtain ⟨c₀, -, y⟩ := x C hC
    have hi₀ : c₀.1 = c.1 := (cell_hi y.cell).symm.trans (cell_hi c5)
    have pp : c₀.2.p = c.2.p := y.living.recs.1.trans c4.recs.1.symm
    have pl : c.2.p = P.p ∧ c.2.D = u := by
      unfold plotsOf at c1
      rw [List.getElem?_map] at c1
      obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 c1
      exact ⟨rfl, rfl⟩
    have PC := y.PC
    have AC := y.AC
    rw [hi₀, pp] at PC AC
    rw [← pl.1, ← pl.2] at c3
    have nn : ∀ {k₀ : ℕ}, (r.play W.seed k₀).fx = fxNow st.N W r.I → (r.play W.seed k₀).fx.sd.n = W.n := fun e => by rw [e]; rfl
    cases hc : c.1 with
    | true =>
      rw [hc] at c3 PC AC c5 c5'
      have use := fun D v shut hD hl => (hH p st κ₀ K₀ K₁ K A Z W r.I (meaning W r) g C c.2 D v shut (hB.lower (by omega)) hK kids.high hs.truth.1 hs.truth.2 hD hl hsm c2 c3 PC AC).1
      obtain ⟨a1, -⟩ := use D v shut (rank_at hs.rank hk.le.2.1 hk.le.2.2) c4
      obtain ⟨a1', a2'⟩ := use D' v' shut' (rank_at hs.rank hk'.le.2.1 hk'.le.2.2) c4'
      obtain ⟨k1, k2⟩ := kit_high (A' := A') c5 (nn h.fx.1) (bits W.n)
      obtain ⟨k1', k2'⟩ := kit_high (A' := A') c5' (nn h'.fx.1) (bits W.n)
      refine .inl ⟨k1, k1', HighTerm.alike k2 a1, HighTerm.alike k2' a1', ?_⟩
      refine SameHigh.alike ?_ ⟨k2.stand, k2.mark⟩ ⟨k2'.stand, k2'.mark⟩
      rcases go with ⟨rfl, rfl, g3⟩ | ⟨rfl, rfl⟩
      · exact a2' v (pl.2 ▸ uv) g3
      · exact .refl _ _ _ _
    | false =>
      rw [hc] at c3 PC AC c5 c5'
      have use := fun D v shut hD hl => (hO p st κ₀ K₀ K₁ K A' Z' W r.I (meaning W r) g C c.2 D v shut (hB.lower (by omega)) hK kids.low hs.truth.1 hs.truth.2 hD hl hsm c2 c3 PC AC).1
      obtain ⟨-, a2'⟩ := use D' v' shut' (rank_at hs.rank hk'.le.2.1 hk'.le.2.2) c4'
      obtain ⟨k1, k2⟩ := kit_low (A := A) c5 (n := W.n) (bits W.n)
      obtain ⟨k1', k2'⟩ := kit_low (A := A) c5' (n := W.n) (bits W.n)
      refine .inr ⟨k1, k1', fun t ht => ?_⟩
      rw [k2.last, k2'.last]
      rcases go with ⟨rfl, rfl, g3⟩ | ⟨rfl, rfl⟩
      · exact a2' v (pl.2 ▸ uv) g3 t (pl.2 ▸ (serve t ht).1) (serve t ht).2
      · rfl

end RangeLIS.Curve.Ind.Comp
