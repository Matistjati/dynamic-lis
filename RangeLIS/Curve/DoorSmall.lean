import RangeLIS.Curve.DoorPart
import RangeLIS.Curve.DoorNear
import RangeLIS.Curve.CSense

/-!
# E1, E2 for the composition: `DoorPart` for `compose T B`

**Paper:** `lem:query`, `lem:assignments`, `lem:pick`.

**`near_part`**: `NearPart` for every `compose T B` whose tools use `doorTool` and `nearT`; **`door_part_compose`**: `DoorPart` for it.  The hypotheses:

| hypothesis | says |
|---|---|
| `Quick K V PL PS` | the programs of paper 2, as in B4; `Few.Right` follows from it (`right_good`) |
| `Keeps T.small U` | after every life the high terms of the small tool are those of `quadBuildT`, `quadEventT` |
| `TriTold B U` | the triangle of a small generation is a story of B4 (`Given`) |
| `Lives T B` | the terms of a small generation are those of one life `SmallTool.at` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open Steps
open RangeLIS.Curve.Little (Kit)
open RangeLIS.Curve.Few (Right)
open DynLIS.CubeOuter (Price)
open RangeLIS.PaperText.Below (bits)

variable {σs σl : Type}

/-- **Every small generation of a true history is a story of B4**; the same premises as in `SmallOk`. -/
def TriTold (B : ℕ) {T : SmallTool} {K : Kit σs σl} (U : Nears T K) : Prop := ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K₁ K' : ℕ) (W : Truth) (I : Place) (M : Meaning) (g : Gen) (q : Plot) (D v : ℕ) (shut : Bool),
  Big B b p st κ₀ K₁ K' → W.Ok B → W.n = p.n → Comp.Living W I st.N M g q D v shut → g.dom.Small → g.dom = q.dom → ∃ Z act, Told W I st.N q v (U.site q) Z act

/-- The small generations of one group, at every date `t` until the present one, consist of one life of the small tool. -/
def LivesGoal (T : Tools) (B : ℕ) : Goal (Comp.compose T B) := fun N _ {_ _} Z Z' W r =>
  ∀ k D, r.Upto k D → ∀ t, r.I.D₀ ≤ t → t ≤ D → ∀ g ∈ ((Comp.sense T B).m N Z Z' W r).G.V (r.I.loc W t), g.dom.Small →
    ∃ (q : Plot) (v : ℕ) (shut : Bool), Comp.Living W r.I N ((Comp.sense T B).m N Z Z' W r) g q D v shut ∧ g.dom = q.dom ∧ g.terms.map Term.dom = (T.small.build q).val.2.map Prod.fst ∧
      ∀ (i : ℕ) (C : Term), g.terms[i]? = some C → (Comp.GroupSt.cells (r.play W.seed k))[C.name]? = ((T.small.at W r.I q v shut).val.2[i]?).map Comp.smallCell

/-- **The state of a group consists of lives**, for its small generations. -/
def Lives (T : Tools) (B : ℕ) : Prop := FromFacts B (Comp.compose T B) (Comp.sense T B) (fun N K _ _ Z Z' W r => Body (Comp.sense T B) N K Z Z' W r) (LivesGoal T B)

/-- At most `n` records in a box, one for each height. -/
theorem held_le {W : Truth} {I : Place} (hI : I.Ok W) (R : Finset ℤ) {b : Box} (h : I.d ≤ b.r₁ ∧ b.c₂ ≤ I.e) : held R b ≤ W.n := by
  have : (R.filter fun r => b.Sees r) ⊆ Finset.Ioc b.r₁ b.c₂ := fun r hr => Finset.mem_Ioc.2 (Finset.mem_filter.1 hr).2
  have c := Finset.card_le_card this
  rw [Int.card_Ioc] at c
  have := hI.labels
  unfold held; omega

/-- **E2 for the composition.** -/
theorem near_part (T : Tools) (B : ℕ) (hT : T.door = doorTool) {K : Kit σs σl} (U : Nears T.small K) {P : Price} {k₀ : ℕ} (hR : Right K P k₀) (hK : Keeps T.small U) (hG : TriTold B U) (hL : Lives T B) :
    NearPart B (Comp.sense T B) (doors_compose T B hT) := by
  obtain ⟨b₁, G⟩ := hG
  obtain ⟨b₂, L⟩ := hL
  obtain ⟨b₃, u⟩ := unit_mild P k₀ B
  refine ⟨max b₁ (max b₂ b₃), fun p st κ₀ K₁ K' A A' Z Z' W r hB hs h => ?_⟩
  have L' := L p st κ₀ K₁ K' A A' Z Z' W r (hB.less (by omega)) hs h
  have bt := one_le_bits p.n
  have K1 : 1 ≤ K₁ := (Nat.one_le_pow _ _ (by omega)).trans (hB.read.1.trans hB.read.2)
  have up : (2 * bits p.n) ^ b₃ ≤ K' := (Nat.pow_le_pow_right (by omega) (by omega)).trans ((Nat.le_mul_of_pos_right _ (Nat.pow_pos K1)).trans hB.up)
  refine near_of_clause up fun k D hk t h1 h2 g hg sm C hC hi x j ho => ?_
  obtain ⟨q, v, shut, live, dom, doms, cells⟩ := L' k D hk t h1 h2 g hg sm
  obtain ⟨Zs, act, told⟩ := G p st κ₀ K₁ K' W r.I _ g q D v shut (hB.less (by omega)) hs.truth.1 hs.truth.2 live sm dom
  obtain ⟨i, hi', ei⟩ := List.getElem_of_mem hC
  have gi : g.terms[i]? = some C := by rw [List.getElem?_eq_getElem hi', ei]
  have cell := cells i C gi
  have box : ((T.small.build q).val.2[i]?).map Prod.fst = some C.dom := by rw [← List.getElem?_map, ← doms, List.getElem?_map, gi]; rfl
  obtain ⟨sv1, sv2⟩ := serving h.frame.good h1 h2 hg
  rw [live.birth] at sv1
  rw [live.until_] at sv2
  have own : q.dom.Owns x j := dom ▸ (h.frame.good.cut _ g hg).sub C hC x j ho
  -- the points at the birth
  have few : q.pts.length ≤ st.N.S * st.N.q ^ 2 := by
    have a := hB.place.num.few
    have e := hB.place.num.same.1
    have r1 := live.recs.1
    have r2 := held_le live.place (((Comp.sense T B).m st.N Z Z' W r).recs g.birth) (b := g.dom) (dom ▸ live.box.2)
    have r3 := live.quota
    rw [if_pos sm] at r3
    rw [hs.truth.2] at r2
    rw [e] at r3 ⊢
    refine (live.list.2.2.trans (le_min ?_ ?_)).trans a
    · rw [r1]; exact r2
    · omega
  -- the high cell of the term
  have hc : (Comp.GroupSt.hi (r.play W.seed k) C).isSome = true := hi
  unfold Comp.GroupSt.hi at hc
  rw [cell] at hc
  cases hx : (T.small.at W r.I q v shut).val.2[i]? with
  | none => rw [hx] at hc; simp at hc
  | some c =>
    rw [hx] at hc cell
    cases c with
    | inr f => simp [Comp.smallCell] at hc
    | inl f =>
      have e : Comp.GroupSt.hi (r.play W.seed k) C = some (.inl f) := by unfold Comp.GroupSt.hi; rw [cell]; rfl
      obtain ⟨ls, l1, l2⟩ := near_one hR hK live.fix (dom ▸ sm) told hx box sv1 sv2 ho own few
      have n : ∀ γ, (doors_compose T B hT).near (r.play W.seed k) C t γ x j = T.small.near (Comp.GroupSt.fx (r.play W.seed k)) f t γ x j := fun γ => by
        change Comp.GroupSt.near (r.play W.seed k) C t γ x j = _
        unfold Comp.GroupSt.near; rw [e]
      have m : ((r.kit W k).stand C) = T.small.high.stand f := by
        change ((Comp.GroupSt.hi (r.play W.seed k) C).map (Comp.highKit T A).stand).getD [] = _
        rw [e]; rfl
      refine ⟨ls, by rw [m]; exact l1, ?_⟩
      have ue := (u W (U.site q) told.size.2.1 told.size.2.2.1 (by rw [told.size.2.2.2, hs.truth.1.layers]))
      rw [hs.truth.2] at ue
      obtain ⟨m1, m2, ps, A₁, B₁, m3, m4⟩ := l2
      refine ⟨m1.trans ue, m2.trans ue, ps, A₁, B₁, m3, fun γ hγ => ?_⟩
      have m5 := m4 γ hγ
      beta_reduce at m5 ⊢
      rw [n γ, U.near]
      rw [U.near] at m5
      exact ⟨m5.1, m5.2.trans (Nat.mul_le_mul_right _ ue)⟩

/-- **E1, E2: `DoorPart` for the composition with the two programs.** -/
theorem door_part_compose (T : Tools) (B : ℕ) (hT : T.door = doorTool) {K : Kit σs σl} (U : Nears T.small K) {V : BelowHalf.Piece.Keep σs σl} {PL PS : Price} (hQ : Little.Quick K V PL PS)
    (hK : Keeps T.small U) (hG : TriTold B U) (hL : Lives T B) : DoorPart B (Comp.compose T B) (Comp.sense T B) :=
  let ⟨_, hR⟩ := Few.right_good hQ
  door_part B _ (doors_compose T B hT) (near_part T B hT U hR hK hG hL)

end RangeLIS.Curve.Ind
