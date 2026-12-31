import RangeLIS.Curve.CInvL

/-!
# The invariant, last part: `LivesPart`

**Paper:** `thm:levels`.

`gen_at`: a generation has in the state the lives of its cells.  **`lives_part`**: `LivesPart B T` from `LogOk`, `CutOk`, `SmallOk`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev bits)
open Place (loc_mono date_spec)
open WaveLIS (Point)

variable {T : Tools} {B : ℕ} {N : Num} {A A' : Maker} {W : Truth} {K K₂ S κ₀ k D : ℕ} {r : Script (composeMake T B N A A')} {Y : Spec (composeMake T B N A A')}

/-- B2 at the birth of a large crossing. -/
def Cells (T : Tools) (W : Truth) (I : Place) (N : Num) (now : ℕ) : Prop := ∀ (s u : ℕ) (P : Plan), (I.D₀ ≤ u ∧ u ≤ now ∧ I.loc W u = s) → PlanOk W I N now s u P → ¬ P.dom.Small →
  ∀ c ∈ plotsOf T (fxOf W I N) P u, CellFacts W I N c.2.dom P.p u c.1 ∧ ((∀ z, z ∈ c.2.pts ↔ z ∈ (I.sub c.2.dom u).pop W u) ∧ c.2.pts.Pairwise fun z z' => z.1 < z'.1) ∧ c.2 = ⟨fxOf W I N, c.2.dom, P.p, u, c.2.pts⟩

theorem cells_of (hc : CutOk B T.cut) : ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K K' : ℕ) (W : Truth) (I : Place) (now : ℕ), Big B b p st κ₀ K K' → W.Ok B → W.n = p.n → I.Ok W → now ≤ W.es.length → Cells T W I st.N now := by
  obtain ⟨b, hb⟩ := hc
  refine ⟨b, fun p st κ₀ K K' W I now hB hW hn hI hnow s u P hu h sm c hc => ?_⟩
  have bx := h.box hI
  have z := h.size
  rw [if_neg sm] at z
  have np : P.p ≤ 2 * W.n := by rw [h.recs]; exact ((held_le_card _ _).trans (recs_labels hI s)).trans (by omega)
  obtain ⟨-, a2, -⟩ := hb p st κ₀ K K' W I (plotOf ⟨st.N, W.seed, bits W.n, I⟩ P u) hB hW hn hI rfl sm bx.1.1 (bx.2.2 sm) bx.1.2.1 bx.1.2.2 (hu.2.1.trans hnow) z np h.list (h.pts_len hW hI hu)
  obtain ⟨x, x1, rfl⟩ := List.mem_map.1 hc
  exact ⟨(a2 x x1).1, (a2 x x1).2, rfl⟩

theorem born_eq (s : GroupSt T A A') (g : Gen) : born s g = ((bases s)[g.name]?).map fun b => (b.P, b.D) := by
  unfold born bases
  rw [List.getElem?_map, Array.getElem?_toList, Option.map_map]; rfl

theorem sees_of {q b : Box} (h : b.r₁ ≤ q.r₁ ∧ q.c₂ ≤ b.c₂) : ∀ y, q.Sees y → b.Sees y := fun y hy => by unfold Box.Sees at hy ⊢; omega

/-- **A generation in the state.** -/
theorem gen_at (hr : r.Right Y W S κ₀) (hW : W.Ok B) (hF : Fresh T A A' W r.I N r.now K) (hC : Cells T W r.I N r.now) (hK : Known T W r.I N r.now r.Z (mkOf W r) K K₂ (meaning W r).G)
    (hk : r.Upto k D) {s : ℕ} (hs : s ≤ r.I.loc W D) {g : Gen} (hg : g ∈ (meaning W r).G.V s) : ∃ P u v shut, GenAt W r k D g P u v shut := by
  have hnow := hr.span.1
  obtain ⟨-, hD, hn⟩ := hk.le
  have hm : r.I.loc W D ≤ r.I.loc W r.now := loc_mono hD hn
  obtain ⟨H, h⟩ := track_run hr hF hK.logs k hk.le.1
  obtain ⟨H', h'⟩ := track_run hr hF hK.logs r.cs.length le_rfl
  rw [upto_clock hr hk] at h
  obtain ⟨E, e1, e2⟩ := h.entry hK.logs hm hs (by rw [hK.V hnow hm hs]; exact hg)
  have hb : E.b ∈ bases (r.play W.seed k) := List.mem_of_getElem? (by rw [h.inv.base, e1]; rfl)
  obtain ⟨pl, d1, d2⟩ := h.src _ hb
  obtain ⟨v, shut, v1, v2, v3, v4, v5, v6, v7⟩ := life_dates hK hD hn ⟨d1, d2⟩ (h.life _ E e1)
  obtain ⟨⟨a0, a1⟩, a2, a3, -⟩ := h.inv.ok _ E e1
  subst e2
  have liv : ∀ q : Plot, (q.fx = fxOf W r.I N ∧ q.p = E.b.P.p ∧ q.D = r.I.date W E.b.g.birth) → (q.dom.Proper ∧ E.b.g.dom.r₁ ≤ q.dom.r₁ ∧ q.dom.c₂ ≤ E.b.g.dom.c₂) →
      ((∀ c, c ∈ q.pts ↔ c ∈ (r.I.sub q.dom q.D).pop W q.D) ∧ q.pts.Pairwise fun c c' => c.1 < c'.1) → Living W r.I N (meaning W r) E.b.g q D v shut := fun q hq box pts =>
    living_of hK rfl hW hr.place hD hn hr.span.2 pl a1 hq d2 box pts (by rw [hq.2.2, ← d1]; exact v1) v4 v5 v6 v7
  have bx := pl.box hr.place
  have pD : (I : Place) → I = r.I → r.I.D₀ ≤ r.I.date W E.b.g.birth ∧ r.I.date W E.b.g.birth ≤ r.now ∧ r.I.loc W (r.I.date W E.b.g.birth) = E.b.g.birth := fun _ _ => by
    obtain ⟨b1, b2, b3⟩ := date_spec (W := W) hD d2; exact ⟨b1, b2.trans hn, b3⟩
  have bk : (bases (r.play W.seed k))[E.b.g.name]? = some E.b := by rw [h.inv.base, e1]; rfl
  have bf : (bases (final W r))[E.b.g.name]? = some E.b := by
    obtain ⟨rest, g1, -⟩ := (play_grow (r := r) (sd := W.seed) hk.le.1).1
    show (bases (r.play W.seed r.cs.length))[_]? = _
    rw [g1, List.getElem?_append_left (List.getElem?_eq_some_iff.1 bk).1]; exact bk
  have ed : r.I.d ≤ E.b.g.dom.r₁ ∧ E.b.g.dom.c₂ ≤ r.I.e := by rw [a1]; exact bx.1.2
  have fst := cellList_fst (T := T) (A := A) (A' := A') (fxOf W r.I N) E.b.P E.b.D E.evs E.shut
  have tdom : E.b.g.terms.map Term.dom = (E.list (fxOf W r.I N) A A').map Prod.fst := by
    rw [a2]; refine List.ext_getElem (by simp) fun j _ _ => ?_
    simp only [List.getElem_map, List.getElem_mapIdx]
  have cell : ∀ (i : ℕ) (C : Term), E.b.g.terms[i]? = some C → ∃ x, (E.list (fxOf W r.I N) A A')[i]? = some x ∧ C.dom = x.1 ∧ (r.play W.seed k).cells[C.name]? = some x.2 := fun i C hi => by
    rw [h.inv.terms_get e1] at hi
    obtain ⟨x, x1, rfl⟩ := Option.map_eq_some_iff.1 hi
    refine ⟨x, x1, rfl, ?_⟩
    have := h.inv.cells _ E e1 i (by rw [← a3]; exact (List.getElem?_eq_some_iff.1 x1).1)
    rw [x1] at this; exact this
  refine ⟨E.b.P, E.b.D, v, shut, ⟨h.inv.nums, h'.inv.nums⟩, ⟨(born_eq (final W r) E.b.g).trans (by rw [bf]; rfl), (born_eq (T := T) (A := A) (A' := A') (r.play W.seed k) E.b.g).trans (by rw [bk]; rfl)⟩, a1, ?_, fun sm => ?_, fun sm => ?_⟩
  · refine liv _ ⟨rfl, rfl, d1⟩ ⟨bx.1.1, by rw [a1]; exact ⟨le_rfl, le_rfl⟩⟩ ?_
    have := pl.list
    rw [← d1] at this; exact this
  · refine ⟨bx.2.1 sm, ?_, fun i C hi => ?_⟩
    · rw [tdom]; exact fst.trans (if_pos sm)
    · obtain ⟨x, x1, -, x3⟩ := cell i C hi
      unfold Entry.list cellList at x1
      rw [if_pos sm] at x1
      have life : (T.small.at W r.I (plotOf (fxOf W r.I N) E.b.P E.b.D) v shut) = smallLife T.small (plotOf (fxOf W r.I N) E.b.P E.b.D) E.evs E.shut := by
        unfold SmallTool.at smallLife
        rw [lifeT_eq, v2]
        show lifeL _ _ _ ((r.I.sub E.b.P.dom E.b.D).dated W E.b.D v) _ = _
        rw [sub_dated (by rw [← a1]; exact ed) _ v1.1, ← a1, ← v3]
      obtain ⟨y1, y2⟩ := List.getElem?_zip_eq_some.1 x1
      rw [List.getElem?_map] at y2
      obtain ⟨c, c1, c2⟩ := Option.map_eq_some_iff.1 y2
      exact ⟨c, by rw [life]; exact c1, by rw [x3, ← c2]⟩
  · have el : E.list (fxOf W r.I N) A A' = _ := if_neg sm
    refine ⟨?_, fun i C hi => ?_⟩
    · rw [tdom]; exact fst.trans (if_neg sm)
    · obtain ⟨x, x1, x2, x3⟩ := cell i C hi
      have hCt := List.mem_of_getElem? hi
      have cut := (hK.good hnow).cut s _ hg
      rw [el, List.getElem?_map] at x1
      obtain ⟨c, c1, rfl⟩ := Option.map_eq_some_iff.1 x1
      dsimp only at x2 x3
      have hu := pD _ rfl
      rw [← d1] at hu
      obtain ⟨f1, f2, f3⟩ := hC E.b.g.birth E.b.D E.b.P hu (by rw [d1]; exact pl) sm c (List.mem_of_getElem? c1)
      have pr := cut.proper C hCt
      have ins : E.b.g.dom.r₁ ≤ c.2.dom.r₁ ∧ c.2.dom.c₂ ≤ E.b.g.dom.c₂ := by
        have ap := f1.apart
        rw [← x2] at ap ⊢
        have ow := cut.sub C hCt C.dom.r₁ C.dom.c₂ (by unfold Box.Owns Box.Has; unfold Box.Proper at pr; omega)
        unfold Box.Owns Box.Has at ow
        omega
      have q1 : c.2.fx = fxOf W r.I N := by rw [f3]
      have q2 : c.2.p = E.b.P.p := by rw [f3]
      have q3 : c.2.D = E.b.D := by rw [f3]
      have hrd : heard c.2.dom E.evs = (r.I.sub c.2.dom c.2.D).dated W c.2.D v := by
        rw [q3, sub_dated ⟨ed.1.trans ins.1, ins.2.trans ed.2⟩ _ v1.1, v3, heard_heard (sees_of ins)]
      refine ⟨c, c1, x2, f1, liv c.2 ⟨q1, q2, q3.trans d1⟩ ⟨by rw [← x2]; exact pr, ins⟩ (by rw [q3]; exact f2), ?_⟩
      rw [x3, hrd, v2]
      unfold largeCell HighTool.at LowTool.at
      rw [lifeT_eq, lifeT_eq]

theorem lived_of (hr : r.Right Y W S κ₀) (hW : W.Ok B) (hF : Fresh T A A' W r.I N r.now K) (hC : Cells T W r.I N r.now) (hK : Known T W r.I N r.now r.Z (mkOf W r) K K₂ (meaning W r).G) : Lived W r where
  at_ _ _ hk _ hs _ hg := gen_at hr hW hF hC hK hk hs hg
  own s g hg C hC' := by
    have good := hK.good hr.span.1
    have ex : ∃ g', (∃ s, g' ∈ (meaning W r).G.V s) ∧ C ∈ g'.terms := ⟨g, ⟨s, hg⟩, hC'⟩
    unfold genOf
    rw [dif_pos ex]
    obtain ⟨⟨s', c1⟩, c2⟩ := ex.choose_spec
    exact (good.terms s' s _ c1 _ hg C c2 C hC' rfl).1

/-- `Fresh` from the contracts. -/
theorem fresh_of (hc : CutOk B T.cut) (hs : SmallOk B T.small) : ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K K' : ℕ) (A A' : Maker) (W : Truth) (I : Place) (now : ℕ),
    Big B b p st κ₀ K K' → W.Ok B → W.n = p.n → I.Ok W → now ≤ W.es.length → Fresh T A A' W I st.N now K' := by
  obtain ⟨b, hb⟩ := fresh_cut hc hs
  exact ⟨b, fun p st κ₀ K K' A A' W I now hB hW hn hI hnow s u P g hu hd hP hg ht => hb p st κ₀ K K' W I now s u P g hB hW hn hI hnow hu hd hP hg (ht.trans (cellList_fst _ _ _ _ _))⟩

/-- **The logs of the composition.** -/
theorem known_of (hl : LogOk B T.log) : ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K K' : ℕ) (A A' : Maker) (W : Truth) (r : Script (composeMake T B st.N A A')) (Y : Spec (composeMake T B st.N A A')) (S : ℕ),
    Big B b p st κ₀ K K' → W.Ok B → W.n = p.n → r.Right Y W S κ₀ → Fresh T A A' W r.I st.N r.now K → Known T W r.I st.N r.now r.Z (mkOf W r) K K' (meaning W r).G := by
  obtain ⟨b, hb⟩ := hl
  refine ⟨b, fun p st κ₀ K K' A A' W r Y S hB hW hn hr hF => ?_⟩
  obtain ⟨⟨f1, -⟩, f2⟩ := hb p st κ₀ K K' W r.I r.now r.Z (mkOf W r) hB hW hn hr.place hr.span.1 hr.span.2 hr.list
  have L : Logs T W r.I st.N r.now r.Z (mkOf W r) K K' := by
    refine ⟨f1, fun m hm hN => (f2 m hm hN).1.1.1, fun m hm hN => (f2 m hm hN).1.2.2, fun m hm hN => (f2 m hm hN).2.1, fun m hm hN v hv => ?_, fun m hm hN v hv hN' => ?_⟩
    · obtain ⟨a1, a2, a3, -⟩ := (f2 m hm hN).2.2.2.2.2 v hv
      exact ⟨a1, a2, a3⟩
    · obtain ⟨-, -, -, -, a5⟩ := (f2 m hm hN).2.2.2.2.2 v hv
      exact (a5 hN').2
  have up : r.Upto r.cs.length r.now := by
    refine ⟨⟨le_rfl, hr.span.1, le_rfl⟩, fun c hc => (hr.inside c (List.mem_of_mem_take hc)).2, fun c hc => ?_⟩
    rw [List.drop_length] at hc; exact absurd hc List.not_mem_nil
  obtain ⟨H, h⟩ := track_run hr hF L r.cs.length le_rfl
  rw [upto_clock hr up] at h
  have hG : (meaning W r).G = logG (T.log.kit (logX T W r.I st.N r.now r.Z (mkOf W r) (r.I.loc W r.now))) W r.I r.now := by rw [← h.logs]; rfl
  obtain ⟨Qs, q1, q2, -⟩ := (f2 _ le_rfl h.named).1.2.1
  exact ⟨L, hG, h.named, Qs, by rw [hG, ← logG_now _ hr.span.1]; exact q1, q2⟩

/-- **The invariant**: every generation so far has its lives in the state. -/
theorem lives_part (hl : LogOk B T.log) (hc : CutOk B T.cut) (hs : SmallOk B T.small) : LivesPart B T := by
  obtain ⟨b₁, h₁⟩ := fresh_of hc hs; obtain ⟨b₂, h₂⟩ := cells_of hc; obtain ⟨b₃, h₃⟩ := known_of hl
  refine ⟨b₁ + b₂ + b₃ + 1, fun p st κ₀ K₁ K' A A' Z Z' W r hB hS _ => ?_⟩
  obtain ⟨hW, hn⟩ := hS.truth
  have hr := hS.right
  have hF := h₁ p st κ₀ K₁ K' A A' W r.I r.now (bigLess hB (by omega)) hW hn hr.place hr.span.2
  have hC := h₂ p st κ₀ K₁ K' W r.I r.now (bigLess hB (by omega)) hW hn hr.place hr.span.2
  have le : κ₀ ≤ K' := by
    have hL := one_le_bits p.n
    have hK : 1 ≤ K₁ := (Nat.one_le_pow _ _ (by omega)).trans (hB.read.1.trans hB.read.2)
    exact hB.read.2.trans (((Nat.le_self_pow (Nat.succ_ne_zero (b₁ + b₂ + b₃)) K₁).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))).trans hB.up)
  have hK := h₃ p st κ₀ K' ((2 * bits p.n) ^ (b₁ + b₂ + b₃ + 1) * K' ^ (b₁ + b₂ + b₃ + 1)) A A' W r _ _ (bigLess ⟨hB.par, hB.deep, hB.place, ⟨hB.read.1, le⟩, le_rfl⟩ (by omega)) hW hn hr hF
  exact lived_of hr hW hF hC hK

end RangeLIS.Curve.Ind.Comp
