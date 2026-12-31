import RangeLIS.Curve.DoorHost

/-!
# The small tool: an ordinary term after a life

**Paper:** `lem:small`, `lem:small-lists`.

* `FlatNow`: what the state knows of one ordinary term (a leaf or a low rectangle); **`flat_now`** from `WrapIs`.
* **`flat_term`**: `FlatTerm` of the contract, with `P_C = A_C = 0`.
* `last_at`: `last t` is the date of the last event on the span until `t`, or the birth.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (band mem_band sorted_band)
open RangeLIS.BelowHalf.Piece (Keep score_band)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Few (quadAt)
open RangeLIS.BelowHalf.Meet (Shape Mat)
open Ind (Truth Meaning)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS : Price} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ v i κ K' : ℕ} {e : Item} {f : SmallFlat σs} {date : ℕ → ℕ} {ver : ℕ → OrdVer σs}
  {W : Truth} {I : Ind.Place} {M : Meaning} {g : Gen} {D : ℕ} {shut : Bool} {C : Curve.Term}

/-- **One ordinary term after a life until `v`.** -/
structure FlatNow (V : Keep σs σl) (κ : ℕ) (q : Site) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ v : ℕ) (e : Item) (f : SmallFlat σs) (date : ℕ → ℕ) (ver : ℕ → OrdVer σs) : Prop where
  mem : e ∈ terms q (Z s₀)
  kind : e.term.kind ≠ .high
  site : f.q = q
  term : f.o.t = e.term
  cell : OrdIs V q f.o Z act s₀ v κ date ver
  tree : ∃ date ver, PtsLog q e.term f.P Z act s₀ v date ver

theorem flat_now (hK : Quick K V PL PS) (hG : Given q Z act s₀ v) (hi : s₀ + i = v) (he : e ∈ terms q (Z s₀)) (h : WrapIs q Z act s₀ v (quadAt K q s₀ (Z s₀) act i) e (.inr f)) :
    ∃ date ver, FlatNow V ((parts PL PS).PM.unit q.n 0) q Z act s₀ v e f date ver := by
  obtain ⟨h1, hk, h2, h4⟩ := h
  obtain ⟨t1, -⟩ := quad_tab hK hG hi.le
  obtain ⟨y, y1, y2⟩ := (tri_state (parts_good hK) hG i hi.le).cell (tree_facts hG) he
  rw [t1] at h2
  rw [h2, Option.some_inj] at y1
  subst y1
  obtain ⟨-, ht, date, ver, hh⟩ := y2
  rw [hi] at hh
  exact ⟨date, ver, he, hk, h1, ht, hh, h4⟩

/-- The kit of one ordinary term. -/
abbrev kitF (K : Kit σs σl) (f : SmallFlat σs) (W : Truth) : Ind.TermKit := (flatKit K).one f W.n (bits W.n)

/-- **`last`**: a date of the life, with no event on the span since then. -/
theorem last_at (K : Kit σs σl) (h : FlatNow V κ q Z act s₀ v e f date ver) {t : ℕ} (h1 : s₀ ≤ t) (h2 : t ≤ v) : (((flatKit K).last f t).val = date (evs (evT e.term act) s₀ t) ∧ ((flatKit K).last f t).cost ≤ 2 * Log.price₂.1.unit q.n 0) ∧
    s₀ ≤ date (evs (evT e.term act) s₀ t) ∧ date (evs (evT e.term act) s₀ t) ≤ t ∧ evs (evT e.term act) (date (evs (evT e.term act) s₀ t)) t = 0 := by
  have tr := h.cell.track
  rw [h.term] at tr
  obtain ⟨-, get, -, fnd, -⟩ := (Log.price₂.2 (OrdVer σs) q.n).2 f.o.log date ver tr.is
  obtain ⟨⟨f0, f1⟩, f2, -⟩ := fnd t (tr.zero.trans_le h1)
  rw [tr.find h1 h2] at f1
  rw [f1] at f0
  obtain ⟨g1, g2⟩ := get _ f0
  obtain ⟨a, b, c, -⟩ := tr.quiet h1 h2
  refine ⟨⟨?_, ?_⟩, a, b, c⟩
  · simp only [flatKit, val_bind, val_pure, f1, g1, Option.map_some, Option.getD_some]
  · simp only [flatKit, cost_bind, cost_pure, f1]; omega

/-- The scores of the contract for a term. -/
theorem flat_score (H : Host W I M g D v shut q Z act s₀) (he : e ∈ terms q (Z s₀)) {t : ℕ} (h1 : s₀ ≤ t) (h2 : t ≤ v) {x j : ℤ} (hx : e.term.l ≤ x) (hj : j ≤ e.term.w) (hxj : x ≤ j) :
    I.score W t x j = score (Z t) (q.a, x) (q.b, j) ∧ I.score W t x j = Story.T q Z t x j := by
  have lb := (term_in H.given he).labels
  have a := H.score t h1 h2 x j (by omega) hxj (by omega)
  refine ⟨a.trans ?_, a⟩
  unfold Story.T trans
  rw [if_pos hxj]

/-- **`FlatTerm`** for one ordinary term, with `P_C = A_C = 0`. -/
theorem flat_term (hK : Quick K V PL PS) (H : Host W I M g D v shut q Z act s₀) (h : FlatNow V ((parts PL PS).PM.unit q.n 0) q Z act s₀ v e f date ver) (hC : C.dom = boxOf e.term) (hP : M.PC C = 0) (hA : M.AC C = 0)
    (hu : (ordPrice₂ PS (parts PL PS).PM).1.unit q.n 0 + 1 ≤ K') (h2 : 2 ≤ K') (hp : q.pen ≤ K') (hl : 2 * Log.price₂.1.unit q.n 0 + 1 ≤ K') : Ind.FlatTerm K' W I M (kitF K f W) D g C := by
  have hG := H.given
  have T := term_in hG h.mem
  have G := ord_good hK hG le_rfl h.cell (le_refl _)
  have hn := hG.story.span
  have read : ∀ t, s₀ ≤ t → t ≤ v → ∀ x j, e.term.Has x j → (f.o.readT K f.q t x j).val = I.score W t x j ∧ (f.o.readT K f.q t x j).cost + 1 ≤ K' := fun t a b x j hx => by
    obtain ⟨r1, r2⟩ := G.read t a b x j (by rw [h.term]; exact hx)
    rw [h.site, r1]
    exact ⟨(flat_score H h.mem a b hx.1 hx.2.2.2.1 hx.2.2.2.2).1.symm, by omega⟩
  have half : ∀ x j, (One.half C.dom).Feas x j → e.term.Has x j := fun x j hx => by
    rw [hC] at hx
    simp only [Shape.Feas, Shape.Row, One.half, boxOf] at hx
    unfold BelowHalf.Term.Has
    omega
  have sum : ∀ a b, ∑ u ∈ Finset.Ico a b, I.seen W C.dom u = evs (evT e.term act) a b := fun a b => Finset.sum_congr rfl fun u _ => by rw [hC]; exact H.seen e.term T.labels.1 T.labels.2 u
  refine ⟨fun s t hs hst ht => ?_, fun _ t ht => ?_, fun t ht L hL hok => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨a1, a2⟩ := H.serving.1 hs
    obtain ⟨b1, b2⟩ := H.serving.1 ht
    have S := G.screen s t a1 a2 b1 b2
    rw [h.term, min_eq_left hst, max_eq_right hst] at S
    dsimp only
    rw [sum, hP, hC, Nat.zero_add]
    refine good_mono S (fun x j hx => ?_) (by omega) (Nat.mul_le_mul_right _ h2) (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨c1, c2⟩ := feas_full.1 hx
    unfold onF
    split_ifs with d
    · beta_reduce
      rw [(flat_score H h.mem b1 b2 c1.1 c2.2 d).2, (flat_score H h.mem a1 a2 c1.1 c2.2 d).2]
    · rfl
  · obtain ⟨t1, t2⟩ := H.serving.1 ht
    obtain ⟨d, w, p⟩ := h.tree
    obtain ⟨p1, p2⟩ := pts_read p hG.site hG.story le_rfl t1 t2
    rw [← p1] at p2
    change (∀ c, c ∈ (ptsT f.P t).val ↔ _) ∧ (ptsT f.P t).val.Pairwise _ ∧ (ptsT f.P t).cost ≤ K' * ((ptsT f.P t).val.length + 1)
    refine ⟨fun c => ?_, ?_, p2.trans (Nat.mul_le_mul_right _ hp)⟩
    · rw [p1, mem_band, hC]
      change _ ↔ _ ∧ e.term.l < c.2 ∧ c.2 ≤ e.term.w
      have lb := T.labels
      exact and_congr_left fun hc => H.pts t t1 t2 c (by omega) (by omega)
    · rw [p1]; exact sorted_band (hG.story.holds t1 t2).sorted _ _
  · obtain ⟨t1, t2⟩ := H.serving.1 ht
    have own : ∀ x ∈ L, e.term.Has x.1 x.2 := fun x hx => by
      have o := hok x hx
      rw [hC] at o
      obtain ⟨⟨⟨o1, o2⟩, o3, o4⟩, o5⟩ := o
      exact ⟨o1, o2, o3, o4, o5⟩
    obtain ⟨m1, m2⟩ := each_spec (C := K' - 1) (fun p : ℤ × ℤ => f.o.readT K f.q t p.1 p.2) L fun x hx => by have := (read t t1 t2 _ _ (own x hx)).2; omega
    change (traverseL (fun p : ℤ × ℤ => f.o.readT K f.q t p.1 p.2) L).val = _ ∧ (traverseL (fun p : ℤ × ℤ => f.o.readT K f.q t p.1 p.2) L).cost ≤ _
    refine ⟨m1.trans (List.map_congr_left fun x hx => (read t t1 t2 _ _ (own x hx)).1), m2.trans (le_of_eq ?_)⟩
    rw [hP, Nat.sub_add_cancel (by omega)]; ring
  · obtain ⟨t1, t2⟩ := H.serving.1 ht
    have tr := h.cell.track
    obtain ⟨-, -, -, fnd, -⟩ := (Log.price₂.2 (OrdVer σs) q.n).2 f.o.log date ver tr.is
    obtain ⟨-, -, a1, a2⟩ := fnd t (tr.zero.trans_le t1)
    have g1 : ((kitF K f W).grab C t).val = (f.q, some (ver (f.o.log.find t).val)) := by
      change (do let v ← f.o.log.at_ t; return (f.q, v) : Steps (Site × Option (OrdVer σs))).val = _
      simp only [val_bind, val_pure, a1]
    have g2 : ((kitF K f W).grab C t).cost = (f.o.log.at_ t).cost := by
      change (do let v ← f.o.log.at_ t; return (f.q, v) : Steps (Site × Option (OrdVer σs))).cost = _
      simp only [cost_bind, cost_pure, Nat.add_zero]
    refine ⟨by rw [g2, hA]; omega, fun x j hx => ?_⟩
    obtain ⟨r1, r2⟩ := read t t1 t2 x j (half x j hx)
    rw [g1]
    change ((K.shorts f.q.spot).read (ver (f.o.log.find t).val).st x j).val = _ ∧ ((K.shorts f.q.spot).read (ver (f.o.log.find t).val).st x j).cost ≤ _
    simp only [Ordi.readT, val_bind, cost_bind, a1] at r1 r2
    exact ⟨r1, by omega⟩
  · obtain ⟨t1, t2⟩ := H.serving.1 ht
    obtain ⟨⟨l1, l2⟩, l3, l4, l5⟩ := last_at K h t1 t2
    have e1 : ((kitF K f W).last C t).val = date (evs (evT e.term act) s₀ t) := l1
    have e2 : ((kitF K f W).last C t).cost ≤ 2 * Log.price₂.1.unit q.n 0 := l2
    dsimp only
    rw [e1, sum, l5]
    refine ⟨⟨H.serving.2 ⟨l3, l4.trans t2⟩, l4⟩, Nat.zero_le _, by omega, fun x j hx => ?_⟩
    obtain ⟨r1, r2⟩ := read _ l3 (l4.trans t2) x j (half x j hx)
    exact ⟨r1, by change (f.o.readT K f.q _ x j).cost ≤ _; omega⟩

end RangeLIS.Curve.Little
