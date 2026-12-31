import RangeLIS.Curve.DoorSizeGroup
import RangeLIS.Curve.DoorSizeSmallMain
import RangeLIS.Curve.ERightQuad

/-!
# The size of the stored numbers, part 15: the small triangles in the state of a group

**Paper:** `sec:formal`, "The size of the numbers".

**`group_each`**: a fact about every small generation through its life holds in the state of the group.  **`group_small`**: after every command of a legal script, each stored small triangle and each of its terms in the array `cells` satisfies `smallStIn`, `smallIn` (`DoorSizeSmall.lean` says what they cover) with the bound `540 X⁴`.
With `group_sized` these are all numbers of the state of a group but the versions of the terms, the large cells, the searches and the contents of an opening.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps WaveLIS
open RangeLIS.PaperText.Below (Ev bits)
open RangeLIS.Curve.Ind RangeLIS.Curve.Ind.Logs RangeLIS.Curve.Little
open RangeLIS.Curve.Ind.Comp (plotOf smallLife composeMake)

variable {σs σl : Type} {W : Truth} {I : Ind.Place} {N : Ind.Num} {B K K₂ m now : ℕ} {Z : List Point} {mk : ℕ → List Gen} {X : ℤ} {T₀ : Tools} {A A' : Maker}

/-- The tools with these logs and this small tool. -/
abbrev withSmall (T₀ : Tools) (Kt : Kit σs σl) : Tools := { T₀ with log := logTool, small := smallTool Kt }

theorem node_in {d e l h : ℤ} (n : Comp.Dyad d e l h) : d ≤ l ∧ h ≤ e := by
  induction n with
  | root => exact ⟨le_rfl, le_rfl⟩
  | left n hl ih => unfold half; omega
  | right n hl ih => unfold half; omega

/-- The number of the terms of a triangle. -/
theorem terms_le {p : Plot} {C : ℤ} (h1 : |p.dom.r₁| ≤ C) (h2 : |p.dom.c₂| ≤ C) (hz : ∀ z ∈ p.pts, |z.2| ≤ C) (hl : (p.pts.length : ℤ) ≤ C) : (termsAt p : ℤ) ≤ 20 * (C + 3) ^ 3 := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans h1
  rw [abs_le] at h1 h2
  have ps := (RangeLIS.BelowHalf.part_size (H := C) (siteAt p).M (siteAt p).quota (siteAt p).S ((p.dom.c₂ - p.dom.r₁).toNat + 1) p.dom.r₁ p.dom.c₂ 0 p.pts (by omega) (by omega) hz).2.1
  have e := (Few.ids (siteAt p) p.pts).2.2
  have ps' : (partOf (siteAt p) p.pts).entries.length ≤ 0 + 1 + 6 * ((p.dom.c₂ - p.dom.r₁).toNat + 1) * p.pts.length ^ 2 := e ▸ ps
  have f : (((p.dom.c₂ - p.dom.r₁).toNat + 1 : ℕ) : ℤ) ≤ 2 * C + 1 := by push_cast; omega
  have g : ((p.pts.length : ℤ)) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
  have k : (((p.dom.c₂ - p.dom.r₁).toNat + 1 : ℕ) : ℤ) * (p.pts.length : ℤ) ^ 2 ≤ (2 * C + 1) * C ^ 2 := mul_le_mul f g (by positivity) (by omega)
  have h' : ((partOf (siteAt p) p.pts).entries.length : ℤ) ≤ 0 + 1 + 6 * (((p.dom.c₂ - p.dom.r₁).toNat + 1 : ℕ) : ℤ) * (p.pts.length : ℤ) ^ 2 := by exact_mod_cast ps'
  have C3 : (C + 3) ^ 3 = C ^ 3 + 9 * C ^ 2 + 27 * C + 27 := by ring
  have c2 : 0 ≤ C ^ 2 := by positivity
  have c3 : 0 ≤ C ^ 3 := by positivity
  have e' : (2 * C + 1) * C ^ 2 = 2 * C ^ 3 + C ^ 2 := by ring
  show ((partOf (siteAt p) p.pts).entries.length : ℤ) ≤ _
  nlinarith

theorem dated_box {u t : ℕ} {x : ℕ × Ev} (hx : x ∈ I.dated W u t) : x.2.InBox I.a I.b I.d I.e := by
  unfold Ind.Place.dated at hx
  obtain ⟨D, _, d2⟩ := List.mem_flatMap.1 hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 d2
  unfold Ind.Place.own at hv
  simpa using (List.mem_filter.1 hv).2

/-- **The plot of a small generation of the group**: its site, its points, the number of its terms. -/
theorem entry_plot (hW : W.Ok B) (hI : I.Ok W) (h0 : I.D₀ ≤ now) (hS : 256 * bits W.n ^ 6 ≤ N.S) (_hm : m ≤ I.loc W now) (hX : (12 * W.n : ℤ) + m + 2 ≤ X) (hf : Sized X (fixN ⟨N, W.seed, bits W.n, I⟩))
    {P : Plan} {D u : ℕ} (hu : u ≤ I.loc W now) (hD : D = I.date W u) (hP : Comp.PlanOk W I N now u D P) (hs : P.dom.Small) :
    let p := plotOf ⟨N, W.seed, bits W.n, I⟩ P D
    siteIn X (siteAt p) ∧ Pts p.pts p.fx.I.a p.fx.I.b p.dom.r₁ p.dom.c₂ ∧ (p.fx.I.a ≤ p.fx.I.b ∧ p.dom.r₁ ≤ p.dom.c₂) ∧ (p.pts.length : ℤ) ≤ X ∧ (termsAt p : ℤ) ≤ 540 * X ^ 3 ∧ p.D ≤ now := by
  have L := live_of hW hI h0 N
  have n1 := hW.pos
  have sl := hI.slab
  have lb := hI.labels
  have X14 : 14 ≤ X := by omega
  obtain ⟨l, h, nd, lh, dm⟩ := hP.node
  have ni := node_in nd
  have dm' : P.dom = tri l h := by
    rcases dm with e | ⟨a, e⟩
    · exact e
    · exfalso; rw [e] at hs; unfold Box.Small cross half at hs; dsimp only at hs; omega
  have r1 : P.dom.r₁ = l := by rw [dm']; rfl
  have c2 : P.dom.c₂ = h := by rw [dm']; rfl
  have w1 : I.d ≤ P.dom.r₁ := by omega
  have w2 : P.dom.c₂ ≤ I.e := by omega
  have eP : P.pts = ptsOf P.dom (qW W I u) := Logs.sorted_ext hP.list.2 (ptsOf_sorted (listOf_sorted hW I (I.date W u))) fun c => by
    rw [hP.list.1, mem_ptsOf, hD, mem_sub ⟨w1, w2⟩, mem_pop]; unfold qW; rw [mem_listOf]
  have hZ : Pts P.pts I.a I.b P.dom.r₁ P.dom.c₂ := by rw [eP]; exact L.span hu P.dom
  have len : (P.pts.length : ℤ) ≤ X := by
    have a : P.pts.length ≤ 12 * W.n := by rw [eP]; exact (List.length_filter_le _ _).trans (L.pts u hu).2
    omega
  -- the numbers of the site
  have hS' : (N.S : ℤ) ≤ X := by
    have := hf (N.S : ℤ) (by simp [fixN])
    rwa [abs_of_nonneg (by positivity)] at this
  have b1 : 1 ≤ bits W.n := by have := seven_le_bits W.n; omega
  have b3 : bits W.n ^ 3 ≤ bits W.n ^ 6 := Nat.pow_le_pow_right b1 (by omega)
  have g1 := lg_small (I.b - I.a).toNat
  have g2 := lg_small (P.dom.c₂ - P.dom.r₁).toNat
  have hq : siteIn X (siteAt (plotOf ⟨N, W.seed, bits W.n, I⟩ P D)) := by
    refine ⟨⟨?_, hS', ?_⟩, fun w hw => ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · show ((12 * W.n : ℕ) : ℤ) ≤ X; omega
    · show ((256 * bits W.n ^ 6 : ℕ) : ℤ) ≤ X; omega
    · have := hf (w : ℤ) (by
        have : (w : ℤ) ∈ seedL W.seed := by
          have hw' : w ∈ (Array.ofFn W.χ).toList := hw
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simpa using hw'))
        exact List.mem_append_right _ this)
      rwa [abs_of_nonneg (by positivity)] at this
    · show |I.a| ≤ X; rw [abs_le]; omega
    · show |I.b| ≤ X; rw [abs_le]; omega
    · show |P.dom.r₁| ≤ X; rw [abs_le]; omega
    · show |P.dom.c₂| ≤ X; rw [abs_le]; omega
    · show |4 * (W.n : ℤ) + 4| ≤ X; rw [abs_le]; omega
    · show ((bits W.n ^ 3 : ℕ) : ℤ) ≤ X; omega
    · show ((DynLIS.CubeOuter.lg (I.b - I.a).toNat : ℕ) : ℤ) ≤ X; omega
    · show ((DynLIS.CubeOuter.lg (P.dom.c₂ - P.dom.r₁).toNat : ℕ) : ℤ) ≤ X; omega
  have x3 : 20 * (X + 3) ^ 3 ≤ 540 * X ^ 3 := by
    have : (X + 3) ^ 3 ≤ (3 * X) ^ 3 := pow_le_pow_left₀ (by omega) (by omega) 3
    have e : (3 * X) ^ 3 = 27 * X ^ 3 := by ring
    omega
  have ts : (termsAt (plotOf ⟨N, W.seed, bits W.n, I⟩ P D) : ℤ) ≤ 20 * (X + 3) ^ 3 := terms_le (by show |P.dom.r₁| ≤ X; rw [abs_le]; omega) (by show |P.dom.c₂| ≤ X; rw [abs_le]; omega)
    (fun z hz => by have := (hZ.inside z hz).2; rw [abs_le]; omega) len
  refine ⟨hq, hZ, ⟨sl.2.1, by show P.dom.r₁ ≤ P.dom.c₂; omega⟩, len, ts.trans x3, ?_⟩
  show D ≤ now
  rw [hD]; exact (Ind.Place.date_spec (I := I) (W := W) h0 hu).2.1

/-- **One small generation through its life in the group.** -/
theorem entry_small (Kt : Kit σs σl) (hW : W.Ok B) (hI : I.Ok W) (h0 : I.D₀ ≤ now) (hS : 256 * bits W.n ^ 6 ≤ N.S) (hm : m ≤ I.loc W now) (hX : (12 * W.n : ℤ) + m + 2 ≤ X) (hf : Sized X (fixN ⟨N, W.seed, bits W.n, I⟩))
    {P : Plan} {D u : ℕ} (hu : u ≤ I.loc W now) (hD : D = I.date W u) (hP : Comp.PlanOk W I N now u D P) (hs : P.dom.Small) {evs : List (ℕ × Ev)} (he : ∀ v ∈ evs, v.1 ≤ now ∧ v.2.InBox I.a I.b I.d I.e) (hl : evs.length ≤ m) (shut : Option ℕ) :
    let r := (smallLife (smallTool Kt) (plotOf ⟨N, W.seed, bits W.n, I⟩ P D) evs shut).val
    ∃ M : ℕ, (M : ℤ) ≤ 540 * X ^ 4 ∧ smallStIn (540 * X ^ 4) now M r.1 ∧ ∀ x ∈ r.2, smallIn (σs := σs) (σl := σl) (540 * X ^ 4) now M x := by
  obtain ⟨hq, hZ, sl, len, ts, now'⟩ := entry_plot hW hI h0 hS hm hX hf hu hD hP hs
  have n1 := hW.pos
  have lb := hI.labels
  have sp := hI.slab
  have X14 : 14 ≤ X := by omega
  have x4 : X ^ 3 ≤ X ^ 4 := pow_le_pow_right₀ (by omega) (by omega)
  have x1 : X ≤ X ^ 4 := le_self_pow₀ (by omega) (by omega)
  have x3 : 20 * (X + 3) ^ 3 ≤ 540 * X ^ 3 := by
    have : (X + 3) ^ 3 ≤ (3 * X) ^ 3 := pow_le_pow_left₀ (by omega) (by omega) 3
    have e : (3 * X) ^ 3 = 27 * X ^ 3 := by ring
    omega
  refine ⟨evs.length * termsAt (plotOf ⟨N, W.seed, bits W.n, I⟩ P D), ?_, small_life_in Kt hq hZ sl len (by omega) (by omega) now' evs (fun v hv => ⟨(he v hv).1, ?_⟩) shut⟩
  · push_cast
    calc (evs.length : ℤ) * (termsAt (plotOf ⟨N, W.seed, bits W.n, I⟩ P D) : ℤ) ≤ X * (540 * X ^ 3) := mul_le_mul (by omega) ts (by positivity) (by omega)
      _ = 540 * X ^ 4 := by ring
  · have b := (he v hv).2
    unfold RangeLIS.PaperText.Below.Ev.InBox at b
    exact ⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩

/-- The events of an entry: their dates, places and number. -/
theorem life_evs {T : Tools} {E : Comp.Entry T} (h0 : I.D₀ ≤ now) (hm : m ≤ I.loc W now) (hD : E.b.D = I.date W E.b.g.birth) (hu : E.b.g.birth ≤ m) (h : Comp.LifeTo T W I N now Z mk m E) :
    (∀ v ∈ E.evs, v.1 ≤ now ∧ v.2.InBox I.a I.b I.d I.e) ∧ E.evs.length ≤ m := by
  have key : ∀ c, E.b.g.birth ≤ c → c ≤ m → E.evs = Comp.heard E.b.g.dom (I.dated W E.b.D (I.date W c)) → (∀ v ∈ E.evs, v.1 ≤ now ∧ v.2.InBox I.a I.b I.d I.e) ∧ E.evs.length ≤ m := fun c h1 h2 e => by
    obtain ⟨a1, a2, a3⟩ := Ind.Place.date_spec (I := I) (W := W) h0 (h2.trans hm)
    obtain ⟨b1, _, _⟩ := Ind.Place.date_spec (I := I) (W := W) h0 (hu.trans hm)
    have bc : E.b.D ≤ I.date W c := by rw [hD]; exact Ind.Place.date_mono h0 h1 (h2.trans hm)
    rw [e]
    refine ⟨fun v hv => ?_, ?_⟩
    · have hv := (List.mem_filter.1 hv).1
      exact ⟨(Comp.dated_mem hv).2.trans a2, dated_box hv⟩
    · refine (List.length_filter_le _ _).trans ?_
      have q := congrArg List.length (Comp.dated_append (I := I) (W := W) (show I.D₀ ≤ E.b.D by rw [hD]; exact b1) bc)
      rw [Comp.dated_len a1, a3, List.length_append] at q
      omega
  rcases h with ⟨_, _, e⟩ | ⟨c, ⟨c1, c2⟩, _, _, _, _, e⟩
  · exact key m hu le_rfl e
  · exact key c c1.le c2 e

theorem small_inj {T : Tools} {A A' : Maker} {z x : T.small.High ⊕ T.small.Flat}
    (h : Comp.smallCell (T := T) (A := A) (A' := A') z = Comp.smallCell x) : z = x := by
  rcases z with z | z <;> rcases x with x | x
  · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h))
  · exact (Sum.inl_ne_inr h).elim
  · exact (Sum.inr_ne_inl h).elim
  · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj h))

theorem large_ne {T : Tools} {A A' : Maker} {c : Bool × Plot} {evs : List (ℕ × Ev)} {shut : Option ℕ}
    {x : T.small.High ⊕ T.small.Flat} (h : Comp.largeCell T A A' c evs shut = Comp.smallCell x) : False := by
  unfold Comp.largeCell at h
  split_ifs at h <;> rcases x with x | x
  · exact Sum.inr_ne_inl (Sum.inl.inj h)
  · exact Sum.inl_ne_inr h
  · exact Sum.inr_ne_inl h
  · exact Sum.inr_ne_inl (Sum.inr.inj h)

/-- **What holds for every small generation through its life holds for the state of the group**, after every command: `QS` for the triangles, `QT` for the terms in `cells`. -/
theorem group_each (Kt : Kit σs σl) {r : Script (composeMake (withSmall T₀ Kt) B N A A')} {Y : Spec (composeMake (withSmall T₀ Kt) B N A A')} {S κ₀ b : ℕ} (hW : W.Ok b) (hr : r.Right Y W S κ₀)
    (hF : Comp.Fresh (withSmall T₀ Kt) A A' W r.I N r.now K) (hL : Comp.Logs (withSmall T₀ Kt) W r.I N r.now r.Z (Comp.mkOf W r) K K₂) {QS : SmallSt σs σl → Prop} {QT : Small σs σl → Prop}
    (one : ∀ (P : Plan) (D u m : ℕ) (evs : List (ℕ × Ev)) (shut : Option ℕ), m ≤ r.I.loc W r.now → u ≤ r.I.loc W r.now → D = r.I.date W u → Comp.PlanOk W r.I N r.now u D P → P.dom.Small → (∀ v ∈ evs, v.1 ≤ r.now ∧ v.2.InBox r.I.a r.I.b r.I.d r.I.e) → evs.length ≤ m →
      let x := (smallLife (smallTool Kt) (plotOf ⟨N, W.seed, bits W.n, r.I⟩ P D) evs shut).val; QS x.1 ∧ ∀ y ∈ x.2, QT y) : ∀ k ≤ r.cs.length, ∀ s : Comp.GroupSt (withSmall T₀ Kt) A A', s = r.play W.seed k →
      (∀ g ∈ s.gens.toList, ∀ Y' ∈ g.tri, QS (Y' : SmallSt σs σl)) ∧
      ∀ c ∈ s.cells.toList, ∀ x : Small σs σl, c = Comp.smallCell (T := withSmall T₀ Kt) x → QT x := fun k hk s es => by
  obtain ⟨H, t⟩ := Comp.track_run hr hF hL k hk
  rw [← es] at t
  have hm : Comp.clockAt r k ≤ r.I.loc W r.now := by
    rw [← Comp.dated_len hr.span.1, ← hr.events]
    exact ((List.take_sublist k r.cs).filterMap _).length_le
  have each : ∀ (i : ℕ) E, H i = some E → E.b.P.dom.Small → _ := fun i E hE hs => by
    have mem : E.b ∈ Comp.bases s := by
      have := t.inv.base i
      rw [hE] at this
      exact List.mem_of_getElem? this
    obtain ⟨p, eD, hu⟩ := t.src _ mem
    obtain ⟨l1, l2⟩ := life_evs hr.span.1 hm eD hu (t.life i E hE)
    exact one _ _ _ _ _ E.shut hm (hu.trans hm) eD (eD ▸ p) hs l1 l2
  refine ⟨fun g hg Y' hY => ?_, fun c hc x hx => ?_⟩
  · obtain ⟨i, hi, e⟩ := List.getElem_of_mem hg
    have e : s.gens[i]? = some g := by rw [← Array.getElem?_toList, List.getElem?_eq_getElem hi, e]
    rw [t.inv.gens i] at e
    obtain ⟨E, hE, rfl⟩ := Option.map_eq_some_iff.1 e
    simp only [Comp.Entry.rec_, Comp.triOf] at hY
    split_ifs at hY with hs
    · have b := (each i E hE hs).1
      cases hY; exact b
    · cases hY
  · obtain ⟨i, hi, e⟩ := List.getElem_of_mem hc
    have ec : s.cells[i]? = some c := by rw [← Array.getElem?_toList, List.getElem?_eq_getElem hi, e]
    have F : ((Comp.bases s).flatMap fun b => b.g.terms).map Term.name = List.range s.cells.size := t.flat
    have hi' : i ∈ List.range s.cells.size := List.mem_range.2 (by rwa [Array.length_toList] at hi)
    rw [← F] at hi'
    obtain ⟨C, hC, eC⟩ := List.mem_map.1 hi'
    obtain ⟨b, hb, hC⟩ := List.mem_flatMap.1 hC
    obtain ⟨j', hj', ej⟩ := List.getElem_of_mem hb
    have eb : (Comp.bases s)[j']? = some b := by rw [List.getElem?_eq_getElem hj', ej]
    rw [t.inv.base j'] at eb
    obtain ⟨E, hE, rfl⟩ := Option.map_eq_some_iff.1 eb
    obtain ⟨_, tm, ln, _⟩ := t.inv.ok j' E hE
    rw [tm] at hC
    obtain ⟨j, hj, eC'⟩ := List.mem_mapIdx.1 hC
    rw [List.length_map, ln] at hj
    have ei : i = E.b.o + j := by rw [← eC, ← eC']
    have q := t.inv.cells j' E hE j hj
    rw [← ei, ec] at q
    obtain ⟨y, hy, ey⟩ := Option.map_eq_some_iff.1 q.symm
    have hy := List.mem_of_getElem? hy
    unfold Comp.Entry.list Comp.cellList at hy
    split_ifs at hy with hs
    · have h2 := (List.of_mem_zip (a := y.1) (b := y.2) hy).2
      obtain ⟨z, hz, ez⟩ := List.mem_map.1 h2
      have b := (each j' E hE hs).2
      have : z = x := by
        rw [ey, hx] at ez
        exact small_inj ez
      exact this ▸ b z hz
    · obtain ⟨w, _, ew⟩ := List.mem_map.1 hy
      exfalso
      rw [← ew, hx] at ey
      exact large_ne ey

/-- **The small triangles of a group, after every command.** -/
theorem group_small (Kt : Kit σs σl) {r : Script (composeMake (withSmall T₀ Kt) B N A A')} {Y : Spec (composeMake (withSmall T₀ Kt) B N A A')} {S κ₀ b : ℕ} (hW : W.Ok b) (hr : r.Right Y W S κ₀)
    (hF : Comp.Fresh (withSmall T₀ Kt) A A' W r.I N r.now K) (hL : Comp.Logs (withSmall T₀ Kt) W r.I N r.now r.Z (Comp.mkOf W r) K K₂) (hS : 256 * bits W.n ^ 6 ≤ N.S) (hX : (12 * W.n : ℤ) + r.I.loc W r.now + 2 ≤ X)
    (hf : Sized X (fixN ⟨N, W.seed, bits W.n, r.I⟩)) : ∀ k ≤ r.cs.length, ∀ s : Comp.GroupSt (withSmall T₀ Kt) A A', s = r.play W.seed k →
      (∀ g ∈ s.gens.toList, ∀ Y' ∈ g.tri, ∃ M : ℕ, (M : ℤ) ≤ 540 * X ^ 4 ∧ smallStIn (540 * X ^ 4) r.now M (Y' : SmallSt σs σl)) ∧
      ∀ c ∈ s.cells.toList, ∀ x : Small σs σl, c = Comp.smallCell (T := withSmall T₀ Kt) x → ∃ M : ℕ, (M : ℤ) ≤ 540 * X ^ 4 ∧ smallIn (540 * X ^ 4) r.now M x :=
  group_each Kt hW hr hF hL fun P D u m evs shut hm hu hD hP hs he hl => by
    obtain ⟨M, a, b, c⟩ := entry_small Kt hW hr.place hr.span.1 hS hm (by omega) hf hu hD hP hs he hl shut
    exact ⟨⟨M, a, b⟩, fun y hy => ⟨M, a, c y hy⟩⟩

end RangeLIS.Curve.Size
