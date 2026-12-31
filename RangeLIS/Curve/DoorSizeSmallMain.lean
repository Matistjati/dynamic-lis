import RangeLIS.Curve.DoorSizeSmallBirth
import RangeLIS.Curve.CInvA

/-!
# The size of the stored numbers, part 14: the small tool, birth, events, closing

**Paper:** `sec:formal`, "The size of the numbers".

`small_birth_in`, **`small_life_in`**.  What is covered and what is not: the table in `DoorSizeSmall.lean`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps WaveLIS
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.Curve.Little
open RangeLIS.Curve.Ind (Plot)
open RangeLIS.Curve.Ind.Comp (runT)

variable {σs σl : Type} {B C : ℤ} {t : ℕ}

/-- The site of a plot. -/
abbrev siteAt (p : Plot) : Site := siteOf p.fx p.dom p.fx.sd.χ.toList

/-- The number of the terms of the triangle, for the count of the versions. -/
abbrev termsAt (p : Plot) : ℕ := (partOf (siteAt p) p.pts).entries.length

theorem birth_trans (K : Kit σs σl) (q : Site) (s : ℕ) {Z : List Point} (hS : (Z.map Prod.fst).Pairwise (· < ·)) (hp : ∀ z ∈ Z, PtIn C z) (hl : (Z.length : ℤ) ≤ C) (hB : 20 * (C + 3) ^ 3 ≤ B) :
    transIn B (triBuildT K q s Z).val.birth.1 := by
  have h := trans_in hS hp hl hB
  simp only [triBuildT, triangleT, val_bind, val_pure]
  exact h

/-- **The birth.** -/
theorem small_birth_in (K : Kit σs σl) {p : Plot} (hq : siteIn C (siteAt p)) (hZ : Pts p.pts p.fx.I.a p.fx.I.b p.dom.r₁ p.dom.c₂) (hs : p.fx.I.a ≤ p.fx.I.b ∧ p.dom.r₁ ≤ p.dom.c₂) (hl : (p.pts.length : ℤ) ≤ C) (hC : 0 ≤ C)
    (hB : 20 * (C + 3) ^ 3 ≤ B) : let r := (smallBuildT K p).val
    smallStIn B p.D 0 r.1 ∧ (∀ x ∈ r.2, smallIn B p.D 0 x.2) ∧ r.1.D.tri.part = partOf (siteAt p) p.pts := by
  have C3 : (C + 3) ^ 3 = C ^ 3 + 9 * C ^ 2 + 27 * C + 27 := by ring
  have c2 : 0 ≤ C ^ 2 := by positivity
  have c3 : 0 ≤ C ^ 3 := by positivity
  have CB : 2 * C + 5 ≤ B := by omega
  obtain ⟨⟨q1, q2, q3⟩, q4, ⟨q5, q6, q7, q8, q9⟩, q10, q11, q12⟩ := id hq
  have hqB : siteIn B (siteAt p) := ⟨⟨by omega, by omega, by omega⟩, fun w hw => (q4 w hw).trans (by omega), ⟨by omega, by omega, by omega, by omega, by omega⟩, by omega, by omega, by omega⟩
  have a1 : |p.fx.I.a| ≤ C := q5
  have a2 : |p.fx.I.b| ≤ C := q6
  have a3 : |p.dom.r₁| ≤ C := q7
  have a4 : |p.dom.c₂| ≤ C := q8
  have hn : (((siteAt p).n : ℕ) : ℤ) + 3 ≤ B := by have : (((siteAt p).n : ℕ) : ℤ) ≤ C := q1; omega
  rw [abs_le] at a1 a2 a3 a4
  have pt : ∀ z ∈ p.pts, PtIn C z := fun z hz => by
    have := hZ.inside z hz
    exact ⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩
  have ps := RangeLIS.BelowHalf.part_size (H := C) (siteAt p).M (siteAt p).quota (siteAt p).S ((p.dom.c₂ - p.dom.r₁).toNat + 1) p.dom.r₁ p.dom.c₂ 0 p.pts (by omega) (by omega) fun z hz => (pt z hz).2
  have pd := RangeLIS.BelowHalf.part_divs (H := C) (siteAt p).M (siteAt p).quota (siteAt p).S ((p.dom.c₂ - p.dom.r₁).toNat + 1) p.dom.r₁ p.dom.c₂ 0 p.pts (by omega) (by omega)
  have ew : (mapL id p.fx.sd.χ.toList).val = p.fx.sd.χ.toList := by rw [val_mapL, List.map_id]
  have ids : ((RangeLIS.BelowHalf.partS (siteAt p).M (siteAt p).quota (siteAt p).S ((p.dom.c₂ - p.dom.r₁).toNat + 1) p.dom.r₁ p.dom.c₂ 0 p.pts).val.2 : ℤ) + 3 ≤ B := by
    have h := ps.2.1
    have f : (((p.dom.c₂ - p.dom.r₁).toNat + 1 : ℕ) : ℤ) ≤ 2 * C + 1 := by push_cast; omega
    have g : ((p.pts.length : ℤ)) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
    have k : (((p.dom.c₂ - p.dom.r₁).toNat + 1 : ℕ) : ℤ) * (p.pts.length : ℤ) ^ 2 ≤ (2 * C + 1) * C ^ 2 := mul_le_mul f g (by positivity) (by omega)
    have h' : ((RangeLIS.BelowHalf.partS (siteAt p).M (siteAt p).quota (siteAt p).S ((p.dom.c₂ - p.dom.r₁).toNat + 1) p.dom.r₁ p.dom.c₂ 0 p.pts).val.2 : ℤ) ≤ 0 + 1 + 6 * (((p.dom.c₂ - p.dom.r₁).toNat + 1 : ℕ) : ℤ) * (p.pts.length : ℤ) ^ 2 := by exact_mod_cast h
    have e : (2 * C + 1) * C ^ 2 = 2 * C ^ 3 + C ^ 2 := by ring
    nlinarith
  have ent : ∀ e ∈ (partOf (siteAt p) p.pts).entries, itemIn B e ∧ (Sorted e.pts ∧ (e.pts.length : ℤ) + C ≤ B) ∧ (e.pts.length : ℤ) + 1 ≤ B := fun e he => by
    obtain ⟨⟨t1, t2, t3, t4⟩, s, _, i2⟩ := ps.2.2 e he
    have len := s.length_le
    exact ⟨⟨by omega, ⟨t1.trans (by omega), t2.trans (by omega), t3.trans (by omega), t4.trans (by omega)⟩, fun z hz => ⟨(pt z (s.subset hz)).1.trans (by omega), (pt z (s.subset hz)).2.trans (by omega)⟩⟩, ⟨hZ.sorted.sublist s, by omega⟩, by omega⟩
  have part : partIn B (partOf (siteAt p) p.pts) := part_in _ (fun e he => (ent e he).1) fun c hc => (pd c hc).trans (by omega)
  have items : (itemsT (partOf (siteAt p) p.pts) []).val = (partOf (siteAt p) p.pts).entries := by rw [(Few.items_spec _ _).1, List.append_nil]
  have start : ∀ {α : Type} {P : α → Prop}, TabIn B P (Table.start (α := α) 0 ((RangeLIS.BelowHalf.partS (siteAt p).M (siteAt p).quota (siteAt p).S ((p.dom.c₂ - p.dom.r₁).toNat + 1) p.dom.r₁ p.dom.c₂ 0 p.pts).val.2 : ℤ)).val := fun {α P} =>
    tab_start (by simp; omega) (by rw [abs_of_nonneg (by positivity)]; omega) (by omega) (by omega)
  have hc : TabIn B (cellIn B p.D 0) (triBuildT K (siteAt p) p.D p.pts).val.cells := by
    simp only [triBuildT, val_bind, val_pure]
    refine cells_birth K hn _ _ (fun e he => ?_) start
    have he : e ∈ (partOf (siteAt p) p.pts).entries := items ▸ he
    exact ⟨(ent e he).1, (ent e he).2.2⟩
  have span : (triBuildT K (siteAt p) p.D p.pts).val.cells.lo = 0 ∧ (triBuildT K (siteAt p) p.D p.pts).val.cells.hi = ((RangeLIS.BelowHalf.partS (siteAt p).M (siteAt p).quota (siteAt p).S ((p.dom.c₂ - p.dom.r₁).toNat + 1) p.dom.r₁ p.dom.c₂ 0 p.pts).val.2 : ℤ) := by
    have keep : ∀ (es : List Item) (T : Table (Little.Cell σs σl)), (cellsBuildT K (siteAt p) p.D es T).val.lo = T.lo ∧ (cellsBuildT K (siteAt p) p.D es T).val.hi = T.hi := fun es => by
      induction es with
      | nil => exact fun _ => ⟨rfl, rfl⟩
      | cons e es ih => intro T; simp only [cellsBuildT, val_bind]; exact ih _
    exact keep _ _
  have hf : TabIn B (fastIn B p.D 0) (Few.quadBuildT K (siteAt p) p.D p.pts).val.fast := by
    simp only [Few.quadBuildT, Few.addT, val_bind, val_pure]
    refine fasts_birth K hn q2 _ _ _ (fun e he => ?_) ?_
    · have he : e ∈ (partOf (siteAt p) p.pts).entries := items ▸ he
      exact (ent e he).2.1
    · have r := hc.1
      refine tab_start r.1 r.2.1 ?_ (by omega)
      rw [span.1, span.2]; omega
  have shelf : TabIn B (fun o : Option ℤ => ∀ h ∈ o, |h| ≤ B) (triBuildT K (siteAt p) p.D p.pts).val.pts := by
    obtain ⟨s1, s2, s3, s4⟩ := shelf_fill (H := C) (abs_le.2 a1) (abs_le.2 a2) p.pts fun z hz => (pt z hz).2
    exact ⟨⟨s1.trans (by omega), s2.trans (by omega), s3.trans (by omega)⟩, fun o ho h hh => (flat_mem s4 o ho h (Option.mem_toList.2 hh)).trans (by omega)⟩
  have rects : ∀ r ∈ (triBuildT K (siteAt p) p.D p.pts).val.birth.2, Sized B [r.1.r₁, r.1.r₂, r.1.c₁, r.1.c₂, r.2] := fun r hr => by
    obtain ⟨⟨r1, r2⟩, ⟨r3, r4⟩, r5⟩ := triangle_in hZ hs.1 hs.2 r hr
    have ab : ∀ x : ℤ, p.dom.r₁ ≤ x → x ≤ p.dom.c₂ → |x| ≤ B := fun x h1 h2 => by rw [abs_le]; omega
    exact sized_cons.2 ⟨ab _ r1.1 r1.2, sized_cons.2 ⟨ab _ r2.1 r2.2, sized_cons.2 ⟨ab _ r3.1 r3.2, sized_cons.2 ⟨ab _ r4.1 r4.2, sized_cons.2 ⟨r5.trans (by omega), sized_nil⟩⟩⟩⟩⟩
  have trans := birth_trans K (siteAt p) p.D (List.pairwise_map.2 hZ.sorted) pt hl hB
  have tri : triIn B p.D 0 (triBuildT K (siteAt p) p.D p.pts).val := ⟨le_rfl, part, hc, shelf, trans, rects⟩
  have hW : TabIn B (smallIn (σs := σs) (σl := σl) B p.D 0) (Table.start (triBuildT K (siteAt p) p.D p.pts).val.cells.lo (triBuildT K (siteAt p) p.D p.pts).val.cells.hi).val := ⟨(tab_start (P := fun _ : ℕ => True) hc.1.1 hc.1.2.1 (by rw [span.1, span.2]; omega) (by omega)).1, fun x hx => absurd hx List.not_mem_nil⟩
  obtain ⟨w1, w2⟩ := wraps_birth (D := (Few.quadBuildT K (siteAt p) p.D p.pts).val) hqB hn hc hf (itemsT (partOf (siteAt p) p.pts) []).val _ (fun e he => (ent e (items ▸ he)).1) hW
  simp only [smallBuildT, val_bind, val_pure, ew]
  exact ⟨⟨hqB, tri, hf, w1⟩, w2, rfl⟩

/-! ### The whole life -/

open RangeLIS.Curve.Ind.Comp (storeL smallLife)

theorem store_mem {α : Type} : ∀ (L : List (ℕ × α)) (l : List α), ∀ y ∈ (storeL L l).val, y ∈ l ∨ ∃ x ∈ L, y = x.2
  | [], l, y, hy => .inl hy
  | x :: L, l, y, hy => by
    simp only [storeL, val_bind] at hy
    rcases store_mem L _ y hy with h | ⟨z, hz, e⟩
    · rcases List.mem_or_eq_of_mem_set h with h | h
      · exact .inl h
      · exact .inr ⟨x, List.mem_cons_self, h⟩
    · exact .inr ⟨z, List.mem_cons_of_mem _ hz, e⟩

/-- **A small triangle through its life**: the state, and its terms as they are in the cells of the group.  The number of versions of one term is at most (events) × (terms of the triangle). -/
theorem small_life_in (K : Kit σs σl) {p : Plot} (hq : siteIn C (siteAt p)) (hZ : Pts p.pts p.fx.I.a p.fx.I.b p.dom.r₁ p.dom.c₂) (hs : p.fx.I.a ≤ p.fx.I.b ∧ p.dom.r₁ ≤ p.dom.c₂) (hl : (p.pts.length : ℤ) ≤ C) (hC : 0 ≤ C)
    (hB : 20 * (C + 3) ^ 3 ≤ B) {t : ℕ} (ht : p.D ≤ t) (evs : List (ℕ × Ev)) (he : ∀ v ∈ evs, v.1 ≤ t ∧ PtIn B v.2.c) (shut : Option ℕ) : let r := (smallLife (smallTool K) p evs shut).val
    smallStIn B t (evs.length * termsAt p) r.1 ∧ ∀ x ∈ r.2, smallIn (σs := σs) (σl := σl) B t (evs.length * termsAt p) x := by
  obtain ⟨b1, b2, b3⟩ := small_birth_in K hq hZ hs hl hC hB
  set f : ℕ → Ev → (SmallSt σs σl × List (Small σs σl)) → Steps (SmallSt σs σl × List (Small σs σl)) := fun D e x => do let r ← smallEventT K D e x.1; let l ← storeL r.2 x.2; return (r.1, l) with hf
  have run : ∀ (evs : List (ℕ × Ev)) (m : ℕ) (x : SmallSt σs σl × List (Small σs σl)), (∀ v ∈ evs, v.1 ≤ t ∧ PtIn B v.2.c) → smallStIn B t m x.1 → (∀ y ∈ x.2, smallIn B t m y) → x.1.D.tri.part = partOf (siteAt p) p.pts →
      smallStIn B t (m + evs.length * termsAt p) (runT f evs x).val.1 ∧ ∀ y ∈ (runT f evs x).val.2, smallIn B t (m + evs.length * termsAt p) y := fun evs => by
    induction evs with
    | nil => intro m x _ h1 h2 _; rw [List.length_nil, Nat.zero_mul, Nat.add_zero]; exact ⟨h1, h2⟩
    | cons v evs ih =>
      intro m x he h1 h2 h3
      obtain ⟨a, b, c⟩ := small_event_in (he v List.mem_cons_self).1 K v.2 (he v List.mem_cons_self).2 h1
      rw [h3] at a b c
      have := ih (m + termsAt p) (f v.1 v.2 x).val (fun w hw => he w (List.mem_cons_of_mem _ hw)) a (fun y hy => by
        rcases store_mem _ _ y hy with h | ⟨z, hz, rfl⟩
        · exact (h2 y h).mono le_rfl (Nat.le_add_right _ _)
        · exact b z hz) c
      rw [List.length_cons, show m + (evs.length + 1) * termsAt p = m + termsAt p + evs.length * termsAt p by ring]
      exact this
  have done := run evs 0 ((smallBuildT K p).val.1, (smallBuildT K p).val.2.map Prod.snd) he (b1.mono ht le_rfl) (fun y hy => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy; exact (b2 z hz).mono ht le_rfl) b3
  rw [Nat.zero_add] at done
  rcases shut with _ | D
  · exact done
  · obtain ⟨c1, c2⟩ := small_close_in done.1
    refine ⟨c1, fun y hy => ?_⟩
    rcases store_mem _ _ y hy with h | ⟨z, hz, rfl⟩
    · exact done.2 y h
    · exact c2 z hz

end RangeLIS.Curve.Size
