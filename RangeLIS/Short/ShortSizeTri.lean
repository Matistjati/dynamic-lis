import RangeLIS.Curve.DoorSizeSmallMain

/-!
# Short proof, sizes 9: the terms of a small triangle, for every site

**Paper:** `lem:small`, `sec:limits`.  The finished proof bounds the terms (`Tri`) together with the tools around them, for the sites of its own plots.  Here the terms alone, for any `Site`: `tri_birth_in` (the birth) and `tri_event_in` (one event).

`pivsIn X`: a high cell has at most `X` pivots in all layers together; at the birth `X = |ws| · |Z|`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Short.Size

open Steps WaveLIS
open RangeLIS.Curve
open RangeLIS.Curve.Size
open RangeLIS.BelowHalf (layersS layersS_spec partS)
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.Curve.Little

variable {σs σl : Type} {B C : ℤ}

/-! ### The names of the terms -/

theorem near_in {B : ℤ} (y : ℤ) : ∀ p : BelowHalf.Part, partIn B p → ∀ e ∈ (BelowHalf.nearS y p).val, itemIn B e
  | .leaf e, h, x, hx => by simp only [BelowHalf.nearS, val_bind, val_pure, List.mem_singleton] at hx; exact hx ▸ h
  | .node c es L R, h, x, hx => by
    simp only [BelowHalf.nearS, val_bind, val_ite, val_appendL] at hx
    split_ifs at hx <;> rcases List.mem_append.1 hx with hx | hx
    · exact h.2.1 x hx
    · exact near_in y L h.2.2.1 x hx
    · exact h.2.1 x hx
    · exact near_in y R h.2.2.2 x hx

theorem incident_in {B : ℤ} (y : ℤ) (p : BelowHalf.Part) (h : partIn B p) : ∀ e ∈ (BelowHalf.incidentS y p).val, itemIn B e := fun e he => by
  simp only [BelowHalf.incidentS, val_bind, val_filterL] at he
  exact near_in y p h e (List.mem_of_mem_filter he)

/-! ### The number of pivots -/

def pivsIn (X : ℕ) : Little.Cell σs σl → Prop
  | .ord _ => True
  | .high c => (c.lays.map fun l => l.ps.size).sum ≤ X

theorem sum_le_mul : ∀ (l : List ℕ) (n : ℕ), (∀ x ∈ l, x ≤ n) → l.sum ≤ l.length * n
  | [], _, _ => by simp
  | x :: l, n, h => by
    have a := h x List.mem_cons_self
    have b := sum_le_mul l n fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

theorem pivs_birth (K : Kit σs σl) {q : Site} {t N : ℕ} {e : Item} (hs : Sorted e.pts) (hl : e.pts.length ≤ N) : pivsIn (q.ws.length * N) (cellBuildT K q t e).val := by
  unfold cellBuildT
  split_ifs
  · change (List.map (fun l : Lay => l.ps.size) (highBuildT K q t e).val.lays).sum ≤ _
    unfold highBuildT High.lays
    simp only [val_bind, val_pure, val_mapL, val_traverseL, val_toArrayL, List.map_map]
    refine (sum_le_mul _ N fun x hx => ?_).trans (le_of_eq ?_)
    · obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hx
      have g : P.length ≤ N := by
        have each : ∀ R ∈ (layersS q.M q.ws e.pts).val.2, R.length ≤ e.pts.length := fun R hR => RangeLIS.BelowHalf.Piece.layer_length _ _ _ R hR
        simp only [fullT, val_bind, val_filterL, val_mapL, List.mem_map] at hP
        obtain ⟨R, hR, rfl⟩ := hP
        split_ifs
        · rcases hF : List.filter (fun P : List Point => !P.isEmpty) (layersS q.M q.ws e.pts).val.2 with _ | ⟨F, Fs⟩
          · simp
          · exact (each F (List.mem_of_mem_filter (hF ▸ List.mem_cons_self))).trans hl
        · exact (each R hR).trans hl
      show P.toArray.size ≤ N
      rw [List.size_toArray]; exact g
    · simp only [fullT, val_bind, val_filterL, val_mapL, List.length_map]
      rw [(layersS_spec (B := q.M) hs q.ws).2, List.length_map]
  · trivial

theorem pivs_births (K : Kit σs σl) {q : Site} {t N : ℕ} : ∀ (es : List Item) (T : Table (Little.Cell σs σl)), (∀ e ∈ es, Sorted e.pts ∧ e.pts.length ≤ N) → TabIn B (pivsIn (q.ws.length * N)) T → TabIn B (pivsIn (q.ws.length * N)) (cellsBuildT K q t es T).val
  | [], _, _, h => h
  | e :: es, T, he, h => by
    simp only [cellsBuildT, val_bind]
    exact pivs_births K es _ (fun e h => he e (List.mem_cons_of_mem _ h)) (h.put _ (pivs_birth K (he e List.mem_cons_self).1 (he e List.mem_cons_self).2))

/-! ### The birth -/

/-- What the birth gives. -/
structure Born (B : ℤ) (q : Site) (t : ℕ) (Z : List Point) (D : Tri σs σl) : Prop where
  tri : triIn B t 0 D
  part : D.part = partOf q Z
  ent : ∀ e ∈ (partOf q Z).entries, itemIn B e ∧ Sorted e.pts ∧ e.pts.length ≤ Z.length ∧ ∀ z ∈ e.pts, z ∈ Z
  pivs : TabIn B (pivsIn (q.ws.length * Z.length)) D.cells
  few : ((partOf q Z).entries.length : ℤ) + 3 ≤ B

/-- **The birth, for every site.** -/
theorem tri_birth_in (K : Kit σs σl) {q : Site} {Z : List Point} (t : ℕ) (hq : siteIn C q) (hZ : Pts Z q.a q.b q.d q.e) (hs : q.a ≤ q.b ∧ q.d ≤ q.e) (hl : (Z.length : ℤ) ≤ C) (hC : 0 ≤ C) (hB : 20 * (C + 3) ^ 3 ≤ B) :
    Born B q t Z (triBuildT K q t Z).val := by
  have C3 : (C + 3) ^ 3 = C ^ 3 + 9 * C ^ 2 + 27 * C + 27 := by ring
  have c2 : 0 ≤ C ^ 2 := by positivity
  have c3 : 0 ≤ C ^ 3 := by positivity
  have CB : 2 * C + 5 ≤ B := by omega
  obtain ⟨⟨q1, q2, q3⟩, q4, ⟨a1, a2, a3, a4, q9⟩, q10, q11, q12⟩ := id hq
  have hn : ((q.n : ℕ) : ℤ) + 3 ≤ B := by omega
  rw [abs_le] at a1 a2 a3 a4
  have pt : ∀ z ∈ Z, PtIn C z := fun z hz => by
    have := hZ.inside z hz
    exact ⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩
  have ps := RangeLIS.BelowHalf.part_size (H := C) q.M q.quota q.S ((q.e - q.d).toNat + 1) q.d q.e 0 Z (by omega) (by omega) fun z hz => (pt z hz).2
  have pd := RangeLIS.BelowHalf.part_divs (H := C) q.M q.quota q.S ((q.e - q.d).toNat + 1) q.d q.e 0 Z (by omega) (by omega)
  have ids : ((partS q.M q.quota q.S ((q.e - q.d).toNat + 1) q.d q.e 0 Z).val.2 : ℤ) + 3 ≤ B := by
    have h := ps.2.1
    have f : (((q.e - q.d).toNat + 1 : ℕ) : ℤ) ≤ 2 * C + 1 := by push_cast; omega
    have g : ((Z.length : ℤ)) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
    have k : (((q.e - q.d).toNat + 1 : ℕ) : ℤ) * (Z.length : ℤ) ^ 2 ≤ (2 * C + 1) * C ^ 2 := mul_le_mul f g (by positivity) (by omega)
    have h' : ((partS q.M q.quota q.S ((q.e - q.d).toNat + 1) q.d q.e 0 Z).val.2 : ℤ) ≤ 0 + 1 + 6 * (((q.e - q.d).toNat + 1 : ℕ) : ℤ) * (Z.length : ℤ) ^ 2 := by exact_mod_cast h
    have e : (2 * C + 1) * C ^ 2 = 2 * C ^ 3 + C ^ 2 := by ring
    nlinarith
  have ent : ∀ e ∈ (partOf q Z).entries, itemIn B e ∧ Sorted e.pts ∧ e.pts.length ≤ Z.length ∧ ∀ z ∈ e.pts, z ∈ Z := fun e he => by
    obtain ⟨⟨t1, t2, t3, t4⟩, s, _, i2⟩ := ps.2.2 e he
    exact ⟨⟨by omega, ⟨t1.trans (by omega), t2.trans (by omega), t3.trans (by omega), t4.trans (by omega)⟩, fun z hz => ⟨(pt z (s.subset hz)).1.trans (by omega), (pt z (s.subset hz)).2.trans (by omega)⟩⟩, hZ.sorted.sublist s, s.length_le, fun z hz => s.subset hz⟩
  have part : partIn B (partOf q Z) := part_in _ (fun e he => (ent e he).1) fun c hc => (pd c hc).trans (by omega)
  have items : (itemsT (partOf q Z) []).val = (partOf q Z).entries := by rw [(Few.items_spec _ _).1, List.append_nil]
  have start : ∀ {α : Type} {P : α → Prop}, TabIn B P (Table.start (α := α) 0 ((partS q.M q.quota q.S ((q.e - q.d).toNat + 1) q.d q.e 0 Z).val.2 : ℤ)).val := fun {α P} =>
    tab_start (by simp; omega) (by rw [abs_of_nonneg (by positivity)]; omega) (by omega) (by omega)
  have hc : TabIn B (cellIn B t 0) (triBuildT K q t Z).val.cells := by
    simp only [triBuildT, val_bind, val_pure]
    refine cells_birth K hn _ _ (fun e he => ?_) start
    have := ent e (items ▸ he)
    exact ⟨this.1, by omega⟩
  have hp : TabIn B (pivsIn (q.ws.length * Z.length)) (triBuildT K q t Z).val.cells := by
    simp only [triBuildT, val_bind, val_pure]
    refine pivs_births K _ _ (fun e he => ?_) start
    have := ent e (items ▸ he)
    exact ⟨this.2.1, this.2.2.1⟩
  have shelf : TabIn B (fun o : Option ℤ => ∀ h ∈ o, |h| ≤ B) (triBuildT K q t Z).val.pts := by
    obtain ⟨s1, s2, s3, s4⟩ := shelf_fill (H := C) (abs_le.2 a1) (abs_le.2 a2) Z fun z hz => (pt z hz).2
    exact ⟨⟨s1.trans (by omega), s2.trans (by omega), s3.trans (by omega)⟩, fun o ho h hh => (flat_mem s4 o ho h (Option.mem_toList.2 hh)).trans (by omega)⟩
  have rects : ∀ r ∈ (triBuildT K q t Z).val.birth.2, Sized B [r.1.r₁, r.1.r₂, r.1.c₁, r.1.c₂, r.2] := fun r hr => by
    obtain ⟨⟨r1, r2⟩, ⟨r3, r4⟩, r5⟩ := triangle_in hZ hs.1 hs.2 r hr
    have ab : ∀ x : ℤ, q.d ≤ x → x ≤ q.e → |x| ≤ B := fun x h1 h2 => by rw [abs_le]; omega
    exact sized_cons.2 ⟨ab _ r1.1 r1.2, sized_cons.2 ⟨ab _ r2.1 r2.2, sized_cons.2 ⟨ab _ r3.1 r3.2, sized_cons.2 ⟨ab _ r4.1 r4.2, sized_cons.2 ⟨r5.trans (by omega), sized_nil⟩⟩⟩⟩⟩
  have trans := birth_trans K q t (List.pairwise_map.2 hZ.sorted) pt hl hB
  have num : (partOf q Z).entries.length ≤ (partS q.M q.quota q.S ((q.e - q.d).toNat + 1) q.d q.e 0 Z).val.2 := by
    have h := (RangeLIS.BelowHalf.next_eq q.M q.quota q.S ((q.e - q.d).toNat + 1) q.d q.e 0 Z).2
    rw [Nat.zero_add] at h; exact h.ge
  exact ⟨⟨le_rfl, part, hc, shelf, trans, rects⟩, rfl, ent, hp, by omega⟩

/-! ### One event -/

/-- **One event**, for every site and every value of the kit. -/
theorem tri_event_in {t m s : ℕ} (hs : s ≤ t) (K : Kit σs σl) (q : Site) (up : Bool) {z : Point} (hz : PtIn B z) {D : Tri σs σl} (h : triIn B t m D) :
    triIn B t (m + D.part.entries.length) (triEventT K q s up z D).val ∧ (triEventT K q s up z D).val.part = D.part := by
  obtain ⟨s₀, part, cells, pts, ⟨tr, rects⟩⟩ := D
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have len := incident_len z.2 part
  refine ⟨⟨h1, h2, ?_, ?_, h5⟩, rfl⟩
  · exact (cells_event hs K q up z _ m cells h3).imp fun _ k => k.mono le_rfl (by dsimp only; omega)
  · show TabIn B _ (pts.put z up).val
    simp only [RangeLIS.BelowHalf.Route.Shelf.put]
    exact h4.put _ fun y hy => by split_ifs at hy <;> [exact Option.some.inj hy ▸ hz.2; cases hy]

end RangeLIS.Short.Size
