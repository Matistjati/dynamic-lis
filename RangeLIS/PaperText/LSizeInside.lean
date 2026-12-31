import RangeLIS.PaperText.LSizeSpec
import RangeLIS.PaperText.ISizeLeg

/-!
# The numbers inside of the structures `innerT` of a small piece

From the numbers of one leg structure (`leg_newT`, `leg_changeT`, `new_leg_readsT`, `ISizeLeg.lean`) to all structures of a small piece, for any points and events, right or wrong.  The proofs are those of the library for `innerK` (`BelowHalf/SizeInside.lean`, `SizePlaced.lean`,
`PaperText/FSmallKit.lean`), with the same conditions and bounds.  **`sizedRoutes`**, **`sizedLeaves`**: what `LSizeSpec.lean` asks for.
-/

set_option autoImplicit false

/-! The first part is in the library's namespace of a small piece, because `Term`, `span`, `edit` are other names in the paper's. -/

namespace RangeLIS.BelowHalf.Piece.OfText

open Steps WaveLIS Store Sel
open DynLIS.CubeBlock (CellSum)
open DynLIS.CubeBlock.K9 (Leg Short Room shortCap legCap)
open RangeLIS.PaperText.Below (innerT leg_newT leg_changeT new_leg_readsT leg_build_fewT leg_event_fewT)

/-! ### Events and builds: the numbers inside -/

variable {H n k : ℕ} {q : Spot} {s : Inst ShortX LegX} {g : Geo ShortX LegX}

theorem editTerm_insideI (t : Term) (z : Point) (up : Bool) (B : TermSt) {G : TermGeo ShortX LegX} (hG : IndexSize H n k G) : IndexSize H n (k + 1) (editTerm innerT q t z up B G).val.1 := by
  unfold editTerm
  split
  · simp only [val_bind, val_pure]
    exact (DynLIS.CubeBlock.K9.short_change (n := q.n) (l := q.x₀) (r := q.x₁) hG z up).2
  · rename_i Ls Gs
    simp only [val_bind, val_pure, val_mapL, val_toArrayL, val_eachFrom, List.map_map, Nat.zero_add]
    intro i s h
    have h := range_some h
    simp only [Function.comp_apply, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    unfold editLeg at hx
    split at hx
    · rename_i L s h1 h2
      simp only [val_bind, val_pure, Option.some.injEq] at hx
      subst hx
      exact (leg_changeT (T := q.T) (n := q.n) (l := q.x₀) (r := q.x₁) (hG i s h2) z up).2
    · simp at hx
  · simp only [val_bind, val_pure]
    exact hG.mono (Nat.le_succ k)

theorem editAll_agedI (h : Aged H n k s g) (z : Point) (up : Bool) : ∀ (es : List Entry) (g' : Geo ShortX LegX), Aged H n (k + 1) s g' → Aged H n (k + 1) s (editAll innerT q s g z up es g').val.1
  | [], _, h' => h'
  | e :: es, g', h' => by
    simp only [editAll, val_bind]
    split
    · rename_i G B h1 h2
      simp only [val_bind, val_pure]
      have new := editTerm_insideI (q := q) e.term z up B.1 (h.at _ G h1)
      generalize (editTerm innerT q e.term z up B.1 G).val.1 = G₂ at new ⊢
      exact editAll_agedI h z up es _ ⟨h'.birth, fun i G' e' => (Arr.look_put i e.id _ G' _ _ _ _ e').elim (fun c => c ▸ new) (h'.geo i G')⟩
    · exact editAll_agedI h z up es g' h'

/-- **One edit**, at any point: the new indices, and both versions in the ticket. -/
theorem edit_agedI (h : Aged H n k s g) (z : Point) (up : Bool) :
    Aged H n (k + 1) s (edit innerT q s g z up).val.1 ∧ (edit innerT q s g z up).val.2.g = g ∧ (edit innerT q s g z up).val.2.g' = (edit innerT q s g z up).val.1 := by
  simp only [edit, val_bind, val_pure]
  exact ⟨editAll_agedI h z up _ g (h.mono (Nat.le_succ k)), trivial, trivial⟩

/-! ### The installation -/

theorem make_insideI (hq : Room (span H q.n) q.n q.x₀ q.x₁) (I : Ink) (d : ℕ) {e : Entry} (ht : |e.term.l| ≤ span H q.n) (hl : e.pts.length ≤ 2 * H + 1) (hp : ∀ p ∈ e.pts, |p.1| ≤ span H q.n ∧ |p.2| ≤ span H q.n) :
    IndexSize H q.n 0 (make innerT q I d e).val.2 := by
  simp only [make, val_bind, val_ite]
  split_ifs
  · simp only [val_pure, val_traverseL, val_toArrayL]
    intro i s h
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map] at h
    cases e' : (layersS q.B q.ws e.pts).val.2[i]? with
    | none => rw [e'] at h; simp at h
    | some ps =>
      rw [e'] at h
      simp only [Option.map_some, Option.getD_some] at h
      have mem := List.mem_of_getElem? e'
      have l := layer_length q.B q.ws e.pts ps mem
      cases ps with
      | nil => simp [buildLeg] at h
      | cons p ps =>
        simp only [buildLeg, val_bind, val_pure, Option.some.injEq] at h
        subst h
        exact leg_newT q.T hq _ hp (fun x hx => hp x (layers_subset mem x hx)) hl (l.trans hl)
  · simp only [val_pure]
    exact DynLIS.CubeBlock.K9.short_new hq (fun x e => by obtain rfl := Option.some.inj e; exact ht) hl

/-- **The installation at any spot** with coordinates between `-H` and `H`, for at most `2 H + 1` points in any order. -/
theorem build_agedI (q : Spot) (I : Ink) {Z : List Point} (h0 : |q.x₀| ≤ 2 * H + 2) (hw : |q.x₁ - q.x₀| ≤ 2 * H + 2) (ha : |q.a| ≤ H) (hb : |q.b| ≤ H) (hz : ∀ z ∈ Z, |z.1| ≤ 2 * H + 2 ∧ |z.2| ≤ H) (hl : Z.length ≤ 2 * H + 1) :
    Aged H q.n 0 (Piece.build innerT q I Z).val.1 (Piece.build innerT q I Z).val.2 := by
  have a := abs_le.1 ha; have b := abs_le.1 hb
  obtain ⟨-, -, p⟩ := part_size (H := H) q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z (by omega) (by omega) fun z h => (hz z h).2
  have room : Room (span H q.n) q.n q.x₀ q.x₁ := ⟨by unfold span; omega, h0.trans (by unfold span; omega), hw.trans (by unfold span; omega)⟩
  refine ⟨fun id B hB => ?_, fun i G h => ?_⟩
  · have hB : ((fillAll (make innerT q I q.ws.length) (partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.1
        (Table.start 0 ((partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.2 : ℤ)).val).val.get id).val = some B := hB
    rcases fillAll_from _ _ _ _ _ hB with ⟨e, he, rfl⟩ | h
    · obtain ⟨⟨t, -⟩, sub, -⟩ := p e he
      refine make_insideI room I _ (t.trans (by unfold span; omega)) (sub.length_le.trans hl) fun x hx => ?_
      obtain ⟨u, v⟩ := hz x (sub.subset hx)
      exact ⟨u.trans (by unfold span; omega), v.trans (by unfold span; omega)⟩
    · simp [Table.start, Table.get, Arr.look] at h
  · have h : ((Table.start (α := TermGeo ShortX LegX) 0 ((partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.2 : ℤ)).val.get i).val = some G := h
    simp [Table.start, Table.get, Arr.look] at h

/-! ### Builds: the values that the new structures give -/

/-- **What is entered for one term.** -/
theorem make_smallI {H : ℕ} {q : Spot} (hq : |q.x₁ - q.x₀| ≤ (2 * H : ℕ)) (I : Ink) (d : ℕ) {e : Entry} (he : e.pts.length ≤ 2 * H + 1) :
    BirthSmall innerT q (make innerT q I d e).val (base H q.n) (2 * H + 1) := by
  obtain ⟨p1, p2⟩ := base_parts H q.n
  have p0 : 0 ≤ base H q.n := add_nonneg p1 p2
  have u1 : shortCap (2 * H) q.n (2 * H + 1) ≤ base H q.n := le_add_of_nonneg_right p2
  have u2 : legCap q.n (2 * H + 1) ≤ base H q.n := le_add_of_nonneg_left p1
  simp only [make, val_bind, val_ite]
  split_ifs
  · -- a high term: one leg index for each layer with marks
    have leg : ∀ (G : Array (Option _)), G.toList = (layersS q.B q.ws e.pts).val.2.map (fun ps => (buildLeg innerT q e (climb (layersS q.B q.ws e.pts).val.1 (layersS q.B q.ws e.pts).val.1 (800 * q.T) 0).val ps).val) →
        ∀ (k : ℕ) s, G[k]? = some (some s) → ∃ ps W, ps.length ≤ 2 * H + 1 ∧ s = ((innerT.legs q).build W e.pts ps).val := by
      intro G hG k s h
      rw [← Array.getElem?_toList, hG, List.getElem?_map, Option.map_eq_some_iff] at h
      obtain ⟨ps, h1, h2⟩ := h
      have l := (layer_length q.B q.ws e.pts ps (List.mem_of_getElem? h1)).trans he
      cases ps with
      | nil => simp [buildLeg] at h2
      | cons p ps => exact ⟨p :: ps, _, l, by simpa [buildLeg, eq_comm] using h2⟩
    simp only [val_bind, val_pure, val_traverseL, val_toArrayL]
    refine ⟨fun z x => by simpa [TermGeo.eyeS] using p0, fun k z x => ?_, fun k z x => ?_, fun Ls hL k L h => ?_⟩
    · simp only [TermGeo.eyeA]
      split
      · rename_i s h
        obtain ⟨ps, W, l, rfl⟩ := leg _ rfl k s h
        exact (new_leg_readsT q.T q.x₀ q.x₁ W he l _ _).1.trans u2
      · simpa using p0
    · simp only [TermGeo.eyeB]
      split
      · rename_i s h
        obtain ⟨ps, W, l, rfl⟩ := leg _ rfl k s h
        exact (new_leg_readsT q.T q.x₀ q.x₁ W he l _ _).2.trans u2
      · simpa using p0
    · obtain rfl : _ = Ls := by injection hL
      have h := each_some h
      simp only [buildSel] at h
      split at h
      · simp at h
      · rename_i p l hp
        simp only [val_bind, val_pure, val_toArrayL, Option.some.injEq] at h
        subst h
        have mem : p :: l ∈ (layersS q.B q.ws e.pts).val.2 := by
          rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray] at hp
          cases h' : (layersS q.B q.ws e.pts).val.2[k]? with
          | none => rw [h'] at hp; simp at hp
          | some ps => rw [h'] at hp; obtain rfl : ps = p :: l := hp; exact List.mem_of_getElem? h'
        have := (layer_length q.B q.ws e.pts _ mem).trans he
        rw [List.size_toArray]; exact_mod_cast this
  · -- a short term
    simp only [val_bind, val_pure]
    refine ⟨fun z x => ?_, fun k z x => by simpa [TermGeo.eyeA] using p0, fun k z x => by simpa [TermGeo.eyeB] using p0, fun Ls hL => by simp at hL⟩
    exact (DynLIS.CubeBlock.K9.new_short_reads hq _ he z x).trans u1

/-- **The installation at any spot** with coordinates between `-H` and `H`, for at most `2 H + 1` points in any order. -/
theorem build_smallI {H : ℕ} (q : Spot) (I : Ink) {Z : List Point} (hw : |q.x₁ - q.x₀| ≤ (2 * H : ℕ)) (ha : |q.a| ≤ H) (hb : |q.b| ≤ H) (hz : ∀ z ∈ Z, |z.2| ≤ H) (hl : Z.length ≤ 2 * H + 1) :
    let s := (Piece.build innerT q I Z).val.1; (∀ (id : ℕ) B, (s.birth.get id).val = some B → BirthSmall innerT q B (base H q.n) (2 * H + 2)) ∧
      (∀ e ∈ s.p.entries, e.term.Near (2 * H + 2) ∧ e.In (H + 2) Z 0 (1 + 6 * (2 * H + 1) * (2 * H + 1) ^ 2)) := by
  intro s
  rw [abs_le] at ha hb
  obtain ⟨-, c, p⟩ := part_size (H := H) q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z (by omega) (by omega) hz
  refine ⟨fun id B hB => ?_, fun e he => ⟨?_, ?_⟩⟩
  · have hB : ((fillAll (make innerT q I q.ws.length) (partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.1
        (Table.start 0 ((partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.2 : ℤ)).val).val.get id).val = some B := hB
    rcases fillAll_from _ _ _ _ _ hB with ⟨e, he, rfl⟩ | h
    · have := make_smallI hw I q.ws.length ((p e he).2.1.length_le.trans hl)
      exact ⟨this.short, this.one, this.two, fun Ls hL k L hk => (this.marks Ls hL k L hk).trans (by omega)⟩
    · simp [Table.start, Table.get, Arr.look] at h
  · obtain ⟨-, -, a, b⟩ := (p e he).1
    rw [abs_le] at a
    exact ⟨by omega, by omega, b.trans (by omega)⟩
  · refine (p e he).mono (List.Sublist.refl _) le_rfl (c.trans ?_)
    have f : (q.b - q.a).toNat + 1 ≤ 2 * H + 1 := by omega
    rw [Nat.zero_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 6 f) (Nat.pow_le_pow_left hl 2)) 1

/-- At most `m` reports. -/
theorem reportsI (m : ℕ) : Reports innerT m (DynLIS.CubeBlock.K9.Few m) := ⟨fun _ W Z _ h => leg_build_fewT W Z h, fun _ _ z up h => leg_event_fewT h z up⟩

end RangeLIS.BelowHalf.Piece.OfText

namespace RangeLIS.PaperText.Below.All

open RangeLIS.Steps WaveLIS RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.BelowHalf.Piece RangeLIS.BelowHalf.Piece.OfText

/-! ### In the routes and in the leaves -/

section Kit
open RangeLIS.BelowHalf.Route (Fits)
open RangeLIS.BelowHalf.Route.OfPiece (ink wtS)
open RangeLIS.BelowHalf.Odds (gridN)

variable {env : Env} {m : ℕ}

/-- **A small piece is built.** -/
theorem ver_newI {F : Route.Frame} {ins : List (ℤ × Twin)} {Z : List Pt} (hF : Fits (gridN env.n) F Z) (hl : ins.length ≤ gridN env.n) (hi : ∀ p ∈ ins, |p.1| ≤ gridN env.n ∧ ProfS env.n m p.2) :
    VerV innerT (Legs env.n) (Aged (gridN env.n) (gridN env.n)) env m 0 ((kitV innerT env).build F ins Z).val.1 := by
  obtain ⟨e1, -⟩ := kitV_build innerT (gridN env.n) (Route.four env.R) env.ws F ins Z
  rw [e1]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hF
  have len : Z.length ≤ 2 * gridN env.n + 1 := by have := h5.length; omega
  have mem : ∀ p ∈ ins.toArray, p ∈ ins := fun p h => by simpa using h
  have pt : ∀ z ∈ Z, |z.1| ≤ 2 * (gridN env.n : ℤ) + 2 ∧ |z.2| ≤ gridN env.n := fun z hz => by
    obtain ⟨a, b, c⟩ := h5.2 z hz; exact ⟨by rw [abs_le]; omega, c⟩
  set q : BelowHalf.Piece.Spot := { Route.spotOf (gridN env.n) (Route.four env.R) env.ws F 0 with n0 := 0, n1 := (ins.toArray.size : ℤ) - 1 } with hq
  have qx : |q.x₁ - q.x₀| ≤ (2 * gridN env.n : ℕ) := by change |F.x₁ - F.x₀| ≤ _; rw [abs_le]; push_cast; omega
  have near : Near (coordN env.n) (BelowHalf.Piece.build innerT q (ink twinVecs ins.toArray) Z).val.1 :=
    BelowHalf.Piece.build_near innerT q _ h3 h4 pt len (by change |(0 : ℤ)| ≤ _; simp; omega) (by change |(ins.toArray.size : ℤ) - 1| ≤ _; rw [List.size_toArray, abs_le]; omega)
  obtain ⟨s1, s2⟩ := build_smallI q (ink twinVecs ins.toArray) qx h3 h4 (fun z hz => (pt z hz).2) len
  refine ⟨⟨fun i t => ?_, s1, fun e he => (s2 e he).1⟩, ⟨F, rfl, h1, h2, h3, h4, h5, h6⟩, by simpa using hl, fun p hp => hi p (mem p hp), near, ?_, rfl, ?_⟩
  · rw [lift_eq]
    change |(wtS twinVecs ins.toArray i t).val| ≤ _
    simp only [wtS, val_bind, List.getElem?_toArray]
    cases hr : ins[i.toNat]? with
    | none => simp only [val_pure, abs_zero]; omega
    | some p => exact profs_rd (hi p (List.mem_of_getElem? hr)).2 t
  · exact BelowHalf.Piece.build_held (reportsI _) le_rfl q _ h3 h4 (fun z hz => (pt z hz).2) len
  · exact build_agedI (H := gridN env.n) q (ink twinVecs ins.toArray) (by change |F.x₀| ≤ _; rw [abs_le]; omega) (by refine qx.trans ?_; push_cast; omega) h3 h4 pt len

/-- **The routes.** -/
theorem sizedRoutes : SizedRoutes innerT := fun _ _ => ⟨reportsI _, fun h a => a.mono h, fun q z up h => (edit_agedI (q := q) h z up).1, fun h1 h2 h3 => ver_newI h1 h2 h3⟩

/-- **The leaves.** -/
theorem sizedLeaves : SizedLeaves innerT := fun env hX => {
  build := fun t Z h1 h2 hZ hl => by
    have p : (0 : ℤ) ≤ leafH env.n := Int.natCast_nonneg _
    have z0 : |(0 : ℤ)| ≤ 2 * (leafH env.n : ℤ) + 2 := by rw [abs_zero]; omega
    have hz : ∀ z ∈ Z, |z.1| ≤ 2 * (leafH env.n : ℤ) + 2 ∧ |z.2| ≤ leafH env.n := fun z hz => ⟨(hZ z hz).1.trans (by omega), (hZ z hz).2⟩
    exact ⟨Piece.build_near innerT (leafSpot env t) (noInk (leafSpot env t)) h1 h2 hz hl z0 z0, Piece.build_slim innerT (leafSpot env t) (noInk (leafSpot env t)) h1 h2 (fun z hz => (hZ z hz).2) hl,
      build_agedI (leafSpot env t) (noInk (leafSpot env t)) z0 (by change |(env.X : ℤ) - 0| ≤ _; rw [abs_le]; omega) h1 h2 hz hl⟩
  more := fun h ⟨a, b, c⟩ => ⟨a, b, c.mono h⟩
  edit := fun z up ⟨a, b, c⟩ _ _ => ⟨a, Piece.edit_slim b z up, (edit_agedI c z up).1⟩ }

/-- Both. -/
theorem goal : Goal := ⟨sizedRoutes, sizedLeaves⟩

end Kit

end RangeLIS.PaperText.Below.All
