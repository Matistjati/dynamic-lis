module

public import RangeLIS.BelowHalf.SizeHighBirth
public import RangeLIS.BelowHalf.SizeHighMask
public import RangeLIS.BelowHalf.SizeHighSpan

/-!
# The size of the numbers in a ticket, and in the table of the present indices

* `build_slim`, `edit_slim`: the range of the table of the present indices, for any inner program.
* **`TicketIn`**: both versions, the terms with their numbers and points, and the masks of a ticket. **`edit_held`**: every edit gives such a ticket, with values of at most `Y + n + 1` in the masks, at any point.
* `Reports K m P`: the leg program never reports more than `m` marks, for states with the property `P`. `innerK_reports`: the final program.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel

variable {σs σl : Type} {K : Inner σs σl} {q : Spot} {I : Ink} {s : Inst σs σl} {g : Geo σs σl} {Y : ℤ} {m : ℕ} {P : σl → Prop}

/-! ### The range of the table -/

theorem editAll_slim (z : Point) (up : Bool) : ∀ (es : List Entry) (g' : Geo σs σl), g'.Slim Y → (editAll K q s g z up es g').val.1.Slim Y
  | [], g', h => h
  | e :: es, g', h => by
    simp only [editAll, val_bind]
    split
    · exact editAll_slim z up es _ (h.put _ _)
    · exact editAll_slim z up es _ h

theorem edit_slim (h : g.Slim Y) (z : Point) (up : Bool) : (edit K q s g z up).val.1.Slim Y := by
  simp only [edit, val_bind, val_pure]; exact editAll_slim z up _ _ h

/-- The number of the terms of a new partition. -/
theorem count_le {H : ℕ} (q : Spot) {Z : List Point} (ha : |q.a| ≤ H) (hb : |q.b| ≤ H) (hz : ∀ z ∈ Z, |z.2| ≤ H) (hl : Z.length ≤ 2 * H + 1) :
    |(((partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.2 : ℕ) : ℤ)| ≤ 6 * (2 * H + 2) ^ 3 + 1 := by
  have a := abs_le.1 ha; have b := abs_le.1 hb
  obtain ⟨-, num, -⟩ := part_size (H := H) q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z (by omega) (by omega) hz
  generalize (partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.2 = N at num
  have f : (q.b - q.a).toNat + 1 ≤ 2 * H + 2 := by omega
  have l : Z.length ≤ 2 * H + 2 := by omega
  have u : N ≤ 6 * (2 * H + 2) ^ 3 + 1 := by
    calc N ≤ 0 + 1 + 6 * ((q.b - q.a).toNat + 1) * Z.length ^ 2 := num
      _ ≤ 0 + 1 + 6 * (2 * H + 2) * (2 * H + 2) ^ 2 := by gcongr
      _ = _ := by ring
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast u

theorem build_slim {H : ℕ} (K : Inner σs σl) (q : Spot) (I : Ink) {Z : List Point} (ha : |q.a| ≤ H) (hb : |q.b| ≤ H) (hz : ∀ z ∈ Z, |z.2| ≤ H) (hl : Z.length ≤ 2 * H + 1) :
    (Piece.build K q I Z).val.2.Slim (2 * H + 2) := slim_start (count_le q ha hb hz hl)

/-! ### Reports -/

/-- At most `m` reports, for states with the property `P`. -/
structure Reports (K : Inner σs σl) (m : ℕ) (P : σl → Prop) : Prop where
  build : ∀ q W Z ps, ps.length ≤ m → P ((K.legs q).build W Z ps).val
  event : ∀ q s z up, P s → P ((K.legs q).event s z up).val.2.1 ∧ ((K.legs q).event s z up).val.2.2.length ≤ m

theorem innerK_reports (m : ℕ) : Reports innerK m (DynLIS.CubeBlock.K9.Few m) :=
  ⟨fun _ W Z _ h => DynLIS.CubeBlock.K9.leg_build_few W Z h, fun _ _ z up h => DynLIS.CubeBlock.K9.leg_event_few h z up⟩

/-- All leg indices of a term. -/
def TermGeo.All (P : σl → Prop) : TermGeo σs σl → Prop
  | .short _ => True
  | .high Gs => ∀ (k : ℕ) s, Gs.getD k none = some s → P s

/-- The present indices `g` of an installation, and those of the installation. -/
structure Held (P : σl → Prop) (Y : ℤ) (s : Inst σs σl) (g : Geo σs σl) : Prop where
  birth : ∀ (i : ℤ) B, (s.birth.get i).val = some B → B.2.All P
  geo : ∀ (i : ℤ) G, (g.get i).val = some G → G.All P
  slim : g.Slim Y

theorem Held.at (h : Held P Y s g) (id : ℕ) : ∀ G, (geoAt s g id).val = some G → G.All P := by
  intro G hG
  simp only [geoAt, val_bind] at hG
  split at hG
  · rename_i G' h'
    simp only [val_pure, Option.some.injEq] at hG
    subst hG; exact h.geo _ _ h'
  · simp only [val_bind, val_pure, Option.map_eq_some_iff] at hG
    obtain ⟨B, h1, rfl⟩ := hG
    exact h.birth _ B h1

/-- The masks of a term. -/
def TermEdit.In (n : ℕ) (V : ℤ) : TermEdit → Prop
  | .short D => D.In n V
  | .high Ds => ∀ (k : ℕ) D, Ds.getD k none = some D → D.In n V

theorem editTerm_in (hK : Reports K m P) (hm : (m : ℤ) ≤ Y) (hY : 1 ≤ Y) {t : Term} (ht : t.In Y) (z : Point) (up : Bool) {B : Birth σs σl} (hB : BirthNear Y B) {G : TermGeo σs σl} (hG : G.All P) :
    (editTerm K q t z up B.1 G).val.1.All P ∧ (editTerm K q t z up B.1 G).val.2.In q.n (Y + q.n + 1) := by
  unfold editTerm
  split
  · simp only [val_bind, val_pure]
    exact ⟨trivial, short_mask ht (by omega) (by omega) _ _ _⟩
  · rename_i Ls Gs hL
    simp only [val_bind, val_pure, val_mapL, val_toArrayL, val_eachFrom, List.map_map, Nat.zero_add]
    have key : ∀ (k : ℕ) x, (editLeg K q t z up (Ls.getD k none) (Gs.getD k none)).val = some x → P x.1 ∧ x.2.In q.n (Y + q.n + 1) := by
      intro k x hx
      unfold editLeg at hx
      split at hx
      · rename_i L s h1 h2
        simp only [val_bind, val_pure, Option.some.injEq] at hx
        subst hx
        obtain ⟨a, b⟩ := hK.event q s z up (hG k s h2)
        exact ⟨a, leg_mask ht hY (by omega) (by omega) (hB.high Ls hL k L h1).size _ (by omega)⟩
      · simp at hx
    refine ⟨fun k s h => ?_, fun k D h => ?_⟩
    · have h := range_some h
      simp only [Function.comp_apply, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      exact (key k x hx).1
    · have h := range_some h
      simp only [Function.comp_apply, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      exact (key k x hx).2
  · simp only [val_bind, val_pure, val_toArrayL]
    exact ⟨hG, fun k D h => by simp at h⟩

/-- **A ticket**: both versions of the indices, the terms, the masks. -/
structure TicketIn (P : σl → Prop) (Y : ℤ) (s : Inst σs σl) (n : ℕ) (t : Ticket σs σl) : Prop where
  old : Held P Y s t.g
  new : Held P Y s t.g'
  term : ∀ x ∈ t.ts, x.1.term.In Y
  masks : ∀ x ∈ t.ts, x.2.In n (Y + n + 1)
  num : ∀ x ∈ t.ts, (x.1.id : ℤ) ≤ 6 * Y ^ 3 + 1
  pts : ∀ x ∈ t.ts, ∀ p ∈ x.1.pts, |p.1| ≤ Y ∧ |p.2| ≤ Y

theorem editAll_in (hK : Reports K m P) (hm : (m : ℤ) ≤ Y) (hS : Near Y s) (h : Held P Y s g) (z : Point) (up : Bool) : ∀ (es : List Entry) (g' : Geo σs σl), (∀ e ∈ es, e.term.In Y) → Held P Y s g' →
    let r := (editAll K q s g z up es g').val; Held P Y s r.1 ∧ ∀ x ∈ r.2, x.1.term.In Y ∧ x.2.In q.n (Y + q.n + 1)
  | [], g', _, hg => ⟨hg, by simp [editAll]⟩
  | e :: es, g', he, hg => by
    have he' := fun e h => he e (List.mem_cons_of_mem _ h)
    simp only [editAll, val_bind]
    split
    · rename_i G B h1 h2
      obtain ⟨a, b⟩ := editTerm_in (q := q) hK hm hS.pos (he e List.mem_cons_self) z up (hS.birth _ B h2) (h.at _ G h1)
      have hg' : Held P Y s (g'.put e.id (editTerm K q e.term z up B.1 G).val.1).val :=
        ⟨h.birth, fun i G' e' => (Arr.look_put i e.id _ G' _ _ _ _ e').elim (fun e => e ▸ a) (hg.geo i G'), hg.slim.put _ _⟩
      obtain ⟨c, d⟩ := editAll_in hK hm hS h z up es _ he' hg'
      simp only [val_bind, val_pure]
      refine ⟨c, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨he _ List.mem_cons_self, b⟩
      · exact d x hx
    · exact editAll_in hK hm hS h z up es g' he' hg

/-- The entries of a ticket are entries of the partition. -/
theorem editAll_sub (z : Point) (up : Bool) : ∀ (es : List Entry) (g' : Geo σs σl), ∀ x ∈ (editAll K q s g z up es g').val.2, x.1 ∈ es
  | [], g', x, h => by simp [editAll] at h
  | e :: es, g', x, h => by
    simp only [editAll, val_bind] at h
    split at h
    · simp only [val_bind, val_pure] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (editAll_sub z up es _ x h)
    · exact List.mem_cons_of_mem _ (editAll_sub z up es _ x h)

/-- **An edit**, at any point. -/
theorem edit_held (hK : Reports K m P) (hm : (m : ℤ) ≤ Y) (hS : Near Y s) (h : Held P Y s g) (z : Point) (up : Bool) :
    Held P Y s (edit K q s g z up).val.1 ∧ TicketIn P Y s q.n (edit K q s g z up).val.2 := by
  simp only [edit, val_bind, val_pure]
  have mem : ∀ e ∈ (incidentS z.2 s.p).val, e ∈ s.p.entries := fun e he => near_entries z.2 s.p e (by
    simp only [incidentS, val_bind, val_filterL] at he; exact List.mem_of_mem_filter he)
  obtain ⟨a, b⟩ := editAll_in (q := q) hK hm hS h z up (incidentS z.2 s.p).val g (fun e he => hS.term e (mem e he)) h
  have sub := fun x hx => mem _ (editAll_sub (K := K) (q := q) (s := s) (g := g) z up (incidentS z.2 s.p).val g x hx)
  exact ⟨a, h, a, fun x hx => (b x hx).1, fun x hx => (b x hx).2, fun x hx => hS.num _ (sub x hx), fun x hx => hS.pts _ (sub x hx)⟩

/-! ### The installation -/

theorem make_held (hK : Reports K m P) (d : ℕ) {e : Entry} (hl : e.pts.length ≤ m) : (make K q I d e).val.2.All P := by
  simp only [make, val_bind, val_ite]
  split_ifs
  · simp only [val_bind, val_pure, val_traverseL, val_toArrayL]
    intro k s h
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map] at h
    cases e' : (layersS q.B q.ws e.pts).val.2[k]? with
    | none => rw [e'] at h; simp at h
    | some ps =>
      rw [e'] at h
      simp only [Option.map_some, Option.getD_some] at h
      have l := layer_length q.B q.ws e.pts ps (List.mem_of_getElem? e')
      cases ps with
      | nil => simp [buildLeg] at h
      | cons p ps =>
        simp only [buildLeg, val_bind, val_pure, Option.some.injEq] at h
        subst h
        exact hK.build _ _ _ _ (l.trans hl)
  · simp only [val_bind, val_pure]; trivial

theorem build_held {H : ℕ} (hK : Reports K m P) (hm : 2 * H + 1 ≤ m) (q : Spot) (I : Ink) {Z : List Point} (ha : |q.a| ≤ H) (hb : |q.b| ≤ H) (hz : ∀ z ∈ Z, |z.2| ≤ H) (hl : Z.length ≤ 2 * H + 1) :
    Held P (2 * H + 2) (Piece.build K q I Z).val.1 (Piece.build K q I Z).val.2 := by
  have a := abs_le.1 ha; have b := abs_le.1 hb
  obtain ⟨-, -, p⟩ := part_size (H := H) q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z (by omega) (by omega) hz
  refine ⟨fun id B hB => ?_, fun i G h => ?_, build_slim K q I ha hb hz hl⟩
  · have hB : ((fillAll (make K q I q.ws.length) (partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.1
        (Table.start 0 ((partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.2 : ℤ)).val).val.get id).val = some B := hB
    rcases fillAll_from _ _ _ _ _ hB with ⟨e, he, rfl⟩ | h
    · exact make_held hK _ (((p e he).2.1.length_le.trans hl).trans hm)
    · simp [Table.start, Table.get, Arr.look] at h
  · have h : ((Table.start (α := TermGeo σs σl) 0 ((partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.2 : ℤ)).val.get i).val = some G := h
    simp [Table.start, Table.get, Arr.look] at h

end RangeLIS.BelowHalf.Piece
