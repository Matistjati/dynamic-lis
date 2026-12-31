module

public import RangeLIS.BelowHalf.SizeHighTicket
public import RangeLIS.CubeBlock.SizeFace

/-!
# The numbers inside the short and leg indices of a small piece

`SizeFace.lean` bounds all numbers in one index by the number of its events. Here is the same for all indices of a small piece, those of the installation and the present ones:

* `IndexSize H n k G`: the indices `G` of one term have had at most `k` events. `Aged H n k s g`: so have all indices in the tables `s` and `g`.
* **`build_aged`**: an installation at any spot with coordinates between `-H` and `H` gives it with `k = 0`. **`edit_aged`**: one edit, at any point, raises `k` by one.

Each term that sees the point of an edit gets one event, in its present index or, before its first event, in that of the installation. So an index has had at most as many events as there were edits since the
installation. Nothing is asked of the point, the tables or the selectors.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store
open DynLIS.CubeBlock (CellSum)
open DynLIS.CubeBlock.K9 (Leg Short Room)

/-- The type of a short index of the program. -/
abbrev ShortX := DynLIS.CubeBlock.K9.Whole (DynLIS.CubeBlock.K6.Strip CellSum)

/-- The type of a leg index of the program. -/
abbrev LegX := DynLIS.CubeBlock.K9.Face DynLIS.CubeBlock.Nums.LegS

/-- What bounds the coordinates and the size of the grid of an index. -/
def span (H n : ℕ) : ℤ := 2 * H + 2 + n

/-- **The indices of one term after at most `k` events.** -/
def IndexSize (H n k : ℕ) : TermGeo ShortX LegX → Prop
  | .short s => Short (span H n) (2 * H + 1) k s
  | .high Gs => ∀ (i : ℕ) s, Gs.getD i none = some s → Leg (span H n) (2 * H + 1) k s

/-- **All indices of a small piece after at most `k` edits**: those of the installation, and the present ones. -/
structure Aged (H n k : ℕ) (s : Inst ShortX LegX) (g : Geo ShortX LegX) : Prop where
  birth : ∀ (i : ℤ) B, (s.birth.get i).val = some B → IndexSize H n k B.2
  geo : ∀ (i : ℤ) G, (g.get i).val = some G → IndexSize H n k G

variable {H n k : ℕ} {q : Spot} {s : Inst ShortX LegX} {g : Geo ShortX LegX}

theorem IndexSize.mono {k' : ℕ} (h : k ≤ k') : ∀ {G : TermGeo ShortX LegX}, IndexSize H n k G → IndexSize H n k' G
  | .short _, a => Short.mono h a
  | .high _, a => fun i s e => Leg.mono h (a i s e)

theorem Aged.mono {k' : ℕ} (h : k ≤ k') (a : Aged H n k s g) : Aged H n k' s g := ⟨fun i B e => (a.birth i B e).mono h, fun i G e => (a.geo i G e).mono h⟩

theorem Aged.at (h : Aged H n k s g) (id : ℕ) : ∀ G, (geoAt s g id).val = some G → IndexSize H n k G := by
  intro G hG
  simp only [geoAt, val_bind] at hG
  split at hG
  · rename_i G' h'
    simp only [val_pure, Option.some.injEq] at hG
    subst hG; exact h.geo _ _ h'
  · simp only [val_bind, val_pure, Option.map_eq_some_iff] at hG
    obtain ⟨B, h1, rfl⟩ := hG
    exact h.birth _ B h1

/-! ### An edit -/

theorem editTerm_inside (t : Term) (z : Point) (up : Bool) (B : TermSt) {G : TermGeo ShortX LegX} (hG : IndexSize H n k G) : IndexSize H n (k + 1) (editTerm innerK q t z up B G).val.1 := by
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
      exact (DynLIS.CubeBlock.K9.leg_change (T := q.T) (n := q.n) (l := q.x₀) (r := q.x₁) (hG i s h2) z up).2
    · simp at hx
  · simp only [val_bind, val_pure]
    exact hG.mono (Nat.le_succ k)

theorem editAll_aged (h : Aged H n k s g) (z : Point) (up : Bool) : ∀ (es : List Entry) (g' : Geo ShortX LegX), Aged H n (k + 1) s g' → Aged H n (k + 1) s (editAll innerK q s g z up es g').val.1
  | [], _, h' => h'
  | e :: es, g', h' => by
    simp only [editAll, val_bind]
    split
    · rename_i G B h1 h2
      simp only [val_bind, val_pure]
      have new := editTerm_inside (q := q) e.term z up B.1 (h.at _ G h1)
      generalize (editTerm innerK q e.term z up B.1 G).val.1 = G₂ at new ⊢
      exact editAll_aged h z up es _ ⟨h'.birth, fun i G' e' => (Arr.look_put i e.id _ G' _ _ _ _ e').elim (fun c => c ▸ new) (h'.geo i G')⟩
    · exact editAll_aged h z up es g' h'

/-- **One edit**, at any point: the new indices, and both versions in the ticket. -/
theorem edit_aged (h : Aged H n k s g) (z : Point) (up : Bool) :
    Aged H n (k + 1) s (edit innerK q s g z up).val.1 ∧ (edit innerK q s g z up).val.2.g = g ∧ (edit innerK q s g z up).val.2.g' = (edit innerK q s g z up).val.1 := by
  simp only [edit, val_bind, val_pure]
  exact ⟨editAll_aged h z up _ g (h.mono (Nat.le_succ k)), trivial, trivial⟩

/-! ### The installation -/

theorem make_inside (hq : Room (span H q.n) q.n q.x₀ q.x₁) (I : Ink) (d : ℕ) {e : Entry} (ht : |e.term.l| ≤ span H q.n) (hl : e.pts.length ≤ 2 * H + 1) (hp : ∀ p ∈ e.pts, |p.1| ≤ span H q.n ∧ |p.2| ≤ span H q.n) :
    IndexSize H q.n 0 (make innerK q I d e).val.2 := by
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
        exact DynLIS.CubeBlock.K9.leg_new q.T hq _ hp (fun x hx => hp x (layers_subset mem x hx)) hl (l.trans hl)
  · simp only [val_pure]
    exact DynLIS.CubeBlock.K9.short_new hq (fun x e => by obtain rfl := Option.some.inj e; exact ht) hl

/-- **The installation at any spot** with coordinates between `-H` and `H`, for at most `2 H + 1` points in any order. -/
theorem build_aged (q : Spot) (I : Ink) {Z : List Point} (h0 : |q.x₀| ≤ 2 * H + 2) (hw : |q.x₁ - q.x₀| ≤ 2 * H + 2) (ha : |q.a| ≤ H) (hb : |q.b| ≤ H) (hz : ∀ z ∈ Z, |z.1| ≤ 2 * H + 2 ∧ |z.2| ≤ H) (hl : Z.length ≤ 2 * H + 1) :
    Aged H q.n 0 (Piece.build innerK q I Z).val.1 (Piece.build innerK q I Z).val.2 := by
  have a := abs_le.1 ha; have b := abs_le.1 hb
  obtain ⟨-, -, p⟩ := part_size (H := H) q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z (by omega) (by omega) fun z h => (hz z h).2
  have room : Room (span H q.n) q.n q.x₀ q.x₁ := ⟨by unfold span; omega, h0.trans (by unfold span; omega), hw.trans (by unfold span; omega)⟩
  refine ⟨fun id B hB => ?_, fun i G h => ?_⟩
  · have hB : ((fillAll (make innerK q I q.ws.length) (partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.1
        (Table.start 0 ((partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.2 : ℤ)).val).val.get id).val = some B := hB
    rcases fillAll_from _ _ _ _ _ hB with ⟨e, he, rfl⟩ | h
    · obtain ⟨⟨t, -⟩, sub, -⟩ := p e he
      refine make_inside room I _ (t.trans (by unfold span; omega)) (sub.length_le.trans hl) fun x hx => ?_
      obtain ⟨u, v⟩ := hz x (sub.subset hx)
      exact ⟨u.trans (by unfold span; omega), v.trans (by unfold span; omega)⟩
    · simp [Table.start, Table.get, Arr.look] at h
  · have h : ((Table.start (α := TermGeo ShortX LegX) 0 ((partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.2 : ℤ)).val.get i).val = some G := h
    simp [Table.start, Table.get, Arr.look] at h

end RangeLIS.BelowHalf.Piece
