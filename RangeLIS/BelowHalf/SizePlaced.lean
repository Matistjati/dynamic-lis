module

public import RangeLIS.BelowHalf.SizeIndex
public import RangeLIS.BelowHalf.SizeLow
public import RangeLIS.BelowHalf.SizePart

/-!
# The bounds `M₀` and `X` for the installations of the final program

**`placed`**: `Placed` (`SizeLow.lean`) holds for the imported programs `innerK`: for every installation with coordinates between `-H` and `H` (`Fits`), at any scale, with any words, inputs
and points, right or wrong,

* the new indices return at most `base H n` for all arguments, a polynomial in `H` and `n` (`SizeIndex.lean`),
* the terms have coordinates between `-H - 2` and `H + 2` (`SizePart.lean`), and a layer has at most `2 H + 1` marks.

* the numbers of the terms are at most `1 + 6 (2 H + 1) ^ 3` (`build_small`, which holds for any spot, so also for the leaves).

So the hypothesis of `kit_meter` is discharged.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open DynLIS.CubeBlock.K9 (shortCap legCap)

variable {H : ℤ}

/-! ### Marks -/

theorem ranks_length : ∀ (Z : List Point) (t : Ordnode ℤ), (DynLIS.CubeOuter.O2.ranks t Z).val.length = Z.length
  | [], _ => rfl
  | z :: Z, t => by simp only [DynLIS.CubeOuter.O2.ranks, val_bind, val_pure, List.length_cons, ranks_length Z]

theorem pick_length (ℓ c m : ℕ) (rs : List (Point × ℕ)) (x : ℕ) : (DynLIS.CubeOuter.O2.oneLayer ℓ c m rs x).val.length ≤ rs.length := by
  unfold DynLIS.CubeOuter.O2.oneLayer
  simp only [val_bind]
  split
  · rw [val_mapL, List.length_map, val_filterL]; exact List.length_filter_le _ _
  · exact Nat.zero_le _

theorem layer_length (B : ℕ) (ws : List ℕ) (Z : List Point) : ∀ ps ∈ (layersS B ws Z).val.2, ps.length ≤ Z.length := by
  intro ps hp
  simp only [layersS, val_bind, val_pure, val_lenL, val_ofPair, val_traverseL, List.mem_map] at hp
  obtain ⟨w, -, rfl⟩ := hp
  refine le_trans ?_ (ranks_length Z .nil).le
  rw [← msort_length DynLIS.CubeOuter.O2.byKeyR Z.length]
  exact pick_length ..

/-! ### One term -/

/-- The bound for the readings, for coordinates at most `H` and the bound `n` of the index. -/
def base (H n : ℕ) : ℤ := shortCap (2 * H) n (2 * H + 1) + legCap n (2 * H + 1)

theorem base_parts (H n : ℕ) : 0 ≤ shortCap (2 * H) n (2 * H + 1) ∧ 0 ≤ legCap n (2 * H + 1) := by
  have := DynLIS.CubeBlock.K9.code_pos (2 * H) n
  exact ⟨by unfold shortCap; positivity, by unfold legCap; positivity⟩

/-- **What is entered for one term.** -/
theorem make_small {H : ℕ} {q : Spot} (hq : |q.x₁ - q.x₀| ≤ (2 * H : ℕ)) (I : Ink) (d : ℕ) {e : Entry} (he : e.pts.length ≤ 2 * H + 1) :
    BirthSmall innerK q (make innerK q I d e).val (base H q.n) (2 * H + 1) := by
  obtain ⟨p1, p2⟩ := base_parts H q.n
  have p0 : 0 ≤ base H q.n := add_nonneg p1 p2
  have u1 : shortCap (2 * H) q.n (2 * H + 1) ≤ base H q.n := le_add_of_nonneg_right p2
  have u2 : legCap q.n (2 * H + 1) ≤ base H q.n := le_add_of_nonneg_left p1
  simp only [make, val_bind, val_ite]
  split_ifs
  · -- a high term: one leg index for each layer with marks
    have leg : ∀ (G : Array (Option _)), G.toList = (layersS q.B q.ws e.pts).val.2.map (fun ps => (buildLeg innerK q e (climb (layersS q.B q.ws e.pts).val.1 (layersS q.B q.ws e.pts).val.1 (800 * q.T) 0).val ps).val) →
        ∀ (k : ℕ) s, G[k]? = some (some s) → ∃ ps W, ps.length ≤ 2 * H + 1 ∧ s = ((innerK.legs q).build W e.pts ps).val := by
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
        exact (DynLIS.CubeBlock.K9.new_leg_reads q.T q.x₀ q.x₁ W he l _ _).1.trans u2
      · simpa using p0
    · simp only [TermGeo.eyeB]
      split
      · rename_i s h
        obtain ⟨ps, W, l, rfl⟩ := leg _ rfl k s h
        exact (DynLIS.CubeBlock.K9.new_leg_reads q.T q.x₀ q.x₁ W he l _ _).2.trans u2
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

/-! ### The installation -/

theorem fill_from {α : Type} (f : Entry → Steps α) : ∀ (es : List Entry) (A : Table α) (i : ℤ) (x : α), ((fill f es A).val.get i).val = some x → (∃ e ∈ es, x = (f e).val) ∨ (A.get i).val = some x
  | [], A, i, x, h => Or.inr h
  | e :: es, A, i, x, h => by
    simp only [fill, val_bind] at h
    rcases fill_from f es _ i x h with ⟨e', h1, h2⟩ | h
    · exact Or.inl ⟨e', List.mem_cons_of_mem _ h1, h2⟩
    · rcases Arr.look_put i e.id (f e).val x A.d A.lo (A.hi + 1) A.t h with h | h
      · exact Or.inl ⟨e, List.mem_cons_self, h⟩
      · exact Or.inr h

theorem fillAll_from {α : Type} (f : Entry → Steps α) : ∀ (p : Part) (A : Table α) (i : ℤ) (x : α), ((fillAll f p A).val.get i).val = some x → (∃ e ∈ p.entries, x = (f e).val) ∨ (A.get i).val = some x
  | .leaf e, A, i, x, h => by
    simp only [fillAll, val_bind] at h
    exact fill_from f [e] A i x h
  | .node c es L R, A, i, x, h => by
    simp only [fillAll, val_bind] at h
    simp only [Part.entries, List.mem_append]
    rcases fillAll_from f R _ i x h with ⟨e, h1, h2⟩ | h
    · exact Or.inl ⟨e, Or.inr (Or.inr h1), h2⟩
    rcases fillAll_from f L _ i x h with ⟨e, h1, h2⟩ | h
    · exact Or.inl ⟨e, Or.inr (Or.inl h1), h2⟩
    rcases fill_from f es _ i x h with ⟨e, h1, h2⟩ | h
    · exact Or.inl ⟨e, Or.inl h1, h2⟩
    · exact Or.inr h

/-- **The installation at any spot** with coordinates between `-H` and `H`, for at most `2 H + 1` points in any order. -/
theorem build_small {H : ℕ} (q : Spot) (I : Ink) {Z : List Point} (hw : |q.x₁ - q.x₀| ≤ (2 * H : ℕ)) (ha : |q.a| ≤ H) (hb : |q.b| ≤ H) (hz : ∀ z ∈ Z, |z.2| ≤ H) (hl : Z.length ≤ 2 * H + 1) :
    let s := (Piece.build innerK q I Z).val.1; (∀ (id : ℕ) B, (s.birth.get id).val = some B → BirthSmall innerK q B (base H q.n) (2 * H + 2)) ∧
      (∀ e ∈ s.p.entries, e.term.Near (2 * H + 2) ∧ e.In (H + 2) Z 0 (1 + 6 * (2 * H + 1) * (2 * H + 1) ^ 2)) := by
  intro s
  rw [abs_le] at ha hb
  obtain ⟨-, c, p⟩ := part_size (H := H) q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z (by omega) (by omega) hz
  refine ⟨fun id B hB => ?_, fun e he => ⟨?_, ?_⟩⟩
  · have hB : ((fillAll (make innerK q I q.ws.length) (partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.1
        (Table.start 0 ((partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val.2 : ℤ)).val).val.get id).val = some B := hB
    rcases fillAll_from _ _ _ _ _ hB with ⟨e, he, rfl⟩ | h
    · have := make_small hw I q.ws.length ((p e he).2.1.length_le.trans hl)
      exact ⟨this.short, this.one, this.two, fun Ls hL k L hk => (this.marks Ls hL k L hk).trans (by omega)⟩
    · simp [Table.start, Table.get, Arr.look] at h
  · obtain ⟨-, -, a, b⟩ := (p e he).1
    rw [abs_le] at a
    exact ⟨by omega, by omega, b.trans (by omega)⟩
  · refine (p e he).mono (List.Sublist.refl _) le_rfl (c.trans ?_)
    have f : (q.b - q.a).toNat + 1 ≤ 2 * H + 1 := by omega
    rw [Nat.zero_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 6 f) (Nat.pow_le_pow_left hl 2)) 1

/-- **`Placed` for the final program**: any scale, words, inputs and points that fit the frame. -/
theorem placed (n S H : ℕ) (ws : List ℕ) : Route.OfPiece.Placed innerK n S ws H (base H n) (2 * H + 2) := by
  intro F ins Z hF
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hF
  have r := build_small (H := H) { Route.spotOf n S ws F 0 with n0 := 0, n1 := (ins.toArray.size : ℤ) - 1 } (Route.OfPiece.ink Route.OfPiece.vecs ins.toArray) (Z := Z)
    (by change |F.x₁ - F.x₀| ≤ _; rw [abs_le]; push_cast; omega) h3 h4 (fun z hz => (h5.2 z hz).2.2) (by have := h5.length; omega)
  exact ⟨r.1, fun e he => (r.2 e he).1⟩

end RangeLIS.BelowHalf.Piece
