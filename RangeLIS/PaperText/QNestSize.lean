import RangeLIS.PaperText.USizeSpec
import RangeLIS.PaperText.TLeafOps
import RangeLIS.PaperText.LSizeInside

/-!
# The sizes of the numbers in a leaf, first part: the inner partition

For the program `leafQ innerT O` (`TLeafOps.lean`), on every tape, for any points in the box, right or wrong answers.  `H` bounds the coordinates (`leafH n` in a leaf).

* **`RowSized O H W`**: what is asked of one layer, the legs of its pivots with their selector: `W q b k x` holds after at most `k` events, with the same box `b` at the build and at the events.  For `pickT` it is in `PSizeRow.lean`.
* `NodeOk`, `NestOk`: a term of the inner partition, and the partition with the structures of all its terms, after at most `k` events.  **`nest_new_ok`**, **`nest_edit_ok`**.
* A term gets the events that it sees, at most one from each event in the leaf: the numbers of the incident terms are different (`near_sub`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Store
open WaveLIS (Point Sorted)
open RangeLIS.BelowHalf.Piece (Spot winOf climb fillAll layer_length tab_spec fill_spec fillAll_eq count_le fill)
open RangeLIS.BelowHalf.Frame (ShortI LegI)
open DynLIS.CubeBlock.K9 (Short Room short_new short_change)
open RangeLIS.PaperText.Below (innerT)

variable {τ : Type}

/-! ### What is asked of a layer -/

/-- A slab with coordinates between `-H` and `H`. -/
structure SpotOk (H : ℕ) (q : Spot) : Prop where
  n : 2 ≤ q.n ∧ q.n ≤ H
  x0 : |q.x₀| ≤ H
  x1 : |q.x₁| ≤ H
  a : |q.a| ≤ H
  b : |q.b| ≤ H

/-- A term of a partition of at most `2H+1` points in the slab, by slots. -/
structure TermFit (H : ℕ) (e : Entry) : Prop where
  term : e.term.In (H + 2)
  pts : ∀ p ∈ e.pts, |p.1| ≤ H ∧ |p.2| ≤ H
  sorted : Sorted e.pts
  few : e.pts.length ≤ 2 * H + 1

/-- **The numbers in one layer of a rectangle**, with its legs from `innerT` and any selector `O`: `W q b k x` holds after at most `k` events. -/
structure RowSized (O : PickOps LegI τ) (H : ℕ) (W : Spot → PickBox → ℕ → RowQ LegI τ → Prop) : Prop where
  new : ∀ {q : Spot} {e : Entry} (k : ℕ) {D : ℕ} {ps : List Point}, SpotOk H q → TermFit H e → D ≤ 2 * H + 1 → (∀ p ∈ ps, p ∈ e.pts) → ps.length ≤ 2 * H + 1 → ps ≠ [] →
    W q (boxQ q e.term D) 0 (rowNew innerT O q e k D ps).val
  edit : ∀ {q : Spot} {b : PickBox} {k : ℕ} {x : RowQ LegI τ} (z : Point) (up : Bool), W q b k x → |z.1| ≤ H → |z.2| ≤ H → W q b (k + 1) (rowEdit innerT O q b z up x).val
  more : ∀ {q : Spot} {b : PickBox} {k k' : ℕ} {x : RowQ LegI τ}, k ≤ k' → W q b k x → W q b k' x

variable {O : PickOps LegI τ} {H k : ℕ} {W : Spot → PickBox → ℕ → RowQ LegI τ → Prop} {q : Spot}

theorem SpotOk.room (h : SpotOk H q) : Room (BelowHalf.Piece.span H q.n) q.n q.x₀ q.x₁ := by
  have a := abs_le.1 h.x0; have b := abs_le.1 h.x1
  exact ⟨by unfold BelowHalf.Piece.span; omega, h.x0.trans (by unfold BelowHalf.Piece.span; omega), by unfold BelowHalf.Piece.span; rw [abs_le]; omega⟩

/-! ### One term -/

/-- **The numbers of one term** after at most `k` events. -/
def NodeOk (H : ℕ) (W : Spot → PickBox → ℕ → RowQ LegI τ → Prop) (q : Spot) (t : BelowHalf.Term) (k : ℕ) : NodeQ ShortI LegI τ → Prop
  | .short s => Short (BelowHalf.Piece.span H q.n) (2 * H + 1) k s
  | .high D Ls => D ≤ 2 * H + 1 ∧ ∀ x ∈ Ls, W q (boxQ q t D) k x

theorem NodeOk.more (hR : RowSized O H W) {t : BelowHalf.Term} {k k' : ℕ} (h : k ≤ k') : ∀ {N : NodeQ ShortI LegI τ}, NodeOk H W q t k N → NodeOk H W q t k' N
  | .short _, a => Short.mono h a
  | .high _ _, a => ⟨a.1, fun x hx => hR.more h (a.2 x hx)⟩

theorem period_le (L S : ℕ) : periodQ L S ≤ L := by
  unfold periodQ
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · simp
  · refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hS).2 ?_)
    have : L ≤ L * S := Nat.le_mul_of_pos_right _ hS
    have : (L + 1) * S = L * S + S := by ring
    change _ < (L + 1) * S
    omega

theorem rows_new_ok (hR : RowSized O H W) (hq : SpotOk H q) {e : Entry} (he : TermFit H e) (k : ℕ) {D : ℕ} (hD : D ≤ 2 * H + 1) : ∀ Ps : List (List Point),
    (∀ ps ∈ Ps, (∀ p ∈ ps, p ∈ e.pts) ∧ ps.length ≤ 2 * H + 1) → ∀ x ∈ (rowsNew innerT O q e k D Ps).val, W q (boxQ q e.term D) 0 x
  | [], _, x, hx => by simp [rowsNew] at hx
  | ps :: Ps, h, x, hx => by
    have ih := rows_new_ok hR hq he k hD Ps fun p hp => h p (List.mem_cons_of_mem _ hp)
    obtain ⟨h1, h2⟩ := h ps List.mem_cons_self
    simp only [rowsNew, val_bind] at hx
    cases ps with
    | nil => exact ih x hx
    | cons p ps =>
      simp only [val_bind, val_pure, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hR.new k hq he hD h1 h2 (by simp)
      · exact ih x hx

/-- **The build of one term.** -/
theorem node_new_ok (hR : RowSized O H W) (hq : SpotOk H q) {e : Entry} (he : TermFit H e) : NodeOk H W q e.term 0 (nodeNew innerT O q e).val := by
  simp only [nodeNew, val_ite]
  split_ifs
  · have top : (layersS q.B q.ws e.pts).val.1 ≤ e.pts.length := by
      rw [(layersS_spec he.sorted q.ws).1]; exact (DynLIS.lis_le_length _).trans (List.length_map ..).le
    have hD := ((period_le (layersS q.B q.ws e.pts).val.1 q.T).trans top).trans he.few
    simp only [val_bind, val_pure]
    exact ⟨hD, rows_new_ok hR hq he _ hD _ fun ps hp => ⟨Piece.layers_subset hp, (layer_length q.B q.ws e.pts ps hp).trans he.few⟩⟩
  · simp only [val_bind, val_pure]
    exact short_new hq.room (fun x e' => by obtain rfl := Option.some.inj e'; exact he.term.1.trans (by unfold BelowHalf.Piece.span; omega)) he.few

theorem rows_edit_ok (hR : RowSized O H W) {b : PickBox} {z : Point} (h1 : |z.1| ≤ H) (h2 : |z.2| ≤ H) (up : Bool) : ∀ Ls : List (RowQ LegI τ), (∀ x ∈ Ls, W q b k x) →
    ∀ x ∈ (rowsEdit innerT O q b z up Ls).val, W q b (k + 1) x
  | [], _, x, hx => by simp [rowsEdit] at hx
  | y :: Ls, h, x, hx => by
    simp only [rowsEdit, val_bind, val_pure, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hR.edit z up (h y List.mem_cons_self) h1 h2
    · exact rows_edit_ok hR h1 h2 up Ls (fun x hx => h x (List.mem_cons_of_mem _ hx)) x hx

/-- **One event in a term.** -/
theorem node_edit_ok (hR : RowSized O H W) (t : BelowHalf.Term) {z : Point} (h1 : |z.1| ≤ H) (h2 : |z.2| ≤ H) (up : Bool) : ∀ {N : NodeQ ShortI LegI τ}, NodeOk H W q t k N →
    NodeOk H W q t (k + 1) (nodeEdit innerT O q t z up N).val
  | .short s, h => by
    simp only [nodeEdit, val_bind, val_pure]
    exact (short_change (n := q.n) (l := q.x₀) (r := q.x₁) h z up).2
  | .high D Ls, h => by
    simp only [nodeEdit, val_bind, val_pure]
    exact ⟨h.1, rows_edit_ok hR h1 h2 up Ls h.2⟩

/-! ### The partition -/

/-- Every entry of the table stands at one of the places `0 … m`. -/
def Placed {α : Type} (m : ℕ) (T : Table α) : Prop := T.t.Full (fun i => 0 ≤ i ∧ i ≤ (m : ℤ)) T.lo (T.hi + 1)

theorem Placed.put {α : Type} {m : ℕ} {T : Table α} (h : Placed m T) {i : ℕ} (hi : i ≤ m) (x : α) : Placed m (T.put i x).val :=
  Store.Arr.Full.put _ h ⟨Int.natCast_nonneg _, by exact_mod_cast hi⟩

theorem fill_placed {α : Type} (f : Entry → Steps α) {m : ℕ} : ∀ (es : List Entry) (T : Table α), (∀ e ∈ es, e.id ≤ m) → Placed m T → Placed m (fill f es T).val
  | [], _, _, h => h
  | e :: es, T, hm, h => by
    simp only [fill, val_bind]
    exact fill_placed f es _ (fun x hx => hm x (List.mem_cons_of_mem _ hx)) (h.put (hm e List.mem_cons_self) _)

/-- **The numbers of the inner partition** after at most `k` events: terms, dividers, and the structure of each term, by its number. -/
structure NestOk (H : ℕ) (W : Spot → PickBox → ℕ → RowQ LegI τ → Prop) (q : Spot) (k : ℕ) (x : NestQ ShortI LegI τ) : Prop where
  ids : (x.p.entries.map Entry.id).Nodup
  term : ∀ e ∈ x.p.entries, TermFit H e
  divs : ∀ c ∈ x.p.divs, |c| ≤ H + 1
  tabs : ∃ (m : ℕ) (F : ℤ → Option (NodeQ ShortI LegI τ)), Table.Is 0 (m : ℤ) x.nodes F ∧ Placed m x.nodes ∧ (m : ℤ) ≤ 6 * (2 * H + 2) ^ 3 + 1 ∧ (∀ e ∈ x.p.entries, e.id ≤ m) ∧
    ∀ i : ℤ, 0 ≤ i → i ≤ m → ∀ N, F i = some N → ∃ e ∈ x.p.entries, (e.id : ℤ) = i ∧ NodeOk H W q e.term k N

theorem NestOk.more (hR : RowSized O H W) {k k' : ℕ} (h : k ≤ k') {x : NestQ ShortI LegI τ} (a : NestOk H W q k x) : NestOk H W q k' x where
  ids := a.ids
  term := a.term
  divs := a.divs
  tabs := by
    obtain ⟨m, F, h1, h2, h3, h5, h4⟩ := a.tabs
    exact ⟨m, F, h1, h2, h3, h5, fun i i0 i1 N e => by obtain ⟨en, a, b, c⟩ := h4 i i0 i1 N e; exact ⟨en, a, b, c.more hR h⟩⟩

/-- **The build**, for at most `2H+1` points by slots. -/
theorem nest_new_ok (hR : RowSized O H W) (hq : SpotOk H q) {Z : List Point} (hs : Sorted Z) (hz : ∀ z ∈ Z, |z.1| ≤ H ∧ |z.2| ≤ H) (hl : Z.length ≤ 2 * H + 1) : NestOk H W q 0 (nestNew innerT O q Z).val := by
  have a := abs_le.1 hq.a; have b := abs_le.1 hq.b
  obtain ⟨-, -, p⟩ := part_size (H := H) q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z (by omega) (by omega) fun z h => (hz z h).2
  have dv := part_divs (H := H) q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z (by omega) (by omega)
  have cnt := count_le q hq.a hq.b (fun z h => (hz z h).2) hl
  obtain ⟨n1, -⟩ := next_eq q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z
  simp only [nestNew, val_bind, val_pure]
  generalize (partS q.B q.T q.T ((q.b - q.a).toNat + 1) q.a q.b 0 Z).val = r at p dv cnt n1 ⊢
  have fit : ∀ e ∈ r.1.entries, TermFit H e := fun e he => by
    obtain ⟨t, s, -⟩ := p e he
    exact ⟨t, fun x hx => hz x (s.subset hx), hs.sublist s, s.length_le.trans hl⟩
  have nd : (r.1.entries.map Entry.id).Nodup := by rw [n1]; exact List.nodup_range'
  have ids : ∀ e ∈ r.1.entries, e.id ≤ r.2 := fun e he => (p e he).2.2.2.le
  obtain ⟨F, f1, f2, f3, -⟩ := fill_spec (nodeNew innerT O q) r.1.entries _ _ (tab_spec (α := NodeQ ShortI LegI τ) (m := r.2)).1 ids nd
  have pl := fill_placed (nodeNew innerT O q) r.1.entries (Table.start 0 (r.2 : ℤ)).val ids (show Placed r.2 _ from trivial)
  rw [← (fillAll_eq (nodeNew innerT O q) r.1 (Table.start 0 (r.2 : ℤ)).val).1] at f1 pl
  refine ⟨nd, fit, dv, r.2, F, f1, pl, (le_abs_self _).trans cnt, ids, fun i _ _ N hN => ?_⟩
  by_cases h : ∃ e ∈ r.1.entries, (e.id : ℤ) = i
  · obtain ⟨e, he, rfl⟩ := h
    rw [f2 e he] at hN
    obtain rfl := Option.some.inj hN
    exact ⟨e, he, rfl, node_new_ok hR hq (fit e he)⟩
  · rw [f3 i fun e he c => h ⟨e, he, c⟩] at hN
    simp at hN

/-- The terms on a path are different terms of the partition. -/
theorem near_sub (y : ℤ) : ∀ p : Part, (nearS y p).val.Sublist p.entries
  | .leaf e => List.Sublist.refl _
  | .node c es L R => by
    rw [(nearS_node ..).1]
    refine List.Sublist.append (List.Sublist.refl es) ?_
    split_ifs
    · exact (near_sub y L).trans (List.sublist_append_left _ _)
    · exact (near_sub y R).trans (List.sublist_append_right _ _)

theorem nodes_edit_ok (hR : RowSized O H W) {z : Point} (h1 : |z.1| ≤ H) (h2 : |z.2| ≤ H) (up : Bool) {p : Part} (nd : (p.entries.map Entry.id).Nodup) {m : ℕ} (hm : ∀ e ∈ p.entries, e.id ≤ m) :
    ∀ (es : List Entry) (T : Table (NodeQ ShortI LegI τ)) (F : ℤ → Option (NodeQ ShortI LegI τ)), (es.map Entry.id).Nodup → (∀ e ∈ es, e ∈ p.entries) → Table.Is 0 (m : ℤ) T F → Placed m T →
      (∀ i : ℤ, 0 ≤ i → i ≤ m → ∀ N, F i = some N → ∃ e ∈ p.entries, (e.id : ℤ) = i ∧ NodeOk H W q e.term (k + 1) N ∧ (e.id ∈ es.map Entry.id → NodeOk H W q e.term k N)) →
      Placed m (nodesEdit innerT O q z up es T).val ∧ ∃ F', Table.Is 0 (m : ℤ) (nodesEdit innerT O q z up es T).val F' ∧
        ∀ i : ℤ, 0 ≤ i → i ≤ m → ∀ N, F' i = some N → ∃ e ∈ p.entries, (e.id : ℤ) = i ∧ NodeOk H W q e.term (k + 1) N
  | [], T, F, _, _, hT, hs, h => ⟨hs, F, hT, fun i i0 i1 N e => by obtain ⟨en, a, b, c, -⟩ := h i i0 i1 N e; exact ⟨en, a, b, c⟩⟩
  | e :: es, T, F, hd, sub, hT, hs, h => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 hd
    have he := sub e List.mem_cons_self
    obtain ⟨⟨g1, -⟩, put⟩ := (tab_spec (m := m)).2.2 T F hT e.id (hm e he)
    have sub' : ∀ e' ∈ es, e' ∈ p.entries := fun e' h' => sub e' (List.mem_cons_of_mem _ h')
    simp only [nodesEdit, val_bind, g1]
    cases hN : F e.id with
    | none => exact nodes_edit_ok hR h1 h2 up nd hm es T F n2 sub' hT hs fun i i0 i1 N hi => (h i i0 i1 N hi).imp fun en c => ⟨c.1, c.2.1, c.2.2.1, fun m => c.2.2.2 (List.mem_cons_of_mem _ m)⟩
    | some N =>
      simp only [val_bind]
      obtain ⟨e', a, b, -, d⟩ := h e.id (Int.natCast_nonneg _) (by exact_mod_cast hm e he) N hN
      obtain rfl : e' = e := List.inj_on_of_nodup_map nd a he (by exact_mod_cast b)
      have new := node_edit_ok hR e'.term h1 h2 up (d (by simp))
      refine nodes_edit_ok hR h1 h2 up nd hm es _ _ n2 sub' (put _).1 (hs.put (hm _ he) _) fun i i0 i1 N' hi => ?_
      split_ifs at hi with c
      · obtain rfl := Option.some.inj hi
        exact ⟨e', he, c.symm, new, fun m => absurd m n1⟩
      · obtain ⟨en, a, b, c, d⟩ := h i i0 i1 N' hi
        exact ⟨en, a, b, c, fun m => d (List.mem_cons_of_mem _ m)⟩

/-- **One event**, right or wrong. -/
theorem nest_edit_ok (hR : RowSized O H W) {x : NestQ ShortI LegI τ} (h : NestOk H W q k x) {z : Point} (h1 : |z.1| ≤ H) (h2 : |z.2| ≤ H) (up : Bool) : NestOk H W q (k + 1) (nestEdit innerT O q x z up).val := by
  obtain ⟨m, F, t1, t0, t2, t3, t4⟩ := h.tabs
  have sub : ((incidentS z.2 x.p).val).Sublist x.p.entries := by
    simp only [incidentS, val_bind, val_filterL]; exact List.filter_sublist.trans (near_sub z.2 x.p)
  obtain ⟨a, F', b, c⟩ := nodes_edit_ok hR h1 h2 up h.ids t3 _ x.nodes F ((sub.map Entry.id).nodup h.ids) (fun e he => sub.subset he) t1 t0 fun i i0 i1 N hi => by
    obtain ⟨e, a, b, c⟩ := t4 i i0 i1 N hi; exact ⟨e, a, b, c.more hR (Nat.le_succ k), fun _ => c⟩
  simp only [nestEdit, val_bind, val_pure]
  exact ⟨h.ids, h.term, h.divs, m, F', b, a, t2, t3, c⟩

end RangeLIS.PaperText.Below.Trade
