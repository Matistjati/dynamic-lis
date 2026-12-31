import RangeLIS.Curve.GReadsGood

/-!
# One group: a right answer of H is a right answer to a request

**Paper:** `thm:ordered-maxima`.

`told_of`: value, least winner, and the first contacts with the names of the layers.  `con_short`: an answer names at most `t` layers.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.Curve.High (mx First Legs low le_mx mx_le Ans)
open RangeLIS.Curve.Pass (Probe Hit)

variable {σ τ α : Type} {N : Nums} {V : View σ τ} {G : Stand σ τ} {Φ : Family} {M : Mat} {n k r q miss κ B : ℕ} {L : List Probe} {C : Call σ τ} {t : ℕ} {Ds : List (CellS σ τ)}

theorem lookup_mem {x : ℕ} {s : ℤ} : ∀ {l : List (ℕ × ℤ)}, l.lookup x = some s → (x, s) ∈ l
  | [], h => by simp at h
  | (y, z) :: l, h => by
    rw [List.lookup_cons] at h
    by_cases c : x = y
    · subst c
      have : z = s := by simpa using h
      rw [this]; exact List.mem_cons_self
    · rw [show (x == y) = false by simpa using c] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

theorem lookup_none {x : ℕ} : ∀ {l : List (ℕ × ℤ)}, l.lookup x = none ↔ x ∉ l.map Prod.fst
  | [] => by simp
  | (y, z) :: l => by
    rw [List.lookup_cons, List.map_cons, List.mem_cons, not_or]
    by_cases c : x = y
    · subst c; simp
    · rw [show (x == y) = false by simpa using c, ← lookup_none (l := l)]
      exact ⟨fun h => ⟨c, h⟩, fun h => h.2⟩

/-- The maximum is taken at the least winner. -/
theorem mx_first {a b x : ℤ} {f : ℤ → ℤ} (h : First a b f x) : mx a b f = f x :=
  le_antisymm (mx_le (h.1.1.1.trans h.1.1.2) h.1.2) (le_mx h.1.1.1 h.1.1.2)

/-- The name of a visited layer. -/
def Call.nameOf (C : Call σ τ) (c : ℕ) : ℕ := (C.A[c]?).elim 0 fun Y => Y.lay.name

theorem hitT_val (C : Call σ τ) (a : Ans ℕ) : (hitT C a).val = ⟨a.val, a.x, a.con.map fun q => (C.nameOf q.1, q.2)⟩ ∧ (hitT C a).cost = a.con.length + 1 := by
  constructor
  · simp only [hitT, val_bind, val_mapL, val_pure]; rfl
  · simp only [hitT, cost_bind, cost_mapL, cost_pure, Nat.add_zero]

/-- Different layers have different names. -/
theorem name_inj (hB : Base N V G Φ M n k r q miss κ B) (hc : Called N G Φ n r L C t Ds) {c c' : ℕ} {Y Y' : Seen σ τ} (h : C.A[c]? = some Y) (h' : C.A[c']? = some Y') (e : Y.lay.name = Y'.lay.name) : c = c' := by
  have nd : (C.A.toList.map fun Y => Y.lay.name).Nodup := by
    have : (C.A.toList.map fun Y => Y.lay.name) = (Ds.flatMap CellS.layers).map LayerS.name := by rw [← hc.lay, List.map_map]; rfl
    rw [this]
    exact subperm_nodup (by obtain ⟨l, h1, h2⟩ := subperm_flatMap hc.sub CellS.layers; exact ⟨l.map LayerS.name, h1.map _, h2.map _⟩) hB.view.names
  have a : (C.A.toList.map fun Y => Y.lay.name)[c]? = some Y.lay.name := by rw [List.getElem?_map]; simp [h]
  have a' : (C.A.toList.map fun Y => Y.lay.name)[c']? = some Y.lay.name := by rw [List.getElem?_map]; simp [h', e]
  obtain ⟨b, a⟩ := List.getElem?_eq_some_iff.1 a
  obtain ⟨b', a'⟩ := List.getElem?_eq_some_iff.1 a'
  exact (List.Nodup.getElem_inj_iff nd).1 (a.trans a'.symm)

/-- A layer of the group is known by its name. -/
theorem lay_eq (hB : Base N V G Φ M n k r q miss κ B) {D D' : CellS σ τ} (hD : D ∈ G.cells) (hD' : D' ∈ G.cells) {Y Y' : LayerS σ τ} (h : Y ∈ D.layers) (h' : Y' ∈ D'.layers) (e : Y.name = Y'.name) : Y = Y' :=
  List.inj_on_of_nodup_map hB.view.names (List.mem_flatMap.2 ⟨D, hD, h⟩) (List.mem_flatMap.2 ⟨D', hD', h'⟩) e

/-- **An answer of H is right for the request.** -/
theorem told_of (hB : Base N V G Φ M n k r q miss κ B) (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) {a : Ans ℕ} (h1 : 0 ≤ a.i) (h2 : a.i < (groupOf Φ G M V C).b) (h : (groupOf Φ G M V C).Right N.D miss a) :
    Told Φ G M ((N.D + 1) * miss) (C.req a.i).i (C.req a.i).j (hitT C a).val := by
  classical
  have as := (ask_at hL hc h1 h2).2.1
  have pj := (ask_at hL hc h1 h2).1
  have w := win_in hB hL hc h1 h2 h.site
  have win := (win_iff hB hL hc h1 h2).1 h.site
  have eT : (groupOf Φ G M V C).T a.x ((groupOf Φ G M V C).j a.i) = M a.x (C.req a.i).j := tail_eq w.2
  rw [(hitT_val C a).1]
  have conOk : ∀ q ∈ a.con, ∃ Y D, At Φ V G M C Ds q.1 Y D ∧ D.box.Has a.x (C.req a.i).j ∧ IsLeast {p | Meets (G.leg Y.lay.name) Y.lay.p₀ Y.lay.p₁ M a.x (C.req a.i).j p} q.2 := fun q hq => by
    obtain ⟨v, i, f⟩ := h.con q hq
    obtain ⟨Y, D, b⟩ := vis_at hc v
    unfold High.Group.In at i
    rw [b.box] at i
    have e : ∀ p, (groupOf Φ G M V C).Contact q.1 a.i a.x p ↔ Meets (G.leg Y.lay.name) Y.lay.p₀ Y.lay.p₁ M a.x (C.req a.i).j p := fun p => by
      unfold High.Group.Contact
      rw [b.box, b.leg, eT]; exact and_assoc.symm
    exact ⟨Y, D, b, ⟨⟨i.1, i.2.1⟩, i.2.2⟩, (e _).1 f.1, fun p hp => f.2 p ((e p).2 hp)⟩
  have nameAt : ∀ {c Y D}, At Φ V G M C Ds c Y D → C.nameOf c = Y.lay.name := fun b => by unfold Call.nameOf; rw [b.at_]; rfl
  have fst : ((a.con.map fun q => (C.nameOf q.1, q.2)).map Prod.fst) = (a.con.map Prod.fst).map C.nameOf := by rw [List.map_map, List.map_map]; rfl
  refine ⟨?_, win, ?_, ?_, ?_, ?_⟩
  · show a.val = _
    rw [mx_first win, h.val]
    refine (mx_first h.site).trans ?_
    show low Φ.l Φ.Λ Φ.f₁ (C.req a.i).i a.x + _ = _
    rw [eT, low_above win.1.1.1]; rfl
  · rw [fst]
    refine List.Nodup.map_on (fun c hc' c' hc'' e => ?_) h.names
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc'
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hc''
    obtain ⟨Y, D, b, -⟩ := conOk q hq
    obtain ⟨Y', D', b', -⟩ := conOk q' hq'
    rw [nameAt b, nameAt b'] at e
    exact name_inj hB hc b.at_ b'.at_ e
  · intro c hc'
    rw [fst] at hc'
    obtain ⟨c, hc'', rfl⟩ := List.mem_map.1 hc'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc''
    obtain ⟨Y, D, b, has, -⟩ := conOk q hq
    exact ⟨D, b.mem, has, by rw [nameAt b]; exact List.mem_map_of_mem b.lay⟩
  · intro D hD has Y hY s hs
    obtain ⟨q, hq, e⟩ := List.mem_map.1 (lookup_mem hs)
    obtain ⟨Y', D', b, -, least⟩ := conOk q hq
    have e1 : C.nameOf q.1 = Y.name := congrArg Prod.fst e
    have e2 : q.2 = s := congrArg Prod.snd e
    have := lay_eq hB b.mem hD b.lay hY (by rw [← nameAt b, e1])
    rw [this, e2] at least
    exact least
  · intro D hD has
    have hD' := hc.all D hD ⟨_, pj, exit_iff.2 has.2⟩
    obtain ⟨v, hv⟩ := List.getElem?_of_mem hD'
    have ne := (hB.view.layers D hD).1
    have cv := hc.cell v D hv
    have : ((C.A.toList.filter fun Y => decide (Y.cell = v)).map Seen.lay).length ≠ 0 := by rw [cv]; omega
    obtain ⟨Y, hY⟩ := List.exists_mem_of_length_pos (l := C.A.toList.filter fun Y => decide (Y.cell = v)) (by rw [List.length_map] at this; omega)
    obtain ⟨y1, y2⟩ := List.mem_filter.1 hY
    obtain ⟨c, hY⟩ := List.getElem?_of_mem y1
    obtain ⟨D', b⟩ := at_of (Φ := Φ) (V := V) (M := M) hc (c := c) (Y := Y) (by simpa using hY)
    have : D' = D := Option.some.inj (b.cell.symm.trans (by rw [of_decide_eq_true y2]; exact hv))
    subst this
    have key := h.most c b.vis (by unfold High.Group.In; rw [b.box]; exact ⟨has.1.1, has.1.2, has.2.1, has.2.2⟩)
    set con' := a.con.map fun q => (C.nameOf q.1, q.2) with hcon
    have e := vis_count (Φ := Φ) (V := V) (M := M) hc (fun Y' => Y'.cell = Y.cell ∧ List.lookup Y'.lay.name con' = none)
      (fun c' => (groupOf Φ G M V C).cell c' = (groupOf Φ G M V C).cell c ∧ c' ∉ a.con.map Prod.fst) fun c' Y' hY' => by
        obtain ⟨D', b'⟩ := at_of (Φ := Φ) (V := V) (M := M) hc hY'
        rw [b.num, b'.num, lookup_none, fst, ← nameAt b']
        refine and_congr_right fun _ => not_congr ⟨fun h => List.mem_map_of_mem h, fun h => ?_⟩
        obtain ⟨c'', m, e⟩ := List.mem_map.1 h
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 m
        obtain ⟨Y'', D'', b'', -⟩ := conOk q hq
        rw [nameAt b', nameAt b''] at e
        rw [name_inj hB hc b'.at_ b''.at_ e.symm]; exact m
    have e' := cell_count hc b.cell fun Y' => List.lookup Y'.name con' = none
    refine le_trans (le_of_eq ?_) (le_trans (le_of_eq (e.trans e').symm) (le_trans (le_of_eq ?_) key))
    · congr 1
    · congr 1

/-- An answer names at most `t` layers. -/
theorem con_short (hB : Base N V G Φ M n k r q miss κ B) (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) {a : Ans ℕ} (h1 : 0 ≤ a.i) (h2 : a.i < (groupOf Φ G M V C).b) (h : (groupOf Φ G M V C).Right N.D miss a) : a.con.length ≤ t := by
  have ok := group_ok hB hL hc
  refine le_trans ?_ (ok.incident a.i h1 h2)
  rw [← List.length_map (f := Prod.fst)]
  refine (List.subperm_of_subset h.names fun c hc' => ?_).length_le
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc'
  obtain ⟨v, i, -⟩ := h.con q hq
  exact List.mem_filter.2 ⟨v, decide_eq_true (((ok.range q.1 v).2.2.2 a.i h1 h2).2 i.2.2)⟩

end RangeLIS.Curve.One
