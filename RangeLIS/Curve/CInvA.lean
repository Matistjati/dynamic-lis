import RangeLIS.Curve.CState

/-!
# The invariant, first part: the state as a table of lives

**Paper:** `thm:levels`.

`Entry`: one generation with the events it has heard, its closing date, and its searches.  `Inv fx s H`: the state `s` is exactly the table `H` of entries.  Each program of `CMake.lean` changes one entry (`Inv.event`, `Inv.close`, `Inv.names`) or adds one (`Inv.bear`).  Nothing here speaks of dates or of the history.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {A A' : Maker}

/-! ### Lives by their events -/

def smallLife (T : SmallTool) (q : Plot) (evs : List (ℕ × Ev)) (shut : Option ℕ) : Steps (T.St × List (T.High ⊕ T.Flat)) :=
  lifeL (do let r ← T.build q; return (r.1, r.2.map Prod.snd))
    (fun D e x => do let r ← T.event q.fx D e x.1; let l ← storeL r.2 x.2; return (r.1, l))
    (fun D x => do let r ← T.close q.fx D x.1; let l ← storeL r.2 x.2; return (r.1, l)) evs shut

/-- The cell `c` of a large crossing after its life. -/
def largeCell (T : Tools) (A A' : Maker) (c : Bool × Plot) (evs : List (ℕ × Ev)) (shut : Option ℕ) : Cell T A A' :=
  if c.1 then .inl (.inr (lifeL ((T.high A).birth c.2) ((T.high A).event c.2.fx) ((T.high A).close c.2.fx) evs shut).val)
  else .inr (.inr (lifeL ((T.low A').birth c.2) ((T.low A').event c.2.fx) ((T.low A').close c.2.fx) evs shut).val)

/-- The events of a list that the box `b` sees. -/
def heard (b : Box) (evs : List (ℕ × Ev)) : List (ℕ × Ev) := evs.filter fun v => decide (b.Sees v.2.c.2)

/-- All terms of the region `P`, born at `u`: their boxes, and their states after the events `evs`. -/
def cellList (T : Tools) (A A' : Maker) (fx : Fix) (P : Plan) (u : ℕ) (evs : List (ℕ × Ev)) (shut : Option ℕ) : List (Box × Cell T A A') :=
  if P.dom.Small then ((T.small.build (plotOf fx P u)).val.2.map Prod.fst).zip ((smallLife T.small (plotOf fx P u) evs shut).val.2.map smallCell)
  else (plotsOf T fx P u).map fun c => (c.2.dom, largeCell T A A' c (heard c.2.dom evs) shut)

def triOf (T : Tools) (fx : Fix) (P : Plan) (u : ℕ) (evs : List (ℕ × Ev)) (shut : Option ℕ) : Option T.small.St :=
  if P.dom.Small then some (smallLife T.small (plotOf fx P u) evs shut).val.1 else none

theorem runT_ind {σ : Type} {f : ℕ → Ev → σ → Steps σ} (Q : σ → Prop) (h : ∀ D e x, Q x → Q (f D e x).val) : ∀ (L : List (ℕ × Ev)) (x : σ), Q x → Q (runT f L x).val
  | [], _, hx => hx
  | v :: L, x, hx => runT_ind Q h L _ (h v.1 v.2 x hx)

theorem smallLife_length (T : SmallTool) (q : Plot) (evs : List (ℕ × Ev)) (shut : Option ℕ) : (smallLife T q evs shut).val.2.length = (T.build q).val.2.length := by
  have h := runT_ind (f := fun D e (x : T.St × List (T.High ⊕ T.Flat)) => do let r ← T.event q.fx D e x.1; let l ← storeL r.2 x.2; return (r.1, l))
    (fun x => x.2.length = (T.build q).val.2.length) (fun D e x hx => (storeL_length _ _).1.trans hx) evs ((T.build q).val.1, (T.build q).val.2.map Prod.snd) (List.length_map ..)
  cases shut with
  | none => exact h
  | some D => exact (storeL_length _ _).1.trans h

/-- The boxes never change. -/
theorem cellList_fst (fx : Fix) (P : Plan) (u : ℕ) (evs : List (ℕ × Ev)) (shut : Option ℕ) :
    (cellList T A A' fx P u evs shut).map Prod.fst = if P.dom.Small then (T.small.build (plotOf fx P u)).val.2.map Prod.fst else (plotsOf T fx P u).map fun c => c.2.dom := by
  unfold cellList
  split_ifs with h
  · exact List.map_fst_zip (by simp only [List.length_map, smallLife_length, le_refl])
  · rw [List.map_map]; rfl

/-! ### The table -/

/-- One generation, the events it has heard, its closing date, its searches. -/
structure Entry (T : Tools) where
  b : Base
  evs : List (ℕ × Ev)
  shut : Option ℕ
  names : Option T.name.St

def Entry.list (fx : Fix) (E : Entry T) (A A' : Maker) : List (Box × Cell T A A') := cellList T A A' fx E.b.P E.b.D E.evs E.shut
def Entry.rec_ (fx : Fix) (E : Entry T) : GenRec T := ⟨E.b, triOf T fx E.b.P E.b.D E.evs E.shut, E.names⟩

/-- **The state `s` is the table `H`.** -/
structure Inv (fx : Fix) (s : GroupSt T A A') (H : ℕ → Option (Entry T)) : Prop where
  nums : s.fx = fx
  gens : ∀ i : ℕ, s.gens[i]? = (H i).map (Entry.rec_ fx)
  ok : ∀ i E, H i = some E → (E.b.g.name = i ∧ E.b.g.dom = E.b.P.dom) ∧ (E.b.g.terms = ((E.list fx A A').map Prod.fst).mapIdx fun j c => (⟨E.b.o + j, c⟩ : Term)) ∧ (E.list fx A A').length = E.b.m ∧ E.b.o + E.b.m ≤ s.cells.size
  cells : ∀ i E, H i = some E → ∀ j < E.b.m, s.cells[E.b.o + j]? = (E.list fx A A')[j]?.map Prod.snd
  apart : ∀ i i' E E', i < i' → H i = some E → H i' = some E' → E.b.o + E.b.m ≤ E'.b.o

variable {fx : Fix} {s s' : GroupSt T A A'} {H : ℕ → Option (Entry T)} {i : ℕ} {E E' : Entry T}

theorem Entry.list_fst (hb : E'.b = E.b) : (E'.list fx A A').map Prod.fst = (E.list fx A A').map Prod.fst := by
  unfold Entry.list; rw [cellList_fst, cellList_fst, hb]

/-- One entry changes, and only its cells. -/
theorem Inv.set (h : Inv fx s H) (hE : H i = some E) (hb : E'.b = E.b) (h1 : s'.fx = fx) (h2 : ∀ j : ℕ, s'.gens[j]? = if j = i then some (E'.rec_ fx) else s.gens[j]?) (h3 : s'.cells.size = s.cells.size)
    (h4 : ∀ j < E.b.m, s'.cells[E.b.o + j]? = (E'.list fx A A')[j]?.map Prod.snd) (h5 : ∀ j : ℕ, (j < E.b.o ∨ E.b.o + E.b.m ≤ j) → s'.cells[j]? = s.cells[j]?) : Inv fx s' (Function.update H i (some E')) := by
  have g : ∀ j F, Function.update H i (some E') j = some F → (j = i ∧ F = E') ∨ (j ≠ i ∧ H j = some F) := fun j F hF => by
    by_cases hj : j = i
    · subst hj; rw [Function.update_self] at hF; exact .inl ⟨rfl, (Option.some.inj hF).symm⟩
    · rw [Function.update_of_ne hj] at hF; exact .inr ⟨hj, hF⟩
  have ap : ∀ j F, j ≠ i → H j = some F → ∀ x < F.b.m, F.b.o + x < E.b.o ∨ E.b.o + E.b.m ≤ F.b.o + x := fun j F hj hF x hx => by
    rcases Nat.lt_or_gt_of_ne hj with hl | hl
    · have := h.apart j i F E hl hF hE; omega
    · have := h.apart i j E F hl hE hF; omega
  refine ⟨h1, fun j => ?_, fun j F hF => ?_, fun j F hF x hx => ?_, fun j j' F F' hj hF hF' => ?_⟩
  · rw [h2 j]
    by_cases hj : j = i
    · subst hj; rw [if_pos rfl, Function.update_self]; rfl
    · rw [if_neg hj, Function.update_of_ne hj]; exact h.gens j
  · rcases g j F hF with ⟨rfl, rfl⟩ | ⟨hj, hF⟩
    · obtain ⟨a1, a2, a3, a4⟩ := h.ok _ E hE
      have e := Entry.list_fst (fx := fx) (A := A) (A' := A') hb
      refine ⟨by rw [hb]; exact a1, by rw [e, hb]; exact a2, ?_, by rw [hb, h3]; exact a4⟩
      rw [hb, ← a3, ← List.length_map (f := Prod.fst), e, List.length_map]
    · rw [h3]; exact h.ok j F hF
  · rcases g j F hF with ⟨rfl, rfl⟩ | ⟨hj, hF⟩
    · rw [hb] at hx ⊢; exact h4 x hx
    · rw [h5 _ (ap j F hj hF x hx)]; exact h.cells j F hF x hx
  · rcases g j F hF with ⟨p, q⟩ | ⟨-, p⟩ <;> rcases g j' F' hF' with ⟨p', q'⟩ | ⟨-, p'⟩
    · omega
    · rw [q, hb]; exact h.apart i j' E F' (p ▸ hj) hE p'
    · rw [q', hb]; exact h.apart j i F E (p' ▸ hj) p hE
    · exact h.apart j j' F F' hj p p'

/-- The parts of the state that are not in the table. -/
theorem Inv.other (h : Inv fx s H) (h1 : s'.fx = s.fx) (h2 : s'.gens = s.gens) (h3 : s'.cells = s.cells) : Inv fx s' H :=
  ⟨h1.trans h.nums, by rw [h2]; exact h.gens, by rw [h3]; exact h.ok, by rw [h3]; exact h.cells, h.apart⟩

theorem Inv.get (h : Inv fx s H) (hE : H i = some E) : s.gens[i]? = some (E.rec_ fx) ∧ i < s.gens.size := by
  have e : s.gens[i]? = some (E.rec_ fx) := by rw [h.gens i, hE]; rfl
  exact ⟨e, (Array.getElem?_eq_some_iff.1 e).1⟩

theorem Inv.fresh (h : Inv fx s H) (hi : s.gens.size ≤ i) : H i = none := by
  have := h.gens i
  rw [Array.getElem?_eq_none hi] at this
  exact Option.map_eq_none_iff.1 this.symm

theorem set_get {α : Type} (a : Array α) {i : ℕ} (hi : i < a.size) (x : α) (j : ℕ) : (a.setIfInBounds i x)[j]? = if j = i then some x else a[j]? := by
  rw [Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h; rw [if_pos rfl, if_pos rfl, if_pos hi]
  · rw [if_neg h, if_neg (Ne.symm h)]

/-! ### The searches -/

theorem Inv.names (h : Inv fx s H) (hE : H i = some E) (n : Option T.name.St) : Inv fx { s with gens := s.gens.setIfInBounds i { E.rec_ fx with names := n } } (Function.update H i (some { E with names := n })) :=
  h.set hE rfl h.nums (fun j => set_get _ (h.get hE).2 _ j) rfl (h.cells i E hE) fun _ _ => rfl

/-! ### A small triangle -/

theorem Inv.small (h : Inv fx s H) (hE : H i = some E) (hs : E.b.P.dom.Small) (hb : E'.b = E.b) (hn : E'.names = E.names) (x : T.small.St × List (ℕ × (T.small.High ⊕ T.small.Flat)))
    (hx : (smallLife T.small (plotOf fx E.b.P E.b.D) E'.evs E'.shut).val = (x.1, (storeL x.2 (smallLife T.small (plotOf fx E.b.P E.b.D) E.evs E.shut).val.2).val)) :
    Inv fx { s with gens := s.gens.setIfInBounds i ⟨E.b, some x.1, E.names⟩, cells := (storeT E.b.o E.b.m x.2 s.cells).val } (Function.update H i (some E')) := by
  obtain ⟨a1, a2, a3, a4⟩ := h.ok i E hE
  set q := plotOf fx E.b.P E.b.D with hq
  set l := (smallLife T.small q E.evs E.shut).val.2 with hl
  have li : ∀ F : Entry T, F.b = E.b → F.list fx A A' = ((T.small.build q).val.2.map Prod.fst).zip ((smallLife T.small q F.evs F.shut).val.2.map smallCell) := fun F hF => by
    unfold Entry.list cellList; rw [hF, if_pos hs]
  have lb : (T.small.build q).val.2.length = E.b.m := by
    rw [← a3, li E rfl, List.length_zip, List.length_map, List.length_map, smallLife_length, min_self]
  have get : ∀ F : Entry T, F.b = E.b → ∀ j < E.b.m, (F.list fx A A')[j]?.map Prod.snd = (smallLife T.small q F.evs F.shut).val.2[j]?.map smallCell := fun F hF j hj => by
    have e1 : j < (smallLife T.small q F.evs F.shut).val.2.length := by rw [smallLife_length, lb]; exact hj
    have e2 : j < (T.small.build q).val.2.length := by rw [lb]; exact hj
    rw [li F hF, List.getElem?_eq_getElem (by simp only [List.length_zip, List.length_map]; omega), List.getElem?_eq_getElem e1]
    simp only [List.getElem_zip, List.getElem_map, Option.map_some]
  obtain ⟨⟨b1, b2, b3⟩, -⟩ := storeT_spec (T := T) (A := A) (A' := A') E.b.o E.b.m x.2 s.cells l (by rw [hl, smallLife_length, lb]) a4 fun j hj => by
    rw [h.cells i E hE j hj]; exact get E rfl j hj
  refine h.set hE hb h.nums (fun j => (set_get _ (h.get hE).2 _ j).trans ?_) b1 (fun j hj => ?_) b3
  · have e : E'.rec_ fx = ⟨E.b, some x.1, E.names⟩ := by
      unfold Entry.rec_ triOf; rw [hb, hn, if_pos hs, ← hq, hx]
    rw [e]
  · rw [get E' hb j hj, hx]; exact b2 j hj

end RangeLIS.Curve.Ind.Comp
