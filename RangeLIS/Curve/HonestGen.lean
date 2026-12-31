import RangeLIS.Curve.CLoops

/-!
# D6, every step is in an account: one generation in the state

**Paper:** `lem:setup`.

`Kept`: the cells of one generation in the arrays of the group are the ends of their lives (`triL` a small triangle, `cellL` one large cell; each hears the events of its own span).  `gcost`: what these lives have cost.

| program | here |
|---|---|
| `genEventT` at a generation that sees the event | `genEvent`: the lives get one more event; the cost is at most 4 times what the lives now cost more, and the loop over the terms |
| `genCloseT` | `genClose`: at most 4 times the lives with their closing |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp.Honest

open Steps
open RangeLIS.PaperText.Below (Ev bits)
open WaveLIS (Point)

variable {T : Tools} {A A' : Maker}

/-! ### Sums over lists -/

theorem mapIdx_sum_le {γ : Type} (a b : γ → ℕ) : ∀ (cs : List γ) (t : ℕ → γ → ℕ), (∀ i c, cs[i]? = some c → t i c + a c ≤ b c) → (cs.mapIdx t).sum + (cs.map a).sum ≤ (cs.map b).sum
  | [], _, _ => by simp
  | c :: cs, t, h => by
    have h0 := h 0 c rfl
    have h1 := mapIdx_sum_le a b cs (fun i => t (i + 1)) fun i c' hc => h (i + 1) c' (by simpa using hc)
    rw [List.mapIdx_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    omega

theorem filter_sum {γ : Type} (p : γ → Bool) (f : γ → ℕ) : ∀ L : List γ, ((L.filter p).map f).sum + 2 * (L.filter p).length = (L.map fun x => if p x then f x + 2 else 0).sum
  | [] => rfl
  | x :: L => by
    have h := filter_sum p f L
    rw [List.map_cons, List.sum_cons, ← h]
    by_cases hx : p x = true
    · rw [List.filter_cons_of_pos hx, List.map_cons, List.sum_cons, List.length_cons]; simp only [hx, if_true]; omega
    · rw [List.filter_cons_of_neg hx]; simp only [hx]; simp

/-! ### The lives of one generation -/

/-- The plot of a region. -/
abbrev plot (fx : Fix) (b : Base) : Plot := ⟨fx, b.P.dom, b.P.p, b.D, b.P.pts⟩

/-- A small triangle after the events `evs`. -/
def triL (T : Tools) (q : Plot) (evs : List (ℕ × Ev)) (shut : Option ℕ) : Steps (T.small.St × List (T.small.High ⊕ T.small.Flat)) :=
  lifeL (do let r ← T.small.build q; return (r.1, r.2.map Prod.snd))
    (fun D e x => do let r ← T.small.event q.fx D e x.1; let l ← storeL r.2 x.2; return (r.1, l))
    (fun D x => do let r ← T.small.close q.fx D x.1; let l ← storeL r.2 x.2; return (r.1, l)) evs shut

/-- The events of a list that a box sees. -/
abbrev seenBy (b : Box) (evs : List (ℕ × Ev)) : List (ℕ × Ev) := evs.filter fun v => decide (b.Sees v.2.c.2)

/-- One cell `c` of a large crossing after the events `evs` of its generation: it hears those of its span. -/
def cellL (T : Tools) (A A' : Maker) (fx : Fix) (b : Base) (evs : List (ℕ × Ev)) (shut : Option ℕ) (c : Box × Bool × List Point) : Steps (Cell T A A') :=
  let q : Plot := ⟨fx, c.1, b.P.p, b.D, c.2.2⟩
  if c.2.1 then (do let x ← lifeL ((T.high A).birth q) ((T.high A).event fx) ((T.high A).close fx) (seenBy c.1 evs) shut; return .inl (.inr x))
  else (do let x ← lifeL ((T.low A').birth q) ((T.low A').event fx) ((T.low A').close fx) (seenBy c.1 evs) shut; return .inr (.inr x))

abbrev cutOf (T : Tools) (fx : Fix) (b : Base) : List (Box × Bool × List Point) := (T.cut (plot fx b)).val

/-- The boxes of the terms. -/
def boxes (T : Tools) (fx : Fix) (b : Base) : List Box := if b.P.dom.Small then (T.small.build (plot fx b)).val.2.map Prod.fst else (cutOf T fx b).map Prod.fst

/-- What `bearT` writes down of a generation. -/
structure BaseOk (T : Tools) (fx : Fix) (b : Base) : Prop where
  dom : b.g.dom = b.P.dom
  len : b.m = (boxes T fx b).length
  terms : b.g.terms = (boxes T fx b).mapIdx fun i X => (⟨b.o + i, X⟩ : Term)

/-- What the lives of the terms of a generation have cost. -/
def gcost (T : Tools) (A A' : Maker) (fx : Fix) (b : Base) (evs : List (ℕ × Ev)) (shut : Option ℕ) : ℕ :=
  if b.P.dom.Small then (triL T (plot fx b) evs shut).cost else ((cutOf T fx b).map fun c => (cellL T A A' fx b evs shut c).cost).sum

/-- The arrays have the ends of these lives. -/
structure Kept (fx : Fix) (C : Array (Cell T A A')) (x : GenRec T) (evs : List (ℕ × Ev)) (shut : Option ℕ) : Prop where
  room : x.b.o + x.b.m ≤ C.size
  small : x.b.P.dom.Small → let t := (triL T (plot fx x.b) evs shut).val
    (x.tri = some t.1 ∧ t.2.length = x.b.m) ∧ ∀ i < x.b.m, C[x.b.o + i]? = t.2[i]?.map smallCell
  large : ¬ x.b.P.dom.Small → x.tri = none ∧ ∀ i c, (cutOf T fx x.b)[i]? = some c → C[x.b.o + i]? = some (cellL T A A' fx x.b evs shut c).val

theorem Kept.congr {fx : Fix} {C C' : Array (Cell T A A')} {x x' : GenRec T} {evs : List (ℕ × Ev)} {shut : Option ℕ} (h : Kept fx C x evs shut) (hb : x'.b = x.b) (ht : x'.tri = x.tri) (hs : C.size ≤ C'.size)
    (hC : ∀ j, x.b.o ≤ j → j < x.b.o + x.b.m → C'[j]? = C[j]?) (hl : ¬ x.b.P.dom.Small → x.b.m = (cutOf T fx x.b).length) : Kept fx C' x' evs shut := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [← hb, ← ht] at h2 h3
  refine ⟨by rw [hb]; omega, fun a => ⟨(h2 a).1, fun i hi => ?_⟩, fun a => ⟨(h3 a).1, fun i c hc => ?_⟩⟩
  · rw [← (h2 a).2 i hi]; exact hC _ (by rw [hb]; omega) (by rw [hb] at hi ⊢; omega)
  · rw [← (h3 a).2 i c hc]
    have := (List.getElem?_eq_some_iff.1 hc).1
    rw [hb] at a this
    exact hC _ (by rw [hb]; omega) (by rw [hb, hl a]; omega)

/-! ### The state before and after a program for one generation -/

/-- Only the generation number `i` and its cells have changed. -/
structure Turn (s s' : GroupSt T A A') (i : ℕ) (x x' : GenRec T) : Prop where
  rest : s'.fx = s.fx ∧ s'.clock = s.clock ∧ s'.logs = s.logs ∧ s'.fam = s.fam ∧ s'.opens = s.opens
  size : s'.gens.size = s.gens.size ∧ s'.cells.size = s.cells.size
  others : ∀ j, j ≠ i → s'.gens[j]? = s.gens[j]?
  this : s'.gens[i]? = some x'
  base : x'.b = x.b ∧ x'.names = x.names
  out : ∀ j, (j < x.b.o ∨ x.b.o + x.b.m ≤ j) → s'.cells[j]? = s.cells[j]?

theorem set_this {α : Type} {G : Array α} {i : ℕ} {x : α} (h : G[i]? = some x) (y : α) : (G.setIfInBounds i y).size = G.size ∧ (∀ j, j ≠ i → (G.setIfInBounds i y)[j]? = G[j]?) ∧ (G.setIfInBounds i y)[i]? = some y := by
  have hi : i < G.size := (Array.getElem?_eq_some_iff.1 h).1
  exact ⟨by simp, fun j hj => by simp [Array.getElem?_setIfInBounds, Ne.symm hj], by simp [hi]⟩

variable {s : GroupSt T A A'} {x : GenRec T} {evs : List (ℕ × Ev)}

/-! ### A small triangle -/

theorem triL_event (q : Plot) (e : ℕ × Ev) : let t := (triL T q evs none).val; let r := T.small.event q.fx e.1 e.2 t.1
    (triL T q (evs ++ [e]) none).val = (r.val.1, (storeL r.val.2 t.2).val) ∧ (triL T q (evs ++ [e]) none).cost = (triL T q evs none).cost + r.cost + r.val.2.length + 2 := by
  have h := lifeL_event (birth := (do let r ← T.small.build q; return (r.1, r.2.map Prod.snd)))
    (f := fun D e x => do let r ← T.small.event q.fx D e x.1; let l ← storeL r.2 x.2; return (r.1, l))
    (close := fun D x => do let r ← T.small.close q.fx D x.1; let l ← storeL r.2 x.2; return (r.1, l)) evs e
  refine ⟨h.1, h.2.trans ?_⟩
  simp only [cost_bind, cost_pure, (storeL_length _ _).2]
  unfold triL; omega

theorem triL_close (q : Plot) (D : ℕ) : let t := (triL T q evs none).val; let r := T.small.close q.fx D t.1
    (triL T q evs (some D)).val = (r.val.1, (storeL r.val.2 t.2).val) ∧ (triL T q evs (some D)).cost = (triL T q evs none).cost + r.cost + r.val.2.length + 1 := by
  have h := lifeL_close (birth := (do let r ← T.small.build q; return (r.1, r.2.map Prod.snd)))
    (f := fun D e x => do let r ← T.small.event q.fx D e x.1; let l ← storeL r.2 x.2; return (r.1, l))
    (close := fun D x => do let r ← T.small.close q.fx D x.1; let l ← storeL r.2 x.2; return (r.1, l)) evs D
  refine ⟨h.1, h.2.trans ?_⟩
  simp only [cost_bind, cost_pure, (storeL_length _ _).2]
  unfold triL; omega

theorem runT_pos {σ : Type} (f : ℕ → Ev → σ → Steps σ) : ∀ (L : List (ℕ × Ev)) (y : σ), 1 ≤ (runT f L y).cost
  | [], _ => le_rfl
  | v :: L, y => by simp only [runT, cost_bind, cost_tick]; omega

theorem lifeL_pos {σ : Type} (birth : Steps σ) (f : ℕ → Ev → σ → Steps σ) (close : ℕ → σ → Steps σ) (E : List (ℕ × Ev)) (shut : Option ℕ) : 1 ≤ (lifeL birth f close E shut).cost := by
  have h := runT_pos f E birth.val
  unfold lifeL; simp only [cost_bind]; omega

/-- The common part of an event and of the closing: a program `f` at the triangle, then its changed terms back. -/
theorem small_turn (hx : s.gens[x.b.g.name]? = some x) (hS : x.b.P.dom.Small) {shut : Option ℕ} (hk : Kept s.fx s.cells x evs none) {evs' : List (ℕ × Ev)} (r : Steps (T.small.St × List (ℕ × (T.small.High ⊕ T.small.Flat))))
    (hr : (triL T (plot s.fx x.b) evs' shut).val = (r.val.1, (storeL r.val.2 (triL T (plot s.fx x.b) evs none).val.2).val)) :
    let p : Steps (GroupSt T A A') := do
      let r ← r; let C ← storeT x.b.o x.b.m r.2 s.cells; let G ← writeA s.gens x.b.g.name ⟨x.b, some r.1, x.names⟩; return { s with gens := G, cells := C }
    ∃ x', Turn s p.val x.b.g.name x x' ∧ Kept s.fx p.val.cells x' evs' shut ∧ p.cost ≤ r.cost + 2 * r.val.2.length + 2 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hk.small hS
  obtain ⟨⟨c1, c2, c3⟩, c4⟩ := storeT_spec (A := A) (A' := A') x.b.o x.b.m r.val.2 s.cells _ h2 hk.room h3
  obtain ⟨g1, g2, g3⟩ := set_this hx ⟨x.b, some r.val.1, x.names⟩
  refine ⟨⟨x.b, some r.val.1, x.names⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨g1, c1⟩, g2, g3, ⟨rfl, rfl⟩, c3⟩, ⟨?_, fun _ => ?_, fun a => absurd hS a⟩, ?_⟩
  · show x.b.o + x.b.m ≤ (storeT x.b.o x.b.m r.val.2 s.cells).val.size
    rw [c1]; exact hk.room
  · show ((some r.val.1 = some (triL T (plot s.fx x.b) evs' shut).val.1 ∧ _) ∧ ∀ i < x.b.m, (storeT x.b.o x.b.m r.val.2 s.cells).val[x.b.o + i]? = _)
    rw [hr]
    exact ⟨⟨rfl, (storeL_length _ _).1.trans h2⟩, c2⟩
  · simp only [cost_bind, cost_pure, cost_writeA]; omega

/-! ### A large crossing -/

theorem BaseOk.cut {fx : Fix} {b : Base} (h : BaseOk T fx b) (hS : ¬ b.P.dom.Small) : b.m = (cutOf T fx b).length ∧ b.g.terms = (cutOf T fx b).mapIdx fun i c => (⟨b.o + i, c.1⟩ : Term) := by
  have h1 := h.len; have h2 := h.terms
  unfold boxes at h1 h2; rw [if_neg hS] at h1 h2
  refine ⟨by rw [h1, List.length_map], h2.trans (List.ext_getElem (by simp) fun i _ _ => by simp)⟩

theorem BaseOk.names {fx : Fix} {b : Base} (h : BaseOk T fx b) : b.g.terms.map Term.name = List.range' b.o b.m ∧ b.g.terms.length = b.m := by
  have e : b.g.terms.length = b.m := by rw [h.terms, h.len]; simp
  refine ⟨List.ext_getElem (by simp [e]) fun i h1 _ => ?_, e⟩
  simp [h.terms]

theorem cellL_event {fx : Fix} {b : Base} (D : ℕ) (v : Ev) (c : Box × Bool × List Point) : let y := cellL T A A' fx b evs none c; let y' := cellL T A A' fx b (evs ++ [(D, v)]) none c
    if c.1.Sees v.c.2 then y'.val = (onCell ((T.high A).event fx D v) ((T.low A').event fx D v) y.val).val ∧ y'.cost = y.cost + (onCell ((T.high A).event fx D v) ((T.low A').event fx D v) y.val).cost + 1 else y' = y := by
  intro y y'
  by_cases hc : c.1.Sees v.c.2
  · have e : seenBy c.1 (evs ++ [(D, v)]) = seenBy c.1 evs ++ [(D, v)] := by simp [seenBy, List.filter_append, hc]
    rw [if_pos hc]
    show (cellL T A A' fx b (evs ++ [(D, v)]) none c).val = (onCell ((T.high A).event fx D v) ((T.low A').event fx D v) (cellL T A A' fx b evs none c).val).val ∧ (cellL T A A' fx b (evs ++ [(D, v)]) none c).cost = (cellL T A A' fx b evs none c).cost + (onCell ((T.high A).event fx D v) ((T.low A').event fx D v) (cellL T A A' fx b evs none c).val).cost + 1
    unfold cellL; rw [e]
    by_cases hh : c.2.1 = true
    · simp only [hh, if_true]
      have h := lifeL_event (birth := (T.high A).birth ⟨fx, c.1, b.P.p, b.D, c.2.2⟩) (f := (T.high A).event fx) (close := (T.high A).close fx) (seenBy c.1 evs) (D, v)
      simp only [val_bind, val_pure, cost_bind, cost_pure, onCell] at h ⊢
      exact ⟨congrArg (fun z => Sum.inl (Sum.inr z)) h.1, by rw [h.2]; omega⟩
    · simp only [hh]
      have h := lifeL_event (birth := (T.low A').birth ⟨fx, c.1, b.P.p, b.D, c.2.2⟩) (f := (T.low A').event fx) (close := (T.low A').close fx) (seenBy c.1 evs) (D, v)
      simp only [val_bind, val_pure, cost_bind, cost_pure, onCell, Bool.false_eq_true, if_false] at h ⊢
      exact ⟨congrArg (fun z => Sum.inr (Sum.inr z)) h.1, by rw [h.2]; omega⟩
  · have e : seenBy c.1 (evs ++ [(D, v)]) = seenBy c.1 evs := by simp [seenBy, List.filter_append, hc]
    rw [if_neg hc]
    show cellL T A A' fx b (evs ++ [(D, v)]) none c = cellL T A A' fx b evs none c
    unfold cellL; rw [e]

theorem cellL_close {fx : Fix} {b : Base} (D : ℕ) (c : Box × Bool × List Point) : let y := cellL T A A' fx b evs none c; let y' := cellL T A A' fx b evs (some D) c
    let o := onCell ((T.high A).close fx D) ((T.low A').close fx D) y.val
    y'.val = o.val ∧ y.cost + o.cost = y'.cost := by
  show (cellL T A A' fx b evs (some D) c).val = (onCell _ _ (cellL T A A' fx b evs none c).val).val ∧ (cellL T A A' fx b evs none c).cost + (onCell _ _ (cellL T A A' fx b evs none c).val).cost = (cellL T A A' fx b evs (some D) c).cost
  unfold cellL
  by_cases hh : c.2.1 = true
  · simp only [hh, if_true]
    have h := lifeL_close (birth := (T.high A).birth ⟨fx, c.1, b.P.p, b.D, c.2.2⟩) (f := (T.high A).event fx) (close := (T.high A).close fx) (seenBy c.1 evs) D
    have h' := lifeL_pos ((T.high A).birth ⟨fx, c.1, b.P.p, b.D, c.2.2⟩) ((T.high A).event fx) ((T.high A).close fx) (seenBy c.1 evs) none
    simp only [val_bind, val_pure, cost_bind, cost_pure, onCell] at h ⊢
    exact ⟨by rw [h.1], by rw [h.2]; omega⟩
  · simp only [hh]
    have h := lifeL_close (birth := (T.low A').birth ⟨fx, c.1, b.P.p, b.D, c.2.2⟩) (f := (T.low A').event fx) (close := (T.low A').close fx) (seenBy c.1 evs) D
    have h' := lifeL_pos ((T.low A').birth ⟨fx, c.1, b.P.p, b.D, c.2.2⟩) ((T.low A').event fx) ((T.low A').close fx) (seenBy c.1 evs) none
    simp only [val_bind, val_pure, cost_bind, cost_pure, onCell, Bool.false_eq_true, if_false] at h ⊢
    exact ⟨by rw [h.1], by rw [h.2]; omega⟩

end RangeLIS.Curve.Ind.Comp.Honest
