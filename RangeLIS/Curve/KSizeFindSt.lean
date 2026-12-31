import RangeLIS.Curve.KSizeFindItem

/-!
# The size of the stored numbers, searches 10: one generation (`St`)

**Paper:** `sec:formal`, "The size of the numbers".

`StIn`: the family and all terms of one generation at the key `b`; `start_in`, `move_in`, `set_in`: the three programs, next to `start_spec`, `move_spec`, `set_spec`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps WaveLIS
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Fam Lent TermKit Desk₀ unitsOf)
open RangeLIS.BelowHalf.Store (Table TableGood)
open RangeLIS.Curve.Quest

variable {B : Lab} {g : Gen} {P : DynLIS.CubeOuter.Price} {x : Desk₀} {T H Z G : ℤ} {t b₀ U π a b D : ℕ} {real : Bool} {s : St} {v : Ev}

/-- **The numbers of the searches of one generation** at the key `b`. -/
structure StIn (T H Z G : ℤ) (t b₀ b : ℕ) (s : St) : Prop where
  fam : s.π ≤ t
  item : ∀ (j : ℕ) (it : Item), s.a[j]? = some it → ItemIn T H Z G t b₀ b it

theorem StIn.wait (h : StIn T H Z G t b₀ b s) (hG : 0 ≤ G) {b' : ℕ} (hb : b ≤ b') : StIn T H Z G t b₀ b' s := ⟨h.fam, fun j it e => (h.item j it e).wait hG hb⟩

/-- **A birth**, or the first family. -/
theorem start_in {P₁ : DynLIS.CubeOuter.Price} (h₁ : ClipBirthGood P₁) (hB : B.Ok g P) (hD : B.Desk g x B.u) (hL : B.Lends x π) {e : ℕ} (hN : B.N = 2 * x.fx.sd.n ^ e + 2) (hS : Space T H Z G t b₀ U B g) (hb : x.kit.b ≤ b₀) (hπ : π ≤ t) : StIn T H Z G t b₀ (keyOf π B.u) (startT x e real π g B.u).val := by
  obtain ⟨p1, -⟩ := Lab.powerT_spec x.fx.sd.n e
  have e1 : (startT x e real π g B.u).val = ⟨real, π, headOf g, (g.terms.map fun C => (itemT x real π B.u B.N C).val).toArray⟩ := by simp only [startT, val_bind, val_pure, p1, val_traverseL, val_toArrayL, ← hN]
  rw [e1]
  refine ⟨hπ, fun j it h => ?_⟩
  simp only [List.getElem?_toArray, List.getElem?_map] at h
  obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.1 h
  exact itemStart_in h₁ hB hD (List.mem_of_getElem? hC) hL hS hb

/-- An entry after `itemsT` is an old one, or that of a term of the list. -/
theorem items_from {f : Term → Item → Steps Item} {o : ℕ} {L : List Term} {A : Array Item} (pw : L.Pairwise fun C C' => C.name - o ≠ C'.name - o) {j : ℕ} {it : Item} (h : (itemsT f o L A).val[j]? = some it) :
    A[j]? = some it ∨ ∃ C ∈ L, ∃ it', C.name - o = j ∧ A[j]? = some it' ∧ it = (f C it').val := by
  obtain ⟨i1, i2, i3, -⟩ := itemsT_spec f o L A pw
  by_cases c : ∃ C ∈ L, C.name - o = j
  · obtain ⟨C, hC, rfl⟩ := c
    have lt : C.name - o < A.size := by rw [← i1]; exact (Array.getElem?_eq_some_iff.1 h).1
    have e := Array.getElem?_eq_getElem lt
    exact Or.inr ⟨C, hC, _, rfl, e, Option.some.inj (h.symm.trans (i2 C _ hC e))⟩
  · exact Or.inl ((i3 j fun C hC e => c ⟨C, hC, e⟩).symm.trans h)

/-- The entry of a term. -/
theorem item_at (row : ∃ o, g.terms.map Term.name = List.range' o g.terms.length) (h : B.StIs g real a b s) {C : Term} (hC : C ∈ g.terms) {it : Item} (e : s.a[C.name - s.o]? = some it) : B.ItemIs real s.π a b C it := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hC
  have pl : C.name - s.o = i := by rw [h.o, name_place row hi]; omega
  obtain ⟨it', k1, k2⟩ := h.item i C hi
  rw [pl, k1] at e
  exact Option.some.inj e ▸ k2

theorem apart (row : ∃ o, g.terms.map Term.name = List.range' o g.terms.length) (h : s.o = headOf g) {L : List Term} (hn : L.Nodup) (hs : ∀ C ∈ L, C ∈ g.terms) : L.Pairwise fun C C' => C.name - s.o ≠ C'.name - s.o :=
  hn.imp_of_mem fun h1 h2 ne e => ne (Lab.place_ne row (hs _ h1) (hs _ h2) (by rw [h] at e; exact e))

/-- **An event that the generation sees.** -/
theorem move_in (hB : B.Ok g P) (hD : B.Desk g x D) (hDE : D ≤ B.L) (row : ∃ o, g.terms.map Term.name = List.range' o g.terms.length) (h : B.StIs g true a b s) (hL : B.Lends x s.π) (ht : ∀ C ∈ g.terms, B.hi C = true → C.dom.Sees v.c.2 → Turns x.kit C (B.tale C) (B.ev C) B.K D)
    (hb : b < 2 * D ∧ B.u ≤ a / 2 ∧ a ≤ b) (hf : Finds x g B.K) (no : ∀ C ∈ g.terms, ∀ v, b / 2 ≤ v → v + 1 < D → B.ev C v = 0) (hS : Space T H Z G t b₀ U B g) (hi : StIn T H Z G t b₀ b s) : StIn T H Z G t b₀ (2 * D) (moveT x g D v s).val := by
  have sp := hB.span
  obtain ⟨f1, -, -⟩ := hf v.c.2
  have e1 : (moveT x g D v s).val = { s with a := (itemsT (moveItemT x s.π D) s.o (g.terms.filter fun C => decide (C.dom.Sees v.c.2)) s.a).val } := by simp only [moveT, val_bind, h.real, if_true, f1, val_pure]
  rw [e1]
  refine ⟨hi.fam, fun j it hj => ?_⟩
  have pw := apart row h.o ((Lab.terms_nodup row).filter fun C => decide (C.dom.Sees v.c.2)) fun C hC => (List.mem_filter.1 hC).1
  rcases items_from pw hj with k | ⟨C, hC, it', k1, k2, rfl⟩
  · exact (hi.item j it k).wait hS.tags hb.1.le
  · obtain ⟨mC, hs⟩ := List.mem_filter.1 hC
    have hs := of_decide_eq_true hs
    rw [← k1] at k2
    exact itemMove_in hB hD (by omega) mC hL (fun hh => ht C mC hh hs) (item_at row h mC k2) hb (Lab.calm_of hB mC (hb.2.1.trans (Nat.div_le_div_right hb.2.2)) (by omega) (no C mC)) (h.past rfl C mC) hS (hi.item _ _ k2)

/-- **A new real family**; `L`: its changes, or those that cut `g`. -/
theorem set_in {P₂ : DynLIS.CubeOuter.Price} (h₂ : TableGood Table.Is P₂) (hB : B.Ok g P) (hD : B.Desk g x D) (hDE : B.u ≤ D ∧ D ≤ B.L) (row : ∃ o, g.terms.map Term.name = List.range' o g.terms.length) (h : B.StIs g true a (2 * D) s) (hL : B.Lends x s.π) (hL' : B.Lends x D) (hper : B.per (2 * D + 1) = D)
    (hf : Finds x g B.K) (box : ∀ C ∈ g.terms, C.dom.r₂ ≤ C.dom.c₂) {L : List Shift} (hU : unitsOf L ≤ U) (hZ : 0 ≤ Z)
    (hG : ∀ C ∈ g.terms, ∀ i y, (full B.φ.n₀ B.φ.n₁ C.dom.r₁ C.dom.r₂).Feas i y → B.Φ C (2 * D + 1) i y = B.Φ C (2 * D) i y + nameLine (localOf B.φ.lo C.dom.r₁ C.dom.r₂ (named B.φ.n₀ B.φ.n₁ (cutting C.dom.r₁ C.dom.r₂ L))) i y)
    (hS : Space T H Z G t b₀ U B g) (hi : StIn T H Z G t b₀ (2 * D) s) : StIn T H Z G t b₀ (2 * D + 1) (setT x g D L s).val := by
  have sp := hB.span; have ky := hS.keys
  have lt : ∀ {C}, C ∈ g.terms → C.name - s.o < s.a.size := fun hC => by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hC
    rw [h.o, name_place row hi, h.size]
    have := (List.getElem?_eq_some_iff.1 hi).1
    omega
  obtain ⟨d1, -⟩ := dealT_spec (o := s.o) (m := s.a.size) h₂ (Lab.terms_nodup row) (fun C hC => (lt hC).le) (fun C hC C' hC' e => Lab.place_ne row hC hC' (by rw [h.o] at e; exact e)) box hf L
  have e1 : (setT x g D L s).val = { s with π := D, a := (itemsT (setItemT x s.π D s.o (dealT x g s.o s.a.size L).val.1) s.o (dealT x g s.o s.a.size L).val.2 s.a).val } := by simp only [setT, val_bind, val_pure]
  rw [e1]
  generalize (dealT x g s.o s.a.size L).val = r at *
  obtain ⟨F, t1, t2⟩ := d1.tab
  refine ⟨by show D ≤ t; omega, fun j it hj => ?_⟩
  rcases items_from (apart row h.o d1.once fun C hC => ((d1.mem C).1 hC).1) hj with k | ⟨C, hC, it', k1, k2, rfl⟩
  · exact (hi.item j it k).wait hS.tags (Nat.le_succ _)
  · have mC := ((d1.mem C).1 hC).1
    rw [← k1] at k2
    have get : (r.1.get ((C.name - s.o : ℕ) : ℤ)).val.getD [] = cutting C.dom.r₁ C.dom.r₂ L := by
      obtain ⟨⟨g1, -⟩, -⟩ := (h₂ (List Shift) s.a.size 0 (s.a.size : ℤ) (Int.natCast_nonneg _) (by omega)).2 r.1 F t1 ((C.name - s.o : ℕ) : ℤ) (Int.natCast_nonneg _) (by have := lt mC; omega)
      rw [g1, t2 C mC]
      split_ifs with k
      · exact k.symm
      · rfl
    have few : unitsOf (cutting C.dom.r₁ C.dom.r₂ L) ≤ unitsOf L := (List.Sublist.map _ List.filter_sublist).sum_le_sum fun _ _ => Nat.zero_le _
    exact itemSet_in hB hD ⟨hDE.1, by omega⟩ mC hL hL' hper (item_at row h mC k2) (h.past rfl C mC) get (few.trans hU) (hG C mC) hS hZ (hi.item _ _ k2)

end RangeLIS.Curve.Size
