import RangeLIS.Curve.UFAnswerLayer
import RangeLIS.Curve.USLab

/-!
# Reading the searches of the state

**Paper:** `lem:regions`.

* `find_item`: the item of a term, by its name.
* `read_layer`: the version of a layer as of the date `t` of the period `π`: its reference `v` is an adoption date, or the birth, with `birth ≤ v ≤ t`, and no event more than the last adoption interval since then.
* `read_flat`: the same for another term.
Prices: two logarithms.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Quest

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.Curve.Little (Log)
open RangeLIS.Curve.Ind (Fam TermKit)
open DynLIS.CubeOuter (Price)

variable {L : Lab} {g : Gen} {C : Term} {real : Bool} {a b k π γ : ℕ} {s : St} {find : ℕ → Option St} {opened : ℕ → Steps (Option (Ind.Took × Low.Versions Low.Ver))}

/-- The item of a term. -/
theorem find_item (h : L.StIs g real a b s) (row : ∃ o, g.terms.map Term.name = List.range' o g.terms.length) (hC : C ∈ g.terms) : ∃ it, s.a[C.name - s.o]? = some it ∧ L.ItemIs real s.π a b C it := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hC
  obtain ⟨it, e1, e2⟩ := h.item i C hi
  have := name_place row hi
  exact ⟨it, by rw [h.o, show C.name - headOf g = i by omega]; exact e1, e2⟩

/-- **One layer.**  `v`: the reference. -/
theorem read_layer (h : L.StIs g real a b s) (row : ∃ o, g.terms.map Term.name = List.range' o g.terms.length) (hC : C ∈ g.terms) (hh : L.hi C = true) (hu : (L.tale C).u = L.u) (hf : find g.name = some s) (hγ : γ < (L.tale C).m) (h1 : a ≤ k) (h2 : k ≤ b) :
    ∃ x : LayVer, ((bankOf find opened).layer g C γ k).val = some x ∧ ((bankOf find opened).layer g C γ k).cost ≤ 2 * Log.price.1.unit L.N 0 + 1 ∧
      x.v = (if real then (L.tale C).ref γ (k / 2) else (L.tale C).u) ∧ (∃ d, x.K.X = (L.tale C).slab L.φ γ d) ∧ (x.K.z₀ = (L.tale C).z.c₁ ∧ x.K.z₁ = (L.tale C).z.c₂) ∧
      ∃ O : Origin, x.K.Good O L.W.n L.κ' ∧ x.Is O (if real then L.Φ C k else wts L.φ L.Λ C.dom.r₁ s.π) ((L.tale C).A γ x.v) ((L.tale C).C γ x.v) := by
  obtain ⟨it, e1, e2⟩ := find_item h row hC
  unfold Lab.ItemIs at e2
  have eb : (find g.name).bind (fun s => s.a[C.name - s.o]?) = some it := by rw [hf]; exact e1
  cases real <;> simp only [hh, if_true, if_false, Bool.false_eq_true] at e2 ⊢
  · obtain ⟨Ks, rfl, e2, e3⟩ := e2
    have hs : γ < Ks.size := by omega
    obtain ⟨⟨d, hd⟩, hz, O, o1, o2, o3, o4⟩ := e3 γ _ (Array.getElem?_eq_getElem hs)
    refine ⟨⟨Ks[γ], L.u, none⟩, ?_, ?_, hu.symm, ⟨d, hd⟩, hz, O, o1, o2, ?_⟩
    · simp only [bankOf, val_bind, val_tick, eb, Array.getElem?_eq_getElem hs, val_pure, Option.map_some]
    · simp only [bankOf, cost_bind, cost_tick, val_tick, eb, cost_pure]; omega
    · rw [← hu]; exact ⟨o3, o4⟩
  · obtain ⟨cs, rfl, e2, e3⟩ := e2
    have hs : γ < cs.size := by omega
    obtain ⟨d, e4⟩ := e3 γ _ (Array.getElem?_eq_getElem hs)
    obtain ⟨O, y, l1, l2, l3, l4⟩ := e4.look h1 h2
    obtain ⟨x1, x2, x3⟩ := e4.axes
    refine ⟨⟨cs[γ].K, (L.tale C).ref γ (k / 2), some y⟩, ?_, ?_, rfl, ⟨d, x1⟩, ⟨x2, x3⟩, O, l1, l3⟩
    · simp only [bankOf, val_bind, val_tick, eb, Array.getElem?_eq_getElem hs, val_pure, l2, Option.map_some]
    · simp only [bankOf, cost_bind, cost_tick, val_tick, eb, Array.getElem?_eq_getElem hs, cost_pure]; omega

/-- **Another term.** -/
theorem read_flat (h : L.StIs g real a b s) (row : ∃ o, g.terms.map Term.name = List.range' o g.terms.length) (hC : C ∈ g.terms) (hh : L.hi C = false) (hf : find g.name = some s) (h1 : a ≤ k) (h2 : k ≤ b) :
    ∃ x : FlatVer, ((bankOf find opened).flat g C k).val = some x ∧ ((bankOf find opened).flat g C k).cost ≤ 2 * Log.price.1.unit L.N 0 + 1 ∧
      (if real then (L.flat C).Near (L.ev C) (L.A C) k x.v else x.v = (L.flat C).u) ∧ ∃ d, x.Is ((L.flat C).slab L.φ d) L.ext (if real then L.Φ C k else wts L.φ L.Λ C.dom.r₁ s.π) ((L.flat C).R x.v) L.W.n L.κ' := by
  obtain ⟨it, e1, e2⟩ := find_item h row hC
  unfold Lab.ItemIs at e2
  have eb : (find g.name).bind (fun s => s.a[C.name - s.o]?) = some it := by rw [hf]; exact e1
  cases real <;> simp only [hh, if_true, if_false, Bool.false_eq_true] at e2 ⊢
  · obtain ⟨c, d, rfl, e2⟩ := e2
    obtain ⟨x, x1, ⟨x2, x3⟩, x4⟩ := KeyLine.at_ e2 h1 h2
    exact ⟨x, by simp only [bankOf, val_bind, val_tick, eb, x1], by simp only [bankOf, cost_bind, cost_tick, val_tick, eb]; omega, x2, d, x3⟩
  · obtain ⟨c, d, rfl, -, e2, -⟩ := e2
    obtain ⟨x, x1, ⟨x2, x3⟩, x4⟩ := KeyLine.at_ e2 h1 h2
    exact ⟨x, by simp only [bankOf, val_bind, val_tick, eb, x1], by simp only [bankOf, cost_bind, cost_tick, val_tick, eb]; omega, x2, d, x3⟩

end RangeLIS.Curve.Quest
