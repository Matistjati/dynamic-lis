import RangeLIS.Curve.UFAnswerSet
import RangeLIS.Curve.UFAnswerLayer

/-!
# All terms of one date together: `View.Good` from the single terms

**Paper:** `lem:regions`.

`LayOk`: one layer is right; `LowIs`: one other term.  `wtOf c`: the allowance `c (P_C + 1 + events of (π, t])` of a term.
* `byName`: a function of the names, from a choice for every item.
* `Shown`: the view lists all terms with a given exit, and all are right.
* `Shown.stand`: the `Stand` behind it.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Quest

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Ind (Meaning Scene Kinds LogKit TermKit HighTerm FlatTerm term_range)

/-- **A choice for every item is a function of the names.** -/
theorem byName {ι β : Type} [Nonempty β] {L : List ι} {name : ι → ℕ} (inj : ∀ a ∈ L, ∀ b ∈ L, name a = name b → a = b) {R : ι → β → Prop} (h : ∀ a ∈ L, ∃ b, R a b) : ∃ f : ℕ → β, ∀ a ∈ L, R a (f (name a)) := by
  classical
  have all : ∀ ν : ℕ, ∃ b, ∀ a ∈ L, name a = ν → R a b := fun ν => by
    by_cases c : ∃ a ∈ L, name a = ν
    · obtain ⟨a, ha, rfl⟩ := c
      obtain ⟨b, hb⟩ := h a ha
      exact ⟨b, fun a' h' e => inj a ha a' h' e.symm ▸ hb⟩
    · exact ⟨Classical.arbitrary β, fun a ha e => absurd ⟨a, ha, e⟩ c⟩
  choose f hf using all
  exact ⟨f, fun a ha => hf _ a ha rfl⟩

variable {σ τ : Type} {B K D now κ m c π t : ℕ} {N : Ind.Num} {W : Ind.Truth} {I : Ind.Place} {M : Meaning} {Y : Ind.Depth} {L : LogKit} {T : TermKit} {Name : ℤ → Prop} {f : Mat} {Λ : ℤ}

/-- **One layer is right** at the date `t`, with some legs that are the true ones on the layer. -/
structure LayOk (Y : Ind.Depth) (T : TermKit) (C : Term) (γ : ℕ) (l : StandLayer) (Name : ℤ → Prop) (f : Mat) (Λ : ℤ) (t κ w m : ℕ) (Z : One.LayerS σ τ) : Prop where
  name : Z.name = T.tag C γ
  axes : Z.p₀ = l.p₀ ∧ Z.p₁ = l.p₁
  good : ∃ J : High.Legs, Z.Good C.dom Name f J κ w m ∧
    ((∀ x p, (full C.dom.r₁ C.dom.r₂ l.p₀ l.p₁).Feas x p → J.A x p = Y.A C l t x p) ∧ ∀ p j, (full l.p₀ l.p₁ C.dom.c₁ C.dom.c₂).Feas p j → J.C p j = Y.C C l t p j) ∧
    ∀ x p, C.dom.r₁ ≤ x → x < C.dom.r₂ → l.p₀ ≤ p → p ≤ l.p₁ → J.A0 x p - Λ ≤ J.A0 (x + 1) p

/-- The allowance of a term. -/
def wtOf (c : ℕ) (W : Ind.Truth) (I : Ind.Place) (M : Meaning) (π t : ℕ) (C : Term) : ℕ := c * (M.PC C + 1 + evs (I.seen W C.dom) π t)

/-- **The view lists the terms in use at the date `t` by their exits**, and every one is right. -/
structure Shown (W : Ind.Truth) (I : Ind.Place) (M : Meaning) (Y : Ind.Depth) (T : TermKit) (Name : ℤ → Prop) (f : Mat) (Λ : ℤ) (π t κ c m : ℕ) (U : One.View σ τ) (cell : Gen × Term → One.CellS σ τ) (lw : Gen × Term → One.LowS τ) : Prop where
  ends : U.d = I.d ∧ U.e = I.e
  high : ∀ j, I.d ≤ j → j ≤ I.e → (U.high j).val = (((allOf M.G (I.loc W t)).filter fun x => One.exit j x.2.dom).filter fun x => T.high x.2).map cell ∧ (U.high j).cost ≤ κ
  low : ∀ j, I.d ≤ j → j ≤ I.e → (U.low j).val = (((allOf M.G (I.loc W t)).filter fun x => One.exit j x.2.dom).filter fun x => !T.high x.2).map lw ∧ (U.low j).cost ≤ κ
  cells : ∀ x ∈ allOf M.G (I.loc W t), T.high x.2 = true → (cell x).box = x.2.dom ∧ (cell x).layers.length = (T.stand x.2).length ∧
    ∀ (γ : ℕ) (l : StandLayer), (T.stand x.2)[γ]? = some l → ∃ Z, (cell x).layers[γ]? = some Z ∧ LayOk Y T x.2 γ l Name f Λ t κ (wtOf c W I M π t x.2) m Z
  lows : ∀ x ∈ allOf M.G (I.loc W t), T.high x.2 = false → (lw x).name = x.2.name ∧ (lw x).box = x.2.dom ∧
    ∃ R : Mat, (lw x).side.Good (One.half x.2.dom) Name f R (I.score W t) κ (wtOf c W I M π t x.2) m

namespace Shown

variable {U : One.View σ τ} {cell : Gen × Term → One.CellS σ τ} {lw : Gen × Term → One.LowS τ}

/-- The high cells in use. -/
def his (G : History) (T : TermKit) (s : ℕ) : List (Gen × Term) := (allOf G s).filter fun x => T.high x.2
def los (G : History) (T : TermKit) (s : ℕ) : List (Gen × Term) := (allOf G s).filter fun x => !T.high x.2

theorem mem_his {G : History} {s : ℕ} {x : Gen × Term} : x ∈ his G T s ↔ x ∈ allOf G s ∧ T.high x.2 = true := List.mem_filter
theorem mem_los {G : History} {s : ℕ} {x : Gen × Term} : x ∈ los G T s ↔ x ∈ allOf G s ∧ T.high x.2 = false := by
  unfold los; rw [List.mem_filter, Bool.not_eq_true']

variable (H : Shown W I M Y T Name f Λ π t κ c m U cell lw) (hS : Scene B N K W I M Y L T D now K) (ht : I.D₀ ≤ t ∧ t ≤ D)
include H

theorem names {x : Gen × Term} (hx : x ∈ his M.G T (I.loc W t)) : (cell x).layers.map One.LayerS.name = (List.range (T.stand x.2).length).map (T.tag x.2) := by
  obtain ⟨m1, m2⟩ := mem_his.1 hx
  obtain ⟨-, e, h⟩ := H.cells x m1 m2
  refine List.ext_getElem? fun γ => ?_
  rw [List.getElem?_map, List.getElem?_map]
  by_cases c : γ < (T.stand x.2).length
  · obtain ⟨Z, z1, z2⟩ := h γ _ (List.getElem?_eq_getElem c)
    rw [z1, List.getElem?_range c]; exact congrArg some z2.name
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [List.length_range]; omega)]; rfl

/-- A layer of a cell is one of the state. -/
theorem layer {x : Gen × Term} (hx : x ∈ his M.G T (I.loc W t)) {Z : One.LayerS σ τ} (hZ : Z ∈ (cell x).layers) :
    ∃ γ l, (T.stand x.2)[γ]? = some l ∧ (cell x).layers[γ]? = some Z ∧ LayOk Y T x.2 γ l Name f Λ t κ (wtOf c W I M π t x.2) m Z := by
  obtain ⟨m1, m2⟩ := mem_his.1 hx
  obtain ⟨-, e, h⟩ := H.cells x m1 m2
  obtain ⟨γ, hγ⟩ := List.getElem?_of_mem hZ
  have c := (List.getElem?_eq_some_iff.1 hγ).1
  obtain ⟨Z', z1, z2⟩ := h γ _ (List.getElem?_eq_getElem (e ▸ c))
  obtain rfl := Option.some.inj (hγ.symm.trans z1)
  exact ⟨γ, _, List.getElem?_eq_getElem (e ▸ c), hγ, z2⟩

include hS ht

theorem at_high {x : Gen × Term} (hx : x ∈ his M.G T (I.loc W t)) : HighTerm N K W I M Y T D x.1 x.2 ∧ I.Serving W M.G x.1 D t ∧ x.2.dom.Proper ∧ I.d ≤ x.2.dom.r₁ ∧ x.2.dom.c₂ ≤ I.e := by
  obtain ⟨m1, m2⟩ := mem_his.1 hx
  obtain ⟨a, b⟩ := mem_allOf.1 m1
  have h := hS.terms _ (Ind.Place.loc_mono ht.1 ht.2) _ a _ b
  rw [if_pos m2] at h
  obtain ⟨e1, e2⟩ := hS.shows.ends
  exact ⟨h, hS.serving ht.1 ht.2 a, e1 ▸ e2 ▸ term_range hS.good a b⟩

/-- **The legs and the allowances as functions of the names.** -/
theorem choice (hk : Kinds K M T (I.loc W D)) : ∃ (leg : ℕ → High.Legs) (w : ℕ → ℕ) (ref : ℕ → Mat) (w' : ℕ → ℕ),
    (∀ x ∈ his M.G T (I.loc W t), ∀ (γ : ℕ) (l : StandLayer) (Z : One.LayerS σ τ), (T.stand x.2)[γ]? = some l → (cell x).layers[γ]? = some Z → w Z.name = wtOf c W I M π t x.2 ∧ Z.Good x.2.dom Name f (leg Z.name) κ (wtOf c W I M π t x.2) m ∧
      ((∀ y p, (full x.2.dom.r₁ x.2.dom.r₂ l.p₀ l.p₁).Feas y p → (leg Z.name).A y p = Y.A x.2 l t y p) ∧ ∀ p j, (full l.p₀ l.p₁ x.2.dom.c₁ x.2.dom.c₂).Feas p j → (leg Z.name).C p j = Y.C x.2 l t p j) ∧
      ∀ y p, x.2.dom.r₁ ≤ y → y < x.2.dom.r₂ → l.p₀ ≤ p → p ≤ l.p₁ → (leg Z.name).A0 y p - Λ ≤ (leg Z.name).A0 (y + 1) p) ∧
    ∀ x ∈ los M.G T (I.loc W t), w' (lw x).name = wtOf c W I M π t x.2 ∧ (lw x).side.Good (One.half x.2.dom) Name f (ref (lw x).name) (I.score W t) κ (wtOf c W I M π t x.2) m := by
  set A := his M.G T (I.loc W t) with hA
  have gens : ∀ x ∈ allOf M.G (I.loc W t), ∀ y ∈ allOf M.G (I.loc W t), x.2.name = y.2.name → x = y := fun x hx y hy e => by
    obtain ⟨a1, a2⟩ := mem_allOf.1 hx
    obtain ⟨b1, b2⟩ := mem_allOf.1 hy
    obtain ⟨p, q⟩ := hS.good.terms _ _ _ a1 _ b1 _ a2 _ b2 e
    exact Prod.ext p q
  -- the layers
  let Ls : List ((Gen × Term) × ℕ) := A.flatMap fun x => (List.range (T.stand x.2).length).map fun γ => (x, γ)
  have mem : ∀ x γ, (x, γ) ∈ Ls ↔ x ∈ A ∧ γ < (T.stand x.2).length := fun x γ => by
    simp only [Ls, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨x', hx, γ', hγ, e⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact ⟨hx, hγ⟩
    · rintro ⟨hx, hγ⟩; exact ⟨x, hx, γ, hγ, rfl⟩
  have inj : ∀ a ∈ Ls, ∀ b ∈ Ls, T.tag a.1.2 a.2 = T.tag b.1.2 b.2 → a = b := fun a ha b hb e => by
    obtain ⟨a1, -⟩ := (mem a.1 a.2).1 ha
    obtain ⟨b1, -⟩ := (mem b.1 b.2).1 hb
    have a2 := mem_allOf.1 (mem_his.1 a1).1
    have b2 := mem_allOf.1 (mem_his.1 b1).1
    obtain ⟨p, q⟩ := hk.tags _ _ a2.1 _ a2.2 _ b2.1 _ b2.2 _ _ e
    exact Prod.ext (gens _ (mem_his.1 a1).1 _ (mem_his.1 b1).1 (congrArg Term.name p)) q
  have hN : Nonempty High.Legs := ⟨⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩⟩
  obtain ⟨leg, hleg⟩ := byName (β := High.Legs) inj (R := fun a J => ∀ (l : StandLayer) (Z : One.LayerS σ τ), (T.stand a.1.2)[a.2]? = some l → (cell a.1).layers[a.2]? = some Z → Z.Good a.1.2.dom Name f J κ (wtOf c W I M π t a.1.2) m ∧
      ((∀ y p, (full a.1.2.dom.r₁ a.1.2.dom.r₂ l.p₀ l.p₁).Feas y p → J.A y p = Y.A a.1.2 l t y p) ∧ ∀ p j, (full l.p₀ l.p₁ a.1.2.dom.c₁ a.1.2.dom.c₂).Feas p j → J.C p j = Y.C a.1.2 l t p j) ∧
      ∀ y p, a.1.2.dom.r₁ ≤ y → y < a.1.2.dom.r₂ → l.p₀ ≤ p → p ≤ l.p₁ → J.A0 y p - Λ ≤ J.A0 (y + 1) p) fun a ha => by
    obtain ⟨a1, a2⟩ := (mem a.1 a.2).1 ha
    obtain ⟨m1, m2⟩ := mem_his.1 a1
    obtain ⟨Z, z1, z2⟩ := (H.cells _ m1 m2).2.2 a.2 _ (List.getElem?_eq_getElem a2)
    obtain ⟨J, hJ⟩ := z2.good
    refine ⟨J, fun l Z' h1 h2 => ?_⟩
    obtain rfl := Option.some.inj (h1.symm.trans (List.getElem?_eq_getElem a2))
    obtain rfl := Option.some.inj (h2.symm.trans z1)
    exact hJ
  obtain ⟨w, hw⟩ := byName (β := ℕ) inj (R := fun a n => n = wtOf c W I M π t a.1.2) fun a _ => ⟨_, rfl⟩
  have inj' : ∀ a ∈ los M.G T (I.loc W t), ∀ b ∈ los M.G T (I.loc W t), a.2.name = b.2.name → a = b := fun a ha b hb e => gens _ (mem_los.1 ha).1 _ (mem_los.1 hb).1 e
  obtain ⟨ref, hr⟩ := byName (β := Mat) inj' (R := fun x R => (lw x).side.Good (One.half x.2.dom) Name f R (I.score W t) κ (wtOf c W I M π t x.2) m) fun x hx => (H.lows x (mem_los.1 hx).1 (mem_los.1 hx).2).2.2
  obtain ⟨w', hw'⟩ := byName (β := ℕ) inj' (R := fun a n => n = wtOf c W I M π t a.2) fun a _ => ⟨_, rfl⟩
  refine ⟨leg, w, ref, w', fun x hx γ l Z h1 h2 => ?_, fun x hx => ?_⟩
  · have hm := (mem x γ).2 ⟨hx, (List.getElem?_eq_some_iff.1 h1).1⟩
    obtain ⟨Z', z1, z2⟩ := (H.cells x (mem_his.1 hx).1 (mem_his.1 hx).2).2.2 γ l h1
    obtain rfl := Option.some.inj (h2.symm.trans z1)
    rw [z2.name]
    exact ⟨hw _ hm, hleg _ hm l Z h1 h2⟩
  · rw [(H.lows x (mem_los.1 hx).1 (mem_los.1 hx).2).1]; exact ⟨hw' x hx, hr x hx⟩

end Shown

end RangeLIS.Curve.Quest
