import RangeLIS.Curve.WCFits
import RangeLIS.Curve.WCCount

/-!
# The capture of one group at one date: every captured term is right

**Paper:** `lem:opening`.

`Shot`: the group, its logs and its terms at the date `t`, as the interface gives them.
* `Shot.item`: an item is the flat term `C`, or a layer of the high cell `C`, of a generation in use.
* `Shot.item_good`: its searches are right, for the matrices of its own readers (`isOf`, `candOf`).
* `Shot.item_offer`: "A feasible concatenation is a raw candidate".
* `Shot.item_cover`: "At a truly optimal pair a layer attains it".
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve

namespace Low

variable {T : Layered} {A C : RangeLIS.BelowHalf.Meet.Mat} {h : ℤ → ℤ} {n κ κ' : ℕ} {W : ℤ}

/-- The heights as they are read. -/
theorem Layered.Fits.height (f : T.Fits A C h n κ W) : T.Fits A C (fun p => (T.h p).val) n κ W where
  slab := f.slab
  ends := f.ends
  drops := f.drops
  reads := f.reads
  rising := f.rising
  heights p h1 h2 := ⟨rfl, (f.heights p h1 h2).2⟩
  order p q h1 h2 h3 := by rw [(f.heights p h1 (h2.trans h3)).1, (f.heights q (h1.trans h2) h3).1]; exact f.order p q h1 h2 h3
  low p h1 h2 := by rw [(f.heights p h1 h2).1]; exact f.low p h1 h2
  far x p k hx := by rw [(f.heights p (feas_full.1 k).2.1 (feas_full.1 k).2.2).1] at hx; exact f.far x p k hx
  far' p q j k k' h1 h2 := by
    rw [(f.heights p (feas_full.1 k).1.1 (feas_full.1 k).1.2).1] at h1
    rw [(f.heights q (feas_full.1 k').1.1 (feas_full.1 k').1.2).1] at h2
    exact f.far' p q j k k' h1 h2

theorem TermOps.Good.mono {σ : Type} {O : TermOps σ} {J : σ → (ℤ → ℤ) → Prop} {cand : ℤ → ℤ → ℤ → Prop} {r : ℕ} (g : O.Good J cand κ r W) (h : κ ≤ κ') : O.Good J cand κ' r W where
  box := g.box
  congr := g.congr
  start := ⟨g.start.1, g.start.2.trans (Nat.mul_le_mul_right _ h)⟩
  bump s w x a b c := ⟨(g.bump s w x a b c).1, (g.bump s w x a b c).2.trans h⟩
  offer s w j a b c d := by obtain ⟨u1, u2, u3⟩ := g.offer s w j a b c d; exact ⟨u1.trans h, u2, u3⟩

end Low

namespace Ind

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open DynLIS.CubeOuter (lg Price)

/-- The offers of an item, with the matrices of its readers. -/
def candOf : Slot → ℤ → ℤ → ℤ → Prop
  | .inl Q => Q.Cand (valsOf Q.a)
  | .inr Q => Q.Cand (valsOf Q.a) (valsOf Q.c) fun p => (Q.h p).val

/-- **What the interface gives for a capture at the date `t`.** -/
structure Shot (B : ℕ) (N : Num) (K : ℕ) (W : Truth) (I : Place) (M : Meaning) (Y : Depth) (T : TermKit) (D t : ℕ) : Prop where
  truth : W.Ok B
  place : I.Ok W
  same : M.G.d = I.d ∧ M.G.e = I.e
  good : M.G.Good K
  now : I.D₀ ≤ t ∧ t ≤ D
  high : ∀ g ∈ M.G.V (I.loc W t), ∀ C ∈ g.terms, T.high C = true → HighTerm N K W I M Y T D g C
  flat : ∀ g ∈ M.G.V (I.loc W t), ∀ C ∈ g.terms, T.high C = false → FlatTerm K W I M T D g C

variable {B : ℕ} {N : Num} {K : ℕ} {W : Truth} {I : Place} {M : Meaning} {Y : Depth} {T : TermKit} {D t : ℕ} {g : Gen} {C : Term}

/-- The items of the group. -/
abbrev itemsOf (W : Truth) (I : Place) (M : Meaning) (T : TermKit) (t : ℕ) : List Item := takeAll W.n T t (M.G.V (I.loc W t))

theorem Shot.serving (h : Shot B N K W I M Y T D t) (hg : g ∈ M.G.V (I.loc W t)) : I.Serving W M.G g D t := by
  obtain ⟨h1, h2⟩ := h.now
  have hl : I.loc W t ≤ I.loc W D := Place.loc_mono h1 h2
  refine ⟨Place.date_le h1 (h.good.birth_le hg), ?_⟩
  unfold Place.until_
  split_ifs with c
  · exact h2
  · obtain ⟨v, e, v1, v2⟩ := h.good.ends_exists hl hg c
    rw [h.good.last_ends e v2]
    obtain ⟨a1, a2, a3⟩ := Place.date_spec (I := I) (W := W) (h1.trans h2) v2
    by_contra k
    have := Place.loc_mono (W := W) (I := I) a1 (not_le.1 k).le
    omega

theorem Shot.span (h : Shot B N K W I M Y T D t) (hg : g ∈ M.G.V (I.loc W t)) (hC : C ∈ g.terms) : C.dom.Proper ∧ I.d ≤ C.dom.r₁ ∧ C.dom.c₂ ≤ I.e := by
  obtain ⟨a, -, b⟩ := in_group h.good hg hC
  rw [h.same.1, h.same.2] at b; exact ⟨a, b⟩

/-- The two kinds of items. -/
def IsFlat (W : Truth) (T : TermKit) (t : ℕ) (C : Term) (x : Item) : Prop := T.high C = false ∧ x = flatItem W.n (depthOf W.n) T t C
def IsLayer (T : TermKit) (t : ℕ) (C : Term) (γ : ℕ) (l : StandLayer) (x : Item) : Prop := T.high C = true ∧ (T.stand C)[γ]? = some l ∧ l.p₀ ≤ l.p₁ ∧ x = layerItem T t C γ l

theorem item {x : Item} (hx : x ∈ itemsOf W I M T t) : ∃ g ∈ M.G.V (I.loc W t), ∃ C ∈ g.terms, IsFlat W T t C x ∨ ∃ γ l, IsLayer T t C γ l x := by
  obtain ⟨g, hg, C, hC, a⟩ := mem_all.1 hx
  refine ⟨g, hg, C, hC, a.imp id ?_⟩
  rintro ⟨a, γ, l, b⟩; exact ⟨γ, l, a, b⟩

/-- The flat term: its matrix. -/
theorem Shot.flat_fits (h : Shot B N K W I M Y T D t) (hg : g ∈ M.G.V (I.loc W t)) (hC : C ∈ g.terms) (hf : T.high C = false) : let Q := flatOf W.n (depthOf W.n) C (T.mat (T.grab C t).val)
    (∀ x j, (One.half C.dom).Feas x j → valsOf Q.a x j = I.score W t x j) ∧ Q.Fits (valsOf Q.a) W.n (K + 1) (2 * W.n) := by
  obtain ⟨p, s⟩ := h.span hg hC
  obtain ⟨d1, d2, -⟩ := depth_spec W.n
  exact Ind.flat_fits h.truth h.place p s ⟨d1, d2⟩ ((h.flat g hg C hC hf).grab t (h.serving hg)).2

/-- The layer: its two legs. -/
theorem Shot.layer_fits (h : Shot B N K W I M Y T D t) (hg : g ∈ M.G.V (I.loc W t)) (hC : C ∈ g.terms) (hf : T.high C = true) {γ : ℕ} {l : StandLayer} (hl : (T.stand C)[γ]? = some l) (hp : l.p₀ ≤ l.p₁) : let Q := layerOf T C γ l (T.leg (T.grab C t).val γ)
    Q.Fits (Y.A C l t) (Y.C C l t) (Y.ht C l) W.n K (2 * W.n) ∧ Q.Fits (valsOf Q.a) (valsOf Q.c) (fun p => (Q.h p).val) W.n K (2 * W.n) ∧
    (∀ x p, Q.slab.right.Feas x p → valsOf Q.a x p = Y.A C l t x p) ∧ ∀ p j, Q.right.Feas p j → valsOf Q.c p j = Y.C C l t p j := by
  have f := Ind.layer_fits h.truth h.place (h.high g hg C hC hf) (h.serving hg) hl hp
  have eA := fun x p k => (f.drops.reads x p k).1
  have eC := fun p j k => (f.reads p j k).1
  exact ⟨f, (f.move le_rfl eA eC).height, eA, eC⟩

/-- **The searches of an item are right.** -/
theorem Shot.item_good (h : Shot B N K W I M Y T D t) {P₁ P₂ : Price} (h1 : Low.PlainGood P₁) (h2 : Low.LayerGood P₂) {x : Item} (hx : x ∈ itemsOf W I M T t) {κ : ℕ} (k1 : P₁.unit W.n (K + 1) ≤ κ) (k2 : P₂.unit W.n K ≤ κ) :
    (opsOf x.2.2).Good (isOf x.2.2) (candOf x.2.2) κ (sizeOf' x.2.2) (2 * W.n) ∧ ((opsOf x.2.2).x₀ = x.1.dom.r₁ ∧ (opsOf x.2.2).x₁ = x.1.dom.r₂ ∧ (opsOf x.2.2).z₀ = x.1.dom.c₁ ∧ (opsOf x.2.2).z₁ = x.1.dom.c₂) := by
  obtain ⟨g, hg, C, hC, ⟨hf, rfl⟩ | ⟨γ, l, hf, hl, hp, rfl⟩⟩ := item hx
  · exact ⟨(h1 _ _ _ _ _ (h.flat_fits hg hC hf).2).mono k1, rfl, rfl, rfl, rfl⟩
  · exact ⟨(h2 _ _ _ _ _ _ _ (h.layer_fits hg hC hf hl hp).2.1).mono k2, rfl, rfl, rfl, rfl⟩

/-- **"A feasible concatenation is a raw candidate."** -/
theorem Shot.item_offer (h : Shot B N K W I M Y T D t) {x : Item} (hx : x ∈ itemsOf W I M T t) {u j a : ℤ} (hc : candOf x.2.2 u j a) :
    (x.1.dom.c₁ ≤ j ∧ j ≤ x.1.dom.c₂) ∧ u ≤ j ∧ a ≤ I.score W t u j := by
  obtain ⟨g, hg, C, hC, ⟨hf, rfl⟩ | ⟨γ, l, hf, hl, hp, rfl⟩⟩ := item hx
  · obtain ⟨c1, c2, c3, rfl⟩ := hc
    exact ⟨c2, c3, ((h.flat_fits hg hC hf).1 u j (feas_half.2 ⟨c1, ⟨c2.1, c3⟩, c2.2⟩)).le⟩
  · obtain ⟨c1, c2, p, c3, c4, rfl⟩ := hc
    obtain ⟨-, -, eA, eC⟩ := h.layer_fits hg hC hf hl hp
    obtain ⟨_, st⟩ := (h.high g hg C hC hf).stand
    obtain ⟨s1, s2⟩ := h.serving hg
    refine ⟨c2, c4.1.trans c4.2, ?_⟩
    have e1 := eA u p (feas_full.2 ⟨c1, c3⟩)
    have e2 := eC p j (feas_full.2 ⟨c3, c2⟩)
    change valsOf _ u p + valsOf _ p j ≤ _
    rw [e1, e2]
    exact (st.offer l (List.mem_of_getElem? hl) t u j p s1 s2 ⟨c1, c2⟩ c3.1 c3.2).1

/-- **"At a truly optimal pair a layer attains it"**, at every pair. -/
theorem Shot.item_cover (h : Shot B N K W I M Y T D t) {u j : ℤ} (h1 : I.d ≤ u) (h2 : u ≤ j) (h3 : j ≤ I.e) :
    ∃ x ∈ itemsOf W I M T t, (x.1.dom.r₁ ≤ u ∧ u ≤ x.1.dom.r₂) ∧ candOf x.2.2 u j (I.score W t u j) := by
  obtain ⟨g, hg, ho⟩ := h.good.owner (I.loc W t) (x := u) (j := j) (by rw [h.same.1]; exact h1) h2 (by rw [h.same.2]; exact h3)
  obtain ⟨C, hC, hb⟩ := List.countP_pos_iff.1 (by rw [(h.good.cut _ g hg).one u j ho]; norm_num)
  obtain ⟨⟨c1, c2⟩, -⟩ := of_decide_eq_true hb
  cases hf : T.high C with
  | false =>
    refine ⟨_, mem_all.2 ⟨g, hg, C, hC, Or.inl ⟨hf, rfl⟩⟩, c1, c1, c2, h2, ?_⟩
    exact ((h.flat_fits hg hC hf).1 u j (feas_half.2 ⟨c1, ⟨c2.1, h2⟩, c2.2⟩)).symm
  | true =>
    obtain ⟨_, st⟩ := (h.high g hg C hC hf).stand
    obtain ⟨s1, s2⟩ := h.serving hg
    have cov := st.cover t u j s1 s2 ⟨c1, c2⟩
    have pos := st.some.1
    have big := st.sample
    obtain ⟨γ, p, q1, q2, q3⟩ : ∃ γ : Fin (T.stand C).length, ∃ p, (((T.stand C).get γ).p₀ ≤ p ∧ p ≤ ((T.stand C).get γ).p₁) ∧ (u ≤ Y.ht C ((T.stand C).get γ) p ∧ Y.ht C ((T.stand C).get γ) p ≤ j) ∧
        Y.A C ((T.stand C).get γ) t u p + Y.C C ((T.stand C).get γ) t p j = I.score W t u j := by
      by_contra no
      have all : Nat.card {γ : Fin (T.stand C).length // ¬ ∃ p, (((T.stand C).get γ).p₀ ≤ p ∧ p ≤ ((T.stand C).get γ).p₁) ∧ (u ≤ Y.ht C ((T.stand C).get γ) p ∧ Y.ht C ((T.stand C).get γ) p ≤ j) ∧
          Y.A C ((T.stand C).get γ) t u p + Y.C C ((T.stand C).get γ) t p j = I.score W t u j} = (T.stand C).length := by
        rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun γ hh => no ⟨γ, hh⟩), Nat.card_eq_fintype_card, Fintype.card_fin]
      rw [all] at cov
      have := Nat.mul_le_mul_right (T.stand C).length big
      omega
    have hl : (T.stand C)[γ.1]? = some ((T.stand C).get γ) := by rw [List.getElem?_eq_getElem γ.2]; rfl
    have hp := q1.1.trans q1.2
    obtain ⟨f, -, eA, eC⟩ := h.layer_fits hg hC hf hl hp
    refine ⟨_, mem_all.2 ⟨g, hg, C, hC, Or.inr ⟨hf, γ.1, _, hl, hp, rfl⟩⟩, c1, c1, c2, p, q1, ?_, ?_⟩
    · have e := (f.heights p q1.1 q1.2).1
      change u ≤ (Low.Layered.h _ p).val ∧ (Low.Layered.h _ p).val ≤ j
      rw [e]; exact q2
    · rw [eA u p (feas_full.2 ⟨c1, q1⟩), eC p j (feas_full.2 ⟨q1, c2⟩)]; exact q3.symm

end Ind

end RangeLIS.Curve
