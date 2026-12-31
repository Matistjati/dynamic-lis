import RangeLIS.Short.GroupBoxStep
import RangeLIS.Short.GroupBoxLays
import RangeLIS.Short.GroupBoxCorner

/-!
# Short proof: lem:group-boxes, one box in the situation `At`

* `Block.Half`: a right box of which at most half of the layers have not reported at both corners.
* `PreGood`, `preT_spec`: values and sites of the corners at both dates.
* `workOf`, `work_good`: the box as a `Work`.
* `high_rep`: a solved pair in a high term has its reports for this term.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot Path Box)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.Short.Pass

open Classical in
/-- **A right box**, with half of the layers. -/
structure Block.Half (C : Calc) (W : Truth) (G : GView) (D f u : ℕ) (q : Block) : Prop where
  names : q.fst.i = q.B.r₁ ∧ q.lst.i = q.B.r₂ ∧ q.B.r₁ ≤ q.B.r₂
  ends : q.fst.z = q.B.c₁ ∧ q.lst.z = q.B.c₂ ∧ q.B.c₁ ≤ q.B.c₂
  corners : RepOk C W G D f q.fst ∧ RepOk C W G D f q.lst
  const : ∀ i x, q.B.r₁ ≤ i → i ≤ q.B.r₂ → q.fst.x ≤ x → x ≤ q.lst.x → C.F D (f - 1) i x - C.F u (f - 1) i x = q.ξ₁
  most : ∀ j ps, q.fst.high = some (j, ps) → ∀ ps', q.lst.high = some (j, ps') → 2 * ((List.zip ps ps').countP fun x => x.1.isNone || x.2.isNone) ≤ ps.length

theorem Block.Ok.half {C : Calc} {W : Truth} {G : GView} {D f u : ℕ} {q : Block} (h : q.Ok C W G D f u) : Block.Half C W G D f u q :=
  ⟨h.names, h.ends, h.corners, h.const, fun j ps h1 ps' h2 => by have := h.most j ps h1 ps' h2; omega⟩

/-- A box with right values and sites at the save. -/
structure PreGood (C : Calc) (W : Truth) (G : GView) (D f u : ℕ) (p : Pre) : Prop where
  half : Block.Half C W G D f u p.q
  v₁ : p.v₁ = (gAt C W f u).val p.q.B.r₁ p.q.B.c₁
  v₂ : p.v₂ = (gAt C W f u).val p.q.B.r₂ p.q.B.c₂
  o₁ : (gAt C W f u).SiteOf p.q.B.r₁ p.q.B.c₁ p.o₁
  o₂ : (gAt C W f u).SiteOf p.q.B.r₂ p.q.B.c₂ p.o₂

def workOf (G : GView) (p : Pre) (k : Kind (Mk G)) (ansT : Option ℤ) (job : ℕ → Option Job) : Work (Mk G) fun t => Fin (lays (tvOf G t.1)).length :=
  ⟨p.q.B, p.q.fst.x, p.q.lst.x, p.o₁, p.o₂, p.q.ξ₁, p.d₁, p.d₂, k, ansT, fun _ γ => job γ.1⟩

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ} {P : Mk (X.group f) → Placed} {p : Pre}

/-- Names, ends, sites, values of a right box. -/
theorem half_facts (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {q : Block} (h : Block.Half C W (X.group f) D f u q) :
    ((C.fst (f - 1) ≤ q.B.r₁ ∧ q.B.r₂ ≤ C.i₁) ∧ C.I.d ≤ q.B.c₁ ∧ q.B.c₂ ≤ C.I.e) ∧ ((gAt C W f D).SiteOf q.B.r₁ q.B.c₁ q.fst.x ∧ (gAt C W f D).SiteOf q.B.r₂ q.B.c₂ q.lst.x) ∧
      (q.fst.v = (gAt C W f D).val q.B.r₁ q.B.c₁ ∧ q.lst.v = (gAt C W f D).val q.B.r₂ q.B.c₂) ∧ q.fst.x ≤ q.B.c₁ ∧ q.lst.x ≤ q.B.c₂ := by
  obtain ⟨n1, n2, n3⟩ := h.names
  obtain ⟨e1, e2, e3⟩ := h.ends
  obtain ⟨k1, k2⟩ := h.corners
  have DD := A.dates.1.trans A.dates.2
  have s1 := (site_iff A hf DD le_rfl k1.name k1.fin).1 k1.site
  have s2 := (site_iff A hf DD le_rfl k2.name k2.fin).1 k2.site
  have w1 := k1.val.trans (val_eq A hf DD le_rfl k1.name k1.fin)
  have w2 := k2.val.trans (val_eq A hf DD le_rfl k2.name k2.fin)
  have l1 := site_le A hf DD le_rfl k1.name k1.fin s1
  have l2 := site_le A hf DD le_rfl k2.name k2.fin s2
  have a1 := k1.name; have a2 := k2.name; have b1 := k1.fin; have b2 := k2.fin
  rw [n1, e1] at s1 w1; rw [n2, e2] at s2 w2
  rw [n1] at a1; rw [n2] at a2; rw [e1] at b1 l1; rw [e2] at b2 l2
  exact ⟨⟨⟨a1.1, a2.2⟩, b1.1, b2.2⟩, ⟨s1, s2⟩, ⟨w1, w2⟩, l1, l2⟩

/-- **The corners at the save.** -/
theorem preT_spec (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (hω : 1 ≤ ω) {q : Block} (h : Block.Half C W (X.group f) D f u q) :
    let r := preT (stationOf n C W K X u D f) q
    r.val.q = q ∧ PreGood C W (X.group f) D f u r.val ∧ r.cost ≤ 32 * ω ^ 4 := by
  obtain ⟨⟨a, b1, b2⟩, -⟩ := half_facts A hf h
  have n3 := h.names.2.2; have e3 := h.ends.2.2
  obtain ⟨h1, h2, h3⟩ := oldT_spec A hf hω (i := q.B.r₁) (z := q.B.c₁) ⟨a.1, n3.trans a.2⟩ ⟨b1, e3.trans b2⟩
  obtain ⟨k1, k2, k3⟩ := oldT_spec A hf hω (i := q.B.r₂) (z := q.B.c₂) ⟨a.1.trans n3, a.2⟩ ⟨b1.trans e3, b2⟩
  intro r
  have hr : r = preT (stationOf n C W K X u D f) q := rfl
  unfold preT at hr
  rw [hr]
  simp only [val_bind, cost_bind, val_pure, cost_pure]
  exact ⟨trivial, ⟨h, h1, k1, h2, k2⟩, by omega⟩

/-- **The box as a `Work`.** -/
theorem work_good (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (h : PreGood C W (X.group f) D f u p) {k : Kind (Mk (X.group f))} {ansT : Option ℤ} {job : ℕ → Option Job}
    (cut : k = .cut → ∃ t, Curve.Part (Rect (P t).toTerm) ⟨p.q.fst.x, p.q.lst.x, p.q.B.c₁, p.q.B.c₂⟩)
    (low : k = .low → ∀ c ∈ ansT, ∀ x z, (p.q.fst.x ≤ x ∧ x ≤ p.q.lst.x) → (p.q.B.c₁ ≤ z ∧ z ≤ p.q.B.c₂) → transAt W (C.slab C.I f) D x z - transAt W (C.slab C.I f) u x z = c)
    (high : ∀ t, k = .high t → High (X.group f) t ∧ (∀ x z, (⟨p.q.fst.x, p.q.lst.x, p.q.B.c₁, p.q.B.c₂⟩ : Box).Has x z → Rect (P t).toTerm x z) ∧
      ∀ γ : Fin (lays (tvOf (X.group f) t.1)).length, ∀ j ∈ job γ.1, j.Good (P t).toTerm (C.F u (f - 1)) (transAt W (C.slab C.I f) D) ((stepOf C W (X.group f) u D f P).lo t γ) ((stepOf C W (X.group f) u D f P).l t γ) p.q.B p.q.fst.x p.q.lst.x) :
    (workOf (X.group f) p k ansT job).Good (stepOf C W (X.group f) u D f P) (High (X.group f)) := by
  obtain ⟨⟨a, b⟩, ⟨s1, s2⟩, ⟨w1, w2⟩, -, -⟩ := half_facts A hf h.half
  exact ⟨⟨h.half.names.2.2, h.half.ends.2.2⟩, a, b, s1, s2, h.o₁, h.o₂, fun i x hi hx => h.half.const i x hi.1 hi.2 hx.1 hx.2, congrArg₂ (· - ·) w1 h.v₁, congrArg₂ (· - ·) w2 h.v₂, cut, low, high⟩

/-- A box in a term. -/
theorem pre_ok (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (h : PreGood C W (X.group f) D f u p) {j : ℕ} {t : TermView} (ht : ((X.group f).term j).val = some t) (i : inT t.box p = true) :
    PreOk (gAt C W f u) (gAt C W f D) t.box p := by
  obtain ⟨⟨a, b⟩, ⟨s1, s2⟩, ⟨w1, w2⟩, -, -⟩ := half_facts A hf h.half
  obtain ⟨⟨i1, i2⟩, i3, i4⟩ := of_decide_eq_true i
  have go := gAt_ok A hf (A.dates.1.trans A.dates.2) le_rfl
  have xx : p.q.fst.x ≤ p.q.lst.x := lbest_mono go.famF go.ordT a.1 h.half.names.2.2 a.2 b.1 h.half.ends.2.2 b.2 s1 s2
  exact ⟨⟨gAt_ok A hf A.dates.1 A.dates.2, go, ⟨rfl, rfl, rfl, rfl⟩, box_in A hf ht, ⟨h.half.names.2.2, h.half.ends.2.2⟩, a, ⟨i3, i4⟩, s1, s2, ⟨⟨i1, xx.trans i2⟩, i1.trans xx, i2⟩, fun i x hi hx => h.half.const i x hi.1 hi.2 hx.1 hx.2⟩, w1, w2⟩

/-- Two terms with a common pair `x ≤ z` are the same. -/
theorem term_unique (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {i j : ℕ} {s t : TermView} (hs : ((X.group f).term i).val = some s) (ht : ((X.group f).term j).val = some t) {x z : ℤ} (le : x ≤ z)
    (a : s.box.Site x ∧ s.box.End z) (b : t.box.Site x ∧ t.box.End z) : i = j := by
  have bs := box_in A hf hs
  obtain ⟨k, -, hk⟩ := (A.parts.group f hf.1 hf.2).part x z ⟨bs.x₀.trans a.1.1, le, a.2.2.trans bs.c₁⟩
  exact (hk i ⟨s, hs, a⟩).trans (hk j ⟨t, ht, b⟩).symm

/-- **A solved pair in a high term**: its reports are those of this term. -/
theorem high_rep (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {r : Rep} (h : RepOk C W (X.group f) D f r) {j : ℕ} {t : TermView} (ht : ((X.group f).term j).val = some t) {ls : List LayerView} (hb : t.body = .high ls) (i : t.box.Site r.x ∧ t.box.End r.z) :
    ∃ ps, r.high = some (j, ps) ∧ ps.length = ls.length ∧ ∀ (q : ℕ) l p, ls[q]? = some l → ps[q]? = some (some p) → (l.at_ W (C.slab C.I f) D).First (transAt W (C.slab C.I f) D) r.x r.z p := by
  cases e : r.high with
  | none => exact absurd i (h.none_ e j t ls ht hb)
  | some y =>
    obtain ⟨j', ps⟩ := y
    obtain ⟨t', ls', h1, h2, h3, h4, h5⟩ := h.some_ j' ps e
    have DD := A.dates.1.trans A.dates.2
    have le := site_le A hf DD le_rfl h.name h.fin ((site_iff A hf DD le_rfl h.name h.fin).1 h.site)
    obtain rfl := term_unique A hf h1 ht le h3 i
    rw [ht] at h1; cases Option.some.inj h1
    rw [hb] at h2; cases h2
    exact ⟨ps, rfl, h4, h5⟩

end

end RangeLIS.Short.Grp
