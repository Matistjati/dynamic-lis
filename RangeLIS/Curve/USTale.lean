import RangeLIS.Curve.USStDefs
import RangeLIS.Curve.USClipGood
import RangeLIS.Curve.WNDefs
import RangeLIS.Curve.UFLife
import RangeLIS.Curve.UFSide

/-!
# One term through its life: what never changes, and what one state says of it

**Paper:** `lem:joint`, `lem:layer-solvers`.

The searches live longer than one state of the group.  So their invariant speaks of a `Tale`: the layers of a high cell with their marks, legs and adoption dates, for all dates, without programs.  `Tells`: a state at the date `D` reads the tale rightly until `D`.  `USStory.lean` gets both from `HighTerm`, `FlatTerm` and `Frame.same`.

| text | here |
|---|---|
| T1–T3, D4: legs, marks and adoption dates of a layer | `Tale` |
| R5, "on the old incoming inputs"; "whenever a direct reference changes" | `Tale.ref`, `Tells.reads`, `Turns` |
| P1, "the period starts at `u`"; R5, "a new exterior input family" | `wts`: the weights of a term at a key |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps WaveLIS
open RangeLIS.Curve.Ind (Fam Lent TermKit Desk₀ refOf)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.BelowHalf.Sel (Marks)
open DynLIS.CubeOuter (Price lg)

/-! ### A high cell -/

/-- **A high cell**: the box, the slab `(a, b]`, the slope `ext` of the extended legs, the birth `u`, `m` layers with the pivots `p₀ γ … p₁ γ` at the places `pl γ p`; the points `Z t` at the date `t`, the extended legs `A γ t`, `C γ t`, and the adoption dates `ad γ i`. -/
structure Tale where
  z : Box
  a : ℤ
  b : ℤ
  ext : ℤ
  u : ℕ
  m : ℕ
  p₀ : ℕ → ℤ
  p₁ : ℕ → ℤ
  pl : ℕ → ℤ → Point
  Z : ℕ → List Point
  A : ℕ → ℕ → Mat
  C : ℕ → ℕ → Mat
  ad : ℕ → ℕ → ℕ

namespace Tale

variable (J : Tale)

/-- **The reference of a layer at the date `t`**: its last adoption. -/
noncomputable def ref (γ t : ℕ) : ℕ := refOf (J.ad γ) t

theorem ref_eq {at_ : ℕ → ℕ} (h : StrictMono at_) {i v : ℕ} (h1 : at_ i ≤ v) (h2 : v < at_ (i + 1)) : refOf at_ v = at_ i := by
  classical
  unfold refOf
  refine le_antisymm ?_ (Nat.le_findGreatest h1 ⟨i, rfl⟩)
  obtain ⟨j, hj⟩ : ∃ j, at_ j = Nat.findGreatest (fun d => ∃ i, at_ i = d) v := Nat.findGreatest_spec (P := fun d => ∃ i, at_ i = d) h1 ⟨i, rfl⟩
  have hv := Nat.findGreatest_le (P := fun d => ∃ i, at_ i = d) v
  rw [← hj] at hv ⊢
  have : j < i + 1 := h.lt_iff_lt.1 (hv.trans_lt h2)
  exact h.monotone (by omega)

/-- The two shapes of the legs. -/
def first (γ : ℕ) : Shape := full J.z.r₁ J.z.r₂ (J.p₀ γ) (J.p₁ γ)
def second (γ : ℕ) : Shape := full (J.p₀ γ) (J.p₁ γ) J.z.c₁ J.z.c₂

/-- The number of pivots of a layer. -/
def marks (γ : ℕ) : ℕ := (J.p₁ γ + 1 - J.p₀ γ).toNat

/-- **The tale is a true one**, for the dates `u … E`; `ev s`: the events in the span after the date `s`. -/
structure Ok (d e : ℤ) (ev : ℕ → ℕ) (n E : ℕ) : Prop where
  box : (d ≤ J.z.r₁ ∧ J.z.c₂ ≤ e) ∧ (J.z.r₁ ≤ J.z.r₂ ∧ J.z.r₂ - J.z.r₁ ≤ n) ∧ (J.z.c₁ ≤ J.z.c₂ ∧ J.z.c₂ - J.z.c₁ ≤ n) ∧ J.z.r₂ ≤ J.z.c₁
  points : ∀ t, J.u ≤ t → t ≤ E → Sorted (J.Z t) ∧ ((J.Z t).map Prod.snd).Nodup ∧ (J.Z t).length ≤ n
  marks : ∀ γ < J.m, (J.p₀ γ ≤ J.p₁ γ ∧ J.p₁ γ - J.p₀ γ ≤ n) ∧ Marks J.a J.b (J.p₀ γ) (J.p₁ γ) (J.pl γ) ∧ ∀ p q, J.p₀ γ ≤ p → p < q → q ≤ J.p₁ γ → (J.pl γ p).2 < (J.pl γ q).2
  legs : ∀ γ < J.m, ∀ t, J.u ≤ t → t ≤ E → (∀ x p, (J.first γ).Feas x p → J.A γ t x p = legFirst (J.Z t) J.a (J.pl γ) J.ext x p) ∧ ∀ p j, (J.second γ).Feas p j → J.C γ t p j = legSecond (J.Z t) J.b (J.pl γ) J.ext p j
  dates : ∀ γ < J.m, StrictMono (J.ad γ) ∧ J.ad γ 0 = J.u
  paths : ∀ γ < J.m, ∀ s t, J.u ≤ s → s ≤ t → t ≤ E → Path (J.first γ) (evs ev s t) (J.A γ s) (J.A γ t) ∧ Path (J.second γ) (evs ev s t) (J.C γ s) (J.C γ t)

end Tale

/-- **A state tells the tale rightly until the date `D`.** -/
structure Tells (T : TermKit) (C : Term) (J : Tale) (n K D : ℕ) : Prop where
  dom : C.dom = J.z
  high : T.high C = true
  ext : T.ext = J.ext
  size : (T.stand C).length = J.m
  axes : ∀ (γ : ℕ) (l : StandLayer), (T.stand C)[γ]? = some l → (l.p₀ = J.p₀ γ ∧ l.p₁ = J.p₁ γ) ∧ l.p₁ - l.p₀ < 2 ^ l.d ∧ J.z.r₂ - J.z.r₁ < 2 ^ l.d ∧ l.d ≤ lg n + 1
  mark : ∀ (γ : ℕ) (l : StandLayer), (T.stand C)[γ]? = some l → ∀ q, J.p₀ γ ≤ q → q ≤ J.p₁ γ → (T.mark C γ q).val = J.pl γ q ∧ (T.mark C γ q).cost ≤ K
  reads : ∀ (γ : ℕ) (l : StandLayer), (T.stand C)[γ]? = some l → ∀ i, J.ad γ i ≤ D → (l.rA (J.ad γ i)).Reads (J.first γ) (J.A γ (J.ad γ i)) K ∧ (l.rC (J.ad γ i)).Reads (J.second γ) (J.C γ (J.ad γ i)) K
  pts : ∀ t, J.u ≤ t → t ≤ D → (T.pts C t).val = J.Z t ∧ (T.pts C t).cost ≤ K * ((J.Z t).length + 1)

/-- **What the last event has changed** at the present date `D`: if a layer has adopted, all have, and the changes of both legs are there. -/
structure Turns (T : TermKit) (C : Term) (J : Tale) (ev : ℕ → ℕ) (K D : ℕ) : Prop where
  turned : ∀ γ < J.m, ∀ i, J.ad γ i < D → D = J.ad γ (i + 1) → ∃ (L : List (List Shift × List Shift)) (VA VC : List Shift), T.turned C = some L ∧ L[γ]? = some (VA, VC) ∧
    ((∀ v ∈ VA, (J.p₀ γ ≤ v.1 ∧ v.1 ≤ J.p₁ γ) ∧ v.2.1 ≤ v.2.2.1) ∧ ∀ v ∈ VC, (J.p₀ γ ≤ v.1 ∧ v.1 ≤ J.p₁ γ) ∧ v.2.1 ≤ v.2.2.1) ∧
    (∀ x p, (J.first γ).Feas x p → J.A γ D x p = J.A γ (J.ad γ i) x p + nameLine VA p x) ∧ (∀ p j, (J.second γ).Feas p j → J.C γ D p j = J.C γ (J.ad γ i) p j + nameLine VC p j) ∧
    VA.length + VC.length ≤ K * (J.marks γ * evs ev (J.ad γ i) D) ∧ 1 ≤ evs ev (J.ad γ i) D
  quiet : T.turned C = none ∨ ∀ γ < J.m, ∃ i, J.ad γ i < D ∧ D = J.ad γ (i + 1)

/-! ### Another term -/

/-- **A flat term**: the box, the slab `(a, b]`, the birth `u`, the points `Z t`, the raw scores `R t`, and the latest date `last t` with stored entries. -/
structure FlatTale where
  z : Box
  a : ℤ
  b : ℤ
  u : ℕ
  Z : ℕ → List Point
  R : ℕ → Mat
  last : ℕ → ℕ

/-- `a ≤ x ≤ b` in both coordinates of the box; the points and the scores of the slab. -/
structure FlatTale.Ok (J : FlatTale) (d e : ℤ) (ev : ℕ → ℕ) (n A E : ℕ) : Prop where
  box : (d ≤ J.z.r₁ ∧ J.z.c₂ ≤ e) ∧ (J.z.r₁ ≤ J.z.r₂ ∧ J.z.r₂ - J.z.r₁ ≤ n) ∧ (J.z.c₁ ≤ J.z.c₂ ∧ J.z.c₂ - J.z.c₁ ≤ n) ∧ J.z.r₁ ≤ J.z.c₁ ∧ J.z.r₂ ≤ J.z.c₂
  width : J.a ≤ J.b
  points : ∀ t, J.u ≤ t → t ≤ E → Pts (J.Z t) J.a J.b J.z.r₁ J.z.c₂ ∧ (J.Z t).length ≤ n
  score : ∀ t, J.u ≤ t → t ≤ E → ∀ x j, (One.half J.z).Feas x j → J.R t x j = score (J.Z t) (J.a, x) (J.b, j)
  /-- "Require the number of earlier local events back to `v` to be `≲ P_C`" -/
  last : ∀ t, J.u ≤ t → t ≤ E → (J.u ≤ J.last t ∧ J.last t ≤ t) ∧ evs ev (J.last t) t ≤ A

/-- **A state tells it rightly until the date `D`.** -/
structure FlatTells (T : TermKit) (C : Term) (J : FlatTale) (K D : ℕ) : Prop where
  dom : C.dom = J.z
  high : T.high C = false
  pts : ¬ J.z.r₂ ≤ J.z.c₁ → ∀ t, J.u ≤ t → t ≤ D → (T.pts C t).val = J.Z t ∧ (T.pts C t).cost ≤ K * ((J.Z t).length + 1)
  last : ∀ t, J.u ≤ t → t ≤ D → (T.last C t).val = J.last t ∧ (T.last C t).cost ≤ K ∧ (T.kept C (J.last t)).Reads (One.half J.z) (J.R (J.last t)) K

/-! ### The weights -/

/-- **The weights of a term** with the first site `r` for the family of the period `π`. -/
def wts (φ : Fam) (Λ r : ℤ) (π : ℕ) : Mat := rooted r (cont φ Λ π)

/-- **What is lent is right** for the period `π`. -/
structure LentOk (x : Desk₀) (φ : Fam) (W : Ind.Truth) (I : Ind.Place) (n S κ₀ : ℕ) (Λ : ℤ) (π : ℕ) : Prop where
  right : x.q.Right φ W I κ₀ π
  ok : φ.Ok I n S π
  steep : x.kit.steep = Λ

variable {x : Desk₀} {φ : Fam} {W : Ind.Truth} {I : Ind.Place} {n S κ₀ π : ℕ} {Λ : ℤ}

theorem LentOk.reads (h : LentOk x φ W I n S κ₀ Λ π) {C : Term} (hr : C.dom.r₁ ≤ C.dom.r₂) (he : C.dom.r₂ ≤ I.e) : (weightsT x π C).Reads (full φ.n₀ φ.n₁ C.dom.r₁ C.dom.r₂) (wts φ Λ C.dom.r₁ π) (4 * κ₀) := fun i y f => by
  obtain ⟨f1, f2⟩ := feas_full.1 f
  have s := h.steep
  obtain ⟨a1, a2⟩ := steep_reads (Λ := Λ) h.right h.ok f1 (f2.2.trans he)
  obtain ⟨b1, b2⟩ := steep_reads (Λ := Λ) h.right h.ok f1 (hr.trans he)
  unfold weightsT rootedT inFam
  rw [s]
  exact ⟨by simp only [val_bind, val_pure, a1, b1]; rfl, by simp only [cost_bind, cost_pure]; omega⟩

theorem LentOk.rising (h : LentOk x φ W I n S κ₀ Λ π) (hΛ : 1 ≤ Λ) {r₁ r₂ : ℤ} (he : r₂ ≤ I.e) : Rising (full φ.n₀ φ.n₁ r₁ r₂) (wts φ Λ r₁ π) :=
  (rooted_same ⟨φ.n₀, φ.n₁, r₁, r₂, 0, 0, 0⟩ _ _).symm.rising (steep_rising h.ok hΛ he)

theorem LentOk.clips (h : LentOk x φ W I n S κ₀ Λ π) (C : Term) {i : ℤ} (h1 : φ.n₀ ≤ i) (h2 : i ≤ φ.n₁) : (clipsT x C i).val = termClip C.dom.r₁ C.dom.r₂ (φ.lo i) ∧ (clipsT x C i).cost ≤ κ₀ := by
  obtain ⟨a, b⟩ := h.right.low i h1 h2
  exact ⟨by simp only [clipsT, termClipT, val_bind, val_pure, a], by simp only [clipsT, termClipT, cost_bind, cost_pure]; omega⟩

end RangeLIS.Curve.Quest
