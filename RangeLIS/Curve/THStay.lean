import RangeLIS.Curve.THClose
import RangeLIS.Curve.KPickLayers

/-!
# T3 at both ends of the life of a high cell: `HighTerm.stay`

**Paper:** `lem:endpoints`.

* `Cell.Good.shut`: the closed cell is still good: the retirement writes only the solvers.
* `StayOk`: the field `HighTerm.stay` for the cell, in the words of the interface: at the birth and, if the cell is shut, at the closing date.
* `stay_ok`: it follows from `DeepOk`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point)
open RangeLIS.PaperText.Below (bits)

variable {A : Maker}

theorem Cell.Good.shut {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B κ : ℕ} {I : Place} {q : Plot} {c : Cell A} {D : ℕ} (h : c.Good Z W p k κ₀ B κ I q D) (F : List Fixed) : ({ c with fin := F } : Cell A).Good Z W p k κ₀ B κ I q D :=
  ⟨h.same, h.clock, h.lays, h.each, h.points, h.shelf, h.turned⟩

/-- Two lists of points by increasing slot with the same members are the same. -/
theorem slots_ext {Z Z' : List Point} (h : Z.Pairwise fun c c' => c.1 < c'.1) (h' : Z'.Pairwise fun c c' => c.1 < c'.1) (e : ∀ c, c ∈ Z ↔ c ∈ Z') : Z = Z' := by
  have nd : ∀ {Z : List Point}, (Z.Pairwise fun c c' => c.1 < c'.1) → Z.Nodup := fun h => h.imp fun {a b} q e => by rw [e] at q; exact lt_irrefl _ q
  exact ((List.perm_ext_iff_of_nodup (nd h) (nd h')).2 e).eq_of_pairwise (fun a b _ _ q q' => absurd q (not_lt.2 q'.le)) h h'

/-- The list that the birth got is the truth. -/
theorem Site.pts_row {W : Truth} {I : Place} {N : Num} {q : Plot} {v B : ℕ} (h : Site W I N q v) (hW : W.Ok B) : q.pts = row W I q q.D :=
  slots_ext h.list.2.1 (row_pts (I := I) (q := q) hW q.D).sorted fun c => (h.list.1 c).trans mem_row.symm

/-- **`HighTerm.stay`**: `s = false`: the solver of the birth; `s = true`: that of the retirement. -/
def StayOk (B : ℕ) : Prop := Always B fun p _ k κ₀ κ K' A Z W I q now => ∀ (c : Cell A), c.Good Z W p k κ₀ B κ I q now → ∀ s : Bool, (s = true → c.Shut W I q κ now) → ∀ C : Term, C.dom = q.dom →
  ∀ (γ : ℕ) (l : StandLayer), ((kit A).stand c)[γ]? = some l → let v := if s then now else q.D; let F := (kit A).stay c γ s; let Y := deep W I c
    (F.p₀ = l.p₀ ∧ F.p₁ = l.p₁) ∧ F.Good (Y.ht C l) C.dom.r₁ C.dom.r₂ C.dom.c₁ C.dom.c₂ (Y.A C l v) (Y.C C l v) K' W.n

theorem stay_ok {B : ℕ} (hD : DeepOk B) : StayOk B := by
  obtain ⟨e₀, hD⟩ := hD
  refine ⟨e₀, fun e he => ?_⟩
  obtain ⟨b, hD⟩ := hD e he
  obtain ⟨b', walk⟩ := walk_paid B e
  refine ⟨max b b', fun p st k κ₀ K K₁ K' A Z W I q now E c hc s hs C hC γ l hl => ?_⟩
  have deep := hD p st k κ₀ K K₁ K' A Z W I q now (E.less (le_max_left _ _)) c hc C γ
  have walk := walk p st k κ₀ K K₁ K' A Z W I q now (E.less (le_max_right _ _)) c _ _ hc
  have pays : c.lays.length + 1 + small W e ≤ K' := by omega
  have d := E.site.dates
  have fx : c.fx = q.fx := hc.same.1
  simp only [kit, List.getElem?_mapIdx, Option.map_eq_some_iff] at hl
  obtain ⟨L, hL, rfl⟩ := hl
  rw [fx]
  obtain ⟨m1, m2, -⟩ := deep L hL
  have ends : ∀ t, q.D ≤ t → t ≤ now → StayGood ((kit A).stay c γ s) L.lay I.a I.b q.dom (slope q.fx) (row W I q t) (c.lays.length + 1 + small W e) W.n →
      let F := (kit A).stay c γ s; let Y := Tall.deep W I c; let l := L.stand q.fx γ
      (F.p₀ = l.p₀ ∧ F.p₁ = l.p₁) ∧ F.Good (Y.ht C l) C.dom.r₁ C.dom.r₂ C.dom.c₁ C.dom.c₂ (Y.A C l t) (Y.C C l t) K' W.n := fun t h1 h2 h => by
    rw [hC]
    exact h.offer pays (funext m2) (m1 t h1 h2).1 (m1 t h1 h2).2
  have all := stay_offer (Z₀ := q.pts) (Z₁ := row W I q now) (c := c) (κ := small W e) (n := W.n) (Λ := slope q.fx) (a := I.a) (b := I.b) (fun l hl => by rw [hc.same.2.1]; exact (hc.each l hl).stay) hL s (fun h => by rw [hc.same.2.1]; exact hs h) C
  rw [hc.same.2.1] at all
  cases s with
  | false => exact ends q.D le_rfl d.2.1 (by rw [← E.site.pts_row E.truth.1]; exact all)
  | true => exact ends now d.2.1 le_rfl all

/-- **The retirement, with the solver of T3 that is proved.** -/
theorem closeOk {B : ℕ} (hP : PicksOk B) : CloseOk B := close_ok fixedGood.2 hP

end RangeLIS.Curve.Ind.Tall
