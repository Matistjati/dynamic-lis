import RangeLIS.Short.SweepFam

/-!
# Short proof: the desk of one term, and live maxima with normalised weights

**Paper:** the desk (D2), (D3); `sec:sweep`: "in a term with the first site `x'` the live maxima use the weights `ω_i(x) - ω_i(x')`, and we add `ω_i(x')` to every result".

| words of the text | here |
|---|---|
| a live maximum of any of the four origins | `DeskVer`: cold start or sweep, with sites or with pivots as rows |
| "the first live maximum" of the sweep, and the live maximum of an ordinary term | `firstOld` |
| "the second one" | `secondOld` |
| what a desk has for one term | `TermDesk`, `TermDesk.Good`: the clauses `OrdOk`, `LayerOk` of the contract, for one term |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Term Place
open RangeLIS.Curve.Low (Ver Layered OneIs oneSolver oneSlab Drops)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.High (mx)
open RangeLIS.BelowHalf.Meet (Mat Shape Top Wins Rising)
open RangeLIS.BelowHalf.Store (Vec)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)
open OldRow (Old)
open Pass (Term)

/-! ### Versions of all origins -/

inductive DeskVer where
  | site (s : Vec × Sw)
  | pivot (s : BelowHalf.Dual.Roots)
  | first (s : (Vec × Sw) × ℤ)
  | second (s : Layered.Two × ℤ)

namespace DeskVer
def site? : DeskVer → Option (Vec × Sw) | site s => some s | _ => none
def pivot? : DeskVer → Option BelowHalf.Dual.Roots | pivot s => some s | _ => none
def first? : DeskVer → Option ((Vec × Sw) × ℤ) | first s => some s | _ => none
def second? : DeskVer → Option (Layered.Two × ℤ) | second s => some s | _ => none
/-- A version that is never used. -/
def none' : DeskVer := site ((Vec.start 0 0).val, .nil)
end DeskVer

/-- **What a desk has for one term.** -/
structure TermDesk where
  live : Old DeskVer
  site : ℕ → Old DeskVer
  pivot : ℕ → Old DeskVer
  edge : ℕ → Bool → ℤ → ℤ → ℤ → Steps (ℤ × ℤ)

/-- **It is right**, for the term `τ` of the group `J`, names `i₀ … i₁`, profiles `F`. -/
def TermDesk.Good (E : TermDesk) (W : Truth) (J : Place) (u : ℕ) (i₀ i₁ : ℤ) (F : Mat) (ω : ℕ) (τ : TermView) : Prop := match τ.body with
  | .ord _ => ∃ I, E.live.Good τ.box.X₀ τ.box.X₁ τ.box.C₀ τ.box.C₁ i₀ i₁ F (transAt W J u) I ω
  | .high ls => ∀ (q : ℕ) (l : LayerView), ls[q]? = some l → 1 ≤ l.ps.size →
    (∃ I, (E.site q).Good τ.box.X₀ τ.box.X₁ 1 l.W i₀ i₁ F (l.at_ W J u).fl I ω) ∧
    (∃ I, (E.pivot q).Good 1 l.W τ.box.C₀ τ.box.C₁ i₀ i₁ ((l.at_ W J u).w τ.box.X₀ τ.box.X₁ F) (l.at_ W J u).sl I ω) ∧
    ∀ x, τ.box.Site x → Picks (E.edge q false x) (fun p => (l.at_ W J u).fl x p + (l.at_ W J u).sl p τ.box.C₀) ω 1 l.W ∧
      Picks (E.edge q true x) (fun p => (l.at_ W J u).fl x p + (l.at_ W J u).sl p τ.box.C₁) ω 1 l.W

/-! ### Changing the matrices where nobody looks, and the price -/

theorem _root_.RangeLIS.Short.OldRow.Old.Good.congr {σ : Type} {E : Old σ} {r0 r1 c0 c1 i0 i1 : ℤ} {F F' S : Mat} {I : ℤ → σ → (ℤ → ℤ) → Prop} {κ : ℕ} (h : E.Good r0 r1 c0 c1 i0 i1 F S I κ) (e : ∀ i s, i0 ≤ i → i ≤ i1 → r0 ≤ s → s ≤ r1 → F i s = F' i s)
    (cg : ∀ i s w w', i0 ≤ i → i ≤ i1 → I i s w → (∀ x, r0 ≤ x → x ≤ r1 → w x = w' x) → I i s w') : E.Good r0 r1 c0 c1 i0 i1 F' S I κ where
  live := h.live
  start i h1 h2 := ⟨cg i _ _ _ h1 h2 (h.start i h1 h2).1 fun x x1 x2 => e i x h1 h2 x1 x2, (h.start i h1 h2).2⟩
  F i s h1 h2 h3 h4 := ⟨(h.F i s h1 h2 h3 h4).1.trans (e i s h1 h2 h3 h4), (h.F i s h1 h2 h3 h4).2⟩
  S := h.S

/-! ### The first live maximum -/

/-- The tree of one name of the library is a live maximum. -/
theorem one_solver {X : Slab} {A : Mat} {a : Entry} {n κ : ℕ} (hX : X.Good n) (hD : Drops a X A κ) : (oneSolver a X).Good X.right A (Low.oneReads.1.unit n κ) (OneIs a X A) where
  ask s w G h hG j hj := by
    have hj : X.p₀ ≤ j ∧ j ≤ X.p₁ := col_full.1 hj
    have fe : ∀ {x}, X.right.Feas x j ↔ X.x₀ ≤ x ∧ x ≤ X.x₁ := feas_full.trans ⟨fun f => f.1, fun f => ⟨f, hj⟩⟩
    obtain ⟨a1, a2, a3, a4⟩ := Low.ask_first hX hD h hj
    have top : G j = mx X.x₀ X.x₁ fun x => w x + A x j := by
      obtain ⟨p, p1, p2⟩ := hG.hit j (col_full.2 hj)
      refine le_antisymm ?_ (High.mx_le hX.sites.1 fun x x1 x2 => hG.le x j (fe.2 ⟨x1, x2⟩))
      rw [← p2]; exact High.le_mx (f := fun x => w x + A x j) (fe.1 p1).1 (fe.1 p1).2
    have win : ∀ p, Wins X.right w A G p j ↔ High.Best X.x₀ X.x₁ (fun x => w x + A x j) p := fun p => by
      constructor
      · rintro ⟨f, e⟩
        refine ⟨fe.1 f, fun y y1 y2 => ?_⟩
        have := hG.le y j (fe.2 ⟨y1, y2⟩); beta_reduce; omega
      · rintro ⟨f, m⟩
        refine ⟨fe.2 f, ?_⟩
        rw [top]; exact (High.Best.eq (f := fun x => w x + A x j) ⟨f, m⟩).symm ▸ rfl
    simp only [win]
    exact ⟨a1.trans top.symm, a2, a3, a4⟩
  shift s w h up v v' := ((Low.oneReads.2 n κ a X A hX hD).2.2 s w h).2 up v v'

/-- The live maximum with sites as rows from a sweep: `ver i` finds the version, `f` reads the profiles, `x₀` is the first site. -/
def firstOld (a : Entry) (X : Slab) (ver : ℤ → Steps (Option Ver)) (f : Entry) : Old ((Vec × Sw) × ℤ) where
  live _ := (oneSolver a X).lift
  start i := do
    let v ← ver i
    let c ← f i X.x₀
    return ((v.map Ver.one).getD ((Vec.start 0 0).val, .nil), c)
  F := f
  S := a

theorem firstOld_good {X : Slab} {A F : Mat} {a f : Entry} {n κ : ℕ} (hX : X.Good n) (hD : Drops a X A κ) {ver : ℤ → Steps (Option Ver)} {i₀ i₁ : ℤ} (hf : f.Reads (full i₀ i₁ X.x₀ X.x₁) F κ)
    (hv : ∀ i, i₀ ≤ i → i ≤ i₁ → (ver i).cost ≤ κ ∧ ∃ v, (ver i).val = some v ∧ OneIs a X A v.one fun x => F i x - F i X.x₀) :
    (firstOld a X ver f).Good X.x₀ X.x₁ X.p₀ X.p₁ i₀ i₁ F A (fun _ s w => ∃ w₀, OneIs a X A s.1 w₀ ∧ ∀ p, w p = w₀ p + s.2) (Low.oneReads.1.unit n κ + 2 * κ) where
  live i _ _ := solver_mono (solver_lift (one_solver hX hD)) (by omega)
  start i h1 h2 := by
    obtain ⟨c1, v, c2, c3⟩ := hv i h1 h2
    obtain ⟨g1, g2⟩ := hf i X.x₀ (feas_full.2 ⟨⟨h1, h2⟩, le_rfl, hX.sites.1⟩)
    simp only [firstOld, val_bind, val_pure, cost_bind, cost_pure, c2, Option.map_some, Option.getD_some, g1]
    exact ⟨⟨_, c3, fun p => by ring⟩, by omega⟩
  F i s h1 h2 h3 h4 := ⟨(hf i s (feas_full.2 ⟨⟨h1, h2⟩, h3, h4⟩)).1, (hf i s (feas_full.2 ⟨⟨h1, h2⟩, h3, h4⟩)).2.trans (by omega)⟩
  S s z h1 h2 h3 h4 := ⟨(hD.reads s z (feas_full.2 ⟨⟨h1, h2⟩, h3, h4⟩)).1, (hD.reads s z (feas_full.2 ⟨⟨h1, h2⟩, h3, h4⟩)).2.trans (by omega)⟩
where
  solver_mono {σ : Type} {O : Solver σ} {S : Shape} {M : Mat} {κ κ' : ℕ} {I : σ → (ℤ → ℤ) → Prop} (h : O.Good S M κ I) (hκ : κ ≤ κ') : O.Good S M κ' I :=
    ⟨fun s w G a b j c => ⟨(h.ask s w G a b j c).1, (h.ask s w G a b j c).2.1, (h.ask s w G a b j c).2.2.1, (h.ask s w G a b j c).2.2.2.trans hκ⟩, fun s w a up v v' => ⟨(h.shift s w a up v v').1, (h.shift s w a up v v').2.trans hκ⟩⟩

/-! ### The second live maximum -/

/-- The live maximum with pivots as rows from a sweep. -/
def secondOld (T : Layered) (ver : ℤ → Steps (Option Ver)) (f : Entry) : Old (Layered.Two × ℤ) where
  live _ := T.twoSolver.lift
  start i := do
    let v ← ver i
    let c ← f i T.x₀
    let s ← T.twoStart (v.getD ⟨((Vec.start 0 0).val, .nil), none⟩)
    return (s, c)
  F i p := do
    let v ← ver i
    let c ← f i T.x₀
    let r ← (oneSolver T.a T.slab).ask ((v.map Ver.one).getD ((Vec.start 0 0).val, .nil)) p
    return r.1 + c
  S := T.c

/-- A number can be taken out of the first maxima. -/
theorem first_add {T : Layered} {A : Mat} (h : T.x₀ ≤ T.x₁) (g : ℤ → ℤ) (c p : ℤ) : T.first A (fun x => g x - c) p + c = mx T.x₀ T.x₁ fun x => g x + A x p := by
  refine le_antisymm ?_ (High.mx_le h fun x h1 h2 => ?_)
  · obtain ⟨x, h1, h2, e⟩ := High.mx_mem (f := fun x => g x - c + A x p) h
    have := High.le_mx (f := fun x => g x + A x p) h1 h2
    unfold Layered.first; beta_reduce at e this ⊢; omega
  · have := High.le_mx (f := fun x => g x - c + A x p) h1 h2
    unfold Layered.first; beta_reduce at this ⊢; omega

theorem secondOld_good {T : Layered} {A C F : Mat} {h : ℤ → ℤ} {f : Entry} {n κ : ℕ} {W : ℤ} (hT : T.Fits A C h n κ W) {ver : ℤ → Steps (Option Ver)} {i₀ i₁ : ℤ} (hf : f.Reads (full i₀ i₁ T.x₀ T.x₁) F κ)
    (hv : ∀ i, i₀ ≤ i → i ≤ i₁ → (ver i).cost ≤ κ ∧ ∃ v, (ver i).val = some v ∧ T.Is A C v fun x => F i x - F i T.x₀) :
    ∃ I, (secondOld T ver f).Good T.p₀ T.p₁ T.z₀ T.z₁ i₀ i₁ (fun i p => mx T.x₀ T.x₁ fun x => F i x + A x p) C I (Low.twoReads.1.unit n κ + Low.oneReads.1.unit n κ + 2 * κ) := by
  obtain ⟨I, I1, I2⟩ := Low.twoReads.2 n κ T A C h W hT
  have sites : T.x₀ ≤ T.x₁ := hT.slab.sites.1
  have hc := fun i h1 h2 => hf i T.x₀ (feas_full.2 ⟨⟨h1, h2⟩, le_rfl, sites⟩)
  refine ⟨fun _ s w => ∃ w₀, I s.1 w₀ ∧ ∀ p, w p = w₀ p + s.2, ⟨fun i _ _ => firstOld_good.solver_mono (solver_lift I1) (by omega), fun i h1 h2 => ?_, fun i p h1 h2 h3 h4 => ?_, fun s z h1 h2 h3 h4 => ?_⟩⟩
  · obtain ⟨c1, v, c2, c3⟩ := hv i h1 h2
    obtain ⟨g1, g2⟩ := hc i h1 h2
    obtain ⟨k1, k2⟩ := I2 v _ c3
    simp only [secondOld, val_bind, val_pure, cost_bind, cost_pure, c2, Option.getD_some, g1]
    exact ⟨⟨_, k1, fun p => (first_add sites (F i) _ p).symm⟩, by omega⟩
  · obtain ⟨c1, v, c2, c3⟩ := hv i h1 h2
    obtain ⟨g1, g2⟩ := hc i h1 h2
    obtain ⟨k1, -, -, k2⟩ := Low.ask_first hT.slab hT.drops c3.one (p := p) ⟨h3, h4⟩
    simp only [secondOld, val_bind, val_pure, cost_bind, cost_pure, c2, Option.map_some, Option.getD_some, g1]
    exact ⟨by rw [k1]; exact first_add sites (F i) _ p, by omega⟩
  · have := hT.reads s z (feas_full.2 ⟨⟨h1, h2⟩, h3, h4⟩)
    exact ⟨this.1, this.2.trans (by omega)⟩

end RangeLIS.Short
