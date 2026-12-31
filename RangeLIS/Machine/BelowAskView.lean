import RangeLIS.Machine.BelowSafeTerm

/-!
# A query of the n^(4/9) structure fits into words (6): one term of a name, and the maximum of a name

A name (`Piece.Name`) is all terms of a piece for one vector of weights. `PlotOk`: an installed piece. `NameOk`: a name after `k` changes.

* `termOf_view`, `termOf_ok`: a term of a name, found or made. `name_ask`: **the maximum at `j`**, at any place `j`. `tie_ok`: the test of a ticket.
* `raw_ok`: a pair without a name.

It uses the statements about one term in `BelowSafeTerm.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Below.Ask

open RangeLIS RangeLIS.BelowHalf RangeLIS.Steps
open BlocksSafe (Far Top far_top far_pos)
open BelowStart (TabOk table_get table_put vec_get)
open C.RangeLIS.BelowHalf

variable {σ : Setting} {σs σl : Type} {K : Piece.Inner σs σl} {q : Piece.Spot} {I : Piece.Ink} {D : Doms σs σl} {I0 : ℤ → ℤ → Prop} {I1 : ℤ → Prop} {Y V W M₀ : ℤ} {k d : ℕ}
  {s : Piece.Inst σs σl} {g : Piece.Geo σs σl} {v : Piece.Name}

/-- **An installed piece.** -/
structure PlotOk (K : Piece.Inner σs σl) (q : Piece.Spot) (I : Piece.Ink) (Y V W M₀ : ℤ) (d : ℕ) (s : Piece.Inst σs σl) : Prop where
  small : Piece.Small K q I s W M₀ Y
  near : Piece.Near Y s
  shape : Piece.Shape d (2 * Y + 3) s
  layers : (d : ℤ) ≤ V
  zero : 0 ≤ M₀

/-- **A name after `k` changes.** -/
structure NameOk (Y W M₀ : ℤ) (k : ℕ) (v : Piece.Name) : Prop where
  after : v.After W M₀ Y k
  sites : v.Sites Y
  lo : |v.lo| ≤ Y
  ends : v.b.In Y

/-- An entry of the piece. -/
def Fine (Y : ℤ) (e : Entry) : Prop := e.term.In Y ∧ e.term.Near Y

theorem PlotOk.fine (h : PlotOk K q I Y V W M₀ d s) (y : ℤ) : ∀ e ∈ (nearS y s.p).val, Fine Y e := fun e he =>
  have := Piece.near_entries y s.p e he
  ⟨h.near.term e this, h.small.term e this⟩

theorem slim_ok (R : Space σ Y V) {α : Type} {T : Store.Table α} (h : T.Slim Y) : TabOk σ T := by
  have a := h.1; have b := h.2.1; have c := R.cube; have p := far_pos (σ := σ)
  generalize Y ^ 3 = c3 at *
  exact ⟨by rw [a]; unfold BelowStart.Wd; rw [abs_zero]; omega, by unfold BelowStart.Wd; rw [abs_le] at *; omega⟩

theorem geoAt_ok (R : Space σ Y V) (hS : Piece.Near Y s) (hg : g.Slim Y) (id : ℕ) : Piece.geoAt.Safe σ σs σl s g id :=
  ⟨table_get (slim_ok R hg) _, table_get (slim_ok R hS.tab) _, fun _ _ => by unfold C.Option.map.Safe; intros; trivial⟩

theorem geoAt_view (hG : Views σ K q D V s g) {id : ℕ} {G : Piece.TermGeo σs σl} (e : (Piece.geoAt s g id).val = some G) : Eyes σ K q D V G := by
  simp only [Piece.geoAt, val_bind] at e
  split at e
  · rename_i G' h
    simp only [val_pure, Option.some.injEq] at e
    exact e ▸ hG.geo _ _ h
  · simp only [val_bind, val_pure, Option.map_eq_some_iff] at e
    obtain ⟨B, h, rfl⟩ := e
    exact hG.birth _ _ h

section Name

variable (R : Space σ Y V) (hV : Piece.cap W M₀ Y + W + 6 * k + 14 ≤ V) (hI : InkOk Y W q I I0 I1) (h : PlotOk K q I Y V W M₀ d s) (hG : Views σ K q D V s g) (hg : g.Slim Y) (hv : NameOk Y W M₀ k v)

include h hG in
theorem PlotOk.term_ok {e : Entry} (he : Fine Y e) {B : Piece.Birth σs σl} (b : (s.birth.get e.id).val = some B) : TermOk σ K q D Y V M₀ e.term B where
  small := h.small.birth _ _ b
  near := h.near.birth _ _ b
  eyes := hG.birth _ _ b
  layers Ls l := (Nat.cast_le.2 (h.shape.layers _ _ b Ls l)).trans h.layers
  thin := h.shape.thin _ _ b
  inside := he.1
  below := he.2

omit R in
include h hG hv in
/-- **A term of a name** has everything that the statements about one term ask. -/
theorem termOf_view {e : Entry} (he : Fine Y e) {U : Piece.View σs σl} (u : (Piece.termOf K q I s g v e).val = some U) :
    TermOk σ K q D Y V M₀ e.term U.B ∧ Eyes σ K q D V U.G ∧ U.N.After (Piece.cap W M₀ Y) W k ∧ U.N.Sites Y := by
  have a := (Piece.termOf_size h.small he.2 hv.after U u).1
  have b := Piece.termOf_sites h.near he.1 hv.sites U u
  suffices c : (s.birth.get e.id).val = some U.B ∧ (Piece.geoAt s g e.id).val = some U.G from ⟨h.term_ok hG he c.1, geoAt_view hG c.2, a, b⟩
  simp only [Piece.termOf, val_bind, val_ite] at u
  split_ifs at u
  split at u
  · rename_i B G N h1 h2 h3
    simp only [val_pure, Option.some.injEq] at u
    subst u; exact ⟨h1, h2⟩
  · rename_i B G h1 h2 h3
    simp only [val_bind, val_pure, Option.map_eq_some_iff] at u
    obtain ⟨N, -, rfl⟩ := u
    exact ⟨h1, h2⟩
  · simp at u

omit R in
include hI hv in
/-- The first site of a term in a name, and the bound for its weights. -/
theorem site_near {e : Entry} (he : Fine Y e) : |max v.lo e.term.l| ≤ Y + 2 ∧ 0 ≤ W := by
  have a := abs_le.1 hv.lo; have b := abs_le.1 he.1.1
  exact ⟨by rw [abs_le]; omega, (abs_nonneg _).trans (hI.size 0 0)⟩

include R hV hI h hG hg hv

theorem termOf_ok {e : Entry} (he : Fine Y e) : Piece.termOf.Safe σ σs σl K q I s g v e D.s0 D.s1 D.s2 D.s3 D.l0 D.l1 D.l2 D.l3 D.l4 I0 I1 := by
  obtain ⟨n, w⟩ := site_near hI hv he
  refine ⟨fun _ => table_get (slim_ok R h.near.tab) _, fun _ => geoAt_ok R h.near hg _, fun _ => table_get (slim_ok R hv.sites.2.1) _, ?_, ?_, ?_⟩
  · rintro - _ - _ - B - G -; exact hI.wt _ _ hv.sites.1 n
  · rintro - _ rfl _ - B b G - w -; exact term_make R (by omega) hI (h.term_ok hG he b) hv.sites.1 w
  · rintro - _ - _ - B - G - _ - _ -; unfold C.Option.map.Safe; intros; trivial

theorem name_vec {z : ℤ} (hz : |z| ≤ Y + 2) : Store.Vec.get.Safe σ (Piece.Name.cold I v) v.b z (I0 v.i) (fun _ _ => True) := by
  have w := (abs_nonneg _).trans (hI.size 0 0)
  obtain ⟨r, -⟩ := Max.room R
  have a := hv.ends.1; have b := hv.ends.2.1
  have c : (v.cold I).Small W := ⟨fun i => hI.size v.i i, fun _ _ => by simpa [Piece.Name.cold, Store.Cold.points] using w⟩
  have cp := Piece.cap_pos (k := k) hI.size h.zero h.near.pos
  have p := far_pos (σ := σ); have y := R.one
  exact vec_get c le_rfl (by omega) (hI.wt _ _ hv.sites.1 hz) (by unfold BelowStart.Wd; omega) (by unfold BelowStart.Wd; rw [abs_le] at *; omega) hv.after.b

theorem askOne_ok (j : ℤ) {e : Entry} (he : Fine Y e) : Piece.askOne.Safe σ σs σl K q I s g v j e D.s0 D.s1 D.s2 D.s3 D.l0 D.l1 D.l2 D.l3 D.l4 I0 I1 := by
  obtain ⟨n, w⟩ := site_near hI hv he
  have c : (v.cold I).Small W := ⟨fun i => hI.size v.i i, fun _ _ => by simpa [Piece.Name.cold, Store.Cold.points] using w⟩
  refine ⟨fun _ => termOf_ok R hV hI h hG hg hv he, ?_, ?_, ?_⟩
  · rintro - _ rfl U u
    obtain ⟨a, b, c, d⟩ := termOf_view h hG hv he u
    exact term_ask R (by omega) hI a b c d j
  · rintro - _ - U -; exact name_vec R hV hI h hG hg hv n
  · rintro - _ rfl U u _ rfl _ rfl
    unfold C.Option.map.Safe
    intro x hx
    obtain ⟨a, -, b, -⟩ := termOf_view h hG hv he u
    have x1 := Piece.askTerm_size hI.size a.small he.2 U.G b j x hx
    have x2 := Store.Vec.get_size c le_rfl hv.after.b (max v.lo e.term.l)
    exact R.fits (by have := R.one; have := R.le; rw [abs_le] at *; omega)

/-- **The maximum of a name at `j`.** -/
theorem name_ask (j : ℤ) : Piece.ask.Safe σ σs σl K q I s g v j D.s0 D.s1 D.s2 D.s3 D.l0 D.l1 D.l2 D.l3 D.l4 I0 I1 := by
  rintro _ rfl
  exact traverseL_safe σ fun e he => askOne_ok R hV hI h hG hg hv j (h.fine j e he)

theorem tie_ok (j : ℤ) {e : Entry} (he : Fine Y e) : Piece.tie.Safe σ σs σl K q I s g v e j D.s0 D.s1 D.s2 D.s3 D.l0 D.l1 D.l2 D.l3 D.l4 I0 I1 :=
  ⟨askOne_ok R hV hI h hG hg hv j he, name_ask R hV hI h hG hg hv j⟩

end Name

/-- **A pair without a name.** -/
theorem raw_ok (R : Space σ Y V) (near : Piece.Near Y s) (h : Piece.Layered d s) (hd : (d : ℤ) ≤ V) (hG : Views σ K q D V s g) (hg : g.Slim Y) (i j : ℤ) :
    Piece.raw.Safe σ σs σl K q s g i j D.s0 D.s1 D.s2 D.s3 D.l0 D.l1 D.l2 D.l3 D.l4 := by
  have r := R.val; have r1 := R.one; have r2 := R.le
  refine ⟨?_, fun _ _ e _ => geoAt_ok R near hg _, fun _ _ e _ => table_get (slim_ok R near.tab) _, ?_, ?_⟩
  · rintro _ rfl; exact filterL_safe σ fun _ _ => trivial
  · rintro _ - e - _ rfl _ - G b - - - - - T -; exact (geoAt_view hG b).s i j
  · rintro _ - e - _ rfl _ rfl G b B b' T G' rfl Ls rfl
    have E := geoAt_view hG b
    have l := h _ _ b' Ls rfl
    refine BelowStart.each_safe (by omega) fun x _ L hL => BelowStart.each_safe ?_ fun p hp => ⟨fun _ _ _ => E.a x i p, fun _ _ _ => E.b x p j ?_, ?_⟩
    · have := ((near.birth _ _ b').high Ls rfl x L hL).size; omega
    · have := ((near.birth _ _ b').high Ls rfl x L hL).size; rw [abs_le]; omega
    · rintro _ - - _ rfl _ rfl
      have a := E.an x i p; have b := E.bn x p j
      exact R.fits (by rw [abs_le] at *; omega)

end RangeLIS.Machine.Below.Ask
