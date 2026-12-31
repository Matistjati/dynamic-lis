import RangeLIS.Machine.BelowPlace
import RangeLIS.Machine.BelowAskSpace
import RangeLIS.Machine.BelowStartStores

/-!
# Small pieces and leaves of the n^(4/9) structure: the room, and the readings of their indices

The conditions of a query and of a ticket ask for a room (`Space σ Y V`) and for readings of the indices that are at most `V` (`Eyes`, `Views`). Both follow from `BelowSafe.Place σ env` alone, for every `n ≥ 1`:

* `viewV env = 2 ^ 9 Λ ^ 3 + #words`, `Λ = Lam n` (`BelowPlace.lean`), covers every reading in small pieces and leaves. Every `V` from `viewV env` to `2 ^ 40 viewV env` is allowed below, so each user keeps its own.
* `Place.space_kit`, `Place.space_leaf`: the room of a small piece of a low or high term (`Y = coordN n`) and of a leaf (`Y = 2 leafH n + 2`).
* `eyes_of`: the readings of an index after `k` events are safe for all arguments, and at most `40 (cap + 1) ^ 2 (grown k + 1)`. For any `H`, `n`, `k`. `views_of`: the same for all indices of a piece.
* `Place.kit_deep`, `Place.leaf_deep`: the room of the indices (`Room`) after at most `4 E + highN n` events (small pieces, also in the private copy of a query), and at most `E` (leaves).
* `kit_views`, `ticket_views`, `leaf_views`, `leaf_term_views`: the pieces as they stand in an epoch.

NOT said here: that the weights of a piece (`Ink`) are read safely, and anything about steps or right answers. That `Place` can hold on a machine, and what the older `Wide.space` does not cover: `BelowSpaceTest.lean`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1100

namespace RangeLIS.Machine.BelowViews

open RangeLIS RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.Steps
open BlocksSafe (Far Room far_pos)
open BelowSafe (Place Lam)
open BelowStart (wd_fit nat_fit)
open Below.Ask (Space Doms Eyes Views)
open Piece (innerK span IndexSize Aged TermGeo Spot ShortX LegX)
open DynLIS.CubeBlock.K9 (grown)
open DynLIS.CubeBlock.K9 renaming cap → capK
open Odds (gridN)
open scoped Scale

variable {σ : Setting} {env : Env} {H k j n : ℕ} {q : Spot} {V : ℤ}

/-- An index has more room than its frame needs. -/
theorem span_le_cap (H n : ℕ) : 1 ≤ span H n ∧ span H n ≤ capK (span H n) (2 * H + 1) := by
  have h1 : (1 : ℤ) ≤ span H n := by unfold span; omega
  refine ⟨h1, ?_⟩
  unfold DynLIS.CubeBlock.K9.cap
  have p : span H n ≤ span H n ^ 2 := le_self_pow₀ h1 (by norm_num)
  have : (0 : ℤ) ≤ ((2 * H + 1 : ℕ) : ℤ) * span H n ^ 2 := by positivity
  nlinarith

/-! ### Readings of an index after `k` events -/

/-- The nine operations of the inner indices, with their conditions. -/
abbrev geoD (σ : Setting) : Doms ShortX LegX := ⟨Own.geo0 σ, Own.geo1 σ, Own.geo2 σ, Own.geo3 σ, Own.geo4 σ, Own.geo5 σ, Own.geo6 σ, Own.geo7 σ, Own.geo8 σ⟩

/-- **All readings of an index are safe and small.** -/
theorem eyes_of (R : Room σ (capK (span H q.n) (2 * H + 1)) (grown (span H q.n) (2 * H + 1) k)) (h : DynLIS.CubeBlock.K9.Room (span H q.n) q.n q.x₀ q.x₁) {G : TermGeo ShortX LegX} (hG : IndexSize H q.n k G)
    (hV : 40 * (capK (span H q.n) (2 * H + 1) + 1) ^ 2 * (grown (span H q.n) (2 * H + 1) k + 1) ≤ V) : Eyes σ innerK q (geoD σ) V G := by
  have c0 := DynLIS.CubeBlock.K9.cap_pos (P := span H q.n) (m := 2 * H + 1)
  have g0 := DynLIS.CubeBlock.K9.grown_pos (P := span H q.n) (m := 2 * H + 1) (k := k)
  have a0 : 0 ≤ (capK (span H q.n) (2 * H + 1) + 1) ^ 2 * (grown (span H q.n) (2 * H + 1) k + 1) := by positivity
  have hV' : (capK (span H q.n) (2 * H + 1) + 1) ^ 2 * (grown (span H q.n) (2 * H + 1) k + 1) ≤ V := by linarith
  have v0 : 0 ≤ V := a0.trans hV'
  have p := far_pos (σ := σ)
  have set : σ.fits (q.x₁ - q.x₀) = true ∧ σ.fits ((q.n + 1 : ℕ) : ℤ) = true := by
    have h1 := h.wide; have h2 := h.num; have c := (span_le_cap H q.n).2; have l := R.lin
    exact ⟨wd_fit (by omega), nat_fit (by push_cast; omega)⟩
  have leg : ∀ {Ls : Array (Option LegX)}, IndexSize H q.n k (.high Ls) → ∀ {i : ℕ} {s : LegX}, Ls[i]? = some (some s) → DynLIS.CubeBlock.K9.Leg (span H q.n) (2 * H + 1) k s :=
    fun {_} hL {i s} e => hL i s (by simp [Array.getD_eq_getD_getElem?, e])
  refine ⟨fun z x => ⟨fun _ _ => set, ?_⟩, fun i z t => ⟨fun _ _ _ _ _ _ => set, ?_⟩, fun i t x ht => ⟨fun _ _ _ _ _ _ => set, ?_⟩, fun z x => ?_, fun i z t => ?_, fun i t x => ?_⟩
  · rintro s rfl; exact BlocksSafe.short_read R h hG z x
  · rintro Ls rfl _ hk s rfl; exact BlocksSafe.leg_front (T := q.T) R h (leg hG hk) _ _
  · rintro Ls rfl _ hk s rfl; exact BlocksSafe.leg_back (T := q.T) R h (leg hG hk) (by rw [abs_le] at ht; omega) _
  · cases G with
    | high Ls => simp only [TermGeo.eyeS, val_pure, abs_zero]; exact v0
    | short s => exact (BlocksSafe.short_near h hG z x).trans hV
  · cases G with
    | short s => simp only [TermGeo.eyeA, val_pure, abs_zero]; exact v0
    | high Ls =>
      simp only [TermGeo.eyeA]
      split
      · rename_i s hk; exact (BlocksSafe.leg_near (T := q.T) (n := q.n) (l := q.x₀) (r := q.x₁) (leg hG hk) _ _).1.trans hV'
      · simp only [val_pure, abs_zero]; exact v0
  · cases G with
    | short s => simp only [TermGeo.eyeB, val_pure, abs_zero]; exact v0
    | high Ls =>
      simp only [TermGeo.eyeB]
      split
      · rename_i s hk; exact (BlocksSafe.leg_near (T := q.T) (n := q.n) (l := q.x₀) (r := q.x₁) (leg hG hk) _ _).2.trans hV'
      · simp only [val_pure, abs_zero]; exact v0

/-- **All readings of a piece**: of the indices of the installation, and of the present ones. -/
theorem views_of (R : Room σ (capK (span H q.n) (2 * H + 1)) (grown (span H q.n) (2 * H + 1) k)) (h : DynLIS.CubeBlock.K9.Room (span H q.n) q.n q.x₀ q.x₁)
    (hV : 40 * (capK (span H q.n) (2 * H + 1) + 1) ^ 2 * (grown (span H q.n) (2 * H + 1) k + 1) ≤ V) {s : Piece.Inst ShortX LegX} {g : Piece.Geo ShortX LegX} (hg : Aged H q.n k s g) : Views σ innerK q (geoD σ) V s g :=
  ⟨fun i B e => eyes_of R h (hg.birth i B e) hV, fun i G e => eyes_of R h (hg.geo i G e) hV⟩

/-! ### The number `V` -/

/-- **The bound for all values** that are read in a piece of an epoch. -/
def viewV (env : Env) : ℤ := 2 ^ 9 * Lam env.n ^ 3 + env.ws.length

theorem lam_cube (env : Env) : Lam env.n ≤ Lam env.n ^ 3 ∧ 2 ^ 64 ≤ Lam env.n := by
  refine ⟨le_self_pow₀ (BelowSafe.lam_one env.n) (by norm_num), ?_⟩
  have : (1 : ℤ) ≤ ((env.n : ℤ) + 2) ^ 5 := one_le_pow₀ (by omega)
  unfold Lam; omega

variable (P : Place σ env)

/-- The room for third powers of `Λ`. -/
theorem _root_.RangeLIS.Machine.BelowSafe.Place.cubic (P : Place σ env) : 2 ^ 100 * Lam env.n ^ 3 ≤ Far σ := by
  have h := BelowSafe.poly_le (x := (env.n : ℤ) + 2) (by omega) 292 708 15 45 P.far
  have e : 2 ^ 100 * Lam env.n ^ 3 = 2 ^ 292 * ((env.n : ℤ) + 2) ^ 15 := by unfold Lam; ring
  rw [e]; exact h

/-- `viewV` is far below `2 ^ (L / 2)`. -/
theorem _root_.RangeLIS.Machine.BelowSafe.Place.view_far (P : Place σ env) : 2 ^ 59 * viewV env ≤ Far σ := by
  have c := P.cubic; have v := P.votes; have a := lam_cube env
  unfold viewV; omega

section
include P

/-- **The room**, for positions up to `Y`. -/
theorem _root_.RangeLIS.Machine.BelowSafe.Place.space {Y : ℤ} (h1 : 1 ≤ Y) (h3 : 6 * Y ^ 3 + 2 ≤ Lam env.n) (v1 : viewV env ≤ V) (v2 : V ≤ 2 ^ 40 * viewV env) : Space σ Y V := by
  have f := P.view_far; have l := P.lin.1
  obtain ⟨a, b⟩ := lam_cube env
  have y : Y ≤ Y ^ 3 := le_self_pow₀ h1 (by norm_num)
  have w : 2 ^ 9 * Lam env.n ^ 3 ≤ viewV env := by unfold viewV; omega
  exact ⟨h1, by omega, by omega, by omega⟩

/-- **The room of a small piece** of a low or high term. -/
theorem _root_.RangeLIS.Machine.BelowSafe.Place.space_kit (v1 : viewV env ≤ V) (v2 : V ≤ 2 ^ 40 * viewV env) : Space σ (coordN env.n) V :=
  P.space (by have := (Words.coord_ge env.n).1; omega) P.words.big.slim v1 v2

/-- **The room of a leaf.** -/
theorem _root_.RangeLIS.Machine.BelowSafe.Place.space_leaf (v1 : viewV env ≤ V) (v2 : V ≤ 2 ^ 40 * viewV env) : Space σ (2 * leafH env.n + 2) V := P.space (by omega) P.words.leaf.2 v1 v2

omit P in
/-- The layers of a high term. -/
theorem layers_le (v1 : viewV env ≤ V) : (env.ws.length : ℤ) ≤ V := by
  have a := lam_cube env
  unfold viewV at v1; omega

/-- **What the statements about one name ask** (`hV` of `name_shift`, `name_apply`; more than the terms ask), for all names of an epoch and of a private copy. -/
theorem _root_.RangeLIS.Machine.BelowSafe.Place.names (hk : k ≤ 4 * env.E + highN env.n) (v1 : viewV env ≤ V) :
    Piece.cap (highN env.n + env.E) (readN env.n) (coordN env.n) + (highN env.n + env.E) + 6 * k + 20 ≤ V := by
  have b := P.words.big
  have c := b.cell; have h := b.high.2; have a := lam_cube env
  have k' : (k : ℤ) ≤ ((4 * env.E + highN env.n : ℕ) : ℤ) := by exact_mod_cast hk
  unfold viewV at v1; omega

/-- The room and the bound, if the numbers in the indices are at most `Λ`. -/
theorem _root_.RangeLIS.Machine.BelowSafe.Place.deep (d : Words.Deep H n k (Lam env.n)) (hj : j ≤ k) (v1 : viewV env ≤ V) : Room σ (capK (span H n) (2 * H + 1)) (grown (span H n) (2 * H + 1) j) ∧
    40 * (capK (span H n) (2 * H + 1) + 1) ^ 2 * (grown (span H n) (2 * H + 1) j + 1) ≤ V := by
  obtain ⟨d1, d2⟩ := d
  have c0 := DynLIS.CubeBlock.K9.cap_pos (P := span H n) (m := 2 * H + 1)
  have g0 := DynLIS.CubeBlock.K9.grown_pos (P := span H n) (m := 2 * H + 1) (k := j)
  have g1 : grown (span H n) (2 * H + 1) j ≤ Lam env.n := by
    refine le_trans ?_ d2
    unfold grown
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (DynLIS.CubeBlock.K9.step_pos (P := span H n) (m := 2 * H + 1)))
  have one := P.lin.2; have l := BelowSafe.lam_le env.n
  obtain ⟨p1, p2⟩ := span_le_cap H n
  refine ⟨P.room.mono (by omega) (d1.trans l) g0 (g1.trans l), le_trans ?_ v1⟩
  have sq : (capK (span H n) (2 * H + 1) + 1) ^ 2 ≤ (2 * Lam env.n) ^ 2 := pow_le_pow_left₀ (by omega) (by omega) 2
  have m : 40 * (capK (span H n) (2 * H + 1) + 1) ^ 2 * (grown (span H n) (2 * H + 1) j + 1) ≤ 40 * (2 * Lam env.n) ^ 2 * (2 * Lam env.n) :=
    mul_le_mul (mul_le_mul_of_nonneg_left sq (by norm_num)) (by omega) (by omega) (by positivity)
  have e : 40 * (2 * Lam env.n) ^ 2 * (2 * Lam env.n) = 320 * Lam env.n ^ 3 := by ring
  have a := (lam_cube env).1
  unfold viewV; omega

/-- **The room of the indices of a small piece**, after at most `4 E + highN n` events (`many env`). -/
theorem _root_.RangeLIS.Machine.BelowSafe.Place.kit_deep (hj : j ≤ 4 * env.E + highN env.n) (v1 : viewV env ≤ V) :
    Room σ (capK (span (gridN env.n) (gridN env.n)) (2 * gridN env.n + 1)) (grown (span (gridN env.n) (gridN env.n)) (2 * gridN env.n + 1) j) ∧
      40 * (capK (span (gridN env.n) (gridN env.n)) (2 * gridN env.n + 1) + 1) ^ 2 * (grown (span (gridN env.n) (gridN env.n)) (2 * gridN env.n + 1) j + 1) ≤ V := P.deep P.words.big.inner hj v1

/-- **The room of the indices of a leaf**, after at most `E` events. -/
theorem _root_.RangeLIS.Machine.BelowSafe.Place.leaf_deep (hj : j ≤ env.E) (v1 : viewV env ≤ V) : let n := env.X + 2 * env.n + T⟮env.R⟯
    Room σ (capK (span (leafH env.n) n) (2 * leafH env.n + 1)) (grown (span (leafH env.n) n) (2 * leafH env.n + 1) j) ∧
      40 * (capK (span (leafH env.n) n) (2 * leafH env.n + 1) + 1) ^ 2 * (grown (span (leafH env.n) n) (2 * leafH env.n + 1) j + 1) ≤ V := P.deep P.words.deep hj v1

/-! ### The pieces of an epoch -/

omit P in
/-- The strip of a version. -/
theorem kit_strip {g : PieceI} (hg : VerL env env.E j g) : g.q.n = gridN env.n ∧ DynLIS.CubeBlock.K9.Room (span (gridN env.n) g.q.n) g.q.n g.q.x₀ g.q.x₁ := by
  obtain ⟨⟨⟨⟨-, ⟨F, e, f⟩, -, -⟩, -, -, qn⟩, -⟩, -⟩ := hg
  obtain ⟨f1, f2, -, -, -, f6⟩ := f
  have x0 : g.q.x₀ = F.x₀ := by rw [e]; rfl
  have x1 : g.q.x₁ = F.x₁ := by rw [e]; rfl
  have s0 : span (gridN env.n) g.q.n = 2 * (gridN env.n : ℤ) + 2 + (gridN env.n : ℤ) := by rw [qn]; rfl
  refine ⟨qn, ?_, ?_, ?_⟩
  · rw [s0, qn]; omega
  · rw [s0, x0, abs_le]; omega
  · rw [s0, x0, x1, abs_le]; omega

/-- **The indices of a version of a small piece**, for any present indices `T` after at most `j` events. -/
theorem kit_views (hj : j ≤ 4 * env.E + highN env.n) (v1 : viewV env ≤ V) {g : PieceI} (hg : VerL env env.E k g) {T : Piece.Geo ShortX LegX} (hT : Aged (gridN env.n) (gridN env.n) j g.s T) : Views σ innerK g.q (geoD σ) V g.s T := by
  obtain ⟨qn, r⟩ := kit_strip hg
  obtain ⟨a, b⟩ := P.kit_deep hj v1
  exact views_of (by rw [qn]; exact a) r (by rw [qn]; exact b) (by rw [qn]; exact hT)

/-- **The indices of a ticket**, before and after the event. -/
theorem ticket_views (hj : j ≤ 4 * env.E + highN env.n) (v1 : viewV env ≤ V) {t : TicketI} (ht : TktL env env.E j t) : Views σ innerK t.old.q (geoD σ) V t.old.s t.t.g ∧ Views σ innerK t.old.q (geoD σ) V t.old.s t.t.g' := by
  obtain ⟨⟨⟨-, v⟩, a, b, c⟩, sh⟩ := ht
  have hg : VerL env env.E j t.old := ⟨⟨v, a⟩, sh⟩
  exact ⟨kit_views P hj v1 hg b, kit_views P hj v1 hg c⟩

/-- **The indices of a leaf.** -/
theorem leaf_views {N : ℕ} (hk : k ≤ env.E) (v1 : viewV env ≤ V) {x : LeafSt ShortI LegI} (h : LeafSize env N k x) : Views σ innerK x.q (geoD σ) V x.s x.g := by
  obtain ⟨t, e, -, -⟩ := h.spot
  have qn : x.q.n = env.X + 2 * env.n + T⟮env.R⟯ := by rw [e, leafSpot_eq]
  obtain ⟨a, b⟩ := P.leaf_deep hk v1
  refine views_of (H := leafH env.n) (by rw [qn]; exact a) ⟨?_, ?_, ?_⟩ (by rw [qn]; exact b) h.inside
  · change _ ≤ 2 * (leafH env.n : ℤ) + 2 + (x.q.n : ℤ); omega
  · rw [e, leafSpot_eq]; change |(0 : ℤ)| ≤ 2 * (leafH env.n : ℤ) + 2 + _; rw [abs_zero]; positivity
  · change _ ≤ 2 * (leafH env.n : ℤ) + 2 + (x.q.n : ℤ)
    rw [qn, e, leafSpot_eq, abs_le]; dsimp only; push_cast; have : (0 : ℤ) ≤ (env.R : ℤ) ^ 4 := by positivity
    omega

/-- The same for a leaf as it stands in an epoch. -/
theorem leaf_term_views (hk : k ≤ env.E) (v1 : viewV env ≤ V) {x : leafTerms.State} (h : TermSize env k (.leaf x)) : Views σ innerK x.q (geoD σ) V x.s x.g := by
  obtain ⟨j, hj, s⟩ := h
  exact leaf_views P (hj.trans hk) v1 s

end

end RangeLIS.Machine.BelowViews
