import RangeLIS.Machine.BelowAskName
import RangeLIS.Machine.BelowAskRoot
import RangeLIS.Machine.BelowSafeTicketEyes

/-!
# A ticket and a wave at a name, n^(4/9) structure

The small pieces of the program (`kitS env`) hold numbers that the size theorems bound: `VerL` for a version, `TktL` for a ticket, `NameK` for a name. Here this becomes what the theorems about one name ask (`BelowAskName.lean`), and then:

* **`kit_apply`**: a ticket (one point enters or leaves the piece) at a name. **`kit_shift`**: a wave (the weights of an interval change by one) at a name. Both for at most `4 E + highN n` changes, that is what a strand of an assignment and the
  private copy of a query can have.
* `eyeN env`: the bound for all values in a piece. `space_of`: positions up to `coordN n` and values up to `eyeN env` have room. `plot_of`, `views_kit`, `ink_of`: the installation, its readings, its weights. `name_of`: a name.
  `weight_ok`: one weight is read. A query uses the same lemmas; what a pair without a name needs (`raw_ok`) is in `plot_of` and `views_kit`.

It is not said that the new name or the wave is right, and nothing about the time.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowTicket

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.BelowHalf.Route RangeLIS.Steps BlocksSafe
open Piece (innerK span)
open Route.OfPiece (ink vecs)
open Odds (gridN)
open BelowSafe (Place Lam)
open Below.Ask (Space PlotOk NameOk InkOk Views)

variable {σ : Setting} {env : Env} {j k : ℕ}

/-- **The bound for all values** in a small piece: readings, maxima, and the number of layers. -/
def eyeN (env : Env) : ℤ := 2 ^ 10 * Lam env.n ^ 3 + env.ws.length

/-- **Positions up to `coordN n`, values up to `eyeN env`.** -/
theorem space_of (H : Place σ env) : Space σ (coordN env.n) (eyeN env) := by
  obtain ⟨l, l1⟩ := H.lin
  have b := H.words.big
  have s := b.slim; have c := b.coord; have c1 := (Words.coord_ge env.n).1
  have v := H.votes
  have r := H.room.lin.2.2.1
  have e : 2 ^ 120 * Lam env.n ^ 3 ≤ (2 ^ 40 * Lam env.n ^ 2 + 1) ^ 2 * (2 ^ 40 * Lam env.n ^ 2 + 1) := by
    have a : 2 ^ 40 * Lam env.n ≤ 2 ^ 40 * Lam env.n ^ 2 + 1 := by nlinarith
    calc 2 ^ 120 * Lam env.n ^ 3 = (2 ^ 40 * Lam env.n) ^ 2 * (2 ^ 40 * Lam env.n) := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by omega) a 2) a (by omega) (by positivity)
  have m : Lam env.n ≤ Lam env.n ^ 3 := le_self_pow₀ l1 (by norm_num)
  have w : (0 : ℤ) ≤ env.ws.length := Int.natCast_nonneg _
  unfold eyeN
  generalize Lam env.n ^ 3 = L3 at *
  generalize (2 ^ 40 * Lam env.n ^ 2 + 1) ^ 2 * (2 ^ 40 * Lam env.n ^ 2 + 1) = x at *
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- The bound for the weights at the cuts, for one name after `k` changes. -/
theorem name_room (H : Place σ env) (hk : k ≤ 4 * env.E + highN env.n) :
    Piece.cap ((highN env.n : ℤ) + env.E) (readN env.n) (coordN env.n) + ((highN env.n : ℤ) + env.E) + 6 * k + 20 ≤ eyeN env ∧
      Piece.cap ((highN env.n : ℤ) + env.E) (readN env.n) (coordN env.n) + 5 * ((4 * env.E + highN env.n : ℕ) : ℤ) + 6 ≤ eyeN env := by
  have l1 := H.lin.2
  have b := H.words.big
  have c := b.cell; have w := b.high; have p := b.par.1
  have m : Lam env.n ≤ Lam env.n ^ 3 := le_self_pow₀ l1 (by norm_num)
  have w0 : (0 : ℤ) ≤ env.ws.length := Int.natCast_nonneg _
  have hk' : (k : ℤ) ≤ ((4 * env.E + highN env.n : ℕ) : ℤ) := by exact_mod_cast hk
  have z : (0 : ℤ) ≤ ((4 * env.E + highN env.n : ℕ) : ℤ) := Int.natCast_nonneg _
  unfold eyeN
  generalize Lam env.n ^ 3 = L3 at *
  generalize ((4 * env.E + highN env.n : ℕ) : ℤ) = y at *
  generalize Piece.cap ((highN env.n : ℤ) + env.E) (readN env.n) (coordN env.n) = u at *
  exact ⟨by omega, by omega⟩

/-- **The room for the indices of a piece** after at most `4 E + highN n` events. -/
theorem kit_room (H : Place σ env) (hk : k ≤ 4 * env.E + highN env.n) :
    Room σ (DynLIS.CubeBlock.K9.cap (span (gridN env.n) (gridN env.n)) (2 * gridN env.n + 1)) (DynLIS.CubeBlock.K9.grown (span (gridN env.n) (gridN env.n)) (2 * gridN env.n + 1) k) ∧ eyeV (gridN env.n) (gridN env.n) k ≤ eyeN env := by
  obtain ⟨a, b⟩ := H.words.big.inner
  have l1 := H.lin.2
  have la := BelowSafe.lam_le env.n
  have g0 := DynLIS.CubeBlock.K9.grown_pos (P := span (gridN env.n) (gridN env.n)) (m := 2 * gridN env.n + 1) (k := k)
  have g : DynLIS.CubeBlock.K9.grown (span (gridN env.n) (gridN env.n)) (2 * gridN env.n + 1) k ≤ Lam env.n := by
    refine le_trans ?_ b
    unfold DynLIS.CubeBlock.K9.grown
    have := DynLIS.CubeBlock.K9.step_pos (P := span (gridN env.n) (gridN env.n)) (m := 2 * gridN env.n + 1)
    have hk' : (k : ℤ) ≤ ((4 * env.E + highN env.n : ℕ) : ℤ) := by exact_mod_cast hk
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hk' this)
  have c1 : 1 ≤ DynLIS.CubeBlock.K9.cap (span (gridN env.n) (gridN env.n)) (2 * gridN env.n + 1) := by
    have p : (1 : ℤ) ≤ span (gridN env.n) (gridN env.n) ^ 2 := one_le_pow₀ (by unfold span; omega)
    unfold DynLIS.CubeBlock.K9.cap; push_cast; nlinarith
  refine ⟨H.room.mono c1 (a.trans la) g0 (g.trans la), (eyeV_le a g l1).trans ?_⟩
  have : (0 : ℤ) ≤ Lam env.n ^ 3 := pow_nonneg (by omega) _
  have w0 : (0 : ℤ) ≤ env.ws.length := Int.natCast_nonneg _
  unfold eyeN; omega

/-! ### A version -/

/-- **The installation of a version.** -/
theorem plot_of (H : Place σ env) {g : PieceI} (hg : VerL env env.E j g) :
    PlotOk innerK g.q (ink vecs g.roots) (coordN env.n) (eyeN env) ((highN env.n : ℤ) + env.E) (readN env.n) env.ws.length g.s := by
  obtain ⟨⟨⟨⟨small, -⟩, near, -, -⟩, -⟩, sh⟩ := hg
  have l1 := H.lin.2
  have e : (2 : ℤ) * coordN env.n + 3 = 4 * gridN env.n + 7 := by unfold coordN; ring
  have : (0 : ℤ) ≤ Lam env.n ^ 3 := pow_nonneg (by omega) _
  exact ⟨small, near, by rw [e]; exact sh, by unfold eyeN; omega, readN_pos _⟩

/-- The place of a small piece in the grid. -/
theorem strip_of {g : PieceI} (hg : VerL env env.E j g) : DynLIS.CubeBlock.K9.Room (span (gridN env.n) (gridN env.n)) g.q.n g.q.x₀ g.q.x₁ := by
  obtain ⟨⟨⟨⟨-, ⟨F, e, f⟩, -, -⟩, -, -, qn⟩, -⟩, -⟩ := hg
  obtain ⟨f1, f2, -, -, -, f6⟩ := f
  have x0 : g.q.x₀ = F.x₀ := by rw [e]; rfl
  have x1 : g.q.x₁ = F.x₁ := by rw [e]; rfl
  have s0 : span (gridN env.n) (gridN env.n) = 2 * (gridN env.n : ℤ) + 2 + (gridN env.n : ℤ) := rfl
  exact ⟨by rw [s0, qn]; omega, by rw [s0, x0, abs_le]; omega, by rw [s0, x0, x1, abs_le]; omega⟩

/-- **The readings of the indices of a version**, for any tables that have had at most `k` events: those of the version, or the two of a ticket. -/
theorem views_kit (H : Place σ env) (hj : j ≤ 4 * env.E + highN env.n) {g : PieceI} (hg : VerL env env.E k g) {T : Piece.Geo ShortI LegI} (hT : Piece.Aged (gridN env.n) (gridN env.n) j g.s T) :
    Views σ innerK g.q (innerD σ) (eyeN env) g.s T := by
  obtain ⟨a, b⟩ := kit_room H hj
  exact views_of a (strip_of hg) b hT

/-- **The weights of a version**: safe at positions up to `coordN n + 2`. -/
theorem ink_of (H : Place σ env) {g : PieceI} (hg : VerL env env.E j g) : InkOk (coordN env.n) ((highN env.n : ℤ) + env.E) g.q (ink vecs g.roots) (fun i z => σ.Half i ∧ σ.Half z) σ.Half := by
  obtain ⟨⟨⟨⟨small, ⟨F, e, f⟩, size, -⟩, -, -, qn⟩, -⟩, -⟩ := hg
  have s := space_of H
  have f1 := s.val; have f2 := s.le; have f3 := s.one
  have half := fun z => H.room.half (z := z)
  have cg := (Words.coord_ge env.n).2
  have n0 : g.q.n0 = 0 := by rw [e]; rfl
  have n1 : g.q.n1 = (g.roots.size : ℤ) - 1 := by rw [e]; rfl
  have b : g.q.b = F.b := by rw [e]; rfl
  have r : (g.roots.size : ℤ) ≤ gridN env.n := by exact_mod_cast size
  refine ⟨small.wt, fun i z hi hz => ⟨(half i).2 (by omega), (half z).2 (by omega)⟩, fun i hi => (half i).2 (by omega), ⟨by rw [n0, abs_zero]; omega, by rw [n1, abs_le]; omega⟩, ?_, by rw [qn]; omega⟩
  rw [b]; exact f.2.2.2.1.trans (by omega)

/-- One weight is read. -/
theorem weight_ok (H : Place σ env) {g : PieceI} (hg : VerL env env.E j g) {i : ℕ} {z : ℤ} (hz : σ.Half z) {p : ℤ × Root} (hp : g.roots[i]? = some p) : Own.kitRd σ env p.2 z := by
  have r := hg.1.1.1.2.roots p (Array.mem_of_getElem? hp)
  have a := H.room.half.1 hz
  exact Below.Ask.kit_rd H (k := env.E) (by omega) r.2 (by have := far_pos (σ := σ); omega)

/-! ### A name -/

theorem vec_in_mono {A B : ℤ} (h : A ≤ B) {v : Store.Vec} (hv : v.In A) : v.In B := by
  obtain ⟨a, b, c⟩ := hv
  refine ⟨a.trans h, b.trans h, c.trans ?_⟩
  unfold DynLIS.CubeOuter.lg
  exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.log_mono_right (by omega)))

/-- **A name after `k` changes.** -/
theorem name_of {v : NameI} (hv : NameK env env.E k v) : NameOk (coordN env.n) ((highN env.n : ℤ) + env.E) (readN env.n) k v.v := by
  obtain ⟨⟨a, q⟩, s⟩ := hv
  have cg : (gridN env.n : ℤ) ≤ coordN env.n := by unfold coordN; omega
  exact ⟨a, s, q.low.trans cg, vec_in_mono cg q.ends⟩

/-! ### The two operations -/

/-- **A wave at a name**: the weights between its ends change by one. -/
theorem kit_shift (H : Place σ env) (hj : j ≤ 4 * env.E + highN env.n) (hk : k ≤ 4 * env.E + highN env.n) {g : PieceI} (hg : VerL env env.E j g) {v : NameI} (hv : NameK env env.E k v) {e : Wave}
    (he : e.Near (Piece.cap ((highN env.n : ℤ) + env.E) (readN env.n) (coordN env.n) + 5 * ((4 * env.E + highN env.n : ℕ) : ℤ) + 3)) : Own.kitShift σ env g v e := by
  obtain ⟨a, b⟩ := name_room H hk
  have op := Below.Ask.name_shift (space_of H) a (ink_of H hg) (plot_of H hg) (views_kit H hj hg hg.1.2) hg.1.1.2.2.1.slim (name_of hv) e.up (show |e.lo| + 3 ≤ eyeN env by have := he.1; omega) (show |e.hi| + 3 ≤ eyeN env by have := he.2; omega)
  exact fun _ _ => ⟨fun a z h _ p hp => weight_ok H hg h.2 hp, fun _ _ _ _ _ _ _ => op⟩

/-- **A ticket at a name**: one point enters or leaves the piece. -/
theorem kit_apply (H : Place σ env) (hj : j ≤ 4 * env.E + highN env.n) (hk : k ≤ 4 * env.E + highN env.n) {t : TicketI} (ht : TktL env env.E j t) {v : NameI} (hv : NameK env env.E k v) : Own.kitApply σ env t v := by
  have hg : VerL env env.E j t.old := ⟨⟨ht.1.1.2, ht.1.2.1⟩, ht.2⟩
  obtain ⟨⟨⟨⟨⟨-, near⟩, -, tin⟩, ⟨-, -, -, qn⟩⟩, -, a1, a2⟩, -⟩ := ht
  have op := Below.Ask.name_apply (space_of H) (name_room H hk).1 (ink_of H hg) (plot_of H hg) (views_kit H hj hg a1) (views_kit H hj hg a2) (by rw [qn]; exact tin) near (name_of hv)
  exact fun _ => ⟨fun a z h _ p hp => weight_ok H hg h.2 hp, fun _ _ _ _ => op⟩

end RangeLIS.Machine.BelowTicket
