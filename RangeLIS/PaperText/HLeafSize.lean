import RangeLIS.PaperText.HLeaf
import RangeLIS.BelowHalf.SizeWordsTerm

/-!
# The numbers in a leaf of the text are small (a section of an earlier version of the text, *Space*)

For `leafT O` this is what `BelowHalf/SizeLeaf.lean` and `Words.leaf_of` are for the leaves of the library. The points are now in a search tree, so nothing is merged. The small piece `O` is any one: `PieceSized O env W` says which numbers it has after `k`
events, and the piece of the library is an instance (`innerSized`).

* `LeafSizeT W env k x`: the state `x` of a leaf after `k` events. `leaf_newT`: the start. `leaf_pushT`: one event, also one after which the piece is built again. This holds for all random numbers, right or wrong.
* `leafWords`: the list of all numbers of the state, with a name for every field. `leaf_ofT`: all of them are at most `B`, with the library's condition `Words.Room env B`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below
open scoped RangeLIS.BelowHalf.Scale
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame WaveLIS
open RangeLIS.BelowHalf.Route (Shelf Fair fill_fair)
open RangeLIS.BelowHalf.Piece (Spot PieceOps innerK pieceOps Aged Near)
open RangeLIS.BelowHalf.Words (Room)

variable {ι γ τ ν : Type} {O : PieceOps ι γ τ ν} {W : Spot → ℕ → ι → γ → Prop} {env : Env} {k : ℕ}

/-- **The numbers of a small piece without inputs**: `W q k s g` holds after at most `k` events, for the points and the heights that occur in a leaf. -/
structure PieceSized (O : PieceOps ι γ τ ν) (env : Env) (W : Spot → ℕ → ι → γ → Prop) : Prop where
  build : ∀ (t : Term) (Z : List Point), |t.l| ≤ leafH env.n → |t.w| ≤ leafH env.n → Spread (leafH env.n) Z → Z.length ≤ 2 * leafH env.n + 1 →
    W (leafSpot env t) 0 (O.build (leafSpot env t) (noInk (leafSpot env t)) Z).val.1 (O.build (leafSpot env t) (noInk (leafSpot env t)) Z).val.2
  more : ∀ {q : Spot} {k k' : ℕ} {s : ι} {g : γ}, k ≤ k' → W q k s g → W q k' s g
  edit : ∀ {q : Spot} {k : ℕ} {s : ι} {g : γ} (z : Point) (up : Bool), W q k s g → |z.1| ≤ leafH env.n → |z.2| ≤ leafH env.n → W q (k + 1) s (O.edit q s g z up).val.1

/-- **The state of a leaf after `k` events.** -/
structure LeafSizeT (W : Spot → ℕ → ι → γ → Prop) (env : Env) (k : ℕ) (x : LeafStT ι γ) : Prop where
  spot : ∃ t : Term, x.q = leafSpot env t ∧ |t.l| ≤ leafH env.n ∧ |t.w| ≤ leafH env.n
  pts : Fair (leafH env.n) 0 env.X x.pts
  age : x.age ≤ T⟮env.R⟯
  piece : W x.q k x.s x.g

/-- The start. -/
theorem leaf_newT (hO : PieceSized O env W) {e : Entry} (h1 : |e.term.l| ≤ leafH env.n) (h2 : |e.term.w| ≤ leafH env.n) (hZ : Spread (leafH env.n) e.pts) (hl : e.pts.length ≤ 2 * leafH env.n + 1) :
    LeafSizeT W env 0 ((leafT O).build env e).val := by
  have b := hO.build e.term e.pts h1 h2 hZ hl
  simp only [leafT, leafStartT, val_bind, val_pure]
  exact ⟨⟨e.term, rfl, h1, h2⟩, fill_fair _ fun z hz => (hZ z hz).2, Nat.zero_le _, b⟩

/-- **One event**, right or wrong. -/
theorem leaf_pushT (hO : PieceSized O env W) (hX : env.X ≤ leafH env.n) {x : LeafStT ι γ} (h : LeafSizeT W env k x) {z : Point} (hz : |z.1| ≤ leafH env.n ∧ |z.2| ≤ leafH env.n) (up : Bool) :
    LeafSizeT W env (k + 1) ((leafT O).edit env x z up).val := by
  obtain ⟨t, q, t1, t2⟩ := h.spot
  have P := h.pts.put z up hz.2
  change LeafSizeT W env (k + 1) (leafEventT O x z up).val
  simp only [leafEventT, val_bind]
  by_cases a : x.age + 1 < x.q.T
  · rw [if_pos a]
    simp only [val_bind, val_pure]
    exact ⟨h.spot, P, by dsimp only; rw [q, leafSpot_eq] at a; exact a.le, hO.edit z up h.piece hz.1 hz.2⟩
  · rw [if_neg a]
    simp only [val_bind, val_pure]
    have L := P.list (Int.natCast_nonneg _)
    have len := L.length
    have b := hO.build t (x.pts.put z up).val.list.val t1 t2 (fun p hp => by
      obtain ⟨a1, a2, a3⟩ := L.2 p hp
      exact ⟨by rw [abs_le]; omega, a3⟩) (by omega)
    rw [← q] at b
    exact ⟨h.spot, P, Nat.zero_le _, hO.more (Nat.zero_le _) b⟩

/-- **The piece of the library.** -/
theorem innerSized {env : Env} (hX : env.X ≤ leafH env.n) :
    PieceSized (pieceOps innerK) env fun q k s g => Near (2 * leafH env.n + 2) s ∧ g.Slim (2 * leafH env.n + 2) ∧ Aged (leafH env.n) q.n k s g where
  build t Z h1 h2 hZ hl := by
    have p : (0 : ℤ) ≤ leafH env.n := Int.natCast_nonneg _
    have z0 : |(0 : ℤ)| ≤ 2 * (leafH env.n : ℤ) + 2 := by rw [abs_zero]; omega
    have hz : ∀ z ∈ Z, |z.1| ≤ 2 * (leafH env.n : ℤ) + 2 ∧ |z.2| ≤ leafH env.n := fun z hz => ⟨(hZ z hz).1.trans (by omega), (hZ z hz).2⟩
    exact ⟨Piece.build_near innerK (leafSpot env t) (noInk (leafSpot env t)) h1 h2 hz hl z0 z0, Piece.build_slim innerK (leafSpot env t) (noInk (leafSpot env t)) h1 h2 (fun z hz => (hZ z hz).2) hl,
      Piece.build_aged (leafSpot env t) (noInk (leafSpot env t)) z0 (by change |(env.X : ℤ) - 0| ≤ _; rw [abs_le]; omega) h1 h2 hz hl⟩
  more h := fun ⟨a, b, c⟩ => ⟨a, b, c.mono h⟩
  edit z up := fun ⟨a, b, c⟩ _ _ => ⟨a, Piece.edit_slim b z up, (Piece.edit_aged c z up).1⟩

/-! ### The list of the numbers -/

/-- All numbers in the state of a leaf are at most `B`; `f` is the condition for the numbers of the piece. -/
def leafWords (B : ℤ) (f : ι → γ → Prop) : LeafStT ι γ → Prop
  | ⟨q, s, g, pts, age⟩ => Words.spot B q ∧ f s g ∧ Words.table B (fun o => ∀ h, o = some h → |h| ≤ B) pts ∧ (age : ℤ) ≤ B

theorem leaf_ofT {B : ℤ} (r : Room env B) (hX : env.X ≤ leafH env.n) {f : ι → γ → Prop} {x : LeafStT ι γ} (h : LeafSizeT W env k x) (hf : W x.q k x.s x.g → f x.s x.g) : leafWords B f x := by
  have l := r.leaf
  have p : (2 : ℤ) ≤ leafH env.n := by unfold leafH; push_cast; omega
  obtain ⟨t, e, h1, h2⟩ := h.spot
  refine ⟨?_, hf h.piece, ⟨?_, ?_, ?_, fun o ho y hy => ?_⟩, le_trans (by exact_mod_cast h.age) r.age⟩
  · rw [e, leafSpot_eq]
    have z : |(0 : ℤ)| ≤ B := by rw [abs_zero]; omega
    exact ⟨r.code, r.age, r.bins, r.ws, z, by rw [abs_of_nonneg (by positivity)]; exact r.X, h1.trans (by omega), h2.trans (by omega), z, z⟩
  · rw [h.pts.1, abs_zero]; omega
  · rw [h.pts.2.1, abs_of_nonneg (by positivity)]; exact r.X
  · have d := h.pts.depth (by omega) (by exact_mod_cast hX)
    have := lg_self (x := (2 * (leafH env.n : ℤ)).toNat) (by omega)
    omega
  · have := Words.flat_leaves _ h.pts.2.2.1 o ho y hy
    omega

/-- For the piece of the library the condition is the library's list. -/
theorem inner_of {B : ℤ} (r : Room env B) (hk : k ≤ env.E) {x : LeafStT (Piece.Inst ShortI LegI) (Piece.Geo ShortI LegI)} (h : LeafSizeT (fun q k s g => Near (2 * leafH env.n + 2) s ∧ g.Slim (2 * leafH env.n + 2) ∧ Aged (leafH env.n) q.n k s g) env k x) :
    Words.inst B x.s ∧ Words.table B (Words.index B) x.g := by
  have l := r.leaf
  obtain ⟨t, e, h1, h2⟩ := h.spot
  obtain ⟨a, b, c⟩ := h.piece
  have deep : Words.Deep (leafH env.n) x.q.n env.E B := by rw [e, leafSpot_eq]; exact r.deep
  exact ⟨Words.inst_of a (fun i x e => Words.index_of deep hk (c.birth i x e)) (by omega) l.2, Words.table_of b (fun i G e => Words.index_of deep hk (c.geo i G e)) (by omega) l.2⟩

end RangeLIS.PaperText.Below
