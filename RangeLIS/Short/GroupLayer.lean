import RangeLIS.Short.GroupLists
import RangeLIS.Short.GroupRuns
import RangeLIS.Short.GroupNums
import RangeLIS.Short.ContactsPoints
import RangeLIS.Short.VoteCount

/-!
# Short proof: one layer of a high term, the program for a list of pairs

**Paper:** `lem:group-points`, "A used layer": "By runs we get `Δw_i` on `[p_-,p_+]` from lem:along (b), then `g_i(z)` and its least best pivot from lem:along (a), and once more with the first product the least best site for this pivot."

* `LReq`: a pair `(i,z)` with the interval `lo … hi` of sites, the runs of `ΔF_i` on it, and the pivots `pm … pp`.
* `LaySit`: a layer at two dates on the names `a … b`, its desk and its two helpers.
* `layerT`, `layerT_spec`: value, site and pivot for each pair, all of them those of the whole term.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Short.Pass
open OldRow (Old Req)

/-- A pair for one layer. -/
structure LReq where
  (i z lo hi : ℤ)
  runs : List Piece
  (pm pp : ℤ)

/-- The two programs of the desk for one layer, its helpers, and its number of pivots. -/
structure LayDesk (τ : Type) where
  W : ℤ
  /-- the number of the layer -/
  q : ℕ
  (site pivot : Old τ)
  edge : (last : Bool) → (x u v : ℤ) → Steps (ℤ × ℤ)
  (qa qc : Screen)

/-- **A layer between the save and now**, on the names `a … b`: the family changes by `nF` patches and a constant, each leg by `nT` patches. -/
structure LaySit {τ : Type} (K : LayDesk τ) (t : Term) (a b : ℤ) (nF nT : ℕ) (Fo F To T : Mat) (lo l : Layer) (κ φ ρ : ℕ) : Prop where
  moves : Moves t a b nF nT Fo F lo l
  okO : lo.Ok t To
  okN : l.Ok t T
  W : lo.W = l.W ∧ K.W = l.W
  site : 1 ≤ l.W → ∃ I, K.site.Good t.X₀ t.X₁ 1 l.W a b Fo lo.fl I κ
  pivot : 1 ≤ l.W → ∃ I, K.pivot.Good 1 l.W t.C₀ t.C₁ a b (lo.w t.X₀ t.X₁ Fo) lo.sl I κ
  edge : 1 ≤ l.W → ∀ x, t.Site x → Picks (K.edge false x) (fun p => lo.fl x p + lo.sl p t.C₀) κ 1 l.W ∧ Picks (K.edge true x) (fun p => lo.fl x p + lo.sl p t.C₁) κ 1 l.W
  qa : K.qa.Good (full t.X₀ t.X₁ 1 l.W) (fun x p => l.fl x p - lo.fl x p) κ φ ρ
  qc : K.qc.Good (full 1 l.W t.C₀ t.C₁) (fun p z => l.sl p z - lo.sl p z) κ φ ρ

/-- A depth `w` that is enough for sizes up to `N` and `k` patches. -/
structure Deep (w N k : ℕ) : Prop where
  size : 2 * N + 2 ≤ 2 ^ w
  few : 18 * w * (2 * k) + 1 < 2 ^ w

theorem Deep.mono {w N k N' k' : ℕ} (h : Deep w N k) (h1 : N' ≤ N) (h2 : k' ≤ k) : Deep w N' k' :=
  ⟨le_trans (by omega) h.size, lt_of_le_of_lt (by gcongr) h.few⟩

def req1 (q : LReq) : Span := ⟨q.i, q.pm, q.pp, q.lo, q.hi, q.runs⟩
def req2 (q : LReq) (P : List Piece) : Req := ⟨q.i, q.z, q.pm, q.pp, P⟩
def req3 (q : LReq) (p : ℤ × ℤ) : Req := ⟨q.i, p.1, q.lo, q.hi, q.runs⟩

/-- **One layer**: value, site, pivot for each pair. -/
def layerT {τ : Type} (K : LayDesk τ) (t : Term) (w : ℕ) (rs : List LReq) : Steps (List (ℤ × ℤ × ℤ)) := do
  let A ← mapL req1 rs
  let P ← runsT K.site ⟨0, 0, t.X₀, t.X₁, 1, K.W⟩ K.qa w w w A
  let B ← zipT req2 rs P
  let v ← pointsT K.pivot ⟨0, 0, 1, K.W, t.C₀, t.C₁⟩ K.qc w w B
  let D ← zipT req3 rs v
  let s ← pointsT K.site ⟨0, 0, t.X₀, t.X₁, 1, K.W⟩ K.qa w w D
  zipT (fun p q => (p.2, q.1, p.1)) v s

/-- **Right pairs for one layer.** -/
structure LReq.Ok (t : Term) (a b : ℤ) (Fo F : Mat) (l : Layer) (q : LReq) : Prop where
  name : a ≤ q.i ∧ q.i ≤ b
  fin : t.End q.z
  rows : t.X₀ ≤ q.lo ∧ q.lo ≤ q.hi ∧ q.hi ≤ t.X₁
  cols : 1 ≤ q.pm ∧ q.pm ≤ q.pp ∧ q.pp ≤ l.W
  runs : Splits (fun x => F q.i x - Fo q.i x) q.hi q.lo q.runs
  /-- lem:contacts (c) -/
  site : ∀ p, q.pm ≤ p → p ≤ q.pp → ∀ y, LBest t.X₀ t.X₁ (fun x => F q.i x + l.fl x p) y → q.lo ≤ y ∧ y ≤ q.hi
  /-- lem:contacts (b) -/
  pivot : ∀ p, LBest 1 l.W (fun p => l.w t.X₀ t.X₁ F q.i p + l.sl p q.z) p → q.pm ≤ p ∧ p ≤ q.pp

/-- The order of the pairs, of their sites and of their pivots. -/
def LReq.Before (q q' : LReq) : Prop := q.i ≤ q'.i ∧ q.z ≤ q'.z ∧ q.hi ≤ q'.lo ∧ q.pp ≤ q'.pm

/-- The answer of a layer: value, least best site, least best pivot. -/
def LayRight (t : Term) (F : Mat) (l : Layer) (i z : ℤ) (u : ℤ × ℤ × ℤ) : Prop :=
  LBest 1 l.W (fun p => l.w t.X₀ t.X₁ F i p + l.sl p z) u.2.2 ∧ LBest t.X₀ t.X₁ (fun x => F i x + l.fl x u.2.2) u.2.1 ∧ u.1 = l.g t.X₀ t.X₁ F i z

theorem lbest_first {X : Axis} {F σ g : Mat} (P : Product X F σ g) {i z s : ℤ} (p : X.Has i z) : First X F σ g i z s ↔ LBest X.r₀ X.r₁ (fun s => F i s + σ s z) s := by
  rw [first_iff P p, lbest_iff]; rfl

/-- `Old.Good` for fewer names. -/
theorem old_names {τ : Type} {E : Old τ} {r0 r1 c0 c1 i0 i1 i0' i1' : ℤ} {F S : Mat} {I : ℤ → τ → (ℤ → ℤ) → Prop} {κ : ℕ} (h : E.Good r0 r1 c0 c1 i0 i1 F S I κ) (h0 : i0 ≤ i0') (h1 : i1' ≤ i1) : E.Good r0 r1 c0 c1 i0' i1' F S I κ :=
  ⟨fun i a b => h.live i (h0.trans a) (b.trans h1), fun i a b => h.start i (h0.trans a) (b.trans h1), fun i s a b => h.F i s (h0.trans a) (b.trans h1), h.S⟩

/-! ### The two moments -/

section
variable {τ : Type} {K : LayDesk τ} {t : Term} {a b : ℤ} {nF nT : ℕ} {Fo N To T : Mat} {ξ : ℤ} {lo l : Layer} {κ φ ρ w M : ℕ}

theorem w_add (hx : t.X₀ ≤ t.X₁) (l : Layer) (N : Mat) (ξ : ℤ) (i p : ℤ) : l.w t.X₀ t.X₁ (fun i x => N i x + ξ) i p = l.w t.X₀ t.X₁ N i p + ξ := by
  obtain ⟨s, hs⟩ := exists_lbest hx fun x => N i x + l.fl x p
  have h : LBest t.X₀ t.X₁ (fun x => N i x + ξ + l.fl x p) s := ⟨hs.1, fun y a b => by have := hs.2.1 y a b; beta_reduce at this ⊢; omega, fun y a b => by have := hs.2.2 y a b; beta_reduce at this ⊢; omega⟩
  unfold Layer.w
  rw [hs.mx, h.mx]; ring

theorem fam_ord (h : Curve.Path (full a b t.X₀ t.X₁) nF Fo N) : Ord a b t.X₀ t.X₁ Fo ∧ Ord a b t.X₀ t.X₁ fun i x => N i x + ξ :=
  ⟨ord_iff.2 h.rising.1, (ord_iff.2 h.rising.2).sub_const (-ξ) fun p j _ _ => by ring⟩

/-- **The first product of a layer**: `w = F ⋆ fl`. -/
theorem LaySit.first (S : LaySit K t a b nF nT Fo (fun i x => N i x + ξ) To T lo l κ φ ρ) (hN : Curve.Path (full a b t.X₀ t.X₁) nF Fo N) (hx : t.X₀ ≤ t.X₁) (ab : a ≤ b) (hW : 1 ≤ l.W) (dp : Deep w M (nF + nT + nT))
    (s1 : t.X₁ - t.X₀ ≤ M) : ∃ I, Moment K.site (axis a b t.X₀ t.X₁ 1 l.W) Fo lo.fl (lo.w t.X₀ t.X₁ Fo) (fun i x => N i x + ξ) l.fl (l.w t.X₀ t.X₁ fun i x => N i x + ξ) I K.qa nF nT κ φ ρ w w := by
  obtain ⟨I, hI⟩ := S.site hW
  obtain ⟨o1, o2⟩ := fam_ord (ξ := ξ) hN
  have sz : (2 * (M : ℤ) + 2) ≤ 2 ^ w := by exact_mod_cast dp.size
  exact ⟨I, ⟨ab, hx, hW⟩, (layer_products_old hx S.okO S.W.1 hW o1).1, (layer_products hx S.okN hW o2).1, ⟨ξ, N, hN, fun _ _ => rfl, S.moves.fst⟩, hI, S.qa, by simp only [axis]; omega, by simp only [axis]; omega,
    (dp.mono le_rfl (by omega : nF + nT ≤ _)).few⟩

/-- **The second product of a layer**: `g = w ⋆ sl`. -/
theorem LaySit.second (S : LaySit K t a b nF nT Fo (fun i x => N i x + ξ) To T lo l κ φ ρ) (hN : Curve.Path (full a b t.X₀ t.X₁) nF Fo N) (hx : t.X₀ ≤ t.X₁) (hc : t.C₀ ≤ t.C₁) (ab : a ≤ b) (hW : 1 ≤ l.W) (dp : Deep w M (nF + nT + nT))
    (s2 : l.W ≤ M) : ∃ I, Moment K.pivot (axis a b 1 l.W t.C₀ t.C₁) (lo.w t.X₀ t.X₁ Fo) lo.sl (lo.g t.X₀ t.X₁ Fo) (l.w t.X₀ t.X₁ fun i x => N i x + ξ) l.sl (l.g t.X₀ t.X₁ fun i x => N i x + ξ) I K.qc (nF + nT) nT κ φ ρ w w := by
  obtain ⟨I, hI⟩ := S.pivot hW
  obtain ⟨o1, o2⟩ := fam_ord (ξ := ξ) hN
  have sz : (2 * (M : ℤ) + 2) ≤ 2 ^ w := by exact_mod_cast dp.size
  have p : Curve.Path (full a b 1 l.W) (nF + nT) (lo.w t.X₀ t.X₁ Fo) (l.w t.X₀ t.X₁ N) := joined_path (X := axis a b t.X₀ t.X₁ 1 l.W) ⟨ab, hx, hW⟩ hN S.moves.fst
  exact ⟨I, ⟨ab, hW, hc⟩, (layer_products_old hx S.okO S.W.1 hW o1).2, (layer_products hx S.okN hW o2).2, ⟨ξ, _, p, fun i p => w_add hx l N ξ i p, S.moves.snd⟩, hI, S.qc, by simp only [axis]; omega, by simp only [axis]; omega,
    dp.few⟩

end

end RangeLIS.Short.Grp
