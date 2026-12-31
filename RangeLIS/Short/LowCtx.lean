import RangeLIS.Short.LowFlat
import RangeLIS.Short.LowInputs

/-!
# Short proof, low calculations, 6: one low rectangle

**Paper:** `sec:low-calculation`, `lem:sweep`.

* `side_larger`, `view_larger`: the claims with a larger price `ω` of direct reads;
* `LowCtx`: everything that is given for one low rectangle; `low_ctx`: it follows from the contracts.
-/

set_option autoImplicit false

namespace RangeLIS.Short.LowT

open Steps
open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.Curve (full)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

variable {W : Truth} {r : Life} {E : Env} {A : GMaker} {Dv : SMaker} {ω ω' K h k b : ℕ}

theorem side_larger {P : Truth → Life → Prop} {B : Life → ℕ} {y : Life → ℕ → ℕ} {y' : Life → ℕ} {Sh : Given → Shape} {M : Truth → Given → ℕ → Mat} {cF cR : Life → ℕ} (H : SideClaims E ω K Dv P B y y' Sh M cF cR) (l : ω ≤ ω') :
    SideClaims E ω' K Dv P B y y' Sh M cF cR where
  birth := H.birth
  run := H.run
  side W r a p k hk := by
    have := H.side W r a p k hk
    dsimp only at this ⊢
    by_cases f : r.fin k <;> simp only [f, ite_true, ite_false] at this ⊢
    · exact this.larger l l (Nat.mul_le_mul_right _ l) (Nat.mul_le_mul_right _ l)
    · exact this.larger l le_rfl le_rfl le_rfl

theorem view_larger {P : Truth → Life → Prop} {B : Life → ℕ} {y : Life → ℕ → ℕ} {Dom : Given → ℤ → ℤ → Prop} {cF cR : Life → ℕ} (H : ViewClaims E ω K A P B y Dom cF cR) (l : ω ≤ ω') : ViewClaims E ω' K A P B y Dom cF cR where
  birth := H.birth
  run := H.run
  view W r a p k hk := by
    have := H.view W r a p k hk
    by_cases f : r.fin k <;> simp only [f, ite_true, ite_false] at this ⊢
    · exact this.larger l l l l
    · exact this.larger l le_rfl le_rfl le_rfl
  first := H.first
  fresh := H.fresh
  plain := H.plain
  narrow W r a p k hk j τ ls e e' x m := (H.narrow W r a p k hk j τ ls e e' x m).trans (Nat.mul_le_mul_right _ l)
  size := H.size

/-- What the program cuts. -/
noncomputable def lowCut (W : Truth) (r : Life) : CalcData × List (List PaperText.Below.Pt) := (cutT r.G.N.g r.G.I (ptsOf W r.G.I r.G.I.D₀) false [] r.G.I.d r.G.mid).val

/-- The bound `V'` of the scores. -/
def lowV (W : Truth) (r : Life) : ℕ := min (5 * Curve.Sample.bins W.n * r.G.N.S * r.G.N.g * r.G.x) W.n

/-- The calculation. -/
noncomputable abbrev lowQ (W : Truth) (r : Life) : Calc := lowCalc W r.G.I (lowCut W r).1 r.G.mid

/-- **One low rectangle.** -/
structure LowCtx (kit : LowKit) (Inv : Calc → Truth → ℕ → (ℕ → GView) → (ℕ → ℕ → Prop) → kit.St → Prop) (b a₀ a a' : ℕ) (W : Truth) (r : Life) (E : Env) (A : GMaker) (Dv : SMaker) (K h : ℕ) : Prop where
  laws : LowLaws kit b a₀ a a' Inv
  hW : W.Ok b
  big : 2 ^ 64 ≤ W.n
  room : Room W E h r
  src : r.G.src = []
  small : r.G.Z.length ≤ r.G.N.S ^ 2 * r.G.x
  low : ∀ D, r.G.I.D₀ ≤ D → D ≤ r.now → transAt W r.G.I D r.G.I.d r.G.I.e ≤ (lowV W r : ℕ)
  X : Here W (early r) E A (L W.n ^ a) K h (lowCut W r).1 (lowCut W r).2 r.G.mid false
  legs : LegClaims E (L W.n ^ a) K h Dv
  all : (lowCut W r).1.AllFirst r.G.I.d r.G.mid
  ok : (lowQ W r).Ok W r.now
  few : (lowCut W r).1.t ≤ W.n

theorem early_room (H : Room W E h r) : Room W E h (early r) := by
  refine ⟨early_ok H.ok, H.mid, ?_, H.unit.2⟩
  have d := Clock.date_now H.ok.right (k := r.cs.length) le_rfl
  exact (own_mono W r.G.I d.1 d.2).trans H.unit.1

theorem low_ctx {kit : LowKit} {Inv : Calc → Truth → ℕ → (ℕ → GView) → (ℕ → ℕ → Prop) → kit.St → Prop} {a₀ a a' a₁ a₂ n H : ℕ} (hl : LowLaws kit b a₀ a a' Inv) (l1 : a₁ ≤ a) (l2 : a₂ ≤ a) (n2 : 2 ≤ n) (hK : 1 ≤ K)
    (hA : GroupClaims ⟨b, n, H⟩ (L n ^ a₁) K h A) (hD : LegClaims ⟨b, n, H⟩ (L n ^ a₂) K h Dv) (R : r.Ok W ⟨b, n, H⟩) (hs : r.G.src = []) (hm : r.G.I.d < r.G.mid ∧ r.G.mid ≤ r.G.I.e) (U : InUnit h W r)
    (small : r.G.Z.length ≤ r.G.N.S ^ 2 * r.G.x) (low : ∀ D, r.G.I.D₀ ≤ D → D ≤ r.now → transAt W r.G.I D r.G.I.d r.G.I.e ≤ (5 * Curve.Sample.bins W.n * r.G.N.S * r.G.N.g * r.G.x : ℕ)) :
    LowCtx kit Inv b a₀ a a' W r ⟨b, n, H⟩ A Dv K h := by
  have en : W.n = n := R.size
  subst en
  have rm : Room W ⟨b, W.n, H⟩ h r := ⟨R, hm, U⟩
  obtain ⟨g16, gS, Sn⟩ := rm.sizes
  have P := R.right.place
  have six := Curve.Text.six_le W.n
  have g1 : 1 ≤ r.G.N.g := by omega
  have er := early_room rm
  obtain ⟨H', -⟩ := cut_ok (leg := false) (src := []) (i₀ := r.G.I.d) (i₁ := r.G.mid) (I := r.G.I) R.truth P.slab.2.1 g1 List.Pairwise.nil
  have H' : CutDone W (early r).G.I (early r).G.N.g (early r).G.src (early r).G.i₀ r.G.mid false (lowCut W r).1 (lowCut W r).2 := by
    show CutDone W r.G.I r.G.N.g r.G.src r.G.I.d r.G.mid false _ _
    rw [hs]; exact H'
  have all : (lowCut W r).1.AllFirst r.G.I.d r.G.mid := ⟨H'.last, H'.all rfl⟩
  exact {
    laws := hl
    hW := R.truth
    big := sizes_big R.nums.2 (by omega)
    room := rm
    src := hs
    small := small
    low := fun D d1 d2 => by
      unfold lowV
      have h1 := low D d1 d2
      have h2 := score_small R.truth P D
      push_cast at h1 ⊢
      exact le_min h1 h2
    X := ⟨er.ok, view_larger hA (Nat.pow_le_pow_right (by omega) l1), Nat.one_le_pow _ _ (by omega), hK, H', fun e => absurd e (by decide), fun f hf => part_inside er.ok er.unit g1 H' hf⟩
    legs := side_larger hD (Nat.pow_le_pow_right (by omega) l2)
    all := all
    ok := (low_calc R.truth P R.right.span H'.cuts hm all).1
    few := H'.few.trans (show r.G.N.g ≤ W.n by omega) }

end RangeLIS.Short.LowT
