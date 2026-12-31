import RangeLIS.Short.KindBase
import RangeLIS.Curve.KBillRoles
import RangeLIS.Curve.PTextTurn

/-!
# The kinds of calculations, part 4: the turned grid

**Paper:** `sec:calculation` ("the helper of the first legs is that of a leg calculation in the turned grid"), `sec:low-calculation` ("`d_τ` is a profile with a single source in the turned grid").
-/

set_option autoImplicit false

namespace RangeLIS.Short

open WaveLIS (Sorted score)
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.PaperText.Below (ch OneEach turn turnPt turnV)

variable {b D : ℕ} {W : Truth} {I : Place}

/-- The points of a place that is a part of the heights of `I`, turned. -/
theorem mem_turned {J : Place} {c : PaperText.Below.Pt} : c ∈ (J.turn W).pop W D ↔ c ∈ turn W.X W.n (J.pop W D) := by
  obtain ⟨c', rfl⟩ : ∃ c', c = turnPt W.X W.n c' := ⟨turnPt W.X W.n c, (PaperText.Below.turnPt_turnPt c).symm⟩
  rw [PaperText.Below.mem_turn, Ind.Logs.mem_pop, Ind.Logs.mem_pop]
  have : (J.turn W).file W D = turn W.X W.n (J.file W D) := Ind.file_turn J.g D
  rw [this, PaperText.Below.mem_turn]
  refine and_congr_right fun _ => ?_
  unfold turnPt Place.turn; simp only; omega

/-- **A score in the turned place.** -/
theorem score_turned (hW : W.Ok b) (J : Place) (u v : PaperText.Below.Pt) : score (ptsOf W (J.turn W) D) (turnV W.X W.n v) (turnV W.X W.n u) = score (ptsOf W J D) u v := by
  rw [score_self' hW u v, ← PaperText.Below.ch_turn (X := W.X) (n := W.n) (J.pop W D) u v]
  exact score_pop hW (PaperText.Below.turn_one (Ind.Tall.pop_single hW J D)) fun c _ _ => mem_turned

/-- **First legs are legs in the turned grid** (the statement of `ClaimsCalc.lean`; nothing about the place is needed). -/
theorem turn_legs (hW : W.Ok b) (I : Place) (mk : ℤ → PaperText.Below.Pt) (x p : ℤ) :
    legFirst (ptsOf W I D) I.a mk (Om W.n) x p = legSecond (ptsOf W (I.turn W) D) (I.turn W).b (fun q => (W.X - (mk q).1, W.n - (mk q).2)) (Om W.n) p (W.n - x) := by
  have := score_turned (D := D) hW I (I.a, x) (mk p)
  unfold legFirst legSecond
  dsimp only
  by_cases c : x ≤ (mk p).2
  · rw [if_pos c, if_pos (by omega), ← this]; rfl
  · rw [if_neg c, if_neg (by omega)]; ring

theorem turn_first' {w : ℤ} {mk : ℤ → PaperText.Below.Pt} (hW : W.Ok b) (_ : I.Ok W) (_ : ∀ p, 1 ≤ p → p ≤ w → (I.a ≤ (mk p).1 ∧ (mk p).1 ≤ I.b) ∧ I.d ≤ (mk p).2 ∧ (mk p).2 ≤ I.e) :
    ∀ x p, I.d ≤ x → x ≤ I.e → 1 ≤ p → p ≤ w → legFirst (ptsOf W I D) I.a mk (Om W.n) x p = legSecond (ptsOf W (I.turn W) D) (I.turn W).b (fun q => (W.X - (mk q).1, W.n - (mk q).2)) (Om W.n) p (W.n - x) :=
  fun x p _ _ _ _ => turn_legs hW I mk x p

/-- **The divider profile** (the statement of `ClaimsCalc.lean`). -/
theorem turn_divider' {μ : ℤ} (hW : W.Ok b) (_ : I.Ok W) (hμ : I.d < μ ∧ μ ≤ I.e) :
    let J : Place := (⟨I.g, I.a, I.b, I.d, μ, I.D₀⟩ : Place).turn W
    ∀ x, I.d ≤ x → x ≤ μ → dividerAt W I μ D x = legsAt W J [(J.a, J.d)] 0 D 0 (W.n - x) := by
  intro J x x1 x2
  have e : score (ptsOf W I D) (I.a, x) (I.b, μ) = score (ptsOf W ⟨I.g, I.a, I.b, I.d, μ, I.D₀⟩ D) (I.a, x) (I.b, μ) := by
    rw [score_self' hW]
    refine (score_pop hW (Ind.Tall.pop_single hW I D) fun c c1 c2 => ?_).symm
    rw [Ind.Logs.mem_pop, Ind.Logs.mem_pop]
    refine and_congr_right fun _ => ?_
    dsimp only at c1 c2 ⊢; omega
  have t := score_turned (D := D) hW ⟨I.g, I.a, I.b, I.d, μ, I.D₀⟩ (I.a, x) (I.b, μ)
  unfold dividerAt transAt transfer legsAt legSecond
  rw [min_eq_left x2, if_pos x2, e, ← t]
  have s : source' [(J.a, J.d)] 0 0 = (J.a, J.d) := rfl
  rw [s, if_pos (show (J.a, J.d).2 ≤ W.n - x by show W.n - μ ≤ W.n - x; omega)]
  rfl

end RangeLIS.Short
