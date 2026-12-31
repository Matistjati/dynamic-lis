import RangeLIS.Short.ShortSizeParts
import RangeLIS.Short.LegDone
import RangeLIS.Short.LowDone

/-!
# Short proof, sizes 16: the leg calculation and the low rectangle

**Paper:** `sec:limits`, with `sec:recurrence`, `sec:low-calculation`.

| the number | Lean |
|---|---|
| the slots `B_f` and the names `i_f` | `calcIn` |
| the groups with their dates and names | `seatIn` |
| the desk | `kitN`, from `LegKit.Sized`, `LowKit.Sized` |
| the events since the last save | `x.k` |
| the leg calculation of the divider | `chairIn` |

**`leg_num`**, **`low_num`**: with the exponent of the parts, if it is at least `e₀`; `e₀` depends only on `b`.  **Not covered**: `LowState.last`, which holds functions.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open LowT (LowLaws lowCut lowState seatsAt divAt pos early deskDate early_ok early_right early_date pos_le early_room div_sits divG low_ctx low_playing)

def calcIn (M : ℕ) (C : CalcData) : Prop := C.t ≤ M ∧ (C.cuts.size ≤ M ∧ ∀ v ∈ C.cuts, |v| ≤ (M : ℤ)) ∧ (C.firsts.size ≤ M ∧ ∀ v ∈ C.firsts, |v| ≤ (M : ℤ)) ∧ |C.i₁| ≤ (M : ℤ)

def legNum {kit : LegKit} {A : GMaker} (kitN : ℕ → kit.St → Prop) (Num : ℕ → A.State → Prop) (M : ℕ) (s : Option (LegState kit A)) : Prop :=
  ∀ x, s = some x → givenIn M x.G ∧ calcIn M x.C ∧ (x.seats.size ≤ M ∧ ∀ y ∈ x.seats, seatIn Num M y) ∧ kitN M x.st ∧ x.k ≤ M

def lowNum {kit : LowKit} {A : GMaker} {Dv : SMaker} (kitN : ℕ → kit.St → Prop) (Num : ℕ → A.State → Prop) (NumD : ℕ → Dv.State → Prop) (M : ℕ) (x : LowState kit A Dv) : Prop :=
  givenIn M x.G ∧ calcIn M x.C ∧ (x.seats.size ≤ M ∧ ∀ y ∈ x.seats, seatIn Num M y) ∧ chairIn NumD M x.divider ∧ kitN M x.st ∧ x.k ≤ M

variable {W : Truth} {E : Env} {r : Life} {k h e M b : ℕ}

theorem calc_in {C : CalcData} {I : Place} (hI : I.Ok W) (X : W.X ≤ 12 * W.n) (c : C.CutsOk I) (f : ∀ f ≤ C.t, 0 ≤ C.fst f ∧ C.fst f ≤ (W.n : ℤ) + 2) (i : |C.i₁| ≤ (W.n : ℤ) + 2) (t : C.t ≤ W.n) (hM : 12 * W.n + 5 ≤ M) : calcIn M C := by
  obtain ⟨c1, c2, c3⟩ := c.1
  have s := hI.slab
  refine ⟨by omega, ⟨by omega, fun v hv => ?_⟩, ⟨by omega, fun v hv => ?_⟩, by omega⟩
  · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.1 hv
    have := c.inside (f := j) (by omega)
    rw [show C.cut j = C.cuts[j] by unfold CalcData.cut; simp [Array.getD_eq_getD_getElem?, hj]] at this
    rw [abs_le]; omega
  · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.1 hv
    have := f j (by omega)
    rw [show C.fst j = C.firsts[j] by unfold CalcData.fst; simp [Array.getD_eq_getD_getElem?, hj]] at this
    rw [abs_le]; omega

theorem since_small (h : r.Right W) (hk : k ≤ r.cs.length) : unsaved W r k ≤ r.now ∧ r.saved k ≤ r.date k ∧ r.date k ≤ r.now := by
  obtain ⟨d1, d2, d3⟩ := h.dates' hk
  exact ⟨(own_few _ _ _).trans d3, d2, d3⟩

/-- The names of the groups of a leg calculation. -/
theorem firsts_in (hr : r.Right W) (T : Tame W r.G) {C : CalcData} {Zs : List (List PaperText.Below.Pt)} (H : CutDone W r.G.I r.G.N.g r.G.src r.G.i₀ (r.G.i₀ + r.G.src.length - 1) true C Zs) :
    (∀ f ≤ C.t, 0 ≤ C.fst f ∧ C.fst f ≤ (W.n : ℤ) + 2) ∧ ∀ f < C.t, Tame W (partG W r C true f) := by
  obtain ⟨h0, h1⟩ := H.sorts rfl
  have t1 := T.first; have t2 := T.last
  have all : ∀ f ≤ C.t, 0 ≤ C.fst f ∧ C.fst f ≤ (W.n : ℤ) + 2 := fun f hf => by
    rcases Nat.eq_zero_or_pos f with rfl | p
    · rw [h0]; omega
    · have := (h1 f p hf).1; omega
  refine ⟨all, fun f hf => ?_⟩
  have a := all (f + 1) hf
  have a' := all f hf.le
  rw [partG_eq]
  refine ⟨a.1, ?_, Nat.zero_le _, le_rfl, Int.natCast_nonneg _⟩
  simp only [if_true, List.length_take, List.length_drop]
  omega

/-- **Leg calculations.** -/
theorem leg_num {kit : LegKit} {kitN : ℕ → kit.St → Prop} (hk : kit.Sized kitN) (b : ℕ) : ∃ e₀, ∀ n H h a K e (A : GMaker) (Num : ℕ → A.State → Prop), 2 ≤ n → 1 ≤ K → e₀ ≤ e →
    GroupClaims ⟨b, n, H⟩ (L n ^ a) K h A → GSize A ⟨b, n, H⟩ (InCap h) e Num → SNum (legOf kit A) ⟨b, n, H⟩ (InUnit h) e (legNum kitN Num) := by
  obtain ⟨c, c4, hc⟩ := given_poly b
  obtain ⟨a₀, e₁, h1⟩ := hk b
  refine ⟨c + e₁, fun n H h a K e A Num n2 K1 he hA hN W r ok dr U T M hM k hk' x hx => ?_⟩
  obtain ⟨a', -, Inv, hl, hi⟩ := h1 a
  by_cases ne : r.G.src = []
  · have q := none_play (kit := kit) (A := A) ne k
    rw [q] at hx; cases hx
  have Y := ctx_of hl n2 K1 hA ok U ne
  have g1 : 1 ≤ r.G.N.g := by have := ok.nums.2.g16; omega
  obtain ⟨st, q, S⟩ := playing Y g1 hk'
  rw [q] at hx
  obtain rfl := Option.some.inj hx
  obtain ⟨⟨g, g5, gn⟩, -⟩ := hc _ W r rfl ok dr T M (base_up (by omega) hM)
  have R := ok.right
  obtain ⟨f1, f2⟩ := firsts_in R T Y.X.H
  obtain ⟨s1, s2, s3⟩ := since_small R hk'
  have t1 := T.first; have t2 := T.last
  have i1 := Y.X.H.last
  have src := List.length_pos_iff.2 ne
  have named : (legQ W r (cutOf W r).1).toCalcData.Named W.n := ⟨(f1 _ le_rfl).1, by show (cutOf W r).1.i₁ ≤ _; omega⟩
  have num : ∀ u ≤ r.now, (W.n + u + 2) ^ e₁ ≤ M := fun u hu => (Nat.pow_le_pow_left (by unfold base; omega) _).trans (base_up (show e₁ ≤ e by omega) hM)
  have ci : calcIn M (cutOf W r).1 := calc_in R.place ok.truth.pos.2 Y.X.H.cuts f1 (by rw [abs_le]; omega) Y.few.2 g5
  refine ⟨g, ci, ⟨?_, fun y hy => ?_⟩, ?_, s1.trans gn⟩
  · show (fan A W r _ true k).toArray.size ≤ M
    rw [List.size_toArray, fan_len]; have := Y.few.2; omega
  · have hy : y ∈ (fan A W r (cutOf W r).1 true k).toArray := hy
    rw [List.mem_toArray] at hy
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hy
    have hf := List.mem_range.1 hf
    exact seat_in hc rfl hN (by omega) c4 (Y.X.I f hf) dr (f2 f hf) hM hk'
  · by_cases fin : r.fin k
    · exact hi _ W _ _ _ _ M named ((S.done fin).1 _ _ (fun f _ _ j _ τ q => ⟨τ, q, stays_refl τ⟩) fun f j t => t) (num _ s3)
    · exact hi _ W _ _ _ _ M named (S.calm fin) (num _ (s2.trans s3))

/-- The lives of a low rectangle, as in `LowClaims`. -/
def InLow (h : ℕ) (W : Truth) (r : Life) : Prop := r.G.src = [] ∧ (r.G.I.d < r.G.mid ∧ r.G.mid ≤ r.G.I.e) ∧ InUnit h W r ∧ (1 ≤ r.G.x ∧ r.G.Z.length ≤ r.G.N.S ^ 2 * r.G.x) ∧
  ∀ D, r.G.I.D₀ ≤ D → D ≤ r.now → transAt W r.G.I D r.G.I.d r.G.I.e ≤ (5 * Curve.Sample.bins W.n * r.G.N.S * r.G.N.g * r.G.x : ℕ)

/-- **Low rectangles.** -/
theorem low_num {kit : LowKit} {kitN : ℕ → kit.St → Prop} (hk : kit.Sized kitN) (b : ℕ) : ∃ e₀, ∀ n H h a K e (A : GMaker) (Dv : SMaker) (Num : ℕ → A.State → Prop) (NumD : ℕ → Dv.State → Prop), 2 ≤ n → 1 ≤ K → e₀ ≤ e →
    GroupClaims ⟨b, n, H⟩ (L n ^ a) K h A → LegClaims ⟨b, n, H⟩ (L n ^ a) K h Dv → GSize A ⟨b, n, H⟩ (InCap h) e Num → SNum Dv ⟨b, n, H⟩ (InUnit h) e NumD →
      SNum (lowOf kit A Dv) ⟨b, n, H⟩ (InLow h) e (lowNum kitN Num NumD) := by
  obtain ⟨c, c4, hc⟩ := given_poly b
  obtain ⟨a₀, e₁, h1⟩ := hk b
  obtain ⟨a₂, hov⟩ := LowT.over_ok
  refine ⟨c + e₁, fun n H h a K e A Dv Num NumD n2 K1 he hA hD hN hND W r ok dr U T M hM k hk' => ?_⟩
  obtain ⟨a', -, Inv, hl, hi⟩ := h1 a
  have Y := low_ctx hl le_rfl le_rfl n2 K1 hA hD ok U.1 U.2.1 U.2.2.1 U.2.2.2.1.2 U.2.2.2.2
  obtain ⟨st, last, q, S⟩ := low_playing (V := solvers) (a₂ := a₂) Y hov hk'
  show lowNum kitN Num NumD M (r.splay (lowWith solvers kit A Dv) k)
  rw [q]
  obtain ⟨⟨g, g5, gn⟩, -⟩ := hc _ W r rfl ok dr T M (base_up (by omega) hM)
  have R := ok.right
  obtain ⟨s1, s2, s3⟩ := since_small R hk'
  have pl := R.place.labels
  have m := U.2.1
  have few := Y.few
  have fs : ∀ f ≤ (lowCut W r).1.t, (lowCut W r).1.fst f = r.G.I.d := Y.all.2
  have i1 : (lowCut W r).1.i₁ = r.G.mid := Y.all.1
  have pk := pos_le r k
  have ed := early_date R pk
  have hM' : base W ⟨b, n, H⟩ (early r) ^ e ≤ M := base_child (E := ⟨b, n, H⟩) (W := W) (r' := early r) (Clock.date_now R le_rfl).2 hM
  have ci : calcIn M (lowCut W r).1 := calc_in R.place ok.truth.pos.2 Y.X.H.cuts (fun f hf => by rw [fs f hf]; omega) (by rw [i1, abs_le]; omega) few g5
  refine ⟨g, ci, ⟨?_, fun y hy => ?_⟩, ?_, ?_, s1.trans gn⟩
  · show (seatsAt A W r _).toArray.size ≤ M
    rw [List.size_toArray, LowT.seats_len]; omega
  · have hy : y ∈ (seatsAt A W r (pos r k)).toArray := hy
    rw [List.mem_toArray] at hy
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hy
    have hf := List.mem_range.1 hf
    refine seat_in hc rfl hN (by omega) c4 (Y.X.I f hf) dr ?_ hM' pk
    rw [partG_eq]
    refine ⟨?_, ?_, Nat.zero_le _, le_rfl, Int.natCast_nonneg _⟩
    · show 0 ≤ (lowCut W r).1.fst (f + 1); rw [fs _ hf]; omega
    · show (lowCut W r).1.fst (f + 1) + ((([] : List PaperText.Below.Pt).length : ℕ) : ℤ) ≤ _; rw [fs _ hf]; simp only [List.length_nil]; omega
  · refine chair_in hc rfl hND (by omega) c4 (div_sits (early_room Y.room)) dr ⟨le_rfl, ?_, T.size, le_rfl, Int.natCast_nonneg _⟩ hM' pk
    show (0 : ℤ) + ((1 : ℕ) : ℤ) ≤ _
    omega
  · refine hi _ W _ _ _ _ M ⟨?_, ?_⟩ S.inv ((Nat.pow_le_pow_left ?_ _).trans (base_up (show e₁ ≤ e by omega) hM))
    · show 0 ≤ (lowCut W r).1.fst (lowCut W r).1.t; rw [fs _ le_rfl]; omega
    · show (lowCut W r).1.i₁ ≤ _; omega
    · unfold base deskDate; omega

end RangeLIS.Short
