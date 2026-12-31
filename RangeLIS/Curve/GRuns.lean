import RangeLIS.Curve.GPriv
import RangeLIS.Curve.RLReweigh

/-!
# One group: runs of the private optimizer (H3, step 2), and sums of runs

**Paper:** `lem:peak`.

* `plusT_spec`, `sumT_spec`: the sum of functions that are given by runs, "coalesced".
* `oneT_spec`: "Thus `C̄_i - R_i` is obtained in runs", the old matrix with the new weights against the old weights.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top)
open RangeLIS.BelowHalf.Store (Splits VecGood Vec)
open RangeLIS.Curve.High (mx mx_mem le_mx)
open DynLIS.CubeOuter (Price lg)

variable {g g' : ℤ → ℤ} {h l s t : ℤ} {σ τ : Type}

/-! ### Sums of runs -/

theorem plusT_spec : ∀ (n : ℕ) (P Q : List Piece) (l : ℤ), P.length + Q.length = n → l ≤ h + 1 → Splits g h l P → Splits g' h l Q →
    Splits (fun x => g x + g' x) h l (plusT P Q).val ∧ (plusT P Q).val.length ≤ P.length + Q.length ∧ (plusT P Q).cost ≤ P.length + Q.length + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P Q l hn hl H H'
  match P, Q with
  | [], Q => rw [plusT]; exact ⟨H, by simp, by simp⟩; all_goals simp
  | p :: P, [] =>
    exfalso
    have a : h < l := H'
    have b := H.1
    omega
  | p :: P, q :: Q =>
    obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := H
    obtain ⟨⟨b1, b2, b3⟩, b4, b5⟩ := H'
    simp only [List.length_cons] at hn
    rw [plusT]
    by_cases c : p.2.1 < q.2.1
    · obtain ⟨i1, i2, i3⟩ := ih (P.length + (Q.length + 1)) (by omega) P ((p.2.1 + 1, q.2.1, q.2.2) :: Q) (p.2.1 + 1) (by simp) (by omega) a5
        ⟨⟨rfl, by show p.2.1 + 1 ≤ q.2.1; omega, b3⟩, fun i i1 i2 => b4 i (by omega) i2, b5⟩
      simp only [if_pos c, val_bind, val_pure, cost_bind, cost_pure, cost_tick, List.length_cons] at i2 i3 ⊢
      exact ⟨⟨⟨a1, a2, a3⟩, fun i i1 i2 => by show g i + g' i = p.2.2 + q.2.2; dsimp only at i2; rw [a4 i i1 i2, b4 i i1 (by omega)], i1⟩, by omega, by omega⟩
    · by_cases c' : q.2.1 < p.2.1
      · obtain ⟨i1, i2, i3⟩ := ih (P.length + 1 + Q.length) (by omega) ((q.2.1 + 1, p.2.1, p.2.2) :: P) Q (q.2.1 + 1) (by simp) (by omega)
          ⟨⟨rfl, by show q.2.1 + 1 ≤ p.2.1; omega, a3⟩, fun i i1 i2 => a4 i (by omega) i2, a5⟩ b5
        simp only [if_neg c, if_pos c', val_bind, val_pure, cost_bind, cost_pure, cost_tick, List.length_cons] at i2 i3 ⊢
        exact ⟨⟨⟨a1, b2, b3⟩, fun i i1 i2 => by show g i + g' i = p.2.2 + q.2.2; dsimp only at i2; rw [a4 i i1 (by omega), b4 i i1 i2], i1⟩, by omega, by omega⟩
      · have e : p.2.1 = q.2.1 := by omega
        obtain ⟨i1, i2, i3⟩ := ih (P.length + Q.length) (by omega) P Q (p.2.1 + 1) rfl (by omega) a5 (by rw [e]; exact b5)
        simp only [if_neg c, if_neg c', val_bind, val_pure, cost_bind, cost_pure, cost_tick, List.length_cons]
        exact ⟨⟨⟨a1, a2, a3⟩, fun i i1 i2 => by show g i + g' i = p.2.2 + q.2.2; dsimp only at i2; rw [a4 i i1 i2, b4 i i1 (by omega)], i1⟩, by omega, by omega⟩

/-- The number of pieces in a list of lists. -/
abbrev many (L : List (List Piece)) : ℕ := (L.map List.length).sum

/-- **The sum of three functions for each member**, coalesced. -/
theorem sumT_spec {α : Type} {f₁ f₂ f₃ : α → ℤ → ℤ} {lo hi : α → ℤ} : ∀ (qs : List α) (L M N : List (List Piece)), (∀ q ∈ qs, lo q ≤ hi q) →
    List.Forall₂ (fun q P => Splits (f₁ q) (hi q) (lo q) P) qs L → List.Forall₂ (fun q P => Splits (f₂ q) (hi q) (lo q) P) qs M → List.Forall₂ (fun q P => Splits (f₃ q) (hi q) (lo q) P) qs N →
    List.Forall₂ (fun q P => Runs (fun x => f₁ q x + f₂ q x + f₃ q x) (lo q) (hi q) P) qs (sumT L M N).val ∧ (sumT L M N).cost ≤ 3 * (many L + many M + many N) + 4 * qs.length + 1
  | [], [], [], [], _, _, _, _ => by simp [sumT]
  | q :: qs, P :: L, Q :: M, R :: N, hq, .cons a a', .cons b b', .cons c c' => by
    have hl := hq q List.mem_cons_self
    obtain ⟨i1, i2⟩ := sumT_spec qs L M N (fun q h => hq q (List.mem_cons_of_mem _ h)) a' b' c'
    obtain ⟨p1, p2, p3⟩ := plusT_spec _ P Q (lo q) rfl (by omega) a b
    obtain ⟨r1, r2, r3⟩ := plusT_spec _ (plusT P Q).val R (lo q) rfl (by omega) p1 c
    obtain ⟨m1, m2, -⟩ := mergeT_spec _ rfl r1
    simp only [sumT, val_bind, val_pure, cost_bind, cost_pure, cost_tick, many, List.map_cons, List.sum_cons, List.length_cons] at i2 ⊢
    exact ⟨.cons m1 i1, by omega⟩

theorem runs_add (c : ℤ) : ∀ {P : List Piece} {l : ℤ}, Runs g l h P → Runs (fun x => g x + c) l h (P.map fun x => (x.1, x.2.1, x.2.2 + c)) := fun {P l} H => by
  refine ⟨?_, ?_⟩
  · have : ∀ (P : List Piece) (l : ℤ), Splits g h l P → Splits (fun x => g x + c) h l (P.map fun x => (x.1, x.2.1, x.2.2 + c)) := fun P => by
      induction P with
      | nil => exact fun l H => H
      | cons p P ih => exact fun l H => ⟨H.1, fun i i1 i2 => by show g i + c = p.2.2 + c; rw [H.2.1 i i1 i2], ih _ H.2.2⟩
    exact this P l H.1
  · exact List.isChain_map_of_isChain _ (fun a b hab => by show a.2.2 + c ≠ b.2.2 + c; omega) H.2

/-! ### One box -/

/-- The maximum over the sites, as a `Top`. -/
theorem top_mx {q q' : ℤ} (hs : s ≤ t) (b : ℤ → ℤ) (M : Mat) : Top (full s t q q') b M fun p => mx s t fun x => b x + M x p where
  le x p f := by
    have h1 : s ≤ x := f.1.1
    have h2 : x < t + 1 := f.1.2
    exact le_mx (f := fun x => b x + M x p) h1 (by omega)
  hit p f := by
    obtain ⟨x, x1, x2, e⟩ := mx_mem (f := fun x => b x + M x p) hs
    exact ⟨x, by simp only [full, Shape.Feas, Shape.Row, Shape.Col] at f ⊢; omega, e.symm⟩

/-- One optimizer, the matrix fixed: the runs of the change of the maximum when the weights change by the unit steps `ws`; `W` is a stripe for this change. -/
theorem solo_spec {P₁ : Price} (h₁ : VecGood Vec.Is P₁) {O : Solver τ} {I : τ → (ℤ → ℤ) → Prop} {A₀ : Mat} {κ d n v : ℕ} {q q' : ℤ} {w : τ} {b e : ℤ → ℤ} {W : Stripe} {ws : List (Bool × ℤ × ℤ)}
    (hO : O.Good (full s t q q') A₀ κ I) (hI : I w b) (hr : Rising (full s t q q') A₀) (hs : s ≤ t ∧ t - s ≤ n ∧ t - s < 2 ^ d) (hq : q ≤ q' ∧ q' - q ≤ n ∧ q' - q < 2 ^ d) (hd : d ≤ lg n + 1)
    (hW : W.IsFor s t e) (hv : vary e s t = v) (hw : ws.length = v) (he : ∀ x, s ≤ x → x ≤ t → total ws x = e x) :
    let r := runsT O (zeroScreen.plusRows W) ⟨s, t, q, q', d⟩ w
    Runs (fun p => (mx s t fun x => b x + total ws x + A₀ x p) - mx s t fun x => b x + A₀ x p) q q' r.val ∧ r.val.length ≤ 2 * v + 1 ∧
      r.cost ≤ runsF (d + 1) (κ + 3 * P₁.unit n 0 + 2) * (1 + v + v + 0 + 1) := by
  have rows : ∀ x, (Axes.shape ⟨s, t, q, q', d⟩).Row x → s ≤ x ∧ x ≤ t := fun x hx => ⟨hx.1, by have : x < t + 1 := hx.2; omega⟩
  have scr := plusRows_good h₁ (zeroScreen_good (Axes.shape ⟨s, t, q, q', d⟩)) rows hs.2.1 hW
  have scr := scr.mono (κ' := κ + 3 * P₁.unit n 0 + 2) (φ' := v) (by omega) (by rw [hv, Nat.zero_add])
  have pa := weights_path hr ws b
  rw [hw] at pa
  exact runsT_spec (X := ⟨s, t, q, q', d⟩) (M := A₀) (M' := A₀) (b := b) (b' := fun p => b p + total ws p) (k := v) ⟨hs, hq, hd⟩ (hO.mono (by omega)) hI (top_mx hs.1 b A₀) (top_mx hs.1 (fun p => b p + total ws p) A₀)
    (scr.congr fun p j hpj => by
      have hp := rows p hpj.1
      show b p + total ws p - b p + (A₀ p j - A₀ p j) = 0 + e p
      rw [he p hp.1 hp.2]; ring) pa

/-- A stripe and unit steps for a correction less its scalar. -/
theorem stripe_of {P₁ : Price} (h₁ : VecGood Vec.Is P₁) {n : ℕ} {u : ℤ → ℤ} {R : List Piece} (hR : Runs u s t R) (hs : s ≤ t ∧ t - s ≤ n) :
    let R' := R.map fun x => (x.1, x.2.1, x.2.2 - u s)
    let W := (Stripe.zeroT s t).val.addAllT 1 R'
    (W.val.IsFor s t (fun x => u x - u s) ∧ W.cost ≤ (2 * P₁.unit n 0 + 1) * R.length + 1) ∧ vary (fun x => u x - u s) s t = vary u s t ∧
      ∃ ws : List (Bool × ℤ × ℤ), ws.length = vary u s t ∧ ∀ x, s ≤ x → x ≤ t → total ws x = u x - u s := by
  intro R' W
  obtain ⟨z1, -⟩ := zeroT_spec h₁ hs.1 hs.2
  obtain ⟨w1, w2⟩ := addAll_spec h₁ hs.1 hs.2 1 R' _ _ z1
  have hR' : Splits (fun x => u x - u s) t s R' := by
    have := (runs_add (-u s) hR).1
    simpa only [← sub_eq_add_neg] using this
  have hv : vary (fun x => u x - u s) s t = vary u s t := Finset.sum_congr rfl fun x _ => by congr 1; ring
  refine ⟨⟨⟨w1.lo_eq, w1.hi_eq, w1.p.congr fun x x1 x2 => ?_, w1.m.congr fun x x1 x2 => ?_⟩, ?_⟩, hv, ?_⟩
  · have := (sumOf_splits 1 hR').1 x x1 x2
    rw [this]; ring
  · have := (sumOf_splits 1 hR').1 x x1 x2
    rw [this]; ring
  · rw [show R'.length = R.length from List.length_map _] at w2; exact w2
  · obtain ⟨u1, -, u3, -⟩ := unitsT_spec R' s 0 hR'
    refine ⟨(unitsT t 0 R').val, ?_, fun x x1 x2 => by rw [u1 x x1 x2]; ring⟩
    rw [u3, climb_eq hR' hs.1, hv]; simp

/-- **The runs of `C̄_i - R_i` on the pivots of one box**: the new weights against the old ones, both on the old matrix. -/
theorem oneT_spec {P₁ : Price} (h₁ : VecGood Vec.Is P₁) {U : Side τ} {S : Shape} {f f' A₀ : Mat} {κ d n id : ℕ} {i q q' : ℤ} {X : Own τ} (hX : Owned U S f f' A₀ κ d id i s t q q' X)
    (hr : Rising (full s t q q') A₀) (hs : s ≤ t ∧ t - s ≤ n ∧ t - s < 2 ^ d) (hq : q ≤ q' ∧ q' - q ≤ n ∧ q' - q < 2 ^ d) (hd : d ≤ lg n + 1) :
    let v := vary (fun x => f' i x - f i x) s t
    Runs (fun p => (mx s t fun x => f' i x + A₀ x p) - mx s t fun x => f i x + A₀ x p) q q' (oneT d X).val ∧ (oneT d X).val.length ≤ 2 * v + 1 ∧
      (oneT d X).cost ≤ (2 * runsF (d + 1) (κ + 3 * P₁.unit n 0 + 2) + 4 * P₁.unit n 0 + 10) * (1 + v) := by
  intro v
  obtain ⟨⟨-, e1, e2, e3, e4⟩, hh, hR, I, g1, g2, -⟩ := hX
  obtain ⟨⟨w1, w2⟩, w3, ws, w4, w5⟩ := stripe_of h₁ hR ⟨hs.1, hs.2.1⟩
  have z2 := (zeroT_spec h₁ hs.1 hs.2.1).2
  have len := runs_length hs.1 hR
  rw [← hh] at w1 w2 w3
  obtain ⟨k1, k2, k3⟩ := solo_spec h₁ g1 g2 hr hs hq hd w1 w3 w4 (fun x x1 x2 => by rw [w5 x x1 x2, hh])
  -- the program
  have e : (oneT d X).val = (runsT X.job.O (zeroScreen.plusRows ((Stripe.zeroT s t).val.addAllT 1 (X.R.map fun x => (x.1, x.2.1, x.2.2 - X.h))).val) ⟨s, t, q, q', d⟩ X.w).val.map fun x => (x.1, x.2.1, x.2.2 + X.h) := by
    simp only [oneT, val_bind, val_mapL, e1, e2, e3, e4]
  have ec : (oneT d X).cost = (Stripe.zeroT s t).cost + (X.R.length + 1 + (((Stripe.zeroT s t).val.addAllT 1 (X.R.map fun x => (x.1, x.2.1, x.2.2 - X.h))).cost +
      ((runsT X.job.O (zeroScreen.plusRows ((Stripe.zeroT s t).val.addAllT 1 (X.R.map fun x => (x.1, x.2.1, x.2.2 - X.h))).val) ⟨s, t, q, q', d⟩ X.w).cost +
        ((runsT X.job.O (zeroScreen.plusRows ((Stripe.zeroT s t).val.addAllT 1 (X.R.map fun x => (x.1, x.2.1, x.2.2 - X.h))).val) ⟨s, t, q, q', d⟩ X.w).val.length + 1)))) := by
    simp only [oneT, cost_bind, val_bind, val_mapL, cost_mapL, e1, e2, e3, e4]
  generalize runsT X.job.O (zeroScreen.plusRows ((Stripe.zeroT s t).val.addAllT 1 (X.R.map fun x => (x.1, x.2.1, x.2.2 - X.h))).val) ⟨s, t, q, q', d⟩ X.w = r at k1 k2 k3 e ec
  refine ⟨?_, by rw [e, List.length_map]; exact k2, ?_⟩
  · rw [e]
    have := runs_add X.h k1
    refine ⟨splits_congr (fun p _ _ => ?_) this.1, this.2⟩
    have key : (mx s t fun x => f' i x + A₀ x p) = (mx s t fun x => f i x + total ws x + A₀ x p) + X.h := by
      have same : ∀ x, s ≤ x → x ≤ t → f' i x + A₀ x p = f i x + total ws x + A₀ x p + X.h := fun x x1 x2 => by rw [w5 x x1 x2, hh]; ring
      obtain ⟨x, x1, x2, x3⟩ := mx_mem (f := fun x => f' i x + A₀ x p) hs.1
      obtain ⟨y, y1, y2, y3⟩ := mx_mem (f := fun x => f i x + total ws x + A₀ x p) hs.1
      have a1 := le_mx (f := fun x => f i x + total ws x + A₀ x p) x1 x2
      have a2 := le_mx (f := fun x => f' i x + A₀ x p) y1 y2
      have b1 := same x x1 x2
      have b2 := same y y1 y2
      omega
    rw [key]; ring
  · have l1 : (2 * P₁.unit n 0 + 1) * X.R.length ≤ (2 * P₁.unit n 0 + 1) * (v + 1) := Nat.mul_le_mul_left _ len
    have l2 : X.R.length ≤ v + 1 := len
    have k3' : r.cost ≤ runsF (d + 1) (κ + 3 * P₁.unit n 0 + 2) * (1 + v + v + 0 + 1) := k3
    have k2' : r.val.length ≤ 2 * v + 1 := k2
    rw [ec]
    generalize runsF (d + 1) (κ + 3 * P₁.unit n 0 + 2) = F at k3' ⊢
    generalize P₁.unit n 0 = u at *
    have m1 : F * (1 + v + v + 0 + 1) = 2 * (F * (1 + v)) := by ring
    have m2 : (2 * u + 1) * (v + 1) = 2 * (u * (1 + v)) + (1 + v) := by ring
    have m3 : (2 * F + 4 * u + 10) * (1 + v) = 2 * (F * (1 + v)) + 4 * (u * (1 + v)) + 10 * (1 + v) := by ring
    have m4 : u ≤ u * (1 + v) := Nat.le_mul_of_pos_right _ (by omega)
    omega

end RangeLIS.Curve.One
