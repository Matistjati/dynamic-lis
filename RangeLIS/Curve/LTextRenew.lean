import RangeLIS.Curve.LTextCost
import RangeLIS.Curve.RSwapGood

/-!
# The text word for word, §10: **`lem_renew`** (lem:renew)

**Paper:** `lem:renew`.

The library renews the live maximum for `σ → σ'` with a list of changes of the weights beside it, and a path through the *scores*.  The text has one path through the *sums* `ω + σ → ω' + σ'`, and one screen for the difference (eq:diff) with the weights in it.  Here the renewal is called with the scores `σ' + (ω' - ω)` and the old weights; then `raiseT` moves `ω' - ω` from the scores to the weights: maxima, slack and witness stay.

| the text | here |
|---|---|
| "the live maximum for `ω` and `σ`" (lem:live) | `Dual.Is B S … R σ ω g`: the version `R` has right stores for the weights, the maxima, the slack and a witness that does not decrease; `B` has the initial functions |
| "all states between are ordered" | `Path` |
| `g' - g` by runs | `Runs` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open Steps
open RangeLIS.BelowHalf (Dual.Base Dual.Roots Dual.Is Dual.ReadsMat Dual.sign Dual.liveGood)
open RangeLIS.BelowHalf.Meet (Mat Shape Rising Top Wins Sits)
open RangeLIS.BelowHalf.Store (Vec Cold vecGood)
open DynLIS.CubeOuter (Price lg)

/-- Adds changes by one on intervals to the stored weights. -/
def addsT (C : Cold) : List (Bool × ℤ × ℤ) → Vec → Steps Vec
  | [], v => do tick; return v
  | w :: ws, v => do
    tick
    let v ← v.add C w.2.1 w.2.2 (Dual.sign w.1)
    addsT C ws v

/-- **The renewal of the text**: `m` reads the old scores, `Q` is the screen of the difference (eq:diff), `ws` the changes of the weights. -/
def renewT (B : Dual.Base) (m : ℤ → ℤ → Steps ℤ) (Q : Screen) (R : Dual.Roots) (ws : List (Bool × ℤ × ℤ)) : Steps (Dual.Roots × List Piece) := do
  let r ← swapT B m Q R []
  let b ← addsT B.b ws r.1.b
  return ({ r.1 with b := b }, r.2)

theorem adds_spec {P : Price} (hP : BelowHalf.Store.VecGood Vec.Is P) {n κ : ℕ} {lo hi : ℤ} {C : Cold} {f : ℤ → ℤ} (h1 : lo ≤ hi) (h2 : hi - lo ≤ n) (hC : C.Reads κ lo hi f) :
    ∀ (ws : List (Bool × ℤ × ℤ)) (v : Vec) (F : ℤ → ℤ), Vec.Is False f lo hi v F → Vec.Is False f lo hi (addsT C ws v).val (fun p => F p + total ws p) ∧ (addsT C ws v).cost ≤ (P.unit n κ + 1) * ws.length + 1
  | [], v, F, H => ⟨H.congr fun i _ _ => by simp [total], by simp [addsT]⟩
  | w :: ws, v, F, H => by
    obtain ⟨a1, a2⟩ := ((hP n κ lo hi C f h1 h2 hC).2 False v F (fun h => h.elim) H).2.1 w.2.1 w.2.2 (Dual.sign w.1)
    obtain ⟨b1, b2⟩ := adds_spec hP h1 h2 hC ws _ _ a1
    simp only [addsT, val_bind, cost_bind, cost_tick, List.length_cons]
    refine ⟨b1.congr fun i _ _ => ?_, by rw [Nat.mul_succ]; omega⟩
    rw [total_cons]
    split_ifs <;> ring

/-- Weights in the scores or beside them: the same live maximum. -/
theorem raise {B : Dual.Base} {S : Shape} {b₀ G₀ g₀ u₀ b G w : ℤ → ℤ} {R : Dual.Roots} {M : Mat} {v : Vec} (h : Dual.Is B S b₀ G₀ g₀ u₀ R (fun p j => M p j + w p) b G) (hM : Rising S M)
    (hv : Vec.Is False b₀ B.lo B.hi v fun p => b p + w p) : Dual.Is B S b₀ G₀ g₀ u₀ { R with b := v } M (fun p => b p + w p) G := by
  have sits : ∀ z x, Sits S (fun p j => M p j + w p) G z x ↔ Sits S M G z x := fun z x => by
    unfold Sits
    exact and_congr_right fun _ => forall_congr' fun y => forall_congr' fun _ => by constructor <;> intro h <;> beta_reduce at h ⊢ <;> omega
  obtain ⟨u, u1, u2, u3⟩ := h.rootU
  obtain ⟨g, g1, g2⟩ := h.rootZ
  exact ⟨hM, ⟨fun z x f => by have := h.top.le z x f; beta_reduce at this ⊢; omega, fun x hx => by obtain ⟨z, f, e⟩ := h.top.hit x hx; exact ⟨z, f, by beta_reduce at e ⊢; omega⟩⟩, hv, h.rootG,
    ⟨u, u1, fun z hz => (sits z _).1 (u2 z hz), u3⟩, g, g1, fun z x hs => by have := g2 z x ((sits z x).2 hs); beta_reduce at this ⊢; omega⟩

/-- The sum of the two prices is `≲ 1 + k`. -/
theorem renew_sum (n k a x y z s t : ℕ) (h1 : s ≤ L n ^ x * (1 + L n ^ a + k + L n ^ a * (1 + k))) (h2 : t ≤ (L n ^ y + 1) * k + 1) : s + (t + 0) ≤ L n ^ ((4 + x + a) + (3 + y) + z + 1) * (1 + k) := by
  have w1 := one_le_pow n a
  have w2 := one_le_pow n y
  have six := six_le n
  have q1 := mul_pow_le (c := 4) (le_refl (L n ^ x)) (le_refl (L n ^ a))
  have q2 := mul_pow_le (c := 3) (le_refl (L n ^ y)) (le_refl (L n ^ 0))
  have m1 := pow_mono n (show 4 + x + a ≤ (4 + x + a) + (3 + y) + z by omega)
  have m2 := pow_mono n (show 3 + y + 0 ≤ (4 + x + a) + (3 + y) + z by omega)
  rw [pow_zero] at q2
  rw [pow_succ]
  generalize L n ^ ((4 + x + a) + (3 + y) + z) = T at m1 m2 ⊢
  have c1 : s ≤ 4 * L n ^ x * L n ^ a * (1 + k) := h1.trans (by
    calc _ ≤ L n ^ x * (4 * L n ^ a * (1 + k)) := Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le ((L n ^ a - 1) * k), Nat.mul_le_mul_right k w1])
      _ = _ := by ring)
  have c2 : t ≤ 3 * L n ^ y * 1 * (1 + k) := h2.trans (by nlinarith [Nat.mul_le_mul_right k w2])
  have r1 := Nat.mul_le_mul_right (1 + k) (q1.trans m1)
  have r2 := Nat.mul_le_mul_right (1 + k) (q2.trans m2)
  calc _ ≤ T * (1 + k) * 2 := by omega
    _ ≤ T * (1 + k) * L n := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **lem:renew (Renewal).**  "Let the situation be as in lem:new-maxima (b), with `P = 1`, let the screen and the values of `D` also be given with rows and columns exchanged, and let `ω' - ω` consist of at most `k` changes by one on intervals.  Then in `≲ 1 + k` time one gets the live maximum for `ω'` and `σ'` and the runs of `g' - g`.  It reads only `σ'`, its own stores and their initial functions, and no other older version."

The situation of (b): `σ`, `σ'` ordered with all pairs feasible, `D` as in (eq:diff) with a screen that flags `≲ k + 1` boxes, `k` signed patches from `ω + σ` to `ω' + σ'` through ordered states.  **Stronger:** nothing is needed with rows and columns exchanged.  The last sentence of the text is the last clause: every reader `m'` of `σ'` is enough to read the new version. -/
theorem lem_renew (a : ℕ) : ∃ b, ∀ (n k : ℕ) (B : Dual.Base) (M₀ : Mat) (b₀ G₀ g₀ u₀ : ℤ → ℤ), let S := full B.lo B.hi B.x0 B.x1
    B.Good (L n ^ a) S M₀ b₀ G₀ g₀ u₀ → B.hi - B.lo ≤ n → B.x1 - B.x0 ≤ n →
    ∀ (R : Dual.Roots) (σ σ' : Mat) (ω g : ℤ → ℤ) (m : ℤ → ℤ → Steps ℤ) (Q : Screen) (ws : List (Bool × ℤ × ℤ)), let ω' := fun s => ω s + total ws s
      Dual.Is B S b₀ G₀ g₀ u₀ R σ ω g → Dual.ReadsMat m (L n ^ a) S σ → Q.Good S (change ω ω' σ σ') (L n ^ a) (L n ^ a * (1 + k)) (L n ^ a) → Path S k (weighted ω σ) (weighted ω' σ') → ws.length ≤ k →
      let r := renewT B m Q R ws
      ∃ g', Dual.Is B S b₀ G₀ g₀ u₀ r.val.1 σ' ω' g' ∧ Runs (fun z => g' z - g z) B.x0 B.x1 r.val.2 ∧ r.cost ≤ L n ^ b * (1 + k) ∧
        ∀ m', Dual.ReadsMat m' (L n ^ a) S σ' → ∀ z, S.Col z → let q := BelowHalf.Dual.ask B m' r.val.1 z
          q.val.1 = g' z ∧ IsLeast {s | Wins S ω' σ' g' s z} q.val.2.1 ∧ IsGreatest {s | Wins S ω' σ' g' s z} q.val.2.2 ∧ q.cost ≤ L n ^ b := by
  obtain ⟨P, hP⟩ := swapGood
  obtain ⟨V, hV⟩ := vecGood
  obtain ⟨A, hA⟩ := Dual.liveGood
  obtain ⟨x, hx⟩ : ∃ x, x = P.c + P.e + a + 1 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = V.c + V.e + a + 1 := ⟨_, rfl⟩
  refine ⟨(4 + x + a) + (3 + y) + (A.c + A.e + a + 1) + 1, fun n k B M₀ b₀ G₀ g₀ u₀ => ?_⟩
  intro S hB h1 h2 R σ σ' ω g m Q ws ω' hR hm hQ hp hw r
  -- the weights as a part of the scores
  have e1 : (fun p j => weighted ω σ p j + -ω p) = σ := by funext p j; unfold weighted; ring
  have e2 : (fun p j => weighted ω' σ' p j + -ω p) = fun p j => σ' p j + total ws p := by funext p j; simp only [weighted, ω']; ring
  have p1 := hp.unweighted fun s => -ω s
  rw [e1, e2] at p1
  have e3 : change ω ω' σ σ' = fun p j => (σ' p j + total ws p) - σ p j := by funext p j; simp only [change, ω']; ring
  rw [e3] at hQ
  obtain ⟨g', s1, s2, -, s4⟩ := hP n _ _ _ k B M₀ b₀ G₀ g₀ u₀ hB h1 h2 R σ _ ω g m Q [] hR hm p1 hQ
  have t0 : (fun s => ω s + total [] s) = ω := by funext s; simp [total]
  rw [t0] at s1
  obtain ⟨d1, d2⟩ := adds_spec hV hB.some h1 hB.coldB ws _ _ s1.rootB
  have rs' : Rising S σ' := by
    have := hp.rising.2
    intro s t j j' a1 a2 a3 a4 a5
    have := this s t j j' a1 a2 a3 a4 a5
    simp only [weighted] at this; omega
  have fin := raise s1 rs' d1
  have rv : r.val = ({ (swapT B m Q R []).val.1 with b := (addsT B.b ws (swapT B m Q R []).val.1.b).val }, (swapT B m Q R []).val.2) := rfl
  have rc : r.cost = (swapT B m Q R []).cost + ((addsT B.b ws (swapT B m Q R []).val.1.b).cost + 0) := rfl
  have fin' : Dual.Is B S b₀ G₀ g₀ u₀ r.val.1 σ' ω' g' := by rw [rv]; exact fin
  refine ⟨g', fin', by rw [rv]; exact s2, ?_, fun m' hm' z hz => ?_⟩
  · have u1 : P.unit n (L n ^ a) ≤ L n ^ x := by rw [hx]; exact unit_le (a := a) P (lg_le_L n) le_rfl
    have u2 : V.unit n (L n ^ a) ≤ L n ^ y := by rw [hy]; exact unit_le (a := a) V (lg_le_L n) le_rfl
    rw [rc]
    refine renew_sum n k a x y (A.c + A.e + a + 1) _ _ (s4.trans ?_) (d2.trans ?_)
    · simp only [List.length_nil, Nat.add_zero]
      exact (Nat.mul_le_mul_right _ u1).trans (le_of_eq (by ring))
    · gcongr
  · have l := ((hA n _ B S M₀ b₀ G₀ g₀ u₀ hB h1 h2).2 _ σ' ω' g' m' fin' hm').1 z hz
    exact ⟨l.1, l.2.1, l.2.2.1, l.2.2.2.trans ((unit_le (a := a) A (lg_le_L n) le_rfl).trans (pow_mono n (by omega)))⟩

end RangeLIS.Curve.Text
