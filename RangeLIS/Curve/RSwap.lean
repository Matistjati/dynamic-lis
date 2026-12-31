import RangeLIS.Curve.RSwapParts

/-!
# R4, replacing one live maximum by another: `swapT` is right, and its price

**Paper:** `lem:renew`.

`swap_spec` goes through the program line by line.  `rSwapF`: the price for each of `k + h + φ + ρ + 1`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins Sits SitEnds Up clamp exists_ends witness_up witness_sits ends_up)
open RangeLIS.BelowHalf.Store (Cold Vec VecGood setAll)
open RangeLIS.BelowHalf.Dual (Base Roots Is ReadsMat LiveGood start)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock (K3.wide K3.wide_spec K3.lg_mono)

/-- One price of a call for all that is called: the screens, both old optimizers, the old witness. -/
def swapK (P₁ P₂ : Price) (n κ : ℕ) : ℕ := κ + 6 * P₁.unit n 0 + 5 + P₂.unit n κ + P₂.unit n (2 * P₁.unit n κ + P₂.unit n κ + κ) + P₁.unit n κ

/-- The price of the replacement. -/
def rSwapF (P₁ P₂ P₃ P₄ : Price) (n κ : ℕ) : ℕ :=
  let a := P₁.unit n κ
  let a₀ := P₁.unit n 0
  let Λ := swapK P₁ P₂ n κ
  let D := lg n + 2
  (lg n + 1) + 1 + 2 * a₀ + (2 * a₀ + 2) + 3 * P₄.unit n Λ + 2 * a₀ + (2 * (2 * a₀ + 1) + 1) + P₂.unit n 0 + 4 * P₄.unit n Λ + 2 * a₀ + (4 * (2 * a₀ + 1) + 1) +
    (D * (32 * renewF (P₃.unit n Λ) Λ + 99) + 32 * (D * D) + 1) + (a + 2) + (2 * (a + 1) + 1) + (4 * (a + 1) + 1) + (a + 2) + ((a + 1) * (32 * D) + 1)

/-- The sum of the prices of the lines of the program, `h` intervals, `s` as in `swap_spec`. -/
theorem swap_price {a a₀ p₀ r p₄ L h k K φ ρ s : ℕ} (hs : k + h + φ + ρ + 1 = s) (hK : K ≤ 2 * (k + h)) :
    L + 1 + (h + 1 + (2 * a₀ + ((2 * a₀ + 1) * h + 1 + (p₄ * (k + h + (φ + 2 * h) + ρ + 1) + (2 * a₀ + ((2 * a₀ + 1) * (2 * (k + h) + 1) + 1 + (p₀ +
      (p₄ * (K + (φ + 2 * (k + h)) + ρ + 1) + (2 * a₀ + ((2 * a₀ + 1) * (2 * K + 1) + 1 + ((L + 2) * (r * (32 * s) + 3 * (32 * s) + 3) + (L + 2) * (L + 2) * (32 * s) + 1 +
        ((a + 1) * h + 1 + ((a + 1) * (2 * (k + h) + 1) + 1 + ((a + 1) * (2 * K + 1) + 1 + ((a + 1) * h + 1 + ((a + 1) * ((L + 2) * (32 * s)) + 1 + 0)))))))))))))))) ≤
    ((L + 1) + 1 + 2 * a₀ + (2 * a₀ + 2) + 3 * p₄ + 2 * a₀ + (2 * (2 * a₀ + 1) + 1) + p₀ + 4 * p₄ + 2 * a₀ + (4 * (2 * a₀ + 1) + 1) +
      ((L + 2) * (32 * r + 99) + 32 * ((L + 2) * (L + 2)) + 1) + (a + 2) + (2 * (a + 1) + 1) + (4 * (a + 1) + 1) + (a + 2) + ((a + 1) * (32 * (L + 2)) + 1)) * s := by
  have h1 : 1 ≤ s := by omega
  have b1 : L + 1 ≤ (L + 1) * s := Nat.le_mul_of_pos_right _ h1
  have b2 : 2 * a₀ ≤ 2 * a₀ * s := Nat.le_mul_of_pos_right _ h1
  have b0 : h + 1 ≤ s := by omega
  have b3 : (2 * a₀ + 1) * h ≤ (2 * a₀ + 1) * s := Nat.mul_le_mul_left _ (by omega)
  have b4 : p₄ * (k + h + (φ + 2 * h) + ρ + 1) ≤ p₄ * (3 * s) := Nat.mul_le_mul_left _ (by omega)
  have b5 : (2 * a₀ + 1) * (2 * (k + h) + 1) ≤ (2 * a₀ + 1) * (2 * s) := Nat.mul_le_mul_left _ (by omega)
  have b6 : p₀ ≤ p₀ * s := Nat.le_mul_of_pos_right _ h1
  have b7 : p₄ * (K + (φ + 2 * (k + h)) + ρ + 1) ≤ p₄ * (4 * s) := Nat.mul_le_mul_left _ (by omega)
  have b8 : (2 * a₀ + 1) * (2 * K + 1) ≤ (2 * a₀ + 1) * (4 * s) := Nat.mul_le_mul_left _ (by omega)
  have b9 : (L + 2) * (r * (32 * s) + 3 * (32 * s) + 3) ≤ (L + 2) * (r * (32 * s) + 3 * (32 * s) + 3 * s) := Nat.mul_le_mul_left _ (by omega)
  have c1 : (a + 1) * h ≤ (a + 1) * s := Nat.mul_le_mul_left _ (by omega)
  have c2 : (a + 1) * (2 * (k + h) + 1) ≤ (a + 1) * (2 * s) := Nat.mul_le_mul_left _ (by omega)
  have c3 : (a + 1) * (2 * K + 1) ≤ (a + 1) * (4 * s) := Nat.mul_le_mul_left _ (by omega)
  have e : ((L + 1) + 1 + 2 * a₀ + (2 * a₀ + 2) + 3 * p₄ + 2 * a₀ + (2 * (2 * a₀ + 1) + 1) + p₀ + 4 * p₄ + 2 * a₀ + (4 * (2 * a₀ + 1) + 1) +
      ((L + 2) * (32 * r + 99) + 32 * ((L + 2) * (L + 2)) + 1) + (a + 2) + (2 * (a + 1) + 1) + (4 * (a + 1) + 1) + (a + 2) + ((a + 1) * (32 * (L + 2)) + 1)) * s =
      (L + 1) * s + 3 * (2 * a₀ * s) + (2 * a₀ + 1) * s + p₄ * (3 * s) + (2 * a₀ + 1) * (2 * s) + p₀ * s + p₄ * (4 * s) + (2 * a₀ + 1) * (4 * s) +
        (L + 2) * (r * (32 * s) + 3 * (32 * s) + 3 * s) + (L + 2) * (L + 2) * (32 * s) + 2 * ((a + 1) * s) + (a + 1) * (2 * s) + (a + 1) * (4 * s) + (a + 1) * ((L + 2) * (32 * s)) + 10 * s := by ring
  rw [e]
  clear e
  linarith

set_option maxHeartbeats 1000000 in
theorem swap_spec {P₁ P₂ P₃ P₄ : Price} (h₁ : VecGood Vec.Is P₁) (h₂ : LiveGood P₂) (h₃ : PointsGood P₃) (h₄ : RunsGood P₄) {n κ φ ρ k : ℕ} {B : Base} {M₀ : Mat}
    {b₀ G₀ g₀ u₀ : ℤ → ℤ} (hB : B.Good κ (full B.lo B.hi B.x0 B.x1) M₀ b₀ G₀ g₀ u₀) (n1 : B.hi - B.lo ≤ n) (n2 : B.x1 - B.x0 ≤ n) {R : Roots} {M M' : Mat} {b G : ℤ → ℤ}
    {m : ℤ → ℤ → Steps ℤ} {Q : Screen} {ws : List (Bool × ℤ × ℤ)} (hR : Is B (full B.lo B.hi B.x0 B.x1) b₀ G₀ g₀ u₀ R M b G) (hm : ReadsMat m κ (full B.lo B.hi B.x0 B.x1) M)
    (hP : Path (full B.lo B.hi B.x0 B.x1) k M M') (hQ : Q.Good (full B.lo B.hi B.x0 B.x1) (fun p j => M' p j - M p j) κ φ ρ) :
    ∃ G', Holds (swapT B m Q R ws) (rSwapF P₁ P₂ P₃ P₄ n κ * (k + ws.length + φ + ρ + 1)) fun r =>
      Is B (full B.lo B.hi B.x0 B.x1) b₀ G₀ g₀ u₀ r.1 M' (fun p => b p + total ws p) G' ∧ Runs (fun j => G' j - G j) B.x0 B.x1 r.2 ∧ r.2.length ≤ 2 * (k + ws.length) + 1 := by
  have hlo : B.lo ≤ B.hi := hB.some
  have hx : B.x0 ≤ B.x1 := by have := hB.good.full B.lo (row_full.2 ⟨le_rfl, hlo⟩); simp only [full] at this; omega
  -- the new maximum, and its negative transpose
  obtain ⟨G', hG', off⟩ := exists_top_off hlo hx (fun p => b p + total ws p) M' G
  have path₁ := weighted_path hP b ws
  obtain ⟨K, hK, path₂⟩ := turned_path hlo hx hP ws hR.top hG' off
  obtain ⟨h, u', hT, hh, hs⟩ := turned_good h₁ h₂ hB n1 n2 hR hm
  obtain ⟨H', hH', -⟩ := exists_top_off hx hlo (fun j => -G' j) (flip M') 0
  have hH : Top (full B.x0 B.x1 B.lo B.hi) (fun j => -G j) (flip M) fun p => -h p := hT.top
  have var₁ := top_vary hlo hx path₁ hR.top hG'
  have var₂ := top_vary hx hlo path₂ hH hH'
  obtain ⟨x, y, hI⟩ := exists_ends (full_good (r₀ := B.lo) (r₁ := B.hi) hx) hP.rising.2 hG'
  obtain ⟨u, U1, U2, U3⟩ := hR.rootU
  obtain ⟨g, Z1, Z2⟩ := hR.rootZ
  -- prices
  have k1 : κ + 3 * P₁.unit n 0 + 1 ≤ swapK P₁ P₂ n κ := by unfold swapK; omega
  have k2 : κ + 1 + 3 * P₁.unit n 0 + 1 ≤ swapK P₁ P₂ n κ := by unfold swapK; omega
  have k3 : κ + 1 + 3 * P₁.unit n 0 + 1 + 1 + 3 * P₁.unit n 0 + 1 + 1 ≤ swapK P₁ P₂ n κ := by unfold swapK; omega
  have k4 : P₂.unit n κ ≤ swapK P₁ P₂ n κ := by unfold swapK; omega
  have k5 : P₂.unit n (2 * P₁.unit n κ + P₂.unit n κ + κ) ≤ swapK P₁ P₂ n κ := by unfold swapK; omega
  have k6 : P₁.unit n κ ≤ swapK P₁ P₂ n κ := by unfold swapK; omega
  generalize hΛ : swapK P₁ P₂ n κ = Λ at k1 k2 k3 k4 k5 k6
  refine ⟨G', ?_⟩
  suffices main : ∃ c, c ≤ rSwapF P₁ P₂ P₃ P₄ n κ * (k + ws.length + φ + ρ + 1) ∧ Holds (swapT B m Q R ws) c fun r =>
      Is B (full B.lo B.hi B.x0 B.x1) b₀ G₀ g₀ u₀ r.1 M' (fun p => b p + total ws p) G' ∧ Runs (fun j => G' j - G j) B.x0 B.x1 r.2 ∧ r.2.length ≤ 2 * (k + ws.length) + 1 by
    obtain ⟨c, h1, h2, h3⟩ := main
    exact ⟨h2, h3.trans h1⟩
  apply Exists.intro
  apply And.intro
  rotate_left
  · -- right
    unfold swapT
    -- the number of halvings
    have hw : Holds (K3.wide (max (B.hi - B.lo) (B.x1 - B.x0)).toNat) (lg n + 1) fun q => q.1 ≤ lg n + 1 ∧ B.hi - B.lo < 2 ^ q.1 ∧ B.x1 - B.x0 < 2 ^ q.1 := by
      obtain ⟨w1, w2, w3, w4⟩ := K3.wide_spec (max (B.hi - B.lo) (B.x1 - B.x0)).toNat
      have lm := K3.lg_mono (show (max (B.hi - B.lo) (B.x1 - B.x0)).toNat ≤ n by omega)
      exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
    apply Holds.bind hw; intro q hq
    have hX₁ : (⟨B.lo, B.hi, B.x0, B.x1, q.1⟩ : Axes).Good n := ⟨⟨hlo, n1, hq.2.1⟩, ⟨hx, n2, hq.2.2⟩, hq.1⟩
    have hX₂ : (⟨B.x0, B.x1, B.lo, B.hi, q.1⟩ : Axes).Good n := ⟨⟨hx, n2, hq.2.2⟩, ⟨hlo, n1, hq.2.1⟩, hq.1⟩
    apply Holds.bind (c := ws.length + 1) (p := fun w => w = ws.map fun x => ((x.2.1, x.2.2, BelowHalf.Dual.sign x.1) : Piece)) ⟨rfl, le_rfl⟩; intro w hw
    have lw : w.length = ws.length := by rw [hw, List.length_map]
    have sw : ∀ i, rSumOf 1 w i = total ws i := fun i => by rw [hw, sumOf_total]
    -- the change of the maximum
    apply Holds.bind (zero_holds h₁ hlo n1); intro W₀ hW₀
    apply Holds.bind (addAll_holds h₁ hlo n1 1 hW₀ (le_of_eq lw)); intro W hW
    have eW : (fun i => 0 + rSumOf 1 w i) = total ws := by funext i; rw [zero_add, sw]
    rw [eW] at hW
    have screen₁ := ((plusRows_good h₁ hQ (fun p hp => row_full.1 hp) n1 hW).mono k1 (Nat.add_le_add_left (vary_total B.lo B.hi ws) φ)).congr
      (D' := change b (fun p => b p + total ws p) M M') fun p j _ => by simp only [change]; ring
    have r₁ := h₄ Roots n Λ (φ + 2 * ws.length) ρ (k + ws.length) ⟨B.lo, B.hi, B.x0, B.x1, q.1⟩ (live B m) (Q.plusRows W) _ M M' b (fun p => b p + total ws p) G G' R hX₁
      ((live_solver h₂ hB n1 n2 hm).mono k4) ⟨G, hR⟩ hR.top hG' screen₁ path₁
    apply Holds.bind (p := fun J => Runs (fun j => G' j - G j) B.x0 B.x1 J ∧ J.length ≤ 2 * (k + ws.length) + 1) ⟨⟨r₁.1, r₁.2.1⟩, r₁.2.2⟩; intro J hJ
    have sJ := fun c => (sumOf_splits c hJ.1.1).1
    -- the change of the least weights
    apply Holds.bind (zero_holds h₁ hx n2); intro V₀ hV₀
    apply Holds.bind (addAll_holds h₁ hx n2 (-1) hV₀ hJ.2); intro V hV
    have vV : vary (fun i => 0 + rSumOf (-1) J i) B.x0 B.x1 ≤ 2 * (k + ws.length) := by
      rw [vary_congr (g := fun j => -(G' j - G j)) fun j h1 h2 => by rw [sJ (-1) j h1 h2]; ring, vary_neg]; exact var₁
    have screen₂ := ((plusRows_good h₁ (turn_good hQ) (fun p hp => row_full.1 hp) n2 hV).mono k2 (Nat.add_le_add_left vV φ)).congr
      (D' := change (fun j => -G j) (fun j => -G' j) (flip M) (flip M')) fun j p f => by
        have f := (feas_full.1 f).1
        rw [sJ (-1) j f.1 f.2]; simp only [change, flip]; ring
    apply Holds.bind (c := P₂.unit n 0) (p := fun t => Is (turned B m R) (full B.x0 B.x1 B.lo B.hi) (fun j => -G j) (fun p => -h p) (fun _ => 0) u' t (flip M) (fun j => -G j) fun p => -h p)
      (h₂ n _ (turned B m R) _ _ _ _ _ _ hT n2 n1).1; intro t ht
    have solver₂ := (live_solver h₂ hT n2 n1 (m := fun j p => m p j) (M := flip M) fun j p f => by
      have := hm p j (feas_full.2 (feas_full.1 f).symm)
      exact ⟨this.1, this.2.trans (by omega)⟩).mono k5
    have r₂ := h₄ Roots n Λ (φ + 2 * (k + ws.length)) ρ K ⟨B.x0, B.x1, B.lo, B.hi, q.1⟩ (live (turned B m R) fun j p => m p j) (Q.turn.plusRows V) _ (flip M) (flip M')
      (fun j => -G j) (fun j => -G' j) (fun p => -h p) H' t hX₂ solver₂ ⟨_, ht⟩ hH hH' screen₂ path₂
    apply Holds.bind (p := fun I => Runs (fun p => H' p - -h p) B.lo B.hi I ∧ I.length ≤ 2 * K + 1) ⟨⟨r₂.1, r₂.2.1⟩, r₂.2.2⟩; intro I hI'
    have sI := fun c => (sumOf_splits c hI'.1.1).1
    -- the new witnesses
    apply Holds.bind (zero_holds h₁ hlo n1); intro E₀ hE₀
    apply Holds.bind (addAll_holds h₁ hlo n1 (-1) hE₀ hI'.2); intro E hE
    have vE : vary (fun i => 0 + rSumOf (-1) I i) B.lo B.hi ≤ 2 * K := by
      rw [vary_congr (g := fun p => -(H' p - -h p)) fun j h1 h2 => by rw [sI (-1) j h1 h2]; ring, vary_neg]; exact var₂
    have raw := (plusRows_good h₁ (turn_good hQ) (fun p hp => row_full.1 hp) n2 hV).mono le_rfl (Nat.add_le_add_left vV φ)
    have screen₃ := ((turn_good (plusRows_good h₁ (turn_good raw) (fun p hp => row_full.1 hp) n1 hE)).mono k3 (Nat.add_le_add_left vE _)).congr
      (D' := fun j p => change (fun j => -G j) (fun j => -G' j) (flip M) (flip M') j p + -(H' p - -h p)) fun j p f => by
        have f := feas_full.1 f
        simp only [flip]
        rw [sJ (-1) j f.1.1 f.1.2, sI (-1) p f.2.1 f.2.2]; simp only [change, flip]; ring
    have uR := ((h₁ n κ B.lo B.hi B.u u₀ hlo n1 hB.coldU).2 False R.u u (fun h => h.elim) U1).1
    have ren : Renewal n Λ (φ + 2 * (k + ws.length)) (φ + 2 * (k + ws.length) + 2 * K) ρ K ⟨B.x0, B.x1, B.lo, B.hi, q.1⟩ (live (turned B m R) fun j p => m p j)
        (Q.turn.plusRows V) ((Q.turn.plusRows V).turn.plusRows E).turn _ t (R.u.get B.u) M M' b (fun p => b p + total ws p) G G' (fun p => -h p) H' u x y :=
      ⟨hX₂, solver₂, ⟨_, ht⟩, hP.rising.1, hP.rising.2, hR.top, hG', hH, hH', screen₂, screen₃, by
        refine path₂.masks.congr fun j p _ => ?_
        simp only [change, weighted]; ring, fun p a c => U2 p (row_full.2 ⟨a, c⟩), U3, fun p a c => ⟨(uR p a c).1, (uR p a c).2.trans k6⟩, hI⟩
    obtain ⟨c1, c2, c3⟩ := renew_spec h₃ ren (T := 32 * (k + ws.length + φ + ρ + 1)) (by omega)
    have dq : q.1 + 1 ≤ lg n + 2 := by omega
    apply Holds.bind (c := (lg n + 2) * (renewF (P₃.unit n Λ) Λ * (32 * (k + ws.length + φ + ρ + 1)) + 3 * (32 * (k + ws.length + φ + ρ + 1)) + 3) +
        (lg n + 2) * (lg n + 2) * (32 * (k + ws.length + φ + ρ + 1)) + 1) (p := fun U => Covers u (fun p => clamp (u p) (x p) (y p)) (B.lo, B.hi) U ∧
          U.length ≤ (lg n + 2) * (32 * (k + ws.length + φ + ρ + 1))) ⟨⟨c1, c2.trans (Nat.mul_le_mul_right _ dq)⟩, c3.trans (by gcongr)⟩; intro U hU
    -- the new version
    apply Holds.bind (addRuns_holds h₁ hlo n1 hB.coldB (fun h => h.elim) 1 hR.rootB (le_of_eq lw)); intro rb hb
    apply Holds.bind (addRuns_holds h₁ hx n2 hB.coldG (fun h => h.elim) 1 hR.rootG hJ.2); intro rG hG
    apply Holds.bind (addRuns_holds h₁ hlo n1 hB.coldZ.1 (fun _ => hB.coldZ.2) (-1) Z1 hI'.2); intro z₁ hz₁
    apply Holds.bind (addRuns_holds h₁ hlo n1 hB.coldZ.1 (fun _ => hB.coldZ.2) (-1) hz₁ (le_of_eq lw)); intro z hz
    apply Holds.bind (setAll_holds h₁ hlo n1 hB.coldU hU.1 U1 hU.2); intro ru hu
    refine Holds.pure ⟨⟨hP.rising.2, hG', hb.congr fun i _ _ => by rw [sw], hG.congr fun i i1 i2 => by rw [sJ 1 i i1 i2]; ring, ⟨_, hu, fun p hp => ?_, ?_⟩, ⟨_, hz, fun p j s => ?_⟩⟩, hJ.1, hJ.2⟩
    · exact witness_sits (full_good hx) hI hp _
    · exact witness_up U3 (ends_up (full_good hx) hP.rising.2 hI).1 (ends_up (full_good hx) hP.rising.2 hI).2
    · -- the slack
      have hp := (feas_full.1 s.1).1
      have sit := U2 p (row_full.2 hp)
      have a1 := Z2 p (u p) sit
      have a2 := hs p (u p) hp.1 hp.2 sit
      have a3 := ((sits_wins hH' hp).2 s).2
      have a4 : rSumOf (-1) w p = - total ws p := by rw [← sw, sumOf_neg]
      rw [sI (-1) p hp.1 hp.2, a4]
      simp only [flip] at a3
      omega
  · -- the price
    have := swap_price (a := P₁.unit n κ) (a₀ := P₁.unit n 0) (p₀ := P₂.unit n 0) (r := renewF (P₃.unit n Λ) Λ) (p₄ := P₄.unit n Λ) (L := lg n) (φ := φ) (ρ := ρ) rfl hK
    unfold rSwapF
    simp only [hΛ]
    exact this

end RangeLIS.Curve
