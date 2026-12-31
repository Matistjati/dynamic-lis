import RangeLIS.Curve.RSwapGood
import RangeLIS.Curve.KSizeFindVec

/-!
# The size of the stored numbers, searches 3: a live maximum replaced by another (R4)

**Paper:** `sec:formal`, "The size of the numbers".

**`swap_in`**: one `swapT` raises the bounds of the four stores by at most `25 Y (k + |ws| + 1)`, if the entries, the weights before and after and the arguments are at most `Y`.
The pieces that are added have the values of `G' - G` and of the change of the least weights `h`, and there are at most `2 (k + |ws|) + 1` and `4 (k + |ws|) + 1` of them; the witnesses are arguments.  So here, other than for `Sw`, the correctness of the program is used: the proof follows `swap_spec` line by line and keeps the values instead of the prices.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins Sits SitEnds Up clamp exists_ends witness_up witness_sits ends_up)
open RangeLIS.BelowHalf.Store (Cold Vec VecGood setAll vecGood Splits)
open RangeLIS.BelowHalf.Dual (Base Roots Is ReadsMat LiveGood start liveGood)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock (K3.wide K3.wide_spec K3.lg_mono)

/-- A piece of a list of runs has a value of the function. -/
theorem splits_mem {g : ℤ → ℤ} {hi : ℤ} : ∀ {L : List Piece} {lo : ℤ}, Splits g hi lo L → ∀ r ∈ L, ∃ i, lo ≤ i ∧ i ≤ hi ∧ g i = r.2.2
  | [], _, _, _, h => absurd h List.not_mem_nil
  | s :: L, lo, ⟨h1, h2, h3⟩, r, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨lo, le_rfl, by omega, h2 lo le_rfl h1.2.1⟩
    · obtain ⟨i, i1, i2, i3⟩ := splits_mem h3 r h
      exact ⟨i, by omega, i2, i3⟩

/-- A maximum of small numbers is small. -/
theorem top_abs {r₀ r₁ c₀ c₁ Y Z : ℤ} {b G : ℤ → ℤ} {M : Mat} (h : Top (full r₀ r₁ c₀ c₁) b M G) (hb : ∀ p, r₀ ≤ p → p ≤ r₁ → |b p| ≤ Y) (hM : ∀ p j, (full r₀ r₁ c₀ c₁).Feas p j → |M p j| ≤ Z) {j : ℤ} (h1 : c₀ ≤ j) (h2 : j ≤ c₁) : |G j| ≤ Y + Z := by
  obtain ⟨p, f, e⟩ := h.hit j (col_full.2 ⟨h1, h2⟩)
  have a := hb p (feas_full.1 f).1.1 (feas_full.1 f).1.2
  have c := hM p j f
  rw [abs_le] at *; omega

/-- **The least values of the initial functions on intervals of the ranges** are at most `C₀`.  (The values at places are not stored.) -/
structure BaseLow (B : Base) (C₀ : ℤ) : Prop where
  b : LeastIn B.b B.lo B.hi C₀
  G : LeastIn B.G B.x0 B.x1 C₀
  u : LeastIn B.u B.lo B.hi C₀
  z : LeastIn B.z B.lo B.hi C₀

/-- The four stores of a version have the ranges of `B`. -/
structure RootsOn (B : Base) (R : Roots) : Prop where
  b : OnRange B.lo B.hi R.b
  G : OnRange B.x0 B.x1 R.G
  u : OnRange B.lo B.hi R.u
  z : OnRange B.lo B.hi R.z

theorem on_of_is {mins : Prop} {f F : ℤ → ℤ} {lo hi : ℤ} {v : Vec} (h : Vec.Is mins f lo hi v F) : OnRange lo hi v := ⟨h.lo_eq, h.hi_eq, by have := h.wide; exact_mod_cast this⟩

theorem roots_on {B : Base} {S : Shape} {b₀ G₀ g₀ u₀ b G : ℤ → ℤ} {R : Roots} {M : Mat} (h : Is B S b₀ G₀ g₀ u₀ R M b G) : RootsOn B R := by
  obtain ⟨u, hu, -⟩ := h.rootU
  obtain ⟨g, hg, -⟩ := h.rootZ
  exact ⟨on_of_is h.rootB, on_of_is h.rootG, on_of_is hu, on_of_is hg⟩

/-- The value of a program, without its price. -/
def Got {α : Type} (m : Steps α) (p : α → Prop) : Prop := p m.val

theorem Got.bind {α β : Type} {m : Steps α} {f : α → Steps β} {c : ℕ} {p : α → Prop} {q : β → Prop} (h : Holds m c p) (h' : ∀ a, p a → Got (f a) q) : Got (m >>= f) q := h' _ h.1

set_option maxHeartbeats 1000000 in
/-- **One replacement**, along `swap_spec`. -/
theorem swap_in {n κ φ ρ k : ℕ} {B : Base} {M₀ : Mat}
    {b₀ G₀ g₀ u₀ : ℤ → ℤ} (hB : B.Good κ (full B.lo B.hi B.x0 B.x1) M₀ b₀ G₀ g₀ u₀) (n1 : B.hi - B.lo ≤ n) (n2 : B.x1 - B.x0 ≤ n) {R : Roots} {M M' : Mat} {b G : ℤ → ℤ}
    {m : ℤ → ℤ → Steps ℤ} {Q : Screen} {ws : List (Bool × ℤ × ℤ)} (hR : Is B (full B.lo B.hi B.x0 B.x1) b₀ G₀ g₀ u₀ R M b G) (hm : ReadsMat m κ (full B.lo B.hi B.x0 B.x1) M)
    (hP : Path (full B.lo B.hi B.x0 B.x1) k M M') (hQ : Q.Good (full B.lo B.hi B.x0 B.x1) (fun p j => M' p j - M p j) κ φ ρ)
    {Y C₀ O : ℤ} (hY : 1 ≤ Y) (hM : ∀ p j, (full B.lo B.hi B.x0 B.x1).Feas p j → |M p j| ≤ Y ∧ |M' p j| ≤ Y) (hb : ∀ p, B.lo ≤ p → p ≤ B.hi → |b p| ≤ Y ∧ |b p + total ws p| ≤ Y)
    (hx' : |B.x0| ≤ C₀ ∧ |B.x1| ≤ C₀) (hC : BaseLow B C₀) (hO : R.Fits O (C₀ + O)) :
    (swapT B m Q R ws).val.1.Fits (O + 25 * Y * (k + ws.length + 1)) (C₀ + (O + 25 * Y * (k + ws.length + 1))) := by
  obtain ⟨P₁, h₁⟩ := vecGood
  obtain ⟨P₂, h₂⟩ := liveGood
  obtain ⟨P₃, h₃⟩ := pointsGood
  obtain ⟨P₄, h₄⟩ := runsGood
  have hlo : B.lo ≤ B.hi := hB.some
  have hx : B.x0 ≤ B.x1 := by have := hB.good.full B.lo (row_full.2 ⟨le_rfl, hlo⟩); simp only [full] at this; omega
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
  -- the sizes of the maxima and of the least weights
  have sG : ∀ j, B.x0 ≤ j → j ≤ B.x1 → |G j| ≤ Y + Y ∧ |G' j| ≤ Y + Y := fun j j1 j2 =>
    ⟨top_abs hR.top (fun p a c => (hb p a c).1) (fun p j f => (hM p j f).1) j1 j2, top_abs hG' (fun p a c => (hb p a c).2) (fun p j f => (hM p j f).2) j1 j2⟩
  have fl : ∀ {j p}, (full B.x0 B.x1 B.lo B.hi).Feas j p → (full B.lo B.hi B.x0 B.x1).Feas p j := fun f => feas_full.2 (feas_full.1 f).symm
  have sH : ∀ p, B.lo ≤ p → p ≤ B.hi → |-h p| ≤ Y + Y + Y ∧ |H' p| ≤ Y + Y + Y := fun p p1 p2 =>
    ⟨top_abs hH (fun j a c => by rw [abs_neg]; exact (sG j a c).1) (fun j p f => (hM p j (fl f)).1) p1 p2, top_abs hH' (fun j a c => by rw [abs_neg]; exact (sG j a c).2) (fun j p f => (hM p j (fl f)).2) p1 p2⟩
  -- prices
  have k1 : κ + 3 * P₁.unit n 0 + 1 ≤ swapK P₁ P₂ n κ := by unfold swapK; omega
  have k2 : κ + 1 + 3 * P₁.unit n 0 + 1 ≤ swapK P₁ P₂ n κ := by unfold swapK; omega
  have k3 : κ + 1 + 3 * P₁.unit n 0 + 1 + 1 + 3 * P₁.unit n 0 + 1 + 1 ≤ swapK P₁ P₂ n κ := by unfold swapK; omega
  have k4 : P₂.unit n κ ≤ swapK P₁ P₂ n κ := by unfold swapK; omega
  have k5 : P₂.unit n (2 * P₁.unit n κ + P₂.unit n κ + κ) ≤ swapK P₁ P₂ n κ := by unfold swapK; omega
  have k6 : P₁.unit n κ ≤ swapK P₁ P₂ n κ := by unfold swapK; omega
  generalize hΛ : swapK P₁ P₂ n κ = Λ at k1 k2 k3 k4 k5 k6
  change Got (swapT B m Q R ws) fun r => r.1.Fits (O + 25 * Y * (k + ws.length + 1)) (C₀ + (O + 25 * Y * (k + ws.length + 1)))
  unfold swapT
  have hw : Holds (K3.wide (max (B.hi - B.lo) (B.x1 - B.x0)).toNat) (lg n + 1) fun q => q.1 ≤ lg n + 1 ∧ B.hi - B.lo < 2 ^ q.1 ∧ B.x1 - B.x0 < 2 ^ q.1 := by
    obtain ⟨w1, w2, w3, w4⟩ := K3.wide_spec (max (B.hi - B.lo) (B.x1 - B.x0)).toNat
    have lm := K3.lg_mono (show (max (B.hi - B.lo) (B.x1 - B.x0)).toNat ≤ n by omega)
    exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
  apply Got.bind hw; intro q hq
  have hX₁ : (⟨B.lo, B.hi, B.x0, B.x1, q.1⟩ : Axes).Good n := ⟨⟨hlo, n1, hq.2.1⟩, ⟨hx, n2, hq.2.2⟩, hq.1⟩
  have hX₂ : (⟨B.x0, B.x1, B.lo, B.hi, q.1⟩ : Axes).Good n := ⟨⟨hx, n2, hq.2.2⟩, ⟨hlo, n1, hq.2.1⟩, hq.1⟩
  apply Got.bind (c := ws.length + 1) (p := fun w => w = ws.map fun x => ((x.2.1, x.2.2, BelowHalf.Dual.sign x.1) : Piece)) ⟨rfl, le_rfl⟩; intro w hw
  have lw : w.length = ws.length := by rw [hw, List.length_map]
  have sw : ∀ i, rSumOf 1 w i = total ws i := fun i => by rw [hw, sumOf_total]
  apply Got.bind (zero_holds h₁ hlo n1); intro W₀ hW₀
  apply Got.bind (addAll_holds h₁ hlo n1 1 hW₀ (le_of_eq lw)); intro W hW
  have eW : (fun i => 0 + rSumOf 1 w i) = total ws := by funext i; rw [zero_add, sw]
  rw [eW] at hW
  have screen₁ := ((plusRows_good h₁ hQ (fun p hp => row_full.1 hp) n1 hW).mono k1 (Nat.add_le_add_left (vary_total B.lo B.hi ws) φ)).congr
    (D' := change b (fun p => b p + total ws p) M M') fun p j _ => by simp only [change]; ring
  have r₁ := h₄ Roots n Λ (φ + 2 * ws.length) ρ (k + ws.length) ⟨B.lo, B.hi, B.x0, B.x1, q.1⟩ (live B m) (Q.plusRows W) _ M M' b (fun p => b p + total ws p) G G' R hX₁
    ((live_solver h₂ hB n1 n2 hm).mono k4) ⟨G, hR⟩ hR.top hG' screen₁ path₁
  apply Got.bind (p := fun J => Runs (fun j => G' j - G j) B.x0 B.x1 J ∧ J.length ≤ 2 * (k + ws.length) + 1) ⟨⟨r₁.1, r₁.2.1⟩, r₁.2.2⟩; intro J hJ
  have sJ := fun c => (sumOf_splits c hJ.1.1).1
  apply Got.bind (zero_holds h₁ hx n2); intro V₀ hV₀
  apply Got.bind (addAll_holds h₁ hx n2 (-1) hV₀ hJ.2); intro V hV
  have vV : vary (fun i => 0 + rSumOf (-1) J i) B.x0 B.x1 ≤ 2 * (k + ws.length) := by
    rw [vary_congr (g := fun j => -(G' j - G j)) fun j h1 h2 => by rw [sJ (-1) j h1 h2]; ring, vary_neg]; exact var₁
  have screen₂ := ((plusRows_good h₁ (turn_good hQ) (fun p hp => row_full.1 hp) n2 hV).mono k2 (Nat.add_le_add_left vV φ)).congr
    (D' := change (fun j => -G j) (fun j => -G' j) (flip M) (flip M')) fun j p f => by
      have f := (feas_full.1 f).1
      rw [sJ (-1) j f.1 f.2]; simp only [change, flip]; ring
  apply Got.bind (c := P₂.unit n 0) (p := fun t => Is (turned B m R) (full B.x0 B.x1 B.lo B.hi) (fun j => -G j) (fun p => -h p) (fun _ => 0) u' t (flip M) (fun j => -G j) fun p => -h p)
    (h₂ n _ (turned B m R) _ _ _ _ _ _ hT n2 n1).1; intro t ht
  have solver₂ := (live_solver h₂ hT n2 n1 (m := fun j p => m p j) (M := flip M) fun j p f => by
    have := hm p j (feas_full.2 (feas_full.1 f).symm)
    exact ⟨this.1, this.2.trans (by omega)⟩).mono k5
  have r₂ := h₄ Roots n Λ (φ + 2 * (k + ws.length)) ρ K ⟨B.x0, B.x1, B.lo, B.hi, q.1⟩ (live (turned B m R) fun j p => m p j) (Q.turn.plusRows V) _ (flip M) (flip M')
    (fun j => -G j) (fun j => -G' j) (fun p => -h p) H' t hX₂ solver₂ ⟨_, ht⟩ hH hH' screen₂ path₂
  apply Got.bind (p := fun I => Runs (fun p => H' p - -h p) B.lo B.hi I ∧ I.length ≤ 2 * K + 1) ⟨⟨r₂.1, r₂.2.1⟩, r₂.2.2⟩; intro I hI'
  have sI := fun c => (sumOf_splits c hI'.1.1).1
  apply Got.bind (zero_holds h₁ hlo n1); intro E₀ hE₀
  apply Got.bind (addAll_holds h₁ hlo n1 (-1) hE₀ hI'.2); intro E hE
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
  apply Got.bind (p := fun U => Covers u (fun p => clamp (u p) (x p) (y p)) (B.lo, B.hi) U) ⟨c1, le_rfl⟩; intro U hU
  -- the new version
  have on := roots_on hR
  have C0 : 0 ≤ C₀ := (abs_nonneg _).trans hx'.1
  have O0 : 0 ≤ O := hO.b.pos
  have w1 : ∀ r ∈ w, |r.2.2| ≤ 1 := fun r hr => by
    rw [hw] at hr; obtain ⟨z, -, rfl⟩ := List.mem_map.1 hr
    cases z.1 <;> simp [BelowHalf.Dual.sign]
  have J1 : ∀ r ∈ J, |r.2.2| ≤ 4 * Y := fun r hr => by
    obtain ⟨i, i1, i2, e⟩ := splits_mem hJ.1.1 r hr
    have := sG i i1 i2
    rw [← e]; simp only [abs_le] at *; omega
  have I1 : ∀ r ∈ I, |r.2.2| ≤ 6 * Y := fun r hr => by
    obtain ⟨i, i1, i2, e⟩ := splits_mem hI'.1.1 r hr
    have := sH i i1 i2
    rw [← e]; simp only [abs_le] at *; omega
  have U0 : ∀ r ∈ U, ∀ i, r.1 ≤ i → i ≤ r.2.1 → B.lo ≤ i → i ≤ B.hi → |r.2.2| ≤ C₀ + O := fun r hr i i1 i2 i3 i4 => by
    have e : clamp (u i) (x i) (y i) = r.2.2 := hU.1 r hr i i1 i2
    have f := (feas_full.1 (witness_sits (full_good hx) hI (row_full.2 ⟨i3, i4⟩) (u i)).1).2
    rw [e] at f
    have a1 := abs_le.1 hx'.1; have a2 := abs_le.1 hx'.2
    rw [abs_le]; omega
  have j1 := runs_on hC.b hlo (c := 1) (by simp) (by omega) w R.b O _ le_rfl on.b hO.b w1
  have j2 := runs_on hC.G hx (c := 1) (by simp) (by omega) J R.G O _ le_rfl on.G hO.G J1
  have j3 := runs_on hC.z hlo (c := -1) (by simp) (by omega) I R.z O _ le_rfl on.z hO.z I1
  have j4 := runs_on hC.z hlo (c := -1) (by simp) (by omega) w _ _ _ (by omega) j3.1 j3.2 w1
  have j5 := all_on hC.u le_rfl hlo U R.u on.u hO.u U0
  -- the sums
  obtain ⟨T, hTd⟩ : ∃ T : ℤ, T = k + ws.length := ⟨_, rfl⟩
  have T0 : (ws.length : ℤ) ≤ T ∧ 0 ≤ T := by constructor <;> omega
  have q1 : (J.length : ℤ) * (4 * Y) ≤ (2 * T + 1) * (4 * Y) := mul_le_mul_of_nonneg_right (by have := hJ.2; omega) (by omega)
  have q2 : (I.length : ℤ) * (6 * Y) ≤ (4 * T + 1) * (6 * Y) := mul_le_mul_of_nonneg_right (by have := hI'.2; omega) (by omega)
  have q3 : T ≤ T * Y := le_mul_of_one_le_right T0.2 hY
  have q4 : 0 ≤ T * Y := mul_nonneg T0.2 (by omega)
  have q5 : (w.length : ℤ) * 1 ≤ T := by rw [lw, mul_one]; exact T0.1
  have eD : 25 * Y * (k + ws.length + 1) = 25 * (T * Y) + 25 * Y := by rw [hTd]; ring
  have q1' : (J.length : ℤ) * (4 * Y) ≤ 8 * (T * Y) + 4 * Y := q1.trans (le_of_eq (by ring))
  have q2' : (I.length : ℤ) * (6 * Y) ≤ 24 * (T * Y) + 6 * Y := q2.trans (le_of_eq (by ring))
  rw [eD]
  apply Got.bind (c := (addRunsT B.b 1 R.b w).cost) (p := fun v => v.Fits (O + (25 * (T * Y) + 25 * Y)) (C₀ + (O + (25 * (T * Y) + 25 * Y)))) ⟨j1.2.mono (by omega) (by omega), le_rfl⟩; intro rb hb'
  apply Got.bind (c := (addRunsT B.G 1 R.G J).cost) (p := fun v => v.Fits (O + (25 * (T * Y) + 25 * Y)) (C₀ + (O + (25 * (T * Y) + 25 * Y)))) ⟨j2.2.mono (by omega) (by omega), le_rfl⟩; intro rG hG
  apply Got.bind (c := (addRunsT B.z (-1) R.z I).cost) (p := fun v => v = (addRunsT B.z (-1) R.z I).val) ⟨rfl, le_rfl⟩; intro z₁ hz₁
  subst hz₁
  apply Got.bind (c := (addRunsT B.z (-1) (addRunsT B.z (-1) R.z I).val w).cost) (p := fun v => v.Fits (O + (25 * (T * Y) + 25 * Y)) (C₀ + (O + (25 * (T * Y) + 25 * Y)))) ⟨j4.2.mono (by omega) (by omega), le_rfl⟩; intro z hz
  apply Got.bind (c := (setAll B.u R.u U).cost) (p := fun v => v.Fits (O + (25 * (T * Y) + 25 * Y)) (C₀ + (O + (25 * (T * Y) + 25 * Y)))) ⟨j5.2.mono (by omega) (by omega), le_rfl⟩; intro ru hu
  exact ⟨hb', hG, hu, hz⟩

end RangeLIS.Curve.Size
