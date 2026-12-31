import RangeLIS.Curve.TEdgeTree
import RangeLIS.Curve.RJLine

/-!
# T2: the change of the maximum of one layer from an adoption, `fromT_spec`

**Paper:** `lem:adoptions`, `lem:edges`.

"Compute the two entire output differences from `v` by R3.  In detail, the weight change from `v` is a sum of at most `k` unit intervals.  Get its runs … Store the difference on stripes by R1.  Combine its tests with those of `C_s-C_v`."
* `row_ws`: signed masks on one row are signed intervals.
* `oneRow_good`, `row_path`: the problem with one row, whose maximum is the row; R3 gives all runs of the weight change.
* **`fromGood`**: all runs of the change of the maximum from the adoption `v` to `s`, at most `4k+1` of them.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf (Dual.sign)
open RangeLIS.BelowHalf.Meet (Mat Shape Rising Top Wins)
open RangeLIS.BelowHalf.Store (Splits VecGood vecGood)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

/-! ### Masks on one row -/

/-- A convex set of integers in an interval is an interval. -/
theorem convex_interval {A : ℤ → Prop} {l h : ℤ} (hA : ∀ x y z, A x → A z → x ≤ y → y ≤ z → A y) : ∃ v w : ℤ, ∀ p, l ≤ p → p ≤ h → (A p ↔ v ≤ p ∧ p ≤ w) := by
  classical
  by_cases ne : ∃ p, (l ≤ p ∧ p ≤ h) ∧ A p
  · obtain ⟨v, v1, v2⟩ := Int.exists_least_of_bdd (P := fun p => (l ≤ p ∧ p ≤ h) ∧ A p) ⟨l, fun p hp => hp.1.1⟩ ne
    obtain ⟨w, w1, w2⟩ := Int.exists_greatest_of_bdd (P := fun p => (l ≤ p ∧ p ≤ h) ∧ A p) ⟨h, fun p hp => hp.1.2⟩ ne
    exact ⟨v, w, fun p h1 h2 => ⟨fun a => ⟨v2 p ⟨⟨h1, h2⟩, a⟩, w2 p ⟨⟨h1, h2⟩, a⟩⟩, fun a => hA v p w v1.2 w1.2 a.1 a.2⟩⟩
  · exact ⟨h + 1, h, fun p h1 h2 => ⟨fun a => absurd ⟨p, ⟨h1, h2⟩, a⟩ ne, fun a => by omega⟩⟩

/-- "the weight change from `v` is a sum of at most `k` unit intervals" -/
theorem row_ws {o c₀ c₁ : ℤ} {k : ℕ} {D : Mat} (h : Masks (full o o c₀ c₁) k D) : ∃ ws : List (Bool × ℤ × ℤ), ws.length = k ∧ ∀ p, c₀ ≤ p → p ≤ c₁ → D o p = total ws p := by
  induction h with
  | zero h => exact ⟨[], rfl, fun p h1 h2 => by rw [h o p (feas_full.2 ⟨⟨le_rfl, le_rfl⟩, h1, h2⟩)]; simp [total]⟩
  | step _ h ih =>
    obtain ⟨ws, w1, w2⟩ := ih
    obtain ⟨A, hA, e, he, h⟩ := h.cases
    obtain ⟨v, w, hv⟩ := convex_interval (A := A o) (l := c₀) (h := c₁) fun x y z h1 h2 h3 h4 => hA o o x z o y h1 h2 le_rfl le_rfl h3 h4
    refine ⟨(decide (e = 1), v, w) :: ws, by rw [List.length_cons, w1], fun p h1 h2 => ?_⟩
    have a := h o p (feas_full.2 ⟨⟨le_rfl, le_rfl⟩, h1, h2⟩)
    have b := hv p h1 h2
    rw [total_cons, ← w2 p h1 h2]
    dsimp only
    have es : Dual.sign (decide (e = 1)) = e := by rcases he with rfl | rfl <;> decide
    rw [es]
    split_ifs with c
    · rw [a.1 (b.2 c)]; ring
    · rw [a.2 fun d => c (b.1 d)]; ring

theorem one_rising (o c₀ c₁ : ℤ) (M : Mat) : Rising (full o o c₀ c₁) M := rising_full.2 fun u v a b _ _ _ _ _ _ => by
  obtain rfl : u = v := by omega
  omega

/-- The problem with one row starts at zero. -/
theorem row_path (o c₀ c₁ : ℤ) : ∀ ws : List (Bool × ℤ × ℤ), Path (full o o c₀ c₁) ws.length (fun _ _ => 0) fun _ p => total ws p
  | [] => .refl (one_rising _ _ _ _)
  | w :: ws => by
    refine .step (row_path o c₀ c₁ ws) (.of (A := fun p j => (full o o c₀ c₁).Feas p j ∧ w.2.1 ≤ j ∧ j ≤ w.2.2) (fun s t j k z x h1 h2 h3 h4 h5 h6 => ⟨feas_full.2 ?_, by omega, by omega⟩) (fun p j a => a.1) w.1 fun p j f => ?_) (one_rising _ _ _ _)
    · have a1 := feas_full.1 h1.1
      have a2 := feas_full.1 h2.1
      omega
    · rw [total_cons]
      exact ⟨fun a => by rw [if_pos a.2]; ring, fun a => by rw [if_neg fun h => a ⟨f, h⟩]; ring⟩

theorem oneRow_good (o c₀ c₁ : ℤ) (κ : ℕ) : (oneRow o).Good (full o o c₀ c₁) (fun _ _ => 0) κ fun s w => w o = s where
  ask s w G hs hG j hj := by
    obtain ⟨p, f, e⟩ := hG.hit j hj
    obtain rfl : p = o := by have := (feas_full.1 f).1; omega
    have one : ∀ q, Wins (full p p c₀ c₁) w (fun _ _ => 0) G q j → q = p := fun q h => by have := (feas_full.1 h.1).1; omega
    refine ⟨by simp only [oneRow, val_pure]; omega, ⟨⟨f, e⟩, fun q h => (one q h).ge⟩, ⟨⟨f, e⟩, fun q h => (one q h).le⟩, Nat.zero_le _⟩
  shift s w hs up v v' := by
    subst hs
    refine ⟨?_, Nat.zero_le _⟩
    simp only [oneRow, val_pure]
    cases up <;> simp only [Dual.sign, Bool.false_eq_true, if_true, if_false] <;> split_ifs <;> ring

/-! ### From an adoption -/

/-- **All runs of the change of the maximum from the adoption date `v` to `s`.** -/
def FromGood (P : Price) : Prop := ∀ (n κ φ Pa k v s : ℕ) (E : Edge) (b : ℕ → ℤ → ℤ) (M : ℕ → Mat) (G G' : ℤ → ℤ), (⟨E.r₀, E.r₁, E.c₀, E.c₁, E.d⟩ : Axes).Good n → 1 ≤ Pa →
  (E.tree v).val = (edgeTreeT E.r₀ E.r₁ E.c₀ E.c₁ (E.w v) (E.m v)).val ∧ (E.tree v).cost ≤ κ → (∀ p, E.r₀ ≤ p → p ≤ E.r₁ → (E.w v p).val = b v p ∧ (E.w v p).cost ≤ κ) → (E.m v).Reads (full E.r₀ E.r₁ E.c₀ E.c₁) (M v) κ →
  (E.dw v s).Good (full E.o E.o E.r₀ E.r₁) (fun _ p => b s p - b v p) κ (φ * k) (κ * (Pa + k)) → Masks (full E.o E.o E.r₀ E.r₁) k (fun _ p => b s p - b v p) →
  (E.dm v s).Good (full E.r₀ E.r₁ E.c₀ E.c₁) (fun p j => M s p j - M v p j) κ (φ * k) (κ * (Pa + k)) → Path (full E.r₀ E.r₁ E.c₀ E.c₁) k (M v) (M s) →
  Top (full E.r₀ E.r₁ E.c₀ E.c₁) (b v) (M v) G → Top (full E.r₀ E.r₁ E.c₀ E.c₁) (b s) (M s) G' → let r := E.fromT v s
    Runs (fun j => G' j - G j) E.c₀ E.c₁ r.val ∧ r.val.length ≤ 4 * k + 1 ∧ r.cost ≤ P.unit n κ * (κ + 1) * (φ + 1) * (Pa + k)

def fromGood : {P // FromGood P} := by
  obtain ⟨P₁, h₁⟩ := runsGood
  obtain ⟨P₂, h₂⟩ := lineGood
  obtain ⟨P₃, h₃⟩ := edgeTreeGood
  obtain ⟨P₄, h₄⟩ := vecGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => 2 * P₁.unit n κ + 5 * P₁.unit n (P₂.unit n (κ + P₃.unit n κ) + κ + 3 * P₄.unit n 0 + 1) + 8 * P₄.unit n 0 + 5 + P₂.unit n (κ + P₃.unit n κ) := by cheap
  refine ⟨P, fun n κ φ Pa k v s E b M G G' hX pa ⟨htree, htc⟩ hw hm hdw hmw hdm hpath hG hG' => ?_⟩
  have hP := hP n κ
  beta_reduce at hP
  obtain ⟨xr, xc, xd⟩ := hX
  dsimp only at xr xc xd
  -- the runs of the weight change
  obtain ⟨ws, w1, w2⟩ := row_ws hmw
  have X₁ : (⟨E.o, E.o, E.r₀, E.r₁, E.d⟩ : Axes).Good n := ⟨⟨le_rfl, by dsimp only; omega, by dsimp only; rw [sub_self]; positivity⟩, xr, xd⟩
  have z : ∀ N : Mat, weighted (fun _ => 0) N = N := fun N => by funext p j; simp [weighted]
  have T : ∀ g : ℤ → ℤ, Top (full E.o E.o E.r₀ E.r₁) (fun _ => 0) (fun _ p => g p) g := fun g =>
    ⟨fun p j _ => by simp, fun j hj => ⟨E.o, feas_full.2 ⟨⟨le_rfl, le_rfl⟩, col_full.1 hj⟩, by simp⟩⟩
  obtain ⟨g1, g2, g3⟩ := h₁ ℤ n κ (φ * k) (κ * (Pa + k)) k ⟨E.o, E.o, E.r₀, E.r₁, E.d⟩ (oneRow E.o) (E.dw v s) (fun s w => w E.o = s) (fun _ _ => 0) (fun _ p => total ws p) (fun _ => 0) (fun _ => 0) (fun _ => 0) (total ws) 0
    X₁ (oneRow_good _ _ _ _) rfl (T fun _ => 0) (T (total ws)) (hdw.congr fun p j f => by
      have f := feas_full.1 f
      have := w2 j f.2.1 f.2.2
      simp only [change]; omega) (by rw [z, z, ← w1]; exact row_path _ _ _ ws)
  -- the stripes
  have ev : E.fromT v s = (do
    let g ← runsT (oneRow E.o) (E.dw v s) ⟨E.o, E.o, E.r₀, E.r₁, E.d⟩ 0
    let W₀ ← Stripe.zeroT E.r₀ E.r₁
    let W ← W₀.addAllT 1 g
    let st ← lineStart E.r₀ E.r₁
    let T ← E.tree v
    runsT (lineSolver (edgePick E.r₀ E.r₁ E.c₀ E.c₁ (E.w v) (E.m v) T) ⟨0, 0, E.r₀, E.r₁, E.c₀, E.c₁, E.d⟩ (fun _ p => E.w v p) (E.m v) .nil 0 E.r₀ E.r₁ E.c₀ E.c₁)
      ((E.dm v s).plusRows W) ⟨E.r₀, E.r₁, E.c₀, E.c₁, E.d⟩ st) := rfl
  dsimp only
  rw [ev]
  simp only [val_bind, cost_bind]
  generalize runsT (oneRow E.o) (E.dw v s) ⟨E.o, E.o, E.r₀, E.r₁, E.d⟩ 0 = g at g1 g2 g3 ⊢
  obtain ⟨a1, a2⟩ := zeroT_spec h₄ xr.1 xr.2.1
  obtain ⟨b1, b2⟩ := addAll_spec h₄ xr.1 xr.2.1 1 g.val _ _ a1
  generalize (Stripe.zeroT E.r₀ E.r₁).val.addAllT 1 g.val = W at b1 b2 ⊢
  have wv : ∀ p, E.r₀ ≤ p → p ≤ E.r₁ → (fun i => 0 + rSumOf 1 g.val i) p = total ws p := fun p p1 p2 => by
    have := (sumOf_splits 1 g1.1).1 p p1 p2
    dsimp only at this ⊢
    rw [this]; ring
  have wvary : vary (fun i => 0 + rSumOf 1 g.val i) E.r₀ E.r₁ ≤ 2 * k := by rw [vary_congr wv, ← w1]; exact vary_total _ _ ws
  have Q := (plusRows_good h₄ hdm (fun p hp => row_full.1 hp) xr.2.1 b1).congr (D' := change (b v) (fun p => b v p + total ws p) (M v) (M s)) fun p j f => by
    have f := feas_full.1 f
    have := wv p f.1.1 f.1.2
    dsimp only at this ⊢
    simp only [change]; rw [this]; ring
  -- the old optimizer
  have X₂ : (⟨0, 0, E.r₀, E.r₁, E.c₀, E.c₁, E.d⟩ : Slab).Good n := ⟨⟨le_rfl, by dsimp only; omega⟩, xr, ⟨xc.1, xc.2.1⟩, xd⟩
  have pick := (h₃ n κ E.r₀ E.r₁ E.c₀ E.c₁ (E.w v) (E.m v) (b v) (M v) xr.1 xr.2.1 xc.1 xc.2.1 hpath.rising.1 hw hm).1 0 E.d
  rw [← htree] at pick
  obtain ⟨I, i1, i2, i3⟩ := h₂ n (κ + P₃.unit n κ) ⟨0, 0, E.r₀, E.r₁, E.c₀, E.c₁, E.d⟩ (edgePick E.r₀ E.r₁ E.c₀ E.c₁ (E.w v) (E.m v) (E.tree v).val) (fun _ => b v) (M v) (fun _ => b v) (M v) (fun _ p => E.w v p) (E.m v) .nil X₂
    (pick.mono (by omega)) (one_rising _ _ _ _) hpath.rising.1 (by exact fun u v _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩) (one_rising _ _ _ _) hpath.rising.1
    (fun i p f => by have f := feas_full.1 f; exact ⟨(hw p f.2.1 f.2.2).1, (hw p f.2.1 f.2.2).2.trans (by omega)⟩) (hm.mono (by omega)) 0 E.r₀ E.r₁ E.c₀ E.c₁ ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, xc.1⟩, le_rfl, xr.1, le_rfl⟩ le_rfl xc.1 le_rfl
  have G2 : Top (full E.r₀ E.r₁ E.c₀ E.c₁) (fun p => b v p + total ws p) (M s) G' := by
    have e : ∀ p j, (full E.r₀ E.r₁ E.c₀ E.c₁).Feas p j → b v p + total ws p = b s p := fun p j f => by have f := (feas_full.1 f).1; have := w2 p f.1 f.2; omega
    exact ⟨fun p j f => by beta_reduce; rw [e p j f]; exact hG'.le p j f, fun j hj => by obtain ⟨p, f, h⟩ := hG'.hit j hj; exact ⟨p, f, by beta_reduce; rw [e p j f]; exact h⟩⟩
  set κ₂ := P₂.unit n (κ + P₃.unit n κ) + κ + 3 * P₄.unit n 0 + 1 with eκ
  obtain ⟨r1, r2, r3⟩ := h₁ _ n κ₂ (φ * k + 2 * k) (κ * (Pa + k)) (k + k) ⟨E.r₀, E.r₁, E.c₀, E.c₁, E.d⟩ _ ((E.dm v s).plusRows W.val) I (M v) (M s) (b v) (fun p => b v p + total ws p) G G' (lineStart E.r₀ E.r₁).val
    ⟨xr, xc, xd⟩ (i1.mono (by omega)) i2 hG G2 (Q.mono (by omega) (by omega)) (by have := weighted_path hpath (b v) ws; rwa [w1] at this)
  refine ⟨r1, by omega, ?_⟩
  -- the price
  set U₁ := P₁.unit n κ
  set U₂ := P₁.unit n κ₂
  set V := P₄.unit n 0
  set L := P₂.unit n (κ + P₃.unit n κ)
  set q := (κ + 1) * (φ + 1) * (Pa + k)
  have q1 : Pa + k ≤ q := Nat.le_mul_of_pos_left _ (by positivity)
  have q2 : (φ + 1) * (Pa + k) ≤ q := by rw [show q = (κ + 1) * ((φ + 1) * (Pa + k)) from Nat.mul_assoc _ _ _]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have q3 : κ * (Pa + k) + (Pa + k) ≤ q := by
    rw [show q = (κ + 1) * (Pa + k) * (φ + 1) by ring, show κ * (Pa + k) + (Pa + k) = (κ + 1) * (Pa + k) by ring]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have q4 : φ * k ≤ (φ + 1) * (Pa + k) := Nat.mul_le_mul (by omega) (by omega)
  have q5 : k + φ * k + κ * (Pa + k) + 1 ≤ 2 * q := by
    have : k + φ * k = (φ + 1) * k := by ring
    have : (φ + 1) * k ≤ (φ + 1) * (Pa + k) := Nat.mul_le_mul_left _ (by omega)
    omega
  have q6 : k + k + (φ * k + 2 * k) + κ * (Pa + k) + 1 ≤ 5 * q := by omega
  have t1 : g.cost ≤ U₁ * (2 * q) := g3.trans (Nat.mul_le_mul_left _ q5)
  have t2 := r3.trans (Nat.mul_le_mul_left _ q6)
  have t3 : W.cost ≤ (2 * V + 1) * (3 * q) + q := b2.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega))
  have t4 : 2 * V * 1 ≤ 2 * V * q := Nat.mul_le_mul_left _ (by omega)
  have t5 : L * 1 ≤ L * q := Nat.mul_le_mul_left _ (by omega)
  have t9 : κ ≤ q := (Nat.le_mul_of_pos_right κ (by omega : 0 < Pa + k)).trans (by omega)
  have t6 := Nat.mul_le_mul_right q hP
  have t7 : (2 * U₁ + 5 * U₂ + 8 * V + 5 + L) * q = U₁ * (2 * q) + U₂ * (5 * q) + ((2 * V + 1) * (3 * q) + q) + 2 * V * q + L * q + q := by ring
  have t8 : P.unit n κ * (κ + 1) * (φ + 1) * (Pa + k) = P.unit n κ * q := by simp only [q]; ring
  rw [t8]
  omega

end RangeLIS.Curve
