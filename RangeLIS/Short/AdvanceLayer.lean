import RangeLIS.Short.AdvanceRec
import RangeLIS.Short.AdvanceMove

/-!
# Short proof: one name in one term moves

**Paper:** `lem:advance`: "In a high term it renews the first live maximum of each layer and returns `Δw_i` by runs … With this change of the weights … it renews the second one."

| text | here |
|---|---|
| the scores change now (a marked term), or have changed | `ModeOk`: reader, screen and path that belong to `Side.mode` |
| the first maximum, then the second one | `layer_move` |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open RangeLIS.Curve.Low (Near)
open RangeLIS.BelowHalf.Meet (Mat Shape Rising Top)
open RangeLIS.BelowHalf.Store (Splits)
open Pass (mx le_mx mx_le exists_lbest)
open DynLIS.CubeOuter (Price lg)

/-- A reader of the old scores and a screen of their change. -/
structure ModeOk (m : Entry × Screen) (S : Shape) (A A' : Mat) (k κ φ ρ : ℕ) : Prop where
  read : m.1.Reads S A κ
  screen : m.2.Good S (fun p z => A' p z - A p z) κ φ ρ
  path : Near S k A A'

/-- The marked terms: the scores change now. -/
theorem mode_now {s : Side} {r₀ r₁ c₀ c₁ : ℤ} {A B : Mat} {k ω κ φ ρ : ℕ} {fin : Prop} (h : s.Good (full r₀ r₁ c₀ c₁) A B k ω κ φ ρ fin) (l : ω ≤ κ) : ModeOk (s.mode false) (full r₀ r₁ c₀ c₁) A B k κ φ ρ :=
  ⟨h.old.mono l, h.diff, h.path⟩

/-- Later the scores stay. -/
theorem mode_after {s : Side} {r₀ r₁ c₀ c₁ : ℤ} {A B : Mat} {k ω κ κ' φ ρ : ℕ} (h : s.Good (full r₀ r₁ c₀ c₁) A B k ω κ φ ρ True) (l : ω ≤ κ') (l1 : 1 ≤ κ') : ModeOk (s.mode true) (full r₀ r₁ c₀ c₁) B B 0 κ' 0 0 :=
  ⟨(h.new trivial).mono l, zero_good (fun _ _ => by simp) l1, ⟨B, .refl h.rising.2, fun _ _ _ => rfl⟩⟩

/-- `mx` is the maximum of the live maximum. -/
theorem top_mx {r0 r1 c0 c1 : ℤ} (h : r0 ≤ r1) (w : ℤ → ℤ) (S : Mat) : Top (full r0 r1 c0 c1) w S fun p => mx r0 r1 fun x => w x + S x p where
  le x p f := le_mx (fun x => w x + S x p) (feas_full.1 f).1.1 (feas_full.1 f).1.2
  hit p hp := by
    obtain ⟨x, hx⟩ := exists_lbest h fun x => w x + S x p
    exact ⟨x, feas_full.2 ⟨hx.1, col_full.1 hp⟩, hx.mx.symm⟩

/-- The change of the maximum. -/
def gainOf (r0 r1 : ℤ) (w : ℤ → ℤ) (S S' : Mat) (ws : List (Bool × ℤ × ℤ)) (z : ℤ) : ℤ := (mx r0 r1 fun x => (w x + total ws x) + S' x z) - mx r0 r1 fun x => w x + S x z

/-- **One cell**: lem:renew with a path to a matrix with the same entries. -/
theorem cel_move : ∃ P : Price, ∀ (n κ a φ ρ k : ℕ) (K : Cel) (r0 r1 c0 c1 i i₁ : ℤ) (w : ℤ → ℤ) (S S' : Mat) (m : Entry × Screen) (ws : List (Bool × ℤ × ℤ)),
    K.Fits n κ a r0 r1 c0 c1 i₁ → K.i₀ ≤ i → i ≤ i₁ → K.At κ a r0 r1 c0 c1 i w S → ModeOk m (full r0 r1 c0 c1) S S' k κ φ ρ →
    let r := K.renewT i m.1 m.2 ws
    r.val.1.Fits n κ (a + (k + ws.length + 1)) r0 r1 c0 c1 i₁ ∧ r.val.1.i₀ = K.i₀ ∧ r.val.1.At κ (a + (k + ws.length + 1)) r0 r1 c0 c1 i (fun p => w p + total ws p) S' ∧
      (∀ κ' a' q0 q1 d0 d1 j v T, K.i₀ ≤ j → j ≤ i₁ → j ≠ i → K.At κ' a' q0 q1 d0 d1 j v T → r.val.1.At κ' a' q0 q1 d0 d1 j v T) ∧
      (Splits (gainOf r0 r1 w S S' ws) c1 c0 r.val.2 ∧ (∀ z, c0 ≤ z → z ≤ c1 → (gainOf r0 r1 w S S' ws z).natAbs ≤ k + ws.length) ∧ vary (gainOf r0 r1 w S S' ws) c0 c1 ≤ 2 * (k + ws.length)) ∧
      r.val.2.length ≤ 2 * (k + ws.length) + 1 ∧ r.cost ≤ P.unit n κ * (k + ws.length + φ + ρ + 1) := by
  obtain ⟨P, h⟩ := renew_spec
  refine ⟨P, fun n κ a φ ρ k K r0 r1 c0 c1 i i₁ w S S' m ws fit i0 i1 hK hm => ?_⟩
  obtain ⟨N, p, e⟩ := hm.path
  have key := h n κ a φ ρ k K r0 r1 c0 c1 i i₁ w S N m.1 m.2 ws fit i0 i1 hK hm.read p (hm.screen.congr fun x z f => by beta_reduce; rw [e x z f])
  dsimp only at key ⊢
  generalize K.renewT i m.1 m.2 ws = r at key ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := key
  have ec : ∀ z, c0 ≤ z → z ≤ c1 → (mx r0 r1 fun x => (w x + total ws x) + S' x z) = mx r0 r1 fun x => (w x + total ws x) + N x z := fun z z1 z2 =>
    Pass.mx_congr fit.rows.1 fun x x1 x2 => by rw [e x z (feas_full.2 ⟨⟨x1, x2⟩, z1, z2⟩)]
  have t := top_mx (c0 := c0) (c1 := c1) fit.rows.1 w S
  have t' := top_mx (c0 := c0) (c1 := c1) fit.rows.1 (fun x => w x + total ws x) N
  have wp := weighted_path p w ws
  refine ⟨a1, a2.1, a3.congr (fun _ _ _ => rfl) fun x z f => (e x z f).symm, a4, ⟨?_, fun z z1 z2 => ?_, ?_⟩, a6, a7⟩
  · exact splits_congr (fun z z1 z2 => by unfold gainOf; rw [ec z z1 z2]) (a5 _ _ t t').1
  · unfold gainOf; rw [ec z z1 z2]; exact top_close wp t t' ⟨z1, z2⟩
  · rw [vary_congr fun z z1 z2 => show gainOf r0 r1 w S S' ws z = _ by unfold gainOf; rw [ec z z1 z2]]
    exact top_vary fit.rows.1 fit.cols.1 wp t t'

/-- **One layer.** -/
theorem layer_move : ∃ P : Price, ∀ (n κ a φ ρ k : ℕ) (b : Bool) (R : LRec) (t : Pass.Term) (l : LayerView) (i i₀ i₁ : ℤ) (N : ℤ → ℤ) (A A' C C' : Mat) (ws : List (Bool × ℤ × ℤ)), 1 ≤ l.ps.size →
    R.Fits n κ a t l.W i₀ i₁ → i₀ ≤ i → i ≤ i₁ → R.At κ a t l.W i N A C → ModeOk (l.fst.mode b) (full t.X₀ t.X₁ 1 l.W) A A' k κ φ ρ → ModeOk (l.snd.mode b) (full 1 l.W t.C₀ t.C₁) C C' k κ φ ρ →
    let r := moveLayerT b i ws l R
    r.val.Fits n κ (a + 4 * (k + ws.length + 1)) t l.W i₀ i₁ ∧ r.val.At κ (a + 4 * (k + ws.length + 1)) t l.W i (fun x => N x + total ws x) A' C' ∧ (∀ a' j N' A₁ C₁, i₀ ≤ j → j ≤ i₁ → j ≠ i → R.At κ a' t l.W j N' A₁ C₁ → r.val.At κ a' t l.W j N' A₁ C₁) ∧
      (r.val.lo = R.lo ∧ r.val.hi = R.hi) ∧ r.cost ≤ P.unit n κ * (k + ws.length + φ + ρ + 1) := by
  obtain ⟨P₁, h⟩ := cel_move
  obtain ⟨P, hP⟩ : DynLIS.CubeBlock.K3.Cheap fun n κ => 5 * P₁.unit n κ + 10 := by cheap
  refine ⟨P, fun n κ a φ ρ k b R t l i i₀ i₁ N A A' C C' ws w1 fit i0 i1 hR hA hC => ?_⟩
  have pr := hP n κ
  beta_reduce at pr
  intro r
  have q : r = moveLayerT b i ws l R := rfl
  unfold moveLayerT at q; rw [if_neg (by omega)] at q
  clear_value r
  have key := h n κ a φ ρ k R.one t.X₀ t.X₁ 1 l.W i i₁ N A A' (l.fst.mode b) ws fit.one.1 (by rw [fit.one.2]; exact i0) i1 hR.1 hA
  dsimp only at key
  generalize R.one.renewT i (l.fst.mode b).1 (l.fst.mode b).2 ws = r₁ at key q
  obtain ⟨a1, a2, a3, a4, ⟨a5, a6, a7⟩, a8, a9⟩ := key
  have W1 : (1 : ℤ) ≤ l.W := by unfold LayerView.W; exact_mod_cast w1
  obtain ⟨u1, -, u3, u4⟩ := unitsT_spec r₁.val.2 1 0 a5
  have q : r = (r₁ >>= fun r => unitsT l.W 0 r.2 >>= fun us => R.two.renewT i (l.snd.mode b).1 (l.snd.mode b).2 us >>= fun r' => pure ⟨r.1, r'.1, R.lo, R.hi⟩) := q
  generalize eu : unitsT l.W 0 r₁.val.2 = us at u1 u3 u4
  have cl := climb_eq (u := 0) a5 W1
  have few : us.val.length ≤ 3 * (k + ws.length) := by
    rw [u3, cl]
    have := a6 1 le_rfl W1
    rw [sub_zero]; omega
  have key := h n κ a φ ρ k R.two 1 l.W t.C₀ t.C₁ i i₁ _ C C' (l.snd.mode b) us.val fit.two.1 (by rw [fit.two.2]; exact i0) i1 hR.2 hC
  dsimp only at key
  generalize e₂ : R.two.renewT i (l.snd.mode b).1 (l.snd.mode b).2 us.val = r₂ at key
  obtain ⟨b1, b2, b3, b4, -, -, b7⟩ := key
  have rv : r.val = ⟨r₁.val.1, r₂.val.1, R.lo, R.hi⟩ := by rw [q]; simp only [val_bind, val_pure, eu, e₂]
  have rc : r.cost = r₁.cost + (us.cost + r₂.cost) := by rw [q]; simp only [cost_bind, cost_pure, eu, e₂, add_zero]
  rw [rv, rc]
  have l1 : a + (k + ws.length + 1) ≤ a + 4 * (k + ws.length + 1) := by omega
  have l2 : a + (k + us.val.length + 1) ≤ a + 4 * (k + ws.length + 1) := by omega
  refine ⟨⟨⟨a1.later l1, a2.trans fit.one.2⟩, b1.later l2, b2.trans fit.two.2⟩, ⟨a3.later l1, (b3.later l2).congr (fun p p1 p2 => ?_) fun _ _ _ => rfl⟩, fun a' j N' A₁ C₁ j0 j1 ne hj => ⟨a4 _ _ _ _ _ _ _ _ _ (by rw [fit.one.2]; exact j0) j1 ne hj.1, b4 _ _ _ _ _ _ _ _ _ (by rw [fit.two.2]; exact j0) j1 ne hj.2⟩, ⟨rfl, rfl⟩, ?_⟩
  · beta_reduce; rw [u1 p p1 p2]; unfold gainOf; ring
  · have few2 : us.cost ≤ 7 * (k + ws.length) + 3 := by rw [u4, ← u3]; omega
    calc _ ≤ P₁.unit n κ * (k + ws.length + φ + ρ + 1) + ((7 * (k + ws.length) + 3) + P₁.unit n κ * (k + us.val.length + φ + ρ + 1)) := Nat.add_le_add a9 (Nat.add_le_add few2 b7)
      _ ≤ P₁.unit n κ * (k + ws.length + φ + ρ + 1) + (10 * (k + ws.length + φ + ρ + 1) + P₁.unit n κ * (4 * (k + ws.length + φ + ρ + 1))) :=
        Nat.add_le_add_left (Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))) _
      _ = (5 * P₁.unit n κ + 10) * (k + ws.length + φ + ρ + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ pr

end RangeLIS.Short
