import RangeLIS.Short.OldRowWorld
import RangeLIS.Short.OldRowSums

/-!
# Old rows (lem:old-row), part 7: entering case 2, and handing over

**Paper (short proof):** `lem:old-row`, *Entering case 2* and *Handing over*.
-/

set_option autoImplicit false

namespace RangeLIS.Short.OldRow

open RangeLIS.Steps
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Curve (Solver Piece full vary repeatT)
open RangeLIS.Curve.High (osc First Best osc_le_vary vary_mono)

variable {τ : Type} {E : Old τ} {A : Array Req} {T : Data} {s q : ℕ → ℤ} {c0 c1 i0 i1 : ℤ} {F S : Mat} {I : ℤ → τ → (ℤ → ℤ) → Prop} {κ L : ℕ}

/-- The solved request at a place, and nothing at the places of the missing neighbours. -/
def sepAt (A : Array Req) (T : Data) (s q : ℕ → ℤ) (a : ℕ) : Option Sep := if 1 ≤ a ∧ a ≤ T.len then some ⟨(rq A a).i, (rq A a).z, s a, q a⟩ else none

/-- What holds for a block: case 1, or a version with (eq:guard) and a bound `φ` for the potential. -/
def StateOk (A : Array Req) (T : Data) (s q : ℕ → ℤ) (S : Mat) (I : ℤ → τ → (ℤ → ℤ) → Prop) (a b : ℕ) (k : Option (Kept τ)) (φ : ℕ) : Prop :=
  match k with
  | none => Meets s q a b
  | some k => KeptOk A T s S I a b k φ

/-- `osc_j(P)` is a part of what a block pays, in both cases. -/
theorem wt_ge {a b : ℕ} : vary (T.D ((a + b) / 2)) (s a) (s b) ≤ wt T s q a b := by
  unfold wt
  split_ifs
  · have := vary_mono (f := T.D ((a + b) / 2)) (show uL s q a ≤ s a by unfold uL; omega) (show s b ≤ uR s q b by unfold uR; omega)
    omega
  · exact le_rfl

section
variable (W : World E A T s q c0 c1 i0 i1 F S I κ L)
include W

theorem World.sep_l {a : ℕ} (h : a ≤ T.len) : (sepAt A T s q a).elim T.r0 Sep.s = s a := by
  unfold sepAt
  split_ifs
  · rfl
  · rw [show a = 0 by omega, W.ok.left.1]; rfl

theorem World.sep_r {b : ℕ} (h : 1 ≤ b) (h' : b ≤ T.len + 1) : (sepAt A T s q b).elim T.r1 Sep.s = s b := by
  unfold sepAt
  split_ifs
  · rfl
  · rw [show b = T.len + 1 by omega, W.ok.right.1]; rfl

/-- *Entering case 2* at the row of `B`, whose old winner lies outside. -/
theorem World.enterAt_spec {f : Bool} {a b : ℕ} (o : 1 ≤ a) (l : a < b) (tp : b ≤ T.len) (d : if f then q b < s a else s b < q a) {u v : ℤ} (u1 : u ≤ s a) (u2 : u ≤ q a) (v1 : s b ≤ v) (v2 : q b ≤ v) :
    let B := farJ f a b
    let r := enterAt E T.r0 T.r1 f ⟨(rq A B).i, (rq A B).z, s B, q B⟩ (s a) (s b)
    KeptOk A T s S I a b r.val (vary (T.D a) u v + vary (T.D b) u v) ∧ r.cost ≤ 7 * κ + 2 + 2 * ((1 + (vary (T.D a) u v + vary (T.D b) u v)) * (κ + 1)) := by
  have ms := W.ok.s_mono l.le (by omega)
  obtain ⟨Sd, k0, k1, kp⟩ := W.ok.enter o l tp d u1 u2 v1 v2
  have oa := osc_le_vary (f := T.D a) (lo := u) (hi := v) (by omega)
  have ob := osc_le_vary (f := T.D b) (lo := u) (hi := v) (by omega)
  generalize farJ f a b = B at Sd k0 k1 kp
  have ⟨_, _, _, b1, b2, _⟩ := Sd
  obtain ⟨a', b', d', -⟩ := W.req B b1 b2
  have O := W.good.live _ a'.1 a'.2
  obtain ⟨g1, g2⟩ := W.good.start _ a'.1 a'.2
  have ra := W.ok.s_rows (j := a) (by omega)
  have rb := W.ok.s_rows (j := b) (by omega)
  have old := W.ok.old B b1 b2
  have rq' := First.row old
  obtain ⟨m1, m2⟩ := W.at_spec b1 b2 rq'.1 rq'.2
  obtain ⟨x1, x2⟩ := W.at_spec b1 b2 ra.1 ra.2
  obtain ⟨y1, y2⟩ := W.at_spec b1 b2 rb.1 rb.2
  obtain ⟨w1, e1, e2, e3⟩ := lower_spec O T.r0 (s a - 1) (1 + T.H B (q B) - T.H B (s a)).toNat g1
  obtain ⟨w2, h1, h2, h3⟩ := lower_spec O (s b + 1) T.r1 (1 + T.H B (q B) - T.H B (s b)).toNat e1
  have n1 : (1 + T.H B (q B) - T.H B (s a)).toNat * (κ + 1) ≤ (1 + (vary (T.D a) u v + vary (T.D b) u v)) * (κ + 1) := Nat.mul_le_mul_right _ (by omega)
  have n2 : (1 + T.H B (q B) - T.H B (s b)).toNat * (κ + 1) ≤ (1 + (vary (T.D a) u v + vary (T.D b) u v)) * (κ + 1) := Nat.mul_le_mul_right _ (by omega)
  have ta := First.top old ra.1 ra.2
  have tb := First.top old rb.1 rb.2
  simp only [enterAt, val_bind, cost_bind, val_pure, cost_pure, m1, x1, y1]
  refine ⟨⟨B, Sd, ⟨rfl, rfl⟩, by push_cast; omega, w2, h1, 0, fun p p1 p2 => ?_, fun p p1 p2 => ?_, fun p p1 p2 => ?_⟩, by omega⟩
  · rw [h2, e2, d' p, if_neg (by omega), if_neg (by omega)]; ring
  · have := First.top old p1 (by omega)
    have e := d' p
    rw [h2, e2, if_pos (by omega), if_neg (by omega)]; dsimp only; omega
  · have := First.top old (y := p) (by omega) p2
    have e := d' p
    rw [h2, e2, if_neg (by omega), if_pos (by omega)]; dsimp only; omega

/-- A new block below a block in case 1. -/
theorem World.enter_spec {a b : ℕ} (l : a < b) (tp : b ≤ T.len + 1) {u v : ℤ} (u1 : u ≤ s a) (u2 : u ≤ q a) (v1 : s b ≤ v) (v2 : q b ≤ v) :
    let r := enter E T.r0 T.r1 (sepAt A T s q a) (sepAt A T s q b)
    StateOk A T s q S I a b r.val (vary (T.D a) u v + vary (T.D b) u v) ∧ r.cost ≤ 7 * κ + 2 + 2 * ((1 + (vary (T.D a) u v + vary (T.D b) u v)) * (κ + 1)) := by
  have sa := W.ok.s_rows (j := a) (by omega)
  have sb := W.ok.s_rows (j := b) (by omega)
  have qa := W.ok.q_rows (j := a) (by omega)
  have qb := W.ok.q_rows (j := b) (by omega)
  by_cases ha : 1 ≤ a
  · by_cases hb : b ≤ T.len
    · rw [sepAt, if_pos ⟨ha, by omega⟩, sepAt, if_pos ⟨by omega, hb⟩]
      simp only [enter]
      split_ifs with k1 k2
      · simp only [val_bind, cost_bind, val_pure, cost_pure, Nat.add_zero]
        exact W.enterAt_spec (f := true) ha l hb k1 u1 u2 v1 v2
      · simp only [val_bind, cost_bind, val_pure, cost_pure, Nat.add_zero]
        exact W.enterAt_spec (f := false) ha l hb k2 u1 u2 v1 v2
      · exact ⟨⟨not_lt.1 k2, not_lt.1 k1⟩, Nat.zero_le _⟩
    · have e : enter E T.r0 T.r1 (sepAt A T s q a) (sepAt A T s q b) = pure none := by
        rw [show sepAt A T s q b = none by rw [sepAt, if_neg (by omega)]]
        cases sepAt A T s q a <;> rfl
      obtain rfl : b = T.len + 1 := by omega
      rw [e]
      refine ⟨⟨?_, ?_⟩, Nat.zero_le _⟩
      · rw [W.ok.right.1]; exact qa.2
      · rw [W.ok.right.2.1]; exact sa.2
  · have e : enter E T.r0 T.r1 (sepAt A T s q a) (sepAt A T s q b) = pure none := by
      rw [show sepAt A T s q a = none by rw [sepAt, if_neg (by omega)]]; rfl
    obtain rfl : a = 0 := by omega
    rw [e]
    refine ⟨⟨?_, ?_⟩, Nat.zero_le _⟩
    · rw [W.ok.left.2.1]; exact sb.1
    · rw [W.ok.left.1]; exact qb.1

/-- *Handing over*: (eq:guard) and (eq:potential-sum) for the two halves. -/
theorem World.hand_spec {k : Kept τ} {a b j φ : ℕ} (hk : KeptOk A T s S I a b k φ) (h1 : a < j) (h2 : j < b) :
    let r := hand E T.r0 T.r1 k (s j)
    ∃ φ₁ φ₂, KeptOk A T s S I a j r.val.1 φ₁ ∧ KeptOk A T s S I j b r.val.2 φ₂ ∧ φ₁ + φ₂ ≤ φ + vary (T.D j) (s a) (s b) ∧
      r.cost ≤ 5 * κ + 2 + 2 * ((1 + (φ + vary (T.D j) (s a) (s b))) * (κ + 1)) := by
  obtain ⟨B, Sd, ⟨ei, ez⟩, hp, w, i0', c, y1, y2, y3⟩ := hk
  have ⟨o, l, tp, b1, b2, sd⟩ := Sd
  have ra := W.ok.s_rows (j := a) (by omega)
  have rb := W.ok.s_rows (j := b) (by omega)
  have rj := W.ok.s_rows (j := j) (by omega)
  have m1 := W.ok.s_mono h1.le (by omega)
  have m2 := W.ok.s_mono h2.le (by omega)
  obtain ⟨a', b', d', -⟩ := W.req B b1 b2
  rw [← ei] at a'
  rw [← ez] at b'
  have O := W.good.live _ a'.1 a'.2
  obtain ⟨f1, f2⟩ := ask_first O W.ok.rows i0' b'.1 b'.2
  have hn : ∀ x, First T.r0 T.r1 (fun p => w p + S p k.z) x → (s a ≤ x ∧ x ≤ s b) := fun x hx => by
    have r := First.row hx
    have t1 := First.top hx ra.1 ra.2
    have t2 := First.top hx rb.1 rb.2
    have := y1 (s a) le_rfl (m1.trans m2)
    have := y1 (s b) (m1.trans m2) le_rfl
    constructor <;> by_contra k
    · have := y2 x r.1 (by omega); omega
    · have := y3 x (by omega) r.2; omega
  set x := ((E.live k.i).ask k.ver k.z).val.2.1 with hx
  have X := hn x f1
  have r := First.row f1
  obtain ⟨u1, u2⟩ := W.at_spec b1 b2 r.1 r.2
  obtain ⟨v1, v2⟩ := W.at_spec b1 b2 rj.1 rj.2
  rw [← ei, ← ez] at u1 u2 v1 v2
  have le := W.ok.hand_le Sd h1 h2 X.1 X.2
  have ov := osc_le_vary (f := T.D j) (m1.trans m2)
  have ps := W.ok.pot_sum Sd h1 h2
  have S1 : Side T k.fwd B a j := ⟨o, h1, by omega, b1, b2, by split_ifs at sd ⊢ <;> omega⟩
  have S2 : Side T k.fwd B j b := ⟨by omega, h2, tp, b1, b2, by split_ifs at sd ⊢ <;> omega⟩
  have p1 := W.ok.pot_nonneg S1
  have p2 := W.ok.pot_nonneg S2
  obtain ⟨w1, e1, e2, e3⟩ := lower_spec O (s j + 1) T.r1 (1 + T.H B x - T.H B (s j)).toNat i0'
  obtain ⟨w2, g1, g2, g3⟩ := lower_spec O T.r0 (s j - 1) (1 + T.H B x - T.H B (s j)).toNat i0'
  have n1 : (1 + T.H B x - T.H B (s j)).toNat * (κ + 1) ≤ (1 + (φ + vary (T.D j) (s a) (s b))) * (κ + 1) := Nat.mul_le_mul_right _ (by omega)
  have ex := y1 x X.1 X.2
  have top : ∀ p, T.r0 ≤ p → p ≤ T.r1 → w p + S p k.z ≤ T.H B x + c := fun p p1 p2 => (First.top f1 p1 p2).trans ex.le
  simp only [hand, val_bind, cost_bind, val_pure, cost_pure, ← hx, u1, v1]
  refine ⟨(pot T s k.fwd B a j).toNat, (pot T s k.fwd B j b).toNat, ⟨B, S1, ⟨ei, ez⟩, by dsimp only; omega, w1, e1, c, fun p q1 q2 => ?_, fun p q1 q2 => ?_, fun p q1 q2 => ?_⟩,
    ⟨B, S2, ⟨ei, ez⟩, by dsimp only; omega, w2, g1, c, fun p q1 q2 => ?_, fun p q1 q2 => ?_, fun p q1 q2 => ?_⟩, by omega, by omega⟩
  · rw [e2, if_neg (by omega)]; have := y1 p q1 (by omega); dsimp only; omega
  · rw [e2, if_neg (by omega)]; have := y2 p q1 q2; dsimp only; omega
  · rw [e2, if_pos (by omega)]; have := top p (by omega) q2; dsimp only; omega
  · rw [g2, if_neg (by omega)]; have := y1 p (by omega) q2; dsimp only; omega
  · rw [g2, if_pos (by omega)]; have := top p q1 (by omega); dsimp only; omega
  · rw [g2, if_neg (by omega)]; have := y3 p q1 q2; dsimp only; omega

/-- **The two halves of a block**: their potentials together are at most the old one plus what the block pays. -/
theorem World.halves_spec {k : Option (Kept τ)} {a b φ : ℕ} (hk : StateOk A T s q S I a b k φ) (h : a + 1 < b) (hb : b ≤ T.len + 1) :
    let j := (a + b) / 2
    let r := halves2 E T.r0 T.r1 (sepAt A T s q a) (sepAt A T s q b) ⟨(rq A j).i, (rq A j).z, s j, q j⟩ k
    ∃ φ₁ φ₂, StateOk A T s q S I a j r.val.1 φ₁ ∧ StateOk A T s q S I j b r.val.2 φ₂ ∧ φ₁ + φ₂ ≤ φ + wt T s q a b ∧ r.cost ≤ 14 * κ + 4 + 4 * ((1 + (φ + wt T s q a b)) * (κ + 1)) := by
  have h1 : a < (a + b) / 2 := by omega
  have h2 : (a + b) / 2 < b := by omega
  have w := wt_ge (T := T) (s := s) (q := q) (a := a) (b := b)
  have em : sepAt A T s q ((a + b) / 2) = some ⟨(rq A ((a + b) / 2)).i, (rq A ((a + b) / 2)).z, s ((a + b) / 2), q ((a + b) / 2)⟩ := by rw [sepAt, if_pos (by omega)]
  have hw : k = none → wt T s q a b = vary (T.D a) (uL s q a) (uR s q b) + 2 * vary (T.D ((a + b) / 2)) (uL s q a) (uR s q b) + vary (T.D b) (uL s q a) (uR s q b) := fun e => by
    subst e; unfold wt; exact if_pos hk
  generalize (a + b) / 2 = j at h1 h2 em w hw ⊢
  rcases k with - | k
  · have hw := hw rfl
    have m1 := W.ok.s_mono h1.le (by omega)
    have m2 := W.ok.s_mono h2.le (by omega)
    have m3 := W.ok.q_mono h1.le (by omega)
    have m4 := W.ok.q_mono h2.le (by omega)
    have x := W.enter_spec h1 (by omega) (u := uL s q a) (v := uR s q b) (by unfold uL; omega) (by unfold uL; omega) (by unfold uR; omega) (by unfold uR; omega)
    have y := W.enter_spec h2 hb (u := uL s q a) (v := uR s q b) (by unfold uL; omega) (by unfold uL; omega) (by unfold uR; omega) (by unfold uR; omega)
    rw [em] at x y
    refine ⟨_, _, x.1, y.1, by omega, ?_⟩
    have n1 := Nat.mul_le_mul_right (κ + 1) (show 1 + (vary (T.D a) (uL s q a) (uR s q b) + vary (T.D j) (uL s q a) (uR s q b)) ≤ 1 + (φ + wt T s q a b) by omega)
    have n2 := Nat.mul_le_mul_right (κ + 1) (show 1 + (vary (T.D j) (uL s q a) (uR s q b) + vary (T.D b) (uL s q a) (uR s q b)) ≤ 1 + (φ + wt T s q a b) by omega)
    have x2 := x.2
    have y2 := y.2
    simp only [halves2, val_bind, cost_bind, val_pure, cost_pure]
    omega
  · obtain ⟨φ₁, φ₂, x1, x2, x3, x4⟩ := W.hand_spec hk h1 h2
    refine ⟨φ₁, φ₂, x1, x2, by omega, ?_⟩
    have m : (1 + (φ + vary (T.D j) (s a) (s b))) * (κ + 1) ≤ (1 + (φ + wt T s q a b)) * (κ + 1) := Nat.mul_le_mul_right _ (by omega)
    simp only [halves2, val_bind, cost_bind, val_pure, cost_pure]
    omega

end

end RangeLIS.Short.OldRow
