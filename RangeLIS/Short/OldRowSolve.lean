import RangeLIS.Short.OldRowStep

/-!
# Old rows (lem:old-row), part 8: one request, and the halving

**Paper (short proof):** `lem:old-row`, *Sum*: "All trials and changes cost `≲ 1 + ℓ + ∑ ν_j + Θ`."

`solve_spec`: a block with the potential bound `φ` costs `C` times (its requests + `d φ` + `d` times what its blocks pay in all `d` depths).
-/

set_option autoImplicit false

namespace RangeLIS.Short.OldRow

open RangeLIS.Steps
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Curve (Solver Piece full vary splits_head cutHigh_splits cutHighT_spec)
open RangeLIS.Curve.High (osc First Best osc_le_vary vary_mono)

variable {τ : Type} {E : Old τ} {A : Array Req} {T : Data} {s q : ℕ → ℤ} {c0 c1 i0 i1 : ℤ} {F S : Mat} {I : ℤ → τ → (ℤ → ℤ) → Prop} {κ L : ℕ}

/-- What a request pays for itself: `1 + ν_j +` the variation of `D_j` on `I_j`. -/
def own (A : Array Req) (T : Data) (j : ℕ) : ℕ := 1 + (rq A j).runs.length + vary (T.D j) (T.lo j) (T.hi j)

/-- The factor, `≲ 1`. -/
def fac (κ L : ℕ) : ℕ := 70 * ((κ + 1) * (L + 1) ^ 2)

/-- The answer: the least best row, and the maximum. -/
def ans (T : Data) (s : ℕ → ℤ) (j : ℕ) : ℤ × ℤ := (s j, T.K j (s j))

/-- The arithmetic of one request.  `X`: the request and what the block pays. -/
theorem one_price {κ L X β v ν t c1 c2 : ℕ} (hX : 1 + ν + v + β ≤ X)
    (h : t ≤ L * ((4 * β + 2 + v) * (κ + 1) + (2 * β + 1) * (L * (4 * κ + 2) + κ + 2) + 2 * ν + 13 * κ + 5) + 1 + 5 * κ) (h1 : c1 ≤ 6 * ν + 6 + 5 * κ) (h2 : c2 ≤ 14 * κ + 4 + 4 * ((1 + β) * (κ + 1))) :
    t + c1 + c2 + 2 ≤ fac κ L * X := by
  have a1 : (4 * β + 2 + v) * (κ + 1) ≤ 4 * X * (κ + 1) := Nat.mul_le_mul_right _ (by omega)
  have a2 : (2 * β + 1) * (L * (4 * κ + 2) + κ + 2) ≤ 2 * X * (4 * ((κ + 1) * (L + 1))) := Nat.mul_le_mul (by omega) (by nlinarith [Nat.zero_le (L * κ)])
  have a3 : (1 + β) * (κ + 1) ≤ X * (κ + 1) := Nat.mul_le_mul_right _ (by omega)
  have b1 : κ + 1 ≤ X * (κ + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have b2 : X ≤ X * (κ + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have a4 : (4 * β + 2 + v) * (κ + 1) + (2 * β + 1) * (L * (4 * κ + 2) + κ + 2) + 2 * ν + 13 * κ + 5 ≤ 27 * (X * (κ + 1) * (L + 1)) := by
    have : X * (κ + 1) ≤ X * (κ + 1) * (L + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have e1 : 4 * X * (κ + 1) = 4 * (X * (κ + 1)) := by ring
    have e2 : 2 * X * (4 * ((κ + 1) * (L + 1))) = 8 * (X * (κ + 1) * (L + 1)) := by ring
    omega
  have a5 := Nat.mul_le_mul (Nat.le_succ L) a4
  have e3 : L.succ * (27 * (X * (κ + 1) * (L + 1))) = 27 * (X * (κ + 1) * (L + 1) ^ 2) := by rw [Nat.succ_eq_add_one]; ring
  have a6 : X * (κ + 1) ≤ X * (κ + 1) * (L + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have e4 : fac κ L * X = 70 * (X * (κ + 1) * (L + 1) ^ 2) := by unfold fac; ring
  omega

/-- The arithmetic of the halving. -/
theorem solve_price {f d n1 n2 n3 φ φ₁ φ₂ w l1 l2 own x y : ℕ} (h : φ₁ + φ₂ ≤ φ + w) (h0 : own + 2 ≤ f * (n3 + (φ + w))) (h2 : x ≤ f * (n2 + d * φ₂ + d * l2) + 1) (h1 : y ≤ f * (n1 + d * φ₁ + d * l1) + 1) :
    1 + own + x + y ≤ f * (n1 + n3 + n2 + (d + 1) * φ + (d + 1) * (w + (l1 + l2))) + 1 := by
  have m := Nat.mul_le_mul_left f (Nat.mul_le_mul_left d h)
  have e1 : f * (n1 + n3 + n2 + (d + 1) * φ + (d + 1) * (w + (l1 + l2))) = f * (n3 + (φ + w)) + f * (n1 + d * l1) + f * (n2 + d * l2) + f * (d * (φ + w)) + f * (l1 + l2) := by ring
  have e2 : f * (n1 + d * φ₁ + d * l1) + f * (n2 + d * φ₂ + d * l2) = f * (n1 + d * l1) + f * (n2 + d * l2) + f * (d * (φ₁ + φ₂)) := by ring
  omega

section
variable (W : World E A T s q c0 c1 i0 i1 F S I κ L)
include W

/-- **One request**: its winners, its value, and its time. -/
theorem World.one_spec {k : Option (Kept τ)} {a b j φ : ℕ} (hk : StateOk A T s q S I a b k φ) (hj : j = (a + b) / 2) (h : a + 1 < b) (hb : b ≤ T.len + 1) (hL : 2 * (φ + wt T s q a b) + 1 < 2 ^ L) :
    let r := one E T.r0 T.r1 c0 c1 L (rq A j) (s a) (s b) k
    r.val = (⟨(rq A j).i, (rq A j).z, s j, q j⟩, ans T s j) ∧
      ∃ t c, r.cost = t + c ∧ t ≤ L * ((4 * (φ + wt T s q a b) + 2 + vary (T.D j) (T.lo j) (T.hi j)) * (κ + 1) + (2 * (φ + wt T s q a b) + 1) * (L * (4 * κ + 2) + κ + 2) + 2 * (rq A j).runs.length + 13 * κ + 5) + 1 + 5 * κ ∧
        c ≤ 6 * (rq A j).runs.length + 6 + 5 * κ := by
  have h1 : a < j := by omega
  have h2 : j < b := by omega
  have j1 : 1 ≤ j := by omega
  have j2 : j ≤ T.len := by omega
  have w := wt_ge (T := T) (s := s) (q := q) (a := a) (b := b)
  rw [← hj] at w
  have hw : k = none → vary (T.D j) (uL s q a) (uR s q b) ≤ wt T s q a b := fun e => by
    subst e; unfold wt; rw [if_pos (show Meets s q a b from hk), hj]; omega
  obtain ⟨a', b', d', e1, e2, e3⟩ := W.req j j1 j2
  have me := W.ok.mem j j1 j2
  have ins := W.ok.inside j j1 j2
  have m1 := W.ok.s_mono h1.le (by omega)
  have m2 := W.ok.s_mono h2.le hb
  have m3 := W.ok.q_mono h1.le (by omega)
  have m4 := W.ok.q_mono h2.le hb
  have ra := W.ok.s_rows (j := a) (by omega)
  have rb := W.ok.s_rows (j := b) (by omega)
  have rj := W.ok.s_rows (j := j) (by omega)
  obtain ⟨g1, g2⟩ := W.good.start _ a'.1 a'.2
  obtain ⟨o1, o2⟩ := ask_first (W.good.live _ a'.1 a'.2) W.ok.rows g1 b'.1 b'.2
  have oq : ((E.live (rq A j).i).ask (E.start (rq A j).i).val (rq A j).z).val.2.1 = q j :=
    (o1.congr (g := T.H j) fun x _ _ => (d' x).symm).unique (W.ok.old j j1 j2)
  obtain ⟨v1, v2⟩ := W.at_spec j1 j2 rj.1 rj.2
  unfold one
  simp only [val_bind, cost_bind, val_pure, cost_pure, e1, e2]
  obtain ⟨p1, p2, p3⟩ := cut_spec (lo := max (T.lo j) (s a)) (hi := min (T.hi j) (s b)) e3 (le_max_left _ _) (min_le_left _ _)
  have hlo : max (T.lo j) (s a) ≤ s j := by omega
  have hhi : s j ≤ min (T.hi j) (s b) := by omega
  have vI : vary (T.D j) (max (T.lo j) (s a)) (min (T.hi j) (s b)) ≤ vary (T.D j) (T.lo j) (T.hi j) := vary_mono (le_max_left _ _) (min_le_left _ _)
  have alo : s a ≤ max (T.lo j) (s a) := le_max_right _ _
  have ahi : min (T.hi j) (s b) ≤ s b := min_le_right _ _
  generalize max (T.lo j) (s a) = lo at p1 p2 p3 hlo vI alo ⊢
  generalize min (T.hi j) (s b) = hi at p1 p2 p3 hhi vI ahi ⊢
  generalize (Curve.cutLowT hi (rq A j).runs) = P1 at p1 p2 p3 ⊢
  generalize (Curve.cutHighT lo P1.val) = P at p1 p2 p3 ⊢
  obtain ⟨z1, z2⟩ := cutHighT_spec (s j) P.val
  have z3 := cutHigh_splits (q := s j) p1
  rw [max_eq_right hlo] at z3
  have z4 := splits_head hhi z3
  suffices g : (middle E T.r0 T.r1 c0 c1 L (rq A j) (s a) (s b) lo hi P.val k).val = s j ∧ (middle E T.r0 T.r1 c0 c1 L (rq A j) (s a) (s b) lo hi P.val k).cost ≤
      L * ((4 * (φ + wt T s q a b) + 2 + vary (T.D j) (T.lo j) (T.hi j)) * (κ + 1) + (2 * (φ + wt T s q a b) + 1) * (L * (4 * κ + 2) + κ + 2) + 2 * (rq A j).runs.length + 13 * κ + 5) + 1 + 5 * κ by
    obtain ⟨m1, m2⟩ := g
    generalize middle E T.r0 T.r1 c0 c1 L (rq A j) (s a) (s b) lo hi P.val k = M at m1 m2 ⊢
    rw [m1, oq, v1, z1, z4]
    exact ⟨rfl, M.cost, P1.cost + (P.cost + ((E.start (rq A j).i).cost + (((E.live (rq A j).i).ask (E.start (rq A j).i).val (rq A j).z).cost + ((E.at (rq A j).i (rq A j).z (s j)).cost + (Curve.cutHighT (s j) P.val).cost)))), by omega, m2, by omega⟩
  rcases k with - | k
  · -- case 1
    have hw := hw rfl
    obtain ⟨n1, n2⟩ := W.tryNear_spec j1 j2 hlo hhi (u := uL s q a) (v := uR s q b) (by unfold uL; omega) (by unfold uR; omega) (by unfold uL; omega) (by unfold uR; omega) p1 g1 L 1 (by omega) (by omega)
    refine ⟨by simp only [middle, val_bind]; exact n1, ?_⟩
    have c1 := Nat.mul_le_mul_right (κ + 1) (show 4 * vary (T.D j) (uL s q a) (uR s q b) + 2 + vary (T.D j) lo hi ≤ 4 * (φ + wt T s q a b) + 2 + vary (T.D j) (T.lo j) (T.hi j) by omega)
    have c2 := Nat.mul_le_mul_left L (show (4 * vary (T.D j) (uL s q a) (uR s q b) + 2 + vary (T.D j) lo hi) * (κ + 1) + 2 * P.val.length + κ + 4 ≤
      (4 * (φ + wt T s q a b) + 2 + vary (T.D j) (T.lo j) (T.hi j)) * (κ + 1) + (2 * (φ + wt T s q a b) + 1) * (L * (4 * κ + 2) + κ + 2) + 2 * (rq A j).runs.length + 13 * κ + 5 by omega)
    simp only [middle, cost_bind]
    omega
  · -- case 2
    have nm := near_mem (f := k.fwd) (m1.trans m2)
    have eo : (if k.fwd = true then s a else s b) = near s k.fwd a b := rfl
    obtain ⟨B, Sd, ⟨ei, ez⟩, -⟩ := id hk
    have ⟨_, _, _, b1, b2, _⟩ := Sd
    obtain ⟨x1, x2⟩ := W.at_spec j1 j2 (x := near s k.fwd a b) (by omega) (by omega)
    obtain ⟨y1, y2⟩ := W.at_spec b1 b2 (x := near s k.fwd a b) (by omega) (by omega)
    rw [← ei, ← ez] at y1 y2
    obtain ⟨n1, n2⟩ := W.tryFar_spec hk h1 h2 hlo hhi alo ahi p1 (e := T.H j (near s k.fwd a b) - T.H B (near s k.fwd a b)) (fun B' q1 q2 q3 q4 => by
      have := (W.at_spec q3 q4 (x := near s k.fwd a b) (by omega) (by omega)).1
      rw [← q1, ← q2, y1] at this; rw [this]) L 1 (by omega) (by omega)
    refine ⟨by simp only [middle, val_bind, eo, x1, y1]; exact n1, ?_⟩
    have c1 := Nat.mul_le_mul_right (κ + 1) (show 4 * (φ + vary (T.D j) (s a) (s b)) + 2 + vary (T.D j) lo hi ≤ 4 * (φ + wt T s q a b) + 2 + vary (T.D j) (T.lo j) (T.hi j) by omega)
    have c3 := Nat.mul_le_mul_right (L * (4 * κ + 2) + κ + 2) (show 2 * (φ + vary (T.D j) (s a) (s b)) + 1 ≤ 2 * (φ + wt T s q a b) + 1 by omega)
    have c2 := Nat.mul_le_mul_left L (show (4 * (φ + vary (T.D j) (s a) (s b)) + 2 + vary (T.D j) lo hi) * (κ + 1) + (2 * (φ + vary (T.D j) (s a) (s b)) + 1) * (L * (4 * κ + 2) + κ + 2) + 2 * P.val.length + 13 * κ + 5 ≤
      (4 * (φ + wt T s q a b) + 2 + vary (T.D j) (T.lo j) (T.hi j)) * (κ + 1) + (2 * (φ + wt T s q a b) + 1) * (L * (4 * κ + 2) + κ + 2) + 2 * (rq A j).runs.length + 13 * κ + 5 by omega)
    simp only [middle, val_bind, cost_bind, eo, x1, y1]
    omega

/-- **The halving.** -/
theorem World.solve_spec : ∀ (d a b : ℕ) (k : Option (Kept τ)) (φ : ℕ) (acc : List (ℤ × ℤ)), a < b → b ≤ T.len + 1 → b - a ≤ 2 ^ d → StateOk A T s q S I a b k φ → 2 * (φ + load T s q d a b) + 1 < 2 ^ L →
    let r := solve E T.r0 T.r1 c0 c1 L A d a b (sepAt A T s q a) (sepAt A T s q b) k acc
    r.val = (List.range' (a + 1) (b - a - 1)).map (ans T s) ++ acc ∧ r.cost ≤ fac κ L * (∑ j ∈ Finset.Ioo a b, own A T j + d * φ + d * load T s q d a b) + 1
  | 0, a, b, k, φ, acc, h, hb, hd, hk, hL => by
    rw [pow_zero] at hd
    rw [show b - a - 1 = 0 by omega]
    exact ⟨rfl, by simp [solve]⟩
  | d + 1, a, b, k, φ, acc, h, hb, hd, hk, hL => by
    unfold solve
    by_cases c : b ≤ a + 1
    · simp only [val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, if_pos c]
      rw [show b - a - 1 = 0 by omega]
      exact ⟨rfl, by omega⟩
    · have el : load T s q (d + 1) a b = wt T s q a b + (load T s q d a ((a + b) / 2) + load T s q d ((a + b) / 2) b) := by rw [load, if_neg c]
      rw [el] at hL ⊢
      obtain ⟨o1, t, tc, o2, o3, o4⟩ := W.one_spec hk rfl (by omega) hb (by omega)
      obtain ⟨φ₁, φ₂, s1, s2, s3, s4⟩ := W.halves_spec hk (by omega) hb
      have em : sepAt A T s q ((a + b) / 2) = some ⟨(rq A ((a + b) / 2)).i, (rq A ((a + b) / 2)).z, s ((a + b) / 2), q ((a + b) / 2)⟩ := by rw [sepAt, if_pos (by omega)]
      simp only [val_bind, cost_bind, cost_tick, val_ite, cost_ite, if_neg c, W.sep_l (a := a) (by omega), W.sep_r (b := b) (by omega) hb, o1]
      rw [pow_succ] at hd
      have pr := one_price (X := own A T ((a + b) / 2) + (φ + wt T s q a b)) (by unfold own; omega) o3 o4 s4
      have h1 : a < (a + b) / 2 := by omega
      have h2 : (a + b) / 2 < b := by omega
      have h3 : (a + b) / 2 - a ≤ 2 ^ d := by omega
      have h4 : b - (a + b) / 2 ≤ 2 ^ d := by omega
      have sum : ∑ j ∈ Finset.Ioo a b, own A T j = ∑ j ∈ Finset.Ioo a ((a + b) / 2), own A T j + own A T ((a + b) / 2) + ∑ j ∈ Finset.Ioo ((a + b) / 2) b, own A T j := by
        rw [show Finset.Ioo a b = Finset.Ioo a ((a + b) / 2) ∪ ({(a + b) / 2} ∪ Finset.Ioo ((a + b) / 2) b) by ext x; simp only [Finset.mem_Ioo, Finset.mem_union, Finset.mem_singleton]; omega,
          Finset.sum_union (by rw [Finset.disjoint_left]; intro x; simp only [Finset.mem_Ioo, Finset.mem_union, Finset.mem_singleton]; omega),
          Finset.sum_union (by rw [Finset.disjoint_left]; intro x; simp only [Finset.mem_Ioo, Finset.mem_singleton]; omega), Finset.sum_singleton, add_assoc]
      have rng : List.range' (a + 1) (b - a - 1) = List.range' (a + 1) ((a + b) / 2 - a - 1) ++ (a + b) / 2 :: List.range' ((a + b) / 2 + 1) (b - (a + b) / 2 - 1) := by
        have e := List.range'_append_1 (s := a + 1) (m := (a + b) / 2 - a - 1) (n := b - (a + b) / 2)
        rw [show a + 1 + ((a + b) / 2 - a - 1) = (a + b) / 2 by omega, show (a + b) / 2 - a - 1 + (b - (a + b) / 2) = b - a - 1 by omega, show b - (a + b) / 2 = (b - (a + b) / 2 - 1) + 1 by omega, List.range'_succ] at e
        exact e.symm
      generalize halves2 E T.r0 T.r1 (sepAt A T s q a) (sepAt A T s q b) _ k = C at s1 s2 s4 pr ⊢
      rw [← em]
      obtain ⟨x1, x2⟩ := World.solve_spec d ((a + b) / 2) b C.val.2 φ₂ acc h2 hb h4 s2 (by omega)
      obtain ⟨y1, y2⟩ := World.solve_spec d a ((a + b) / 2) C.val.1 φ₁ (ans T s ((a + b) / 2) :: (solve E T.r0 T.r1 c0 c1 L A d ((a + b) / 2) b (sepAt A T s q ((a + b) / 2)) (sepAt A T s q b) C.val.2 acc).val) h1 (by omega) h3 s1 (by omega)
      refine ⟨?_, ?_⟩
      · rw [y1, x1, rng]; simp
      · have o2' : (one E T.r0 T.r1 c0 c1 L (A.getD ((a + b) / 2 - 1) ⟨0, 0, 0, 0, []⟩) (s a) (s b) k).cost = t + tc := o2
        rw [o2']
        rw [sum]
        have := solve_price s3 pr x2 y2
        omega

end

end RangeLIS.Short.OldRow
