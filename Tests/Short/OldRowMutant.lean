import RangeLIS.Short.OldRowMain

/-!
# Old rows: a cost mutant

**Paper (short proof):** `lem:old-row`.  The proof saves work in case 2: the version with eq:guard is borrowed from the block above, so the shifts are paid once, by the potential.

`mutRows` is `oldRows` without this: **no version is borrowed**, and every request begins its trials again from the first version of its own input (case 1 always).  Its answers are the same.

**The family**, for `m ≥ 1`: two rows and one column; `F° = (-m, 0)`, `σ° = 0`; `m` equal requests with `I_j = {0}` and `D_j = (m+1, 0)`.  The old winner is row 1 and the new one row 0, for all requests.  `Θ = m + 1`, since only one segment `{j} × [0,1]` fits into an ordered list.  So the bound of lem:old-row is `≲ 1 + 3m`, but each request of the mutant lowers row 1 by `λ = 1, 2, 4, …` up to `λ ≥ m`.

* `family_asked`, `family_good`: the family satisfies the hypotheses of lem:old-row; `family_real`: so `oldRows` keeps the bound.
* `mutant_cost`: the mutant takes at least `m²` steps; **`mutant_breaks`**: no power of `L` saves its bound.
-/

set_option autoImplicit false

namespace RangeLIS.Short.OldRow

open RangeLIS.Steps
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.Curve (Solver Piece repeatT jumpsT headV cutLowT cutHighT full vary feas_full col_full repeatT_spec)
open RangeLIS.Curve.High (First sumL)
open RangeLIS.Curve.Text (L lt_L six_le)

section mutant
variable {τ : Type} (E : Old τ) (r0 r1 c0 c1 : ℤ)

/-- `solve` without `halves2`. -/
def mutSolve (L : ℕ) (A : Array Req) : ℕ → (a b : ℕ) → (l r : Option Sep) → List (ℤ × ℤ) → Steps (List (ℤ × ℤ))
  | 0, _, _, _, _, acc => do tick; return acc
  | d + 1, a, b, l, r, acc => do
    tick
    if b ≤ a + 1 then return acc else do
      let m := (a + b) / 2
      let x ← one E r0 r1 c0 c1 L (A.getD (m - 1) ⟨0, 0, 0, 0, []⟩) (l.elim r0 Sep.s) (r.elim r1 Sep.s) none
      let acc ← mutSolve L A d m b (some x.1) r acc
      mutSolve L A d a m l (some x.1) (x.2 :: acc)

/-- **The mutant.** -/
def mutRows (L : ℕ) (rs : List Req) : Steps (List (ℤ × ℤ)) := do
  let A ← toArrayL rs
  mutSolve E r0 r1 c0 c1 L A L 0 (A.size + 1) none none []

end mutant

/-! ### The family -/

/-- A live maximum over two rows with the scores 0: the state is the pair of weights. -/
def pairT : Solver (ℤ × ℤ) where
  ask w _ := ⟨(max w.1 w.2, if w.2 ≤ w.1 then 0 else 1, if w.1 ≤ w.2 then 1 else 0), 1⟩
  shift w up u v := ⟨(if u ≤ 0 ∧ 0 ≤ v then w.1 + (if up then 1 else -1) else w.1, if u ≤ 1 ∧ 1 ≤ v then w.2 + (if up then 1 else -1) else w.2), 1⟩

def famF (m : ℕ) : Mat := fun _ s => if s = 0 then -m else 0
def famD (m : ℕ) : ℤ → ℤ := fun s => if s = 0 then m + 1 else 0
def famOld (m : ℕ) : Old (ℤ × ℤ) := ⟨fun _ => pairT, fun _ => ⟨(-m, 0), 1⟩, fun i s => ⟨famF m i s, 1⟩, fun _ _ => ⟨0, 1⟩⟩
def famReq (m : ℕ) : Req := ⟨0, 0, 0, 0, [(0, 0, m + 1)]⟩
def famReqs (m : ℕ) : List Req := List.replicate m (famReq m)

/-- The state stands for the weights. -/
def Pair (s : ℤ × ℤ) (w : ℤ → ℤ) : Prop := w 0 = s.1 ∧ w 1 = s.2

theorem pair_good : pairT.Good (full 0 1 0 0) (fun _ _ => 0) 1 Pair := by
  constructor
  · rintro s w G ⟨h0, h1⟩ hG j hj
    have hc := hj
    have hj := col_full.1 hj
    have a0 := hG.le 0 j (feas_full.2 ⟨by omega, hj⟩)
    have a1 := hG.le 1 j (feas_full.2 ⟨by omega, hj⟩)
    obtain ⟨p, fp, ep⟩ := hG.hit j hc
    beta_reduce at a0 a1 ep
    have rp := (feas_full.1 fp).1
    have cp : p = 0 ∨ p = 1 := by omega
    have g : G j = max s.1 s.2 := by rcases cp with rfl | rfl <;> omega
    have win : ∀ q, BelowHalf.Meet.Wins (full 0 1 0 0) w (fun _ _ => 0) G q j ↔ (q = 0 ∧ s.2 ≤ s.1) ∨ (q = 1 ∧ s.1 ≤ s.2) := fun q => by
      constructor
      · rintro ⟨f, e⟩
        beta_reduce at e
        have := (feas_full.1 f).1
        have : q = 0 ∨ q = 1 := by omega
        rcases this with rfl | rfl <;> simp only [zero_ne_one, one_ne_zero, true_and, false_and, or_false, false_or] <;> omega
      · rintro (⟨rfl, l⟩ | ⟨rfl, l⟩)
        · exact ⟨feas_full.2 ⟨by omega, hj⟩, by beta_reduce; omega⟩
        · exact ⟨feas_full.2 ⟨by omega, hj⟩, by beta_reduce; omega⟩
    refine ⟨g.symm, ⟨(win _).2 ?_, fun q hq => ?_⟩, ⟨(win _).2 ?_, fun q hq => ?_⟩, le_rfl⟩
    · dsimp only [pairT]; split_ifs <;> omega
    · have := (win q).1 hq; dsimp only [pairT]; split_ifs <;> omega
    · dsimp only [pairT]; split_ifs <;> omega
    · have := (win q).1 hq; dsimp only [pairT]; split_ifs <;> omega
  · rintro s w ⟨h0, h1⟩ up v v'
    refine ⟨⟨?_, ?_⟩, le_rfl⟩ <;> dsimp only [pairT] <;> split_ifs <;> simp_all [BelowHalf.Dual.sign]

theorem family_good (m : ℕ) : (famOld m).Good 0 1 0 0 0 0 (famF m) (fun _ _ => 0) (fun _ => Pair) 1 :=
  ⟨fun _ _ _ => pair_good, fun _ _ _ => ⟨⟨rfl, rfl⟩, le_rfl⟩, fun _ _ _ _ _ _ => ⟨rfl, le_rfl⟩, fun _ _ _ _ _ _ => ⟨rfl, le_rfl⟩⟩

theorem famD_vary (m : ℕ) {l h : ℤ} (h0 : 0 ≤ l) (h1 : l ≤ h) (h2 : h ≤ 1) : vary (famD m) l h = if l < h then m + 1 else 0 := by
  by_cases c : l < h
  · obtain rfl : l = 0 := by omega
    obtain rfl : h = 1 := by omega
    have : Finset.Ico (0 : ℤ) 1 = {0} := by decide
    rw [if_pos c, vary, this, Finset.sum_singleton]
    simp only [famD, zero_add, one_ne_zero, if_false, if_true]; omega
  · obtain rfl : l = h := by omega
    simp [vary]

theorem family_asked (m : ℕ) : Asked (famReqs m) (fun _ => famD m) (famF m) (fun _ _ => 0) 0 1 0 0 0 0 (m + 1) := by
  have get : ∀ j (h : j < (famReqs m).length), (famReqs m)[j] = famReq m := fun j h => List.getElem_replicate _
  refine ⟨List.pairwise_replicate.2 (Or.inr ⟨le_rfl, le_rfl, le_rfl⟩), fun R hR => ?_, fun j h => ?_, fun j h x hx => ?_, ?_⟩
  · rw [List.eq_of_mem_replicate hR]; simp [famReq]
  · rw [get j h]
    refine ⟨⟨rfl, le_rfl, le_rfl⟩, fun i a b => ?_, ?_⟩
    · obtain rfl : i = 0 := le_antisymm b a
      rfl
    · show (0 : ℤ) < 0 + 1; omega
  · rw [get j h] at hx ⊢
    obtain ⟨⟨⟨x0, x1⟩, x2⟩, -⟩ := hx
    have := x2 0 le_rfl zero_le_one
    simp only [famReq, famF, famD, if_true] at this ⊢
    by_cases c : x = 0
    · omega
    · rw [if_neg c, if_neg c] at this; omega
  · have key : ∀ l : List Piece1, l.Pairwise (fun x y => x.j < y.j ∧ x.hi ≤ y.lo) → (∀ x ∈ l, x.j < (famReqs m).length ∧ (0 : ℤ) ≤ x.lo ∧ x.lo ≤ x.hi ∧ x.hi ≤ 1) →
        sumL l (fun x => vary (famD m) x.lo x.hi) ≤ m + 1 ∧ ((∀ x ∈ l, (1 : ℤ) ≤ x.lo) → sumL l (fun x => vary (famD m) x.lo x.hi) = 0) := by
      intro l
      induction l with
      | nil => intro _ _; exact ⟨Nat.zero_le _, fun _ => rfl⟩
      | cons y l ih =>
        intro hp hr
        obtain ⟨p1, p2⟩ := List.pairwise_cons.1 hp
        obtain ⟨r1, r2⟩ := List.forall_mem_cons.1 hr
        obtain ⟨i1, i2⟩ := ih p2 r2
        have e : sumL (y :: l) (fun x => vary (famD m) x.lo x.hi) = vary (famD m) y.lo y.hi + sumL l (fun x => vary (famD m) x.lo x.hi) := rfl
        rw [e, famD_vary m r1.2.1 r1.2.2.1 r1.2.2.2]
        constructor
        · split_ifs with c
          · rw [i2 fun x hx => by have := (p1 x hx).2; omega]
          · omega
        · intro h
          obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
          rw [i2 h2, if_neg (by omega)]
    exact fun l a b => (key l a b).1

/-- **The program of the paper keeps its bound on the family.** -/
theorem family_real : ∃ b, ∀ m : ℕ, (oldRows (famOld m) 0 1 0 0 (2 * L (m + 1)) (famReqs m)).cost ≤ L (m + 1) ^ b * (1 + m + m + (m + 1)) := by
  obtain ⟨b, h⟩ := lem_old_row 0
  refine ⟨b, fun m => ?_⟩
  obtain ⟨-, -, c⟩ := h (ℤ × ℤ) (famOld m) (famReqs m) (fun _ => famD m) (famF m) (fun _ _ => 0) 0 1 0 0 0 0 (fun _ => Pair) (m + 1) (m + 1) (by simpa using family_good m) zero_le_one
    (Curve.rising_full.2 fun _ _ _ _ _ _ _ _ _ _ => (add_comm _ _).le) (Curve.rising_full.2 fun _ _ _ _ _ _ _ _ _ _ => le_rfl) (family_asked m) (by push_cast; omega) (by simp [famReqs]) le_rfl
  have e : ((famReqs m).map fun R => R.runs.length).sum = m := by simp [famReqs, famReq]
  rwa [e, show (famReqs m).length = m from List.length_replicate] at c

/-! ### The mutant is slow -/

theorem repeat_cost {σ : Type} (O : Solver σ) (up : Bool) (l h : ℤ) : ∀ (k : ℕ) (s : σ), k ≤ (repeatT O up l h k s).cost
  | 0, _ => Nat.zero_le _
  | k + 1, s => by
    have := repeat_cost O up l h k (O.shift s up l h).val
    simp only [repeatT, cost_bind, cost_tick]; omega

/-- "For `λ = 1, 2, 4, …`": the trials do not end before `λ ≥ m`. -/
theorem try_cost (m : ℕ) : ∀ (n lam : ℕ), m ≤ lam * 2 ^ n → m ≤ (tryNear (famOld m) 0 1 0 0 0 0 [(0, 0, (m : ℤ) + 1)] (-(m : ℤ), 0) (n + 1) lam).cost
  | n, lam, h => by
    have sp := (repeatT_spec (O := pairT) (I := Pair) (κ := 1) (fun s w a up v v' => pair_good.shift s w a up v v') false (0 + 1) 1 lam
      (repeatT pairT false 0 (0 - 1) lam (-(m : ℤ), 0)).val _ (repeatT_spec (O := pairT) (I := Pair) (κ := 1) (fun s w a up v v' => pair_good.shift s w a up v v') false 0 (0 - 1) lam
        (-(m : ℤ), 0) (famF m 0) ⟨rfl, rfl⟩).1).1
    have big := repeat_cost pairT false (0 + 1) 1 lam (repeatT pairT false 0 (0 - 1) lam (-(m : ℤ), 0)).val
    generalize ht : repeatT pairT false (0 + 1) 1 lam (repeatT pairT false 0 (0 - 1) lam (-(m : ℤ), 0)).val = t at sp big
    obtain ⟨t0, t1⟩ := sp
    have t0' : t.val.1 = -m := by rw [← t0]; simp [famF]
    have t1' : t.val.2 = -lam := by rw [← t1]; simp [famF, BelowHalf.Dual.sign]
    have ev : (addD 0 1 ((famOld m).live 0) 0 0 [(0, 0, (m : ℤ) + 1)] lam (-(m : ℤ), 0)).val = t.val := by
      simp only [addD, famOld, val_bind, ht, jumpsT, headV, sub_self, Int.natAbs_zero, repeatT, val_pure]
    have ec : lam ≤ (addD 0 1 ((famOld m).live 0) 0 0 [(0, 0, (m : ℤ) + 1)] lam (-(m : ℤ), 0)).cost := by
      simp only [addD, famOld, cost_bind, ht]; omega
    by_cases c : m ≤ lam
    · simp only [tryNear, cost_bind, cost_tick]; omega
    · cases n with
      | zero => simp at h; omega
      | succ n =>
        have ih := try_cost m n (2 * lam) (by rw [pow_succ] at h; calc m ≤ lam * (2 ^ n * 2) := h
                                                                      _ = _ := by ring)
        have ask : (((famOld m).live 0).ask t.val 0).val.2.1 = 1 := by
          show (if t.val.2 ≤ t.val.1 then (0 : ℤ) else 1) = 1
          rw [if_neg (by omega)]
        rw [tryNear]
        simp only [cost_bind, ev, ask]
        rw [if_neg (by omega)]
        omega

theorem try_val (m : ℕ) (P : List Piece) (s : ℤ × ℤ) : ∀ n lam : ℕ, (tryNear (famOld m) 0 1 0 0 0 0 P s n lam).val = 0
  | 0, _ => rfl
  | n + 1, lam => by
    rw [tryNear]
    simp only [val_bind]
    split_ifs with c
    · simp only [val_pure]; omega
    · exact try_val m P s n (2 * lam)

theorem one_cost {m n : ℕ} (hn : m ≤ 2 ^ n) {p0 p1 : ℤ} (h0 : p0 ≤ 0) (h1 : 0 ≤ p1) : let r := one (famOld m) 0 1 0 0 (n + 1) (famReq m) p0 p1 none
    m ≤ r.cost ∧ r.val.1.s = 0 := by
  have lo : max (famReq m).lo p0 = 0 := max_eq_left h0
  have hi : min (famReq m).hi p1 = 0 := min_eq_left h1
  have cut : (cutHighT 0 (cutLowT 0 (famReq m).runs).val).val = [(0, 0, (m : ℤ) + 1)] := by simp [cutHighT, cutLowT, famReq]
  have T := try_cost m n 1 (by omega)
  constructor
  · simp only [one, lo, hi, cost_bind, cut, middle]
    have e : (tryNear (famOld m) 0 1 (famReq m).i (famReq m).z 0 0 [(0, 0, (m : ℤ) + 1)] ((famOld m).start (famReq m).i).val (n + 1) 1).cost = _ := rfl
    have T' : m ≤ (tryNear (famOld m) 0 1 (famReq m).i (famReq m).z 0 0 [(0, 0, (m : ℤ) + 1)] ((famOld m).start (famReq m).i).val (n + 1) 1).cost := T
    omega
  · simp only [one, lo, hi, val_bind, val_pure, middle]
    exact try_val m _ _ _ _

theorem mutSolve_cost {m n : ℕ} (hn : m ≤ 2 ^ n) {A : Array Req} (hA : ∀ j, 1 ≤ j → j ≤ m → A.getD (j - 1) ⟨0, 0, 0, 0, []⟩ = famReq m) : ∀ (d a b : ℕ) (l r : Option Sep) (acc : List (ℤ × ℤ)), b ≤ m + 1 → b - a ≤ 2 ^ d →
    (∀ x ∈ l, x.s = 0) → (∀ x ∈ r, x.s = 0) → m * (b - a - 1) ≤ (mutSolve (famOld m) 0 1 0 0 (n + 1) A d a b l r acc).cost
  | 0, a, b, l, r, acc, _, h, _, _ => by
    rw [show b - a - 1 = 0 by simp at h; omega]; exact Nat.zero_le _
  | d + 1, a, b, l, r, acc, hb, h, hl, hr => by
    rw [mutSolve]
    by_cases c : b ≤ a + 1
    · rw [show b - a - 1 = 0 by omega]; exact Nat.zero_le _
    · simp only [if_neg c, cost_bind]
      rw [hA ((a + b) / 2) (by omega) (by omega)]
      have L0 : l.elim 0 Sep.s ≤ 0 := by cases l with
        | none => exact le_rfl
        | some x => exact (hl x rfl).le
      have R0 : 0 ≤ r.elim 1 Sep.s := by cases r with
        | none => exact zero_le_one
        | some x => exact (hr x rfl).ge
      obtain ⟨o1, o2⟩ := one_cost hn L0 R0
      rw [pow_succ] at h
      have s : ∀ x ∈ some (one (famOld m) 0 1 0 0 (n + 1) (famReq m) (l.elim 0 Sep.s) (r.elim 1 Sep.s) none).val.1, x.s = 0 := fun x hx => by
        rw [← Option.some.inj hx]; exact o2
      have i1 := mutSolve_cost hn hA d ((a + b) / 2) b _ r acc hb (by omega) s hr
      have i2 := mutSolve_cost hn hA d a ((a + b) / 2) l _ ((one (famOld m) 0 1 0 0 (n + 1) (famReq m) (l.elim 0 Sep.s) (r.elim 1 Sep.s) none).val.2 ::
        (mutSolve (famOld m) 0 1 0 0 (n + 1) A d ((a + b) / 2) b (some (one (famOld m) 0 1 0 0 (n + 1) (famReq m) (l.elim 0 Sep.s) (r.elim 1 Sep.s) none).val.1) r acc).val) (by omega) (by omega) hl s
      have e : b - a - 1 = (b - (a + b) / 2 - 1) + ((a + b) / 2 - a - 1) + 1 := by omega
      rw [e, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega

/-- **The mutant takes at least `m²` steps on the family.** -/
theorem mutant_cost (m : ℕ) : m * m ≤ (mutRows (famOld m) 0 1 0 0 (2 * L (m + 1)) (famReqs m)).cost := by
  have t := lt_L (m + 1)
  have six := six_le (m + 1)
  have big : 2 ^ L (m + 1) ≤ 2 ^ (2 * L (m + 1) - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have big' : 2 ^ (2 * L (m + 1) - 1) ≤ 2 ^ (2 * L (m + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have len : (famReqs m).toArray.size = m := by simp [famReqs]
  have key := mutSolve_cost (m := m) (n := 2 * L (m + 1) - 1) (by omega) (A := (famReqs m).toArray) (fun j h1 h2 => by
    simp [Array.getD, famReqs, show j - 1 < m by omega]) (2 * L (m + 1)) 0 (m + 1) none none [] le_rfl (by omega) (by simp) (by simp)
  rw [show 2 * L (m + 1) - 1 + 1 = 2 * L (m + 1) by omega, show m + 1 - 0 - 1 = m by omega] at key
  have e : (mutRows (famOld m) 0 1 0 0 (2 * L (m + 1)) (famReqs m)).cost = (toArrayL (famReqs m)).cost + (mutSolve (famOld m) 0 1 0 0 (2 * L (m + 1)) (famReqs m).toArray (2 * L (m + 1)) 0 (m + 1) none none []).cost := by
    simp only [mutRows, cost_bind, val_toArrayL, len]
  omega

/-- A power is less than an exponential. -/
theorem small_pow (b : ℕ) : ∃ t : ℕ, (t + 9) ^ b * 6 < 2 ^ t := by
  have lim := tendsto_pow_const_mul_const_pow_of_abs_lt_one b (r := 1 / 2) (by rw [abs_of_pos] <;> norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (lim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (6 * 2 ^ 9) by norm_num)))
  refine ⟨N, ?_⟩
  have h := hN (N + 9) (by omega)
  have p : (0 : ℝ) < 2 ^ N := by positivity
  rw [one_div, inv_pow, pow_add 2 N 9, ← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by norm_num)] at h
  have h' : ((N + 9 : ℕ) : ℝ) ^ b * 6 < 2 ^ N := by nlinarith
  exact_mod_cast h'

/-- **The bound of lem:old-row is false for the mutant**, with every power of the logarithm: `1 + ℓ + ∑ ν_j + Θ = 1 + m + m + (m+1)`. -/
theorem mutant_breaks (b : ℕ) : ∃ m : ℕ, L (m + 1) ^ b * (1 + m + m + (m + 1)) < (mutRows (famOld m) 0 1 0 0 (2 * L (m + 1)) (famReqs m)).cost := by
  obtain ⟨t, ht⟩ := small_pow b
  refine ⟨2 ^ t, lt_of_lt_of_le ?_ (mutant_cost _)⟩
  have p : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have l : L (2 ^ t + 1) ≤ t + 9 := by
    unfold L
    refine Nat.clog_le_of_le_pow ?_
    rw [pow_add]; omega
  calc L (2 ^ t + 1) ^ b * (1 + 2 ^ t + 2 ^ t + (2 ^ t + 1)) ≤ (t + 9) ^ b * (6 * 2 ^ t) := Nat.mul_le_mul (Nat.pow_le_pow_left l _) (by omega)
    _ = (t + 9) ^ b * 6 * 2 ^ t := by ring
    _ < 2 ^ t * 2 ^ t := Nat.mul_lt_mul_of_pos_right ht (by omega)

end RangeLIS.Short.OldRow

#print axioms RangeLIS.Short.OldRow.family_real
#print axioms RangeLIS.Short.OldRow.mutant_breaks

-- `m`, same answers, steps of `oldRows`, steps of the mutant, `1 + ℓ + ∑ ν + Θ`
open RangeLIS.Short.OldRow RangeLIS.Curve.Text in
#eval [8, 16, 32, 64, 128, 256, 512].map fun m => let r := oldRows (famOld m) 0 1 0 0 (2 * L (m + 1)) (famReqs m); let q := mutRows (famOld m) 0 1 0 0 (2 * L (m + 1)) (famReqs m)
  (m, decide (r.val = q.val), r.cost, q.cost, 2 + 3 * m)
