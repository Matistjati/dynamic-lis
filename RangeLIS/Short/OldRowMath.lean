import RangeLIS.Short.OldRowDefs

/-!
# Old rows (lem:old-row), part 2: all inequalities of the proof

**Paper (short proof):** `lem:old-row`, `eq:potential-max`, `eq:potential-sum`, `eq:enter`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.OldRow

open RangeLIS.Curve (vary)
open RangeLIS.Curve.High (osc First Best sub_le_osc osc_sub osc_nonneg first_le_best)

/-- `x` brought into `[lo, hi]`. -/
def pin (lo hi x : ℤ) : ℤ := max lo (min x hi)

/-- `λ` outside of the interval. -/
def out (lo hi : ℤ) (lam : ℕ) (x : ℤ) : ℤ := if lo ≤ x ∧ x ≤ hi then 0 else lam

variable {T : Data} {s q : ℕ → ℤ}

theorem First.row {lo hi : ℤ} {f : ℤ → ℤ} {x : ℤ} (h : First lo hi f x) : lo ≤ x ∧ x ≤ hi := h.1.1
theorem First.top {lo hi : ℤ} {f : ℤ → ℤ} {x y : ℤ} (h : First lo hi f x) (h1 : lo ≤ y) (h2 : y ≤ hi) : f y ≤ f x := h.1.2 y h1 h2
theorem First.least {lo hi : ℤ} {f : ℤ → ℤ} {x y : ℤ} (h : First lo hi f x) (h1 : lo ≤ y) (h2 : y ≤ hi) (e : f x ≤ f y) : x ≤ y :=
  h.2 y ⟨⟨h1, h2⟩, fun z z1 z2 => (h.1.2 z z1 z2).trans e⟩

theorem near_mem {f : Bool} {a b : ℕ} (m : s a ≤ s b) : s a ≤ near s f a b ∧ near s f a b ≤ s b := by unfold near; split_ifs <;> omega

section
variable (h : T.Ok s q)
include h

theorem Data.Ok.s_rows {j : ℕ} (hj : j ≤ T.len + 1) : T.r0 ≤ s j ∧ s j ≤ T.r1 := by
  have r := h.rows
  rcases Nat.eq_zero_or_pos j with rfl | p
  · rw [h.left.1]; exact ⟨le_rfl, r⟩
  · rcases Nat.lt_or_ge T.len j with k | k
    · obtain rfl : j = T.len + 1 := by omega
      rw [h.right.1]; exact ⟨r, le_rfl⟩
    · exact First.row (h.new j p k)

theorem Data.Ok.q_rows {j : ℕ} (hj : j ≤ T.len + 1) : T.r0 ≤ q j ∧ q j ≤ T.r1 := by
  have r := h.rows
  rcases Nat.eq_zero_or_pos j with rfl | p
  · rw [h.left.2.1]; exact ⟨le_rfl, r⟩
  · rcases Nat.lt_or_ge T.len j with k | k
    · obtain rfl : j = T.len + 1 := by omega
      rw [h.right.2.1]; exact ⟨r, le_rfl⟩
    · exact First.row (h.old j p k)

/-- "Suppose that the `s_j` do not decrease": it follows from the intervals. -/
theorem Data.Ok.s_mono {j j' : ℕ} (h1 : j ≤ j') (h2 : j' ≤ T.len + 1) : s j ≤ s j' := by
  rcases Nat.eq_zero_or_pos j with rfl | p
  · rw [h.left.1]; exact (h.s_rows h2).1
  · rcases Nat.lt_or_ge T.len j' with k | k
    · obtain rfl : j' = T.len + 1 := by omega
      rw [h.right.1]; exact (h.s_rows (h1.trans h2)).2
    · rcases h1.eq_or_lt with rfl | l
      · exact le_rfl
      · exact (h.mem j p (by omega)).2.trans ((h.ord j j' p l k).trans (h.mem j' (by omega) k).1)

/-- "The `q_j` do not decrease." -/
theorem Data.Ok.q_mono {j j' : ℕ} (h1 : j ≤ j') (h2 : j' ≤ T.len + 1) : q j ≤ q j' := by
  rcases Nat.eq_zero_or_pos j with rfl | p
  · rw [h.left.2.1]; exact (h.q_rows h2).1
  · rcases Nat.lt_or_ge T.len j' with k | k
    · obtain rfl : j' = T.len + 1 := by omega
      rw [h.right.2.1]; exact (h.q_rows (h1.trans h2)).2
    · by_contra c
      have a := h.old j p (by omega)
      have b := h.old j' (by omega) k
      have r := h.rise j j' (q j') (q j) p h1 k (First.row b).1 (by omega) (First.row a).2
      have x := First.top b (First.row a).1 (First.row a).2
      exact c (First.least a (First.row b).1 (First.row b).2 (by omega))

/-! ### Case 1 -/

/-- **A trial in case 1.**  `x`: the least best row of `H_j + D_j(pin) - λ·[outside]`, for the interval `[lo, hi] ∋ s_j`.  If `x` is in the interval, it is `s_j`; otherwise `λ ≤ osc_j(U)`. -/
theorem Data.Ok.trial_near {j : ℕ} (j1 : 1 ≤ j) (j2 : j ≤ T.len) {lo hi x c : ℤ} {lam : ℕ} (hlo : lo ≤ s j) (hhi : s j ≤ hi)
    {t : ℤ → ℤ} (ht : ∀ p, T.r0 ≤ p → p ≤ T.r1 → t p = T.H j p + T.D j (pin lo hi p) - out lo hi lam p + c) (hx : First T.r0 T.r1 t x) :
    ((lo ≤ x ∧ x ≤ hi) → x = s j) ∧ (¬(lo ≤ x ∧ x ≤ hi) → ∀ u v, u ≤ lo → hi ≤ v → u ≤ q j → q j ≤ v → (lam : ℤ) ≤ osc u v (T.D j)) := by
  have S := h.new j j1 j2
  have Q := h.old j j1 j2
  obtain ⟨x1, x2⟩ := First.row hx
  obtain ⟨s1, s2⟩ := First.row S
  have es := ht (s j) s1 s2
  have ex := ht x x1 x2
  have a := First.top hx s1 s2
  have b := First.top S x1 x2
  have b' := First.top S (First.row Q).1 (First.row Q).2
  have d := First.top Q x1 x2
  unfold Data.K at b b'
  rw [out, if_pos ⟨hlo, hhi⟩, show pin lo hi (s j) = s j by unfold pin; omega] at es
  refine ⟨fun k => ?_, fun k u v u1 v1 u2 v2 => ?_⟩
  · rw [out, if_pos k, show pin lo hi x = x by unfold pin; omega] at ex
    exact le_antisymm (First.least hx s1 s2 (by omega)) (First.least S x1 x2 (by unfold Data.K; omega))
  · rw [out, if_neg k] at ex
    have := sub_le_osc (f := T.D j) (lo := u) (hi := v) (p := pin lo hi x) (q := q j) (by unfold pin; omega) (by unfold pin; omega) u2 v2
    omega

/-! ### Case 2 -/

/-- "Let `E_j = H_j - H`. … this does not increase with the row", in the direction of the case. -/
theorem Data.Ok.away {f : Bool} {B a b j : ℕ} (S : Side T f B a b) (h1 : a ≤ j) (h2 : j ≤ b) {x y : ℤ} (hx : T.r0 ≤ x ∧ x ≤ T.r1) (hy : T.r0 ≤ y ∧ y ≤ T.r1) (d : Dir f x y) :
    T.H j y - T.H B y ≤ T.H j x - T.H B x := by
  obtain ⟨o, l, t, b1, b2, sd⟩ := S
  cases f
  · simp only [Dir, Bool.false_eq_true, ↓reduceIte] at d sd
    have := h.rise B j y x b1 (by omega) (by omega) hy.1 d hx.2
    omega
  · simp only [Dir, ↓reduceIte] at d sd
    have := h.rise j B x y (by omega) (by omega) b2 hx.1 d hy.2
    omega

/-- (eq:potential-max), upper part: every row of `P` has `H(x) - H(s_a) ≤ Φ(a,b)`. -/
theorem Data.Ok.pot_max {f : Bool} {B a b : ℕ} (S : Side T f B a b) {x : ℤ} (h1 : s a ≤ x) (h2 : x ≤ s b) : T.H B x - T.H B (near s f a b) ≤ pot T s f B a b := by
  have ⟨o, l, t, b1, b2, sd⟩ := S
  have ra := h.s_rows (j := a) (by omega)
  have rb := h.s_rows (j := b) (by omega)
  have m := h.s_mono l.le (by omega)
  have key : ∀ e, e = farJ f a b → s e = far s f a b → T.H B x - T.H B (s e) ≤ osc (s a) (s b) (T.D e) := fun e e1 e2 => by
    have e3 : a ≤ e ∧ e ≤ b := by rw [e1]; unfold farJ; split_ifs <;> omega
    have w := h.away S (j := e) e3.1 e3.2 (x := x) (y := s e) ⟨by omega, by omega⟩ (h.s_rows (by omega)) (by
      rw [e2]; unfold Dir far; split_ifs <;> omega)
    have k := First.top (h.new e (by omega) (by omega)) (y := x) (by omega) (by omega)
    unfold Data.K at k
    have := sub_le_osc (f := T.D e) (lo := s a) (hi := s b) (p := s e) (q := x) (h.s_mono e3.1 (by omega)) (h.s_mono e3.2 (by omega)) h1 h2
    omega
  have := key _ rfl (by unfold farJ far; split_ifs <;> rfl)
  unfold pot
  rw [show s (farJ f a b) = far s f a b by unfold farJ far; split_ifs <;> rfl] at this
  omega

/-- (eq:potential-max), lower part. -/
theorem Data.Ok.pot_nonneg {f : Bool} {B a b : ℕ} (S : Side T f B a b) : 0 ≤ pot T s f B a b := by
  have m := near_mem (f := f) (h.s_mono S.lt.le (by have := S.top; omega))
  have := h.pot_max S m.1 m.2
  omega

/-- **A trial in case 2.**  `y`: the sums of the kept version, with (eq:guard); `x`: the least best row of the trial. -/
theorem Data.Ok.trial_far {f : Bool} {B a b j : ℕ} (S : Side T f B a b) (h1 : a < j) (h2 : j < b) {lo hi x c c' : ℤ} {lam : ℕ} (hlo : lo ≤ s j) (hhi : s j ≤ hi) (alo : s a ≤ lo) (ahi : hi ≤ s b)
    {y t : ℤ → ℤ} (y1 : ∀ p, s a ≤ p → p ≤ s b → y p = T.H B p + c) (y2 : ∀ p, T.r0 ≤ p → p < s a → y p < y (s a)) (y3 : ∀ p, s b < p → p ≤ T.r1 → y p < y (s b))
    (ht : ∀ p, T.r0 ≤ p → p ≤ T.r1 → t p = y p + (T.D j (pin lo hi p) - out lo hi lam p) +
      max (T.H j (pin (s a) (s b) p) - T.H B (pin (s a) (s b) p)) (T.H j (near s f a b) - T.H B (near s f a b) - lam) + c') (hx : First T.r0 T.r1 t x) :
    (s a ≤ x ∧ x ≤ s b) ∧ (((lo ≤ x ∧ x ≤ hi) ∧ T.H j (near s f a b) - T.H B (near s f a b) - lam ≤ T.H j x - T.H B x) → x = s j) ∧
      (¬((lo ≤ x ∧ x ≤ hi) ∧ T.H j (near s f a b) - T.H B (near s f a b) - lam ≤ T.H j x - T.H B x) → (lam : ℤ) ≤ pot T s f B a b + osc (s a) (s b) (T.D j)) := by
  have ⟨o, l, tp, b1, b2, sd⟩ := S
  have ra := h.s_rows (j := a) (by omega)
  have rb := h.s_rows (j := b) (by omega)
  have N := h.new j (by omega) (by omega)
  obtain ⟨x1, x2⟩ := First.row hx
  have nm := near_mem (f := f) (h.s_mono l.le (by omega))
  -- a row outside of `P` is not a best row
  have X : s a ≤ x ∧ x ≤ s b := by
    constructor <;> by_contra k
    · have e := ht x x1 x2
      have e' := ht (s a) ra.1 ra.2
      have := y2 x x1 (by omega)
      have := First.top hx ra.1 ra.2
      rw [show pin lo hi x = pin lo hi (s a) by unfold pin; omega, show pin (s a) (s b) x = pin (s a) (s b) (s a) by unfold pin; omega, out, if_neg (by omega)] at e
      have : out lo hi lam (s a) ≤ lam := by unfold out; split_ifs <;> omega
      omega
    · have e := ht x x1 x2
      have e' := ht (s b) rb.1 rb.2
      have := y3 x (by omega) x2
      have := First.top hx rb.1 rb.2
      rw [show pin lo hi x = pin lo hi (s b) by unfold pin; omega, show pin (s a) (s b) x = pin (s a) (s b) (s b) by unfold pin; omega, out, if_neg (by omega)] at e
      have : out lo hi lam (s b) ≤ lam := by unfold out; split_ifs <;> omega
      omega
  have s1 := First.row N
  have es := ht (s j) s1.1 s1.2
  have ex := ht x x1 x2
  rw [y1 _ (by omega) (by omega), show pin (s a) (s b) (s j) = s j by unfold pin; omega, show pin lo hi (s j) = s j by unfold pin; omega, out, if_pos ⟨hlo, hhi⟩] at es
  rw [y1 _ X.1 X.2, show pin (s a) (s b) x = x by unfold pin; omega] at ex
  have g := First.top hx s1.1 s1.2
  have k1 := First.top N x1 x2
  have k2 := First.top N (y := (near s f a b)) (by omega) (by omega)
  unfold Data.K at k1 k2
  refine ⟨X, fun k => ?_, fun k => ?_⟩
  · rw [out, if_pos k.1, show pin lo hi x = x by unfold pin; omega, max_eq_left k.2] at ex
    have m := le_max_left (T.H j (s j) - T.H B (s j)) (T.H j (near s f a b) - T.H B (near s f a b) - lam)
    exact le_antisymm (First.least hx s1.1 s1.2 (by omega)) (First.least N x1 x2 (by unfold Data.K; omega))
  · have m := le_max_left (T.H j (s j) - T.H B (s j)) (T.H j (near s f a b) - T.H B (near s f a b) - lam)
    have p0 := h.pot_nonneg S
    have pm := h.pot_max S X.1 X.2
    have rp : s a ≤ pin lo hi x ∧ pin lo hi x ≤ s b := by unfold pin; omega
    have u1 := sub_le_osc (f := T.D j) (lo := s a) (hi := s b) (p := pin lo hi x) (q := (near s f a b)) rp.1 rp.2 nm.1 nm.2
    have u2 := sub_le_osc (f := T.D j) (lo := s a) (hi := s b) (p := pin lo hi x) (q := x) rp.1 rp.2 X.1 X.2
    have o0 : 0 ≤ out lo hi lam x := by unfold out; split_ifs <;> omega
    rcases lt_or_ge (T.H j x - T.H B x) (T.H j (near s f a b) - T.H B (near s f a b) - lam) with w | w
    · rw [max_eq_right w.le] at ex
      omega
    · rw [max_eq_left w] at ex
      have : ¬(lo ≤ x ∧ x ≤ hi) := fun q => k ⟨q, w⟩
      rw [out, if_neg this] at ex
      omega

/-- *Handing over*: "the number is at most `1 + Φ(a,b) + osc_j(P)`". -/
theorem Data.Ok.hand_le {f : Bool} {B a b j : ℕ} (S : Side T f B a b) (h1 : a < j) (h2 : j < b) {x : ℤ} (x1 : s a ≤ x) (x2 : x ≤ s b) :
    T.H B x - T.H B (s j) ≤ pot T s f B a b + osc (s a) (s b) (T.D j) := by
  have ⟨o, l, tp, b1, b2, sd⟩ := S
  have ra := h.s_rows (j := a) (by omega)
  have rb := h.s_rows (j := b) (by omega)
  have m1 := h.s_mono h1.le (by omega)
  have m2 := h.s_mono h2.le (by omega)
  have nm := near_mem (f := f) (m1.trans m2)
  have p := h.pot_max S x1 x2
  have w := h.away S h1.le h2.le (x := near s f a b) (y := s j) ⟨by omega, by omega⟩ (h.s_rows (by omega)) (by unfold Dir near; split_ifs <;> omega)
  have k := First.top (h.new j (by omega) (by omega)) (y := near s f a b) (by omega) (by omega)
  unfold Data.K at k
  have := sub_le_osc (f := T.D j) (lo := s a) (hi := s b) (p := s j) (q := near s f a b) m1 m2 nm.1 nm.2
  omega

/-- (eq:potential-sum): `Φ(a,j) + Φ(j,b) ≤ Φ(a,b) + osc_j(P)`. -/
theorem Data.Ok.pot_sum {f : Bool} {B a b j : ℕ} (S : Side T f B a b) (h1 : a < j) (h2 : j < b) :
    pot T s f B a j + pot T s f B j b ≤ pot T s f B a b + osc (s a) (s b) (T.D j) := by
  have := S.top
  have m1 := h.s_mono h1.le (by omega)
  have m2 := h.s_mono h2.le (by omega)
  cases f
  · simp only [pot, far, near, farJ, Bool.false_eq_true, ↓reduceIte]
    have := osc_sub (f := T.D a) (le_refl (s a)) m2 m1
    have := osc_sub (f := T.D j) m1 (le_refl (s b)) m2
    omega
  · simp only [pot, far, near, farJ, ↓reduceIte]
    have := osc_sub (f := T.D j) (le_refl (s a)) m2 m1
    have := osc_sub (f := T.D b) m1 (le_refl (s b)) m2
    omega

/-- *Entering case 2* (eq:enter): `B` is the solved neighbour at the far end, `A` the one at the near end, and the old winner `q_B` lies on the other side of the near end.  `[u, v] = U`. -/
theorem Data.Ok.enter {f : Bool} {a b : ℕ} (o : 1 ≤ a) (l : a < b) (tp : b ≤ T.len) (d : if f then q b < s a else s b < q a) {u v : ℤ} (u1 : u ≤ s a) (u2 : u ≤ q a) (v1 : s b ≤ v) (v2 : q b ≤ v) :
    let B := farJ f a b
    Side T f B a b ∧ T.H B (q B) - T.H B (s a) ≤ osc u v (T.D a) + osc u v (T.D b) ∧ T.H B (q B) - T.H B (s b) ≤ osc u v (T.D a) + osc u v (T.D b) ∧ pot T s f B a b ≤ osc u v (T.D a) + osc u v (T.D b) := by
  have ms := h.s_mono l.le (by omega)
  have mq := h.q_mono l.le (by omega)
  have n1 := osc_nonneg (f := T.D a) (show u ≤ v by omega)
  have n2 := osc_nonneg (f := T.D b) (show u ≤ v by omega)
  have ka := fun y => First.top (y := y) (h.new a o (by omega))
  have kb := fun y => First.top (y := y) (h.new b (by omega) tp)
  have oa := fun p q (p1 : u ≤ p) (p2 : p ≤ v) (q1 : u ≤ q) (q2 : q ≤ v) => sub_le_osc (f := T.D a) p1 p2 q1 q2
  have ob := fun p q (p1 : u ≤ p) (p2 : p ≤ v) (q1 : u ≤ q) (q2 : q ≤ v) => sub_le_osc (f := T.D b) p1 p2 q1 q2
  have ra := h.s_rows (j := a) (by omega)
  have rb := h.s_rows (j := b) (by omega)
  have qa := h.q_rows (j := a) (by omega)
  have qb := h.q_rows (j := b) (by omega)
  unfold Data.K at ka kb
  cases f
  · simp only [Bool.false_eq_true, ↓reduceIte] at d
    have S : Side T false a a b := ⟨o, l, tp, o, by omega, by simp⟩
    simp only [farJ, pot, far, near, Bool.false_eq_true, ↓reduceIte]
    have w := h.away S (j := b) l.le le_rfl (x := q a) (y := s b) qa rb (by simp only [Dir, Bool.false_eq_true, ↓reduceIte]; omega)
    have w' := h.away S (j := b) l.le le_rfl (x := s b) (y := s a) rb ra (by simp only [Dir, Bool.false_eq_true, ↓reduceIte]; omega)
    have e1 := ka _ qa.1 qa.2
    have e2 := kb _ qa.1 qa.2
    have e3 := oa (s a) (q a) (by omega) (by omega) (by omega) (by omega)
    have e4 := ob (s b) (q a) (by omega) (by omega) (by omega) (by omega)
    have e5 := First.top (h.old a o (by omega)) ra.1 ra.2
    have e6 := osc_sub (f := T.D a) u1 v1 ms
    exact ⟨S, by omega, by omega, by omega⟩
  · simp only [↓reduceIte] at d
    have S : Side T true b a b := ⟨o, l, tp, by omega, tp, by simp⟩
    simp only [farJ, pot, far, near, ↓reduceIte]
    have w := h.away S (j := a) le_rfl l.le (x := q b) (y := s a) qb ra (by simp only [Dir, ↓reduceIte]; omega)
    have e1 := kb _ qb.1 qb.2
    have e2 := ka _ qb.1 qb.2
    have e3 := ob (s b) (q b) (by omega) (by omega) (by omega) (by omega)
    have e4 := oa (s a) (q b) (by omega) (by omega) (by omega) (by omega)
    have e5 := First.top (h.old b (by omega) tp) rb.1 rb.2
    have e6 := osc_sub (f := T.D b) u1 v1 ms
    exact ⟨S, by omega, by omega, by omega⟩

end

end RangeLIS.Short.OldRow
