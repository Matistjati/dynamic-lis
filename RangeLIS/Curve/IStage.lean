import RangeLIS.Curve.INum

/-!
# The place of one step in the induction (D3, E3)

**Paper:** `lem:division`, `lem:right`.

`Stage`: the numbers of the step, and the pairs (remaining large steps, level) of the group and of its two kinds of children.  `Stage.Ok`: the conditions on the numbers, and the rank of D3 for **every** group that a large crossing starts, large or small.  **`inner_ok`, `left_ok`, `right_stage`: the interior and both exteriors have them.**
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

variable {p : Par} {c i Js : ℕ}

/-- `top`: the pair (remaining large steps, level) of the group; `high`, `low`: the pairs of the groups in its high layers and in its low crossing.  `none`: a group at this place has no large crossing, so it starts no groups at all. -/
structure Stage where
  N : Num
  top : ℕ × ℕ
  high : Option (ℕ × ℕ)
  low : Option (ℕ × ℕ)

/-- The factor `J` of the groups of one kind. -/
def Par.factor (p : Par) (k : Option (ℕ × ℕ)) : ℕ := (k.map fun k => p.J k.2).getD 0

/-- **What a step needs of its place.**  If the group can ever have a large crossing, `S² < X`, then every group that this crossing starts has the pair `k`: a small role, with at most `S²` records, and a large role in one of `A` groups, which has `2 A X' ≤ X`: "`2 A f ≤ max(A S², p)`" (D3).  `X'` is the whole number of records it ever sees. -/
structure Stage.Ok (st : Stage) (p : Par) (c : ℕ) : Prop where
  num : st.N.Ok p c (p.factor st.high) (p.factor st.low)
  high : ∀ X, p.Within X st.top → p.S ^ 2 < X → ∃ k, st.high = some k ∧ ∀ X', (X' ≤ p.S ^ 2 ∨ 2 * st.N.G * X' ≤ X) → p.Within X' k
  low : ∀ X, p.Within X st.top → p.S ^ 2 < X → ∃ k, st.low = some k ∧ ∀ X', (X' ≤ p.S ^ 2 ∨ 2 * st.N.L * X' ≤ X) → p.Within X' k

/-- D3: the interior at the level `i` with at most `h` remaining large steps. -/
def Stage.inner (p : Par) : ℕ → ℕ → Stage
  | 0, i => ⟨p.num i, (0, i), none, none⟩
  | h + 1, i => ⟨p.num i, (h + 1, i), if i < p.d then some (h, i + 1) else none, some (h, i)⟩

/-- **LEFT and CENTER**: the root is the interior at the level 0, with its own price at a small high layer. -/
def Stage.left (p : Par) (h : ℕ) : Stage := { Stage.inner p h 0 with N := p.left }

/-- **E3**: one more step outside, above the whole interior with at most `h` large steps. -/
def Stage.right (p : Par) (Js h : ℕ) : Stage := ⟨p.right Js, (h, 0), if 0 < p.d then some (h, 1) else none, some (h, 0)⟩

theorem Par.Ok.last_le (h : p.Ok c) (hc : 1 ≤ c) (hi : i ≤ p.d) : p.J p.d ≤ p.J i := by
  have le : ∀ j < p.d, p.J (j + 1) ≤ p.J j := fun j hj => (Nat.le_mul_of_pos_left _ (Nat.pow_pos h.one.2.1)).trans ((Nat.le_mul_of_pos_left _ hc).trans (h.step j hj))
  have : ∀ k, i + k ≤ p.d → p.J (i + k) ≤ p.J i := by
    intro k; induction k with
    | zero => exact fun _ => le_rfl
    | succ k ih => exact fun hk => (le (i + k) (by omega)).trans (ih (by omega))
  have := this (p.d - i) (by omega)
  rwa [show i + (p.d - i) = p.d by omega] at this

theorem role_le {X X' G : ℕ} (hG : 1 ≤ G) (h : 2 * G * X' ≤ X) : X' ≤ X := (Nat.le_mul_of_pos_left _ (by omega)).trans h

/-- One level down: `X' ≤ X / J` with `J ≥ J_d`. -/
theorem Par.down (h : p.Ok c) {X X' G : ℕ} (hG : p.J p.d ≤ G) (hX : X * p.J p.d ^ i ≤ p.S ^ 2 * p.J p.d ^ p.d) (h' : 2 * G * X' ≤ X) : X' * p.J p.d ^ (i + 1) ≤ p.S ^ 2 * p.J p.d ^ p.d := by
  refine le_trans ?_ hX
  calc X' * p.J p.d ^ (i + 1) = p.J p.d * X' * p.J p.d ^ i := by ring
    _ ≤ G * X' * p.J p.d ^ i := by gcongr
    _ ≤ X * p.J p.d ^ i := Nat.mul_le_mul_right _ (by nlinarith)

/-- At the last level nothing is large. -/
theorem Par.Within.last (h : p.Ok c) {X n : ℕ} (hX : p.Within X (n, p.d)) : X ≤ p.S ^ 2 := Nat.le_of_mul_le_mul_right hX.2.2 (Nat.pow_pos (h.one.2.2.1 _))

/-- A small role is within every pair. -/
theorem Par.Within.small (h : p.Ok c) {X : ℕ} {k : ℕ × ℕ} (hk : k.2 ≤ p.d) (hX : X ≤ p.S ^ 2) : p.Within X k :=
  ⟨hk, hX.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos h.one.2.1)), Nat.mul_le_mul hX (Nat.pow_le_pow_right (h.one.2.2.1 _) hk)⟩

theorem inner_rank (h : p.Ok c) (hc : 2 ≤ c) (hi : i ≤ p.d) (n : ℕ) : let st := Stage.inner p n i
    (∀ X, p.Within X st.top → p.S ^ 2 < X → ∃ k, st.high = some k ∧ ∀ X', (X' ≤ p.S ^ 2 ∨ 2 * p.J i * X' ≤ X) → p.Within X' k) ∧
    ∀ X, p.Within X st.top → p.S ^ 2 < X → ∃ k, st.low = some k ∧ ∀ X', (X' ≤ p.S ^ 2 ∨ 2 * p.F * X' ≤ X) → p.Within X' k := by
  have hF := h.one.2.1
  have hJ := h.one.2.2.1 i
  have jd := h.last_le (by omega) hi
  have fj : p.F ≤ p.J i := by
    have h1 := (h.level (by omega) hi).1; have h2 : p.F ≤ p.F ^ 2 := Nat.le_self_pow (by norm_num) _
    have h3 : p.F ^ 2 ≤ c * p.F ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  cases n with
  | zero =>
    have no : ∀ {X : ℕ}, p.Within X (0, i) → p.S ^ 2 < X → False := fun {X} hX hX' => by
      have h1 := hX.2.1
      simp only [pow_zero, Nat.mul_one] at h1; omega
    exact ⟨fun X a b => (no a b).elim, fun X a b => (no a b).elim⟩
  | succ n =>
    have cut : ∀ {X X' G : ℕ}, p.F ≤ G → X ≤ p.S ^ 2 * p.F ^ (n + 1) → 2 * G * X' ≤ X → X' ≤ p.S ^ 2 * p.F ^ n := fun {X X' G} hG hX h' => by
      refine Nat.le_of_mul_le_mul_left ?_ hF
      calc p.F * X' ≤ G * X' := Nat.mul_le_mul_right _ hG
        _ ≤ X := by nlinarith
        _ ≤ _ := hX
        _ = _ := by ring
    refine ⟨fun X a b => ?_, fun X a b => ⟨(n, i), rfl, fun X' e => e.elim (Par.Within.small h hi) fun e => ⟨a.1, cut le_rfl a.2.1 e, ?_⟩⟩⟩
    · rcases Nat.lt_or_ge i p.d with hd | hd
      · exact ⟨(n, i + 1), if_pos hd, fun X' e => e.elim (Par.Within.small h hd) fun e => ⟨hd, cut fj a.2.1 e, Par.down h jd a.2.2 e⟩⟩
      · obtain rfl : i = p.d := le_antisymm hi hd
        exact absurd (Par.Within.last h a) (Nat.not_le.2 b)
    · exact (Nat.mul_le_mul_right _ (role_le hF e)).trans a.2.2

theorem inner_num (h : p.Ok c) (hc : 2 ≤ c) (hi : i ≤ p.d) (n : ℕ) : (p.num i).Ok p c (p.factor (Stage.inner p n i).high) (p.factor (Stage.inner p n i).low) := by
  refine (num_ok h hc hi).mono ?_ ?_
  · cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      show p.factor (if i < p.d then some (n, i + 1) else none) ≤ p.below i
      unfold Par.below; split_ifs <;> exact le_rfl
  · cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact le_rfl

/-- **The interior.** -/
theorem inner_ok (h : p.Ok c) (hc : 2 ≤ c) (hi : i ≤ p.d) (n : ℕ) : (Stage.inner p n i).Ok p c := by
  obtain ⟨h1, h2⟩ := inner_rank h hc hi n
  have h3 := inner_num h hc hi n
  cases n <;> exact ⟨h3, h1, h2⟩

/-- **LEFT and CENTER.** -/
theorem left_ok (h : p.Ok c) (hc : 2 ≤ c) (n : ℕ) : (Stage.left p n).Ok p c := by
  obtain ⟨h1, h2⟩ := inner_rank h hc (Nat.zero_le p.d) n
  have h3 := inner_num h hc (Nat.zero_le p.d) n
  exact ⟨⟨h3.same, h3.one, h3.bins, h3.roles, h3.wide, h3.adopt, h3.high, h3.save, h3.low, h.near⟩, h1, h2⟩

/-- **RIGHT.** -/
theorem right_stage (h : p.Ok c) (hc : 2 ≤ c) (h1 : c * (p.F ^ 3 * p.J 0) ≤ Js) (h2 : c * Js ≤ p.S) (n : ℕ) : (Stage.right p Js n).Ok p c := by
  have hJ := h.one.2.2.1 0
  refine ⟨(right_ok h hc h1 h2).mono ?_ le_rfl, fun X a b => ?_, fun X a b => ⟨(n, 0), rfl, fun X' e => e.elim (Par.Within.small h (Nat.zero_le _)) fun e =>
    ⟨a.1, (role_le one_le_two e).trans a.2.1, (Nat.mul_le_mul_right _ (role_le one_le_two e)).trans a.2.2⟩⟩⟩
  · show p.factor (if 0 < p.d then some (n, 1) else none) ≤ p.below 0
    unfold Par.below; split_ifs <;> exact le_rfl
  · rcases Nat.eq_zero_or_pos p.d with hd | hd
    · have h3 : X * p.J p.d ^ 0 ≤ p.S ^ 2 * p.J p.d ^ p.d := a.2.2; rw [hd, pow_zero, Nat.mul_one, Nat.mul_one] at h3; omega
    · exact ⟨(n, 1), if_pos hd, fun X' e => e.elim (Par.Within.small h hd) fun e => ⟨hd, (role_le hJ e).trans a.2.1, Par.down h (h.last_le (by omega) (Nat.zero_le _)) a.2.2 e⟩⟩

end RangeLIS.Curve.Ind
