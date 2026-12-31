import RangeLIS.Short.CalcFwd

/-!
# Short proof, thm:calc: from west to east, all cuts

**Paper:** `sec:calc-helper`, "*Points*": "At each depth, group `f` costs `≲ 1 + ℓ + k + Σ P_c` with its own helpers."

`load c`: what the cut `c` costs, `κ (ℓ + k + 1 + cφ e_c) + cρ e_c` for the `e_c` events of the group west of it.  `states_ok`: the state at each cut is right, and has `≲ ℓ + k + Σ C_c` runs.  `fwd_spec`: the way to the east.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Calcul

open RangeLIS.Steps
open RangeLIS.Curve (Piece Screen linesC Ordered)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf.Store (Splits)
open Grp (zipT optT there Opt zipT_ofFn zipT_spec reduce_pairwise reduce_mem reduce_length)

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {T : Trio τ} {dep : ℕ}

local notation "EE" => envOf T n C W K X u D dep

variable (cφ C W u D) in
/-- The number of elements that count at the cut `c`. -/
def bulk (N c : ℕ) : ℕ := N + (C.I.own W u D).length + 1 + cφ * C.evts W u D c
variable (κ cφ cρ C W u D) in
/-- What the cut `c` costs. -/
def load (N c : ℕ) : ℕ := κ * bulk cφ C W u D N c + cρ * C.evts W u D c

theorem bulk_load {N c : ℕ} (hκ : 1 ≤ κ) : bulk cφ C W u D N c ≤ load κ cφ cρ C W u D N c := (Nat.le_mul_of_pos_left _ hκ).trans (Nat.le_add_right _ _)

/-- The price of eq:runs. -/
theorem lines_load {N c : ℕ} (hκ : 1 ≤ κ) (hd : 1 ≤ dep) : linesC dep N (κ + 1) (cφ * C.evts W u D c) (cρ * C.evts W u D c) ≤ 25 * dep ^ 2 * load κ cφ cρ C W u D N c := by
  have B := bulk_load (κ := κ) (cφ := cφ) (cρ := cρ) (C := C) (W := W) (u := u) (D := D) (N := N) (c := c) hκ
  set Y := bulk cφ C W u D N c with hY
  set Z := load κ cφ cρ C W u D N c with hZ
  have y1 : N + 2 * (cφ * C.evts W u D c) + 1 ≤ 2 * Y := by rw [hY]; unfold bulk; omega
  have z1 : κ * Y + cρ * C.evts W u D c = Z := by rw [hZ, hY]; rfl
  have a : (κ + 1) * (N + 2 * (cφ * C.evts W u D c) + 1) ≤ 4 * (κ * Y) := by
    calc _ ≤ (2 * κ) * (2 * Y) := Nat.mul_le_mul (by omega) y1
      _ = _ := by ring
  have d2 : dep ≤ dep ^ 2 := Nat.le_self_pow (by omega) _
  have e1 : 1 ≤ dep ^ 2 := Nat.one_le_pow _ _ hd
  unfold linesC
  calc _ ≤ dep * (20 * Z) + dep * dep * (2 * Z) + 1 := by gcongr <;> omega
    _ ≤ dep ^ 2 * (20 * Z) + dep ^ 2 * (2 * Z) + dep ^ 2 * Z := by
        have : 1 ≤ Z := by have : 1 ≤ Y := (by omega); omega
        rw [show dep * dep = dep ^ 2 by ring]
        have := Nat.mul_le_mul e1 this
        gcongr
    _ ≤ _ := by nlinarith

variable {N ψ : ℕ} {m : Fin N → Mid} {M : ℕ}

/-- **From the cut `c` to the cut `c + 1`.** -/
theorem pass_spec (A : At b n ω κ cφ cρ C W K X u D src) (hT : TrioOk n κ cφ cρ C W K X u D T M) (H : Depth n C W X D ψ m) (hd : 4 * n + 4 ≤ 2 ^ dep) {c : ℕ} (hc : c < C.t) {s : Fin N → Option (List Piece)} (hs : Cut n C W K X u D T dep m c s) :
    ∃ s' : Fin N → Option (List Piece), (passT EE c (List.ofFn m) (List.ofFn s)).val = List.ofFn s' ∧ Cut n C W K X u D T dep m (c + 1) s' ∧
      (passT EE c (List.ofFn m) (List.ofFn s)).cost ≤ M * groupN κ cφ cρ (N + sumO List.length s) (C.I.own W u D).length (C.evts W u D (c + 1)) + linesC dep N (κ + 1) (cφ * C.evts W u D (c + 1)) (cρ * C.evts W u D (c + 1)) + 7 * N + 7 ∧
      sumO List.length s' ≤ N + 6 * (C.I.own W u D).length + dep * (N + 2 * (cφ * C.evts W u D (c + 1))) := by
  set U : Fin N → Option Quest := fun i => (s i).map fun P => (⟨(m i).i, (m i).low EE (c + 1), (m i).high EE (c + 1), (m i).loAt c, (m i).upAt c, P⟩ : Quest) with hU
  have Us : ∀ i q, U i = some q → C.fst c ≤ (m i).i ∧ ∃ P, s i = some P ∧ Splits (fun x => C.F D c (m i).i x - C.F u c (m i).i x) ((m i).high EE c) ((m i).low EE c) P ∧ q = ⟨(m i).i, (m i).low EE (c + 1), (m i).high EE (c + 1), (m i).loAt c, (m i).upAt c, P⟩ := fun i q h => by
    by_cases a : C.fst c ≤ (m i).i
    · obtain ⟨P, e, hP⟩ := (hs i).1 a
      simp only [hU, e, Option.map_some, Option.some.injEq] at h
      exact ⟨a, P, e, hP, h.symm⟩
    · simp [hU, (hs i).2 a] at h
  have len := reduce_length U
  have sq : ((there (List.ofFn U)).map fun q => q.runs.length).sum = sumO List.length s := by
    rw [sumO_there]; unfold sumO
    exact Finset.sum_congr rfl fun i _ => by simp only [hU]; cases s i <;> rfl
  obtain ⟨g1, g2, g3⟩ := hT.intervals (c + 1) (by omega) (by omega) (there (List.ofFn U)) (fun q hq => by
      obtain ⟨i, hi⟩ := reduce_mem hq
      obtain ⟨a, P, -, hP, rfl⟩ := Us i q hi
      have B := low_high (T := T) (dep := dep) A (H.ok i) (c := c + 1) (by omega)
      exact quest_ok A (H.ok i) H.few hc a ⟨le_rfl, B.2.1, le_rfl⟩ hP) (reduce_pairwise fun i j ij x hx y hy => by
      obtain ⟨a, P, -, -, rfl⟩ := Us i x hx
      obtain ⟨a', P', -, -, rfl⟩ := Us j y hy
      exact quest_before A (H.ok i) (H.ok j) (H.ord i j ij) hc a le_rfl le_rfl P P') (len.trans H.small)
  rw [sq] at g3
  obtain ⟨v, v1, v2, v3, v4⟩ := opt_fn (f := T.intervals (stationOf n C W K X u D (c + 1))) (U := U) List.length ⟨g1, g3.trans (Nat.mul_le_mul_left _ (show groupN κ cφ cρ ((there (List.ofFn U)).length + sumO List.length s) _ _ ≤ groupN κ cφ cρ (N + sumO List.length s) (C.I.own W u D).length (C.evts W u D (c + 1)) by unfold groupN; gcongr)), g2.trans (Nat.add_le_add_right len _)⟩
  obtain ⟨w, w1, w2, w3, w4⟩ := enter_spec (T := T) A H hd (c := c + 1) (by omega)
  obtain ⟨z1, z1'⟩ := zipT_spec (fun (m : Mid) (o : Option (List Piece)) => o.map fun P => (⟨m.i, m.low EE (c + 1), m.high EE (c + 1), m.loAt c, m.upAt c, P⟩ : Quest)) (List.ofFn m) (List.ofFn s)
  rw [Grp.zipWith_ofFn] at z1
  obtain ⟨z2, z2'⟩ := zipT_spec (fun a b : Option (List Piece) => a <|> b) (List.ofFn v) (List.ofFn w)
  rw [Grp.zipWith_ofFn] at z2
  rw [List.length_ofFn] at z1' z2'
  refine ⟨fun i => v i <|> w i, ?_, fun i => ?_, ?_, (sumO_or _ _ _).trans (Nat.add_le_add v4 w4)⟩
  · unfold passT; simp only [val_bind, z1, w1]
    have : (optT ((envOf T n C W K X u D dep).T.intervals ((envOf T n C W K X u D dep).station c)) (List.ofFn U)).val = List.ofFn v := v1
    rw [this]; exact z2
  · have m1 := A.calc_.suffix.1 c hc
    by_cases a : C.fst c ≤ (m i).i
    · obtain ⟨P, e, -⟩ := (hs i).1 a
      have w5 : w i = none := (w2 i).2 fun q => by have := q.2.resolve_left (by omega); simp only [Nat.add_sub_cancel] at this; omega
      refine ⟨fun _ => ?_, fun q => absurd (m1.trans a) q⟩
      rcases v2 i with ⟨-, h⟩ | ⟨x, y, h1, h2, h3⟩
      · simp [hU, e] at h
      · obtain ⟨-, P', -, -, rfl⟩ := Us i x h1
        exact ⟨y, by show (v i <|> w i) = _; rw [h2, w5]; rfl, h3.1⟩
    · have v5 : v i = none := by
        rcases v2 i with ⟨h, -⟩ | ⟨x, y, h1, h2, h3⟩
        · exact h
        · simp [hU, (hs i).2 a] at h1
      refine ⟨fun q => ?_, fun q => ?_⟩
      · obtain ⟨P, h1, h2⟩ := (w2 i).1 ⟨q, Or.inr (by simp only [Nat.add_sub_cancel]; omega)⟩
        exact ⟨P, by show (v i <|> w i) = _; rw [v5, h1]; rfl, h2⟩
      · show (v i <|> w i) = _
        rw [v5, (w2 i).2 fun h => q h.1]; rfl
  · unfold passT; simp only [cost_bind, z1, w1]
    have e : (optT ((envOf T n C W K X u D dep).T.intervals ((envOf T n C W K X u D dep).station c)) (List.ofFn U)).val = List.ofFn v := v1
    have e' : (optT ((envOf T n C W K X u D dep).T.intervals ((envOf T n C W K X u D dep).station c)) (List.ofFn U)).cost ≤ _ := v3
    change _ + ((optT ((envOf T n C W K X u D dep).T.intervals ((envOf T n C W K X u D dep).station c)) (List.ofFn U)).cost + _) ≤ _
    rw [e]
    omega

/-! ### All cuts -/

/-- The states, as the program finds them. -/
def states (E : Env τ) (ms : List Mid) : ℕ → List (Option (List Piece))
  | 0 => (enterT E 0 ms).val
  | c + 1 => (passT E c ms (states E ms c)).val

/-- The states of the cuts `c, …, 0`. -/
def stack (E : Env τ) (ms : List Mid) : ℕ → List (List (Option (List Piece)))
  | 0 => [states E ms 0]
  | c + 1 => states E ms (c + 1) :: stack E ms c

theorem stack_head (E : Env τ) (ms : List Mid) (c : ℕ) : (stack E ms c).headD [] = states E ms c := by cases c <;> rfl
theorem stack_tail (E : Env τ) (ms : List Mid) (c : ℕ) : (stack E ms (c + 1)).tail = stack E ms c := rfl

theorem fwd_val (E : Env τ) (ms : List Mid) : ∀ c, (fwdT E ms c).val = stack E ms c
  | 0 => rfl
  | c + 1 => by simp only [fwdT, val_bind, val_pure, fwd_val E ms c, stack_head]; rfl

/-- **All states are right.** -/
theorem states_ok (A : At b n ω κ cφ cρ C W K X u D src) (hT : TrioOk n κ cφ cρ C W K X u D T M) (H : Depth n C W X D ψ m) (hd : 4 * n + 4 ≤ 2 ^ dep) (d1 : 1 ≤ dep) :
    ∀ c ≤ C.t, ∃ s : Fin N → Option (List Piece), states EE (List.ofFn m) c = List.ofFn s ∧ Cut n C W K X u D T dep m c s ∧ sumO List.length s ≤ 9 * dep * bulk cφ C W u D N c := fun c => by
  have few : ∀ c, N + 6 * (C.I.own W u D).length + dep * (N + 2 * (cφ * C.evts W u D c)) ≤ 9 * dep * bulk cφ C W u D N c := fun c => by
    have y : N + 6 * (C.I.own W u D).length ≤ 7 * bulk cφ C W u D N c := by unfold bulk; omega
    have y' : N + 2 * (cφ * C.evts W u D c) ≤ 2 * bulk cφ C W u D N c := by unfold bulk; omega
    calc _ ≤ dep * (7 * bulk cφ C W u D N c) + dep * (2 * bulk cφ C W u D N c) := Nat.add_le_add (y.trans (Nat.le_mul_of_pos_left _ d1)) (Nat.mul_le_mul_left _ y')
      _ = _ := by ring
  induction c with
  | zero =>
    intro hc
    obtain ⟨v, v1, v2, -, v4⟩ := enter_spec (T := T) A H hd (c := 0) hc
    refine ⟨v, v1, fun i => ⟨fun a => (v2 i).1 ⟨a, Or.inl rfl⟩, fun a => (v2 i).2 fun q => a q.1⟩, v4.trans (le_trans ?_ (few 0))⟩
    omega
  | succ c ih =>
    intro hc
    obtain ⟨s, s1, s2, -⟩ := ih (by omega)
    obtain ⟨s', p1, p2, -, p4⟩ := pass_spec A hT H hd (by omega) s2
    exact ⟨s', by rw [states, s1]; exact p1, p2, p4.trans (few _)⟩

theorem group_load {N c : ℕ} {l : ℕ} (d1 : 1 ≤ dep) (hl : l ≤ 9 * dep * bulk cφ C W u D N c) : groupN κ cφ cρ (N + l) (C.I.own W u D).length (C.evts W u D (c + 1)) ≤ 9 * dep * (load κ cφ cρ C W u D N c + load κ cφ cρ C W u D N (c + 1)) := by
  have e : 1 + (N + l) + (C.I.own W u D).length + cφ * C.evts W u D (c + 1) = bulk cφ C W u D N (c + 1) + l := by unfold bulk; ring
  unfold groupN
  rw [e]
  have d9 : 1 ≤ 9 * dep := by omega
  calc _ ≤ κ * (bulk cφ C W u D N (c + 1) + 9 * dep * bulk cφ C W u D N c) + cρ * C.evts W u D (c + 1) := by gcongr
    _ = load κ cφ cρ C W u D N (c + 1) + 9 * dep * (κ * bulk cφ C W u D N c) := by unfold load; ring
    _ ≤ 9 * dep * load κ cφ cρ C W u D N (c + 1) + 9 * dep * load κ cφ cρ C W u D N c := Nat.add_le_add (Nat.le_mul_of_pos_left _ d9) (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    _ = _ := by ring

/-- **The time of the way to the east.** -/
theorem fwd_cost (A : At b n ω κ cφ cρ C W K X u D src) (hT : TrioOk n κ cφ cρ C W K X u D T M) (H : Depth n C W X D ψ m) (hd : 4 * n + 4 ≤ 2 ^ dep) (d1 : 1 ≤ dep) (hM : 1 ≤ M) :
    ∀ c ≤ C.t, (fwdT EE (List.ofFn m) c).cost + 41 * M * dep ^ 2 * load κ cφ cρ C W u D N c ≤ 82 * M * dep ^ 2 * ∑ g ∈ Finset.range (c + 1), load κ cφ cρ C W u D N g := by
  have κ1 := A.size.2.2
  have e1 : 1 ≤ dep ^ 2 := Nat.one_le_pow _ _ d1
  have e2 : 1 ≤ M * dep ^ 2 := Nat.mul_pos hM e1
  have d2 : dep ≤ dep ^ 2 := Nat.le_self_pow (by omega) _
  -- one cut
  have step : ∀ c < C.t, (passT EE c (List.ofFn m) (states EE (List.ofFn m) c)).cost ≤ 41 * M * dep ^ 2 * (load κ cφ cρ C W u D N c + load κ cφ cρ C W u D N (c + 1)) := fun c hc => by
    obtain ⟨s, s1, s2, s3⟩ := states_ok A hT H hd d1 c hc.le
    obtain ⟨-, -, -, p, -⟩ := pass_spec A hT H hd hc s2
    rw [s1]
    refine p.trans ?_
    have a := Nat.mul_le_mul_left M (group_load (κ := κ) (cρ := cρ) d1 s3)
    have b := lines_load (κ := κ) (cφ := cφ) (cρ := cρ) (C := C) (W := W) (u := u) (D := D) (N := N) (c := c + 1) κ1 d1
    have c' : 7 * N + 7 ≤ 7 * load κ cφ cρ C W u D N (c + 1) := le_trans (by unfold bulk; omega) (Nat.mul_le_mul_left 7 (bulk_load (cφ := cφ) (cρ := cρ) κ1))
    set x := load κ cφ cρ C W u D N c
    set y := load κ cφ cρ C W u D N (c + 1)
    calc _ ≤ M * (9 * dep * (x + y)) + 25 * dep ^ 2 * y + 7 * y := by omega
      _ ≤ 9 * (M * dep ^ 2) * (x + y) + 25 * (M * dep ^ 2) * (x + y) + 7 * (M * dep ^ 2) * (x + y) := by
          have h1 : M * (9 * dep * (x + y)) ≤ 9 * (M * dep ^ 2) * (x + y) := by
            calc _ = 9 * (M * dep) * (x + y) := by ring
              _ ≤ _ := by gcongr
          have h2 : 25 * dep ^ 2 * y ≤ 25 * (M * dep ^ 2) * (x + y) := by
            have : dep ^ 2 ≤ M * dep ^ 2 := Nat.le_mul_of_pos_left _ hM
            gcongr; omega
          have h3 : 7 * y ≤ 7 * (M * dep ^ 2) * (x + y) := Nat.mul_le_mul (by omega) (by omega)
          omega
      _ = _ := by ring
  intro c
  induction c with
  | zero =>
    intro hc
    obtain ⟨-, -, -, v3, -⟩ := enter_spec (T := T) A H hd (c := 0) hc
    have b := lines_load (κ := κ) (cφ := cφ) (cρ := cρ) (C := C) (W := W) (u := u) (D := D) (N := N) (c := 0) κ1 d1
    have c' : 3 * N + 3 ≤ 3 * load κ cφ cρ C W u D N 0 := le_trans (by unfold bulk; omega) (Nat.mul_le_mul_left 3 (bulk_load (cφ := cφ) (cρ := cρ) κ1))
    simp only [fwdT, cost_bind, cost_pure, Nat.add_zero, Finset.sum_range_one, Nat.zero_add]
    set x := load κ cφ cρ C W u D N 0
    calc _ ≤ 25 * dep ^ 2 * x + 3 * x + 41 * M * dep ^ 2 * x := by omega
      _ ≤ 25 * (M * dep ^ 2) * x + 3 * (M * dep ^ 2) * x + 41 * M * dep ^ 2 * x := by
          have : dep ^ 2 ≤ M * dep ^ 2 := Nat.le_mul_of_pos_left _ hM
          have h3 : 3 * x ≤ 3 * (M * dep ^ 2) * x := Nat.mul_le_mul_right _ (by omega)
          gcongr
      _ = 69 * M * dep ^ 2 * x := by ring
      _ ≤ _ := by gcongr; omega
  | succ c ih =>
    intro hc
    have a := ih (by omega)
    have b := step c (by omega)
    simp only [fwdT, cost_bind, cost_pure, fwd_val, stack_head, Nat.add_zero]
    rw [Finset.sum_range_succ]
    set x := load κ cφ cρ C W u D N c
    set y := load κ cφ cρ C W u D N (c + 1)
    set S := ∑ g ∈ Finset.range (c + 1), load κ cφ cρ C W u D N g
    calc _ ≤ (fwdT EE (List.ofFn m) c).cost + 41 * M * dep ^ 2 * (x + y) + 41 * M * dep ^ 2 * y := by omega
      _ = ((fwdT EE (List.ofFn m) c).cost + 41 * M * dep ^ 2 * x) + 82 * M * dep ^ 2 * y := by ring
      _ ≤ 82 * M * dep ^ 2 * S + 82 * M * dep ^ 2 * y := Nat.add_le_add_right a _
      _ = _ := by ring

end

end RangeLIS.Short.Calcul
