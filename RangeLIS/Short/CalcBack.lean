import RangeLIS.Short.CalcPass

/-!
# Short proof, thm:calc: from east to west

**Paper:** `sec:calc-helper`, "*Points*": "Then we go back from east to west: lem:group-points for the one pair `(i,x^f)` gives the site `x^{f-1}` and the report.  In this way the new paths are solved."

`BackOk c`: the path is known east of the cut `c`.  `back_spec`: one group; `backW_spec`: all groups, with the time.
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

/-- The end in the group `g` of a path that is known east of the cut `c`. -/
def endOf (t : ℕ) (m : Mid) (acc : List (Option Rep)) (c g : ℕ) : ℤ := if g = t then m.z else (acc.getD (g - c) none).elim 0 Rep.x

variable (C W X D) in
/-- The report of a new pair says what its neighbours allow. -/
def ToldM (m : Mid) (c : ℕ) (r : Rep) : Prop := Told C W (X.group (c + 1)) D (c + 1) ⟨m.i, m.z, m.z, m.loAt c, m.upAt c, []⟩ r

variable (n C W K X u D T dep) in
/-- **The path is known east of the cut `c`.** -/
structure BackOk (m : Mid) (c : ℕ) (x : Tail) : Prop where
  here : C.fst c ≤ m.i → x.1 = endOf C.t m x.2 c c ∧ m.low (envOf T n C W K X u D dep) c ≤ x.1 ∧ x.1 ≤ m.high (envOf T n C W K X u D dep) c
  len : x.2.length = C.t - c
  on : ∀ g, c ≤ g → g < C.t → C.fst g ≤ m.i → ∃ r, x.2.getD (g - c) none = some r ∧ RepOk C W (X.group (g + 1)) D (g + 1) r ∧ r.i = m.i ∧ r.z = endOf C.t m x.2 c (g + 1) ∧ ToldM C W X D m g r
  off : ∀ g, c ≤ g → g < C.t → ¬ C.fst g ≤ m.i → x.2.getD (g - c) none = none

theorem end_cons {t : ℕ} {m : Mid} {acc : List (Option Rep)} {c g : ℕ} (o : Option Rep) (h : c + 1 ≤ g) : endOf t m (o :: acc) c g = endOf t m acc (c + 1) g := by
  unfold endOf; rw [show g - c = (g - (c + 1)) + 1 by omega, List.getD_cons_succ]

variable {N ψ : ℕ} {m : Fin N → Mid} {M : ℕ}

/-- **One group on the way back.** -/
theorem back_spec (A : At b n ω κ cφ cρ C W K X u D src) (hT : TrioOk n κ cφ cρ C W K X u D T M) (H : Depth n C W X D ψ m) {c : ℕ} (hc : c < C.t) {s : Fin N → Option (List Piece)} (hs : Cut n C W K X u D T dep m c s)
    {x : Fin N → Tail} (hx : ∀ i, BackOk n C W K X u D T dep (m i) (c + 1) (x i)) :
    ∃ y : Fin N → Tail, (backS EE c (List.ofFn m) (List.ofFn s) (List.ofFn x)).val = List.ofFn y ∧ (∀ i, BackOk n C W K X u D T dep (m i) c (y i)) ∧
      (backS EE c (List.ofFn m) (List.ofFn s) (List.ofFn x)).cost ≤ M * groupN κ cφ cρ (N + sumO List.length s) (C.I.own W u D).length (C.evts W u D (c + 1)) + 5 * N + 5 := by
  have m1 := A.calc_.suffix.1 c hc
  set U : Fin N → Option Quest := fun i => (s i).map fun P => (⟨(m i).i, (x i).1, (x i).1, (m i).loAt c, (m i).upAt c, P⟩ : Quest) with hU
  have Us : ∀ i q, U i = some q → C.fst c ≤ (m i).i ∧ ∃ P, s i = some P ∧ Splits (fun x => C.F D c (m i).i x - C.F u c (m i).i x) ((m i).high EE c) ((m i).low EE c) P ∧ q = ⟨(m i).i, (x i).1, (x i).1, (m i).loAt c, (m i).upAt c, P⟩ := fun i q h => by
    by_cases a : C.fst c ≤ (m i).i
    · obtain ⟨P, e, hP⟩ := (hs i).1 a
      simp only [hU, e, Option.map_some, Option.some.injEq] at h
      exact ⟨a, P, e, hP, h.symm⟩
    · simp [hU, (hs i).2 a] at h
  have len := reduce_length U
  have sq : ((there (List.ofFn U)).map fun q => q.runs.length).sum = sumO List.length s := by
    rw [sumO_there]; unfold sumO
    exact Finset.sum_congr rfl fun i _ => by simp only [hU]; cases s i <;> rfl
  obtain ⟨g1, g3⟩ := hT.points (c + 1) (by omega) (by omega) (there (List.ofFn U)) (fun q hq => by
      obtain ⟨i, hi⟩ := reduce_mem hq
      obtain ⟨a, P, -, hP, rfl⟩ := Us i q hi
      obtain ⟨-, h1, h2⟩ := (hx i).here (m1.trans a)
      exact ⟨quest_ok A (H.ok i) H.few hc a ⟨h1, le_rfl, h2⟩ hP, rfl⟩) (reduce_pairwise fun i j ij q hq q' hq' => by
      obtain ⟨a, P, -, -, rfl⟩ := Us i q hq
      obtain ⟨a', P', -, -, rfl⟩ := Us j q' hq'
      exact quest_before A (H.ok i) (H.ok j) (H.ord i j ij) hc a ((hx i).here (m1.trans a)).2.2 ((hx j).here (m1.trans a')).2.1 P P') (len.trans H.small)
  rw [sq] at g3
  obtain ⟨v, v1, v2, v3, -⟩ := opt_fn (f := T.points (stationOf n C W K X u D (c + 1))) (U := U) (fun _ => 0) ⟨g1, g3.trans (Nat.mul_le_mul_left _ (show groupN κ cφ cρ ((there (List.ofFn U)).length + sumO List.length s) _ _ ≤ groupN κ cφ cρ (N + sumO List.length s) (C.I.own W u D).length (C.evts W u D (c + 1)) by unfold groupN; gcongr)), (by simp : _ ≤ 0)⟩
  obtain ⟨z0, z0'⟩ := zipT_spec (Prod.mk : Mid → Tail → Mid × Tail) (List.ofFn m) (List.ofFn x)
  rw [Grp.zipWith_ofFn] at z0
  obtain ⟨z1, z1'⟩ := zipT_spec (fun (p : Mid × Tail) (o : Option (List Piece)) => o.map fun P => (⟨p.1.i, p.2.1, p.2.1, p.1.loAt c, p.1.upAt c, P⟩ : Quest)) (List.ofFn fun i => (m i, x i)) (List.ofFn s)
  rw [Grp.zipWith_ofFn] at z1
  obtain ⟨z2, z2'⟩ := zipT_spec (fun (x : Tail) (r : Option Rep) => ((r.elim x.1 Rep.x, r :: x.2) : Tail)) (List.ofFn x) (List.ofFn v)
  rw [Grp.zipWith_ofFn] at z2
  rw [List.length_ofFn] at z0' z1' z2'
  refine ⟨fun i => ((v i).elim (x i).1 Rep.x, v i :: (x i).2), ?_, fun i => ?_, ?_⟩
  · unfold backS; simp only [val_bind, z0, z1]
    have : (optT ((envOf T n C W K X u D dep).T.points ((envOf T n C W K X u D dep).station c)) (List.ofFn U)).val = List.ofFn v := v1
    rw [this]; exact z2
  · have B := hx i
    have L1 : (v i :: (x i).2).length = C.t - c := by rw [List.length_cons, B.len]; omega
    -- the groups further east
    have O : ∀ g, c + 1 ≤ g → (v i :: (x i).2).getD (g - c) none = (x i).2.getD (g - (c + 1)) none := fun g h => by
      rw [show g - c = (g - (c + 1)) + 1 by omega, List.getD_cons_succ]
    by_cases a : C.fst c ≤ (m i).i
    · obtain ⟨P, e, -⟩ := (hs i).1 a
      obtain ⟨r, hv, r1, r2, r3⟩ : ∃ r, v i = some r ∧ (r.i = (m i).i ∧ r.z = (x i).1) ∧ RepOk C W (X.group (c + 1)) D (c + 1) r ∧ ToldM C W X D (m i) c r := by
        rcases v2 i with ⟨-, h⟩ | ⟨q, y, h1, h2, h3⟩
        · simp [hU, e] at h
        · obtain ⟨-, P', -, -, rfl⟩ := Us i q h1
          exact ⟨y, h2, h3.1, h3.2.1, h3.2.2⟩
      obtain ⟨h1, h2, h3⟩ := B.here (m1.trans a)
      refine ⟨fun _ => ?_, L1, fun g g1 g2 g3 => ?_, fun g g1 g2 g3 => ?_⟩
      · dsimp only
        rw [hv]
        refine ⟨?_, ?_, ?_⟩
        · unfold endOf; rw [if_neg (by omega), Nat.sub_self]; rfl
        · rw [low_cut hc]
          cases e1 : (m i).loAt c with
          | none => exact (rep_site r2).1
          | some r' =>
            obtain ⟨w, hw, a', k, k1, k2, k3, -⟩ := lo_rep (H.ok i) hc e1
            exact site_mono A ⟨by omega, by omega⟩ k r2 (by omega) (by rw [k3, r1.2]; exact (lo_le (H.ok i) hw (by omega) (m1.trans a')).trans h2)
        · rw [high_cut hc]
          cases e1 : (m i).upAt c with
          | none => exact (rep_site r2).2
          | some r' =>
            obtain ⟨w, hw, a', k, k1, k2, k3, -⟩ := up_rep (H.ok i) hc e1
            exact site_mono A ⟨by omega, by omega⟩ r2 k (by omega) (by rw [k3, r1.2]; exact h3.trans (le_up (H.ok i) hw (by omega) (m1.trans a')))
      · by_cases ge : g = c
        · subst ge
          refine ⟨r, by rw [Nat.sub_self, List.getD_cons_zero, hv], r2, r1.1, ?_, r3⟩
          rw [end_cons _ le_rfl, r1.2]; exact h1
        · obtain ⟨r', q1, q2, q3, q4, q5⟩ := B.on g (by omega) g2 g3
          exact ⟨r', by rw [← q1]; exact O g (by omega), q2, q3, by rw [end_cons _ (by omega)]; exact q4, q5⟩
      · rw [show (((v i).elim (x i).1 Rep.x, v i :: (x i).2) : Tail).2 = v i :: (x i).2 from rfl, O g (by by_contra q; exact g3 (by rwa [show g = c by omega]))]
        exact B.off g (by by_contra q; exact g3 (by rwa [show g = c by omega])) g2 g3
    · have hv : v i = none := by
        rcases v2 i with ⟨h, -⟩ | ⟨q, y, h1, h2, h3⟩
        · exact h
        · simp [hU, (hs i).2 a] at h1
      refine ⟨fun q => absurd q a, L1, fun g g1 g2 g3 => ?_, fun g g1 g2 g3 => ?_⟩
      · have ge : c + 1 ≤ g := by by_contra q; exact a (by rwa [show c = g by omega])
        obtain ⟨r', q1, q2, q3, q4, q5⟩ := B.on g ge g2 g3
        exact ⟨r', by rw [← q1]; exact O g ge, q2, q3, by rw [end_cons _ (by omega)]; exact q4, q5⟩
      · by_cases ge : g = c
        · subst ge; rw [Nat.sub_self]; exact hv
        · exact (O g (by omega)).trans (B.off g (by omega) g2 g3)
  · unfold backS; simp only [cost_bind, z0, z1]
    have e : (optT ((envOf T n C W K X u D dep).T.points ((envOf T n C W K X u D dep).station c)) (List.ofFn U)).val = List.ofFn v := v1
    have e' : (optT ((envOf T n C W K X u D dep).T.points ((envOf T n C W K X u D dep).station c)) (List.ofFn U)).cost ≤ _ := v3
    change _ + (_ + ((optT ((envOf T n C W K X u D dep).T.points ((envOf T n C W K X u D dep).station c)) (List.ofFn U)).cost + _)) ≤ _
    rw [e]
    omega

/-- **All groups on the way back.** -/
theorem backW_spec (A : At b n ω κ cφ cρ C W K X u D src) (hT : TrioOk n κ cφ cρ C W K X u D T M) (H : Depth n C W X D ψ m) (hd : 4 * n + 4 ≤ 2 ^ dep) (d1 : 1 ≤ dep) (hM : 1 ≤ M) :
    ∀ c ≤ C.t, ∀ x : Fin N → Tail, (∀ i, BackOk n C W K X u D T dep (m i) c (x i)) →
    ∃ y : Fin N → Tail, (backW EE (List.ofFn m) c (stack EE (List.ofFn m) c).tail (List.ofFn x)).val = List.ofFn y ∧ (∀ i, BackOk n C W K X u D T dep (m i) 0 (y i)) ∧
      (backW EE (List.ofFn m) c (stack EE (List.ofFn m) c).tail (List.ofFn x)).cost + 14 * M * dep * load κ cφ cρ C W u D N c ≤ 1 + 28 * M * dep * ∑ g ∈ Finset.range (c + 1), load κ cφ cρ C W u D N g := fun c => by
  induction c with
  | zero =>
    intro _ x hx
    refine ⟨x, rfl, hx, ?_⟩
    simp only [backW, cost_bind, cost_tick, cost_pure, Nat.zero_add, Finset.sum_range_one]
    have : 14 * M * dep * load κ cφ cρ C W u D N 0 ≤ 28 * M * dep * load κ cφ cρ C W u D N 0 := by gcongr; omega
    omega
  | succ c ih =>
    intro hc x hx
    obtain ⟨s, s1, s2, s3⟩ := states_ok A hT H hd d1 c (by omega)
    obtain ⟨y, y1, y2, y3⟩ := back_spec A hT H (by omega) s2 hx
    obtain ⟨z, z1, z2, z3⟩ := ih (by omega) y y2
    refine ⟨z, ?_, z2, ?_⟩
    · simp only [backW, val_bind, stack_tail, stack_head, s1, y1]; exact z1
    · simp only [backW, cost_bind, stack_tail, stack_head, s1, y1]
      have a := Nat.mul_le_mul_left M (group_load (κ := κ) (cρ := cρ) d1 s3)
      have q : 5 * N + 5 ≤ 5 * load κ cφ cρ C W u D N (c + 1) := le_trans (by unfold bulk; omega) (Nat.mul_le_mul_left 5 (bulk_load (cφ := cφ) (cρ := cρ) A.size.2.2))
      have k0 : 1 ≤ M * dep := Nat.mul_pos hM d1
      rw [Finset.sum_range_succ]
      set x' := load κ cφ cρ C W u D N c
      set y' := load κ cφ cρ C W u D N (c + 1)
      set S := ∑ g ∈ Finset.range (c + 1), load κ cφ cρ C W u D N g
      set R := (backW EE (List.ofFn m) c (stack EE (List.ofFn m) c).tail (List.ofFn y)).cost
      have a' : M * groupN κ cφ cρ (N + sumO List.length s) (C.I.own W u D).length (C.evts W u D (c + 1)) + 5 * N + 5 ≤ 14 * M * dep * (x' + y') := by
        calc _ ≤ M * (9 * dep * (x' + y')) + 5 * (M * dep * (x' + y')) := by
              have : y' ≤ M * dep * (x' + y') := le_trans (by omega) (Nat.le_mul_of_pos_left (x' + y') k0)
              omega
          _ = _ := by ring
      have z3 : R + 14 * M * dep * x' ≤ 1 + 28 * M * dep * S := z3
      calc _ ≤ 14 * M * dep * (x' + y') + R + 14 * M * dep * y' := by
            have := y3.trans a'
            omega
        _ = (R + 14 * M * dep * x') + 28 * M * dep * y' := by ring
        _ ≤ 1 + 28 * M * dep * S + 28 * M * dep * y' := Nat.add_le_add_right z3 _
        _ = _ := by ring

end

end RangeLIS.Short.Calcul
