import RangeLIS.Curve.ETopMain

/-!
# Empty cells

**Paper:** a statement of the longer text (`thm:main`), `sec:epochs`.

The structure for `2n` integers, used as in paper 2 (`botV`): for each cell a `z` that never changes and then its value, or `z`.
`downAdv`: the adversary for the integers; `cells_play`: both runs side by side; **`cells_of`**: the bounds for the cells, from those for the integers, for any service.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Top

open Steps
open RangeLIS.BelowHalf (Service)
open RangeLIS.Curve.Ind (Step)
open RangeLIS.BelowHalf.Odds (tapes)
open RangeLIS.Headline (prob)
open RangeLIS.PaperText (E.Adversary E.arr E.assignTimes)
open RangeLIS.PaperText.XGap (Arr Adv botV ofService cellsW CellsOk Vals editTimes low twice twiceS length_twice set_twice lis_twice)

/-- A request to the cells, for the integers (positions there count from 1). -/
def downOp (z : ℤ) : PaperText.XGap.Op (ℕ × Option ℤ) → PaperText.E.Op
  | .edit e => .assign (2 * e.1 + 2) (low z e.2)
  | .ask l r => .report (2 * l + 1) (2 * r + 2)

/-- The answers of the cells are one less. -/
def lessOne : List (Option ℕ) → List (Option ℕ) := List.map (Option.map fun k => k - 1)

def downAdv (z : ℤ) (adv : Adv (ℕ × Option ℤ)) : PaperText.E.Adversary := fun seen => downOp z (adv (lessOne seen))

variable {z : ℤ} {n : ℕ} {E : ℝ} {adv : Adv (ℕ × Option ℤ)}

theorem down_in (h : ∀ seen, CellsOk (z < ·) n (adv seen)) (seen : List (Option ℕ)) : (downAdv z adv seen).In (2 * n) := by
  have k := h (lessOne seen)
  unfold downAdv
  cases e : adv (lessOne seen) with
  | edit e' => rw [e] at k; have := k.1; exact ⟨by omega, by omega⟩
  | ask l r => rw [e] at k; obtain ⟨k1, k2⟩ := k; exact ⟨by omega, by omega, by omega⟩

/-- The array of the integers. -/
def flat (z : ℤ) (xs : Arr) : ℕ → ℤ := fun i => (twice z xs).getD (i - 1) z

theorem arr_flat {xs : Arr} (h : xs.length = n) : PaperText.E.arr (2 * n) (flat z xs) = twice z xs := by
  have l := length_twice z xs
  refine List.ext_getElem (by rw [PaperText.E.length_arr, l, h]) fun i i1 i2 => ?_
  simp only [PaperText.E.arr, flat, List.getElem_map, List.getElem_range, Nat.add_sub_cancel]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i2]; rfl

theorem vals_set {xs : Arr} (h : Vals (z < ·) xs) {p : ℕ} {c : Option ℤ} (hc : ∀ v, c = some v → z < v) : Vals (z < ·) (xs.set p c) := fun v hv =>
  (List.mem_or_eq_of_mem_set hv).elim (h v) fun e => hc v e.symm

theorem play_succ {τ α ε : Type} (V : PaperText.XGap.Dyn τ α ε) (W : PaperText.XGap.World α ε) (adv : Adv ε) (t : ℕ) (σ : V.State) (a : α) (seen : List (Option ℕ)) : PaperText.XGap.play V W adv (t + 1) σ a seen =
    (PaperText.XGap.serve V W σ a (adv seen)).2.2 :: PaperText.XGap.play V W adv t (PaperText.XGap.serve V W σ a (adv seen)).1 (PaperText.XGap.serve V W σ a (adv seen)).2.1 ((PaperText.XGap.serve V W σ a (adv seen)).2.2.ans :: seen) := rfl

/-- **The two runs.** -/
theorem cells_play (S : Service (List Bool)) (h : ∀ seen, CellsOk (z < ·) n (adv seen)) : ∀ (t : ℕ) (σ : S.State) (xs : Arr) (a : ℕ → ℤ) (seen : List (Option ℕ)), xs.length = n → Vals (z < ·) xs →
    PaperText.E.arr (2 * n) a = twice z xs →
    let L := PaperText.XGap.play (botV (ofService S) z) cellsW adv t σ xs (lessOne seen)
    let L' := PaperText.E.play S (downAdv z adv) t σ a seen
    (PaperText.E.AllRight L' → PaperText.XGap.AllRight cellsW L) ∧ editTimes L = (PaperText.E.assignTimes L').map (· + 1) ∧
      ∀ x ∈ L, ∀ l r, x.op = .ask l r → ∃ y ∈ L', (∃ l' r', y.op = .report l' r') ∧ x.steps = y.steps + 1
  | 0, σ, xs, a, seen, _, _, _ => ⟨fun _ _ h => (by cases h), rfl, fun _ h => (by cases h)⟩
  | t + 1, σ, xs, a, seen, hl, hv, ha => by
    have k := h (lessOne seen)
    cases e : adv (lessOne seen) with
    | edit d =>
      obtain ⟨p, c⟩ := d
      rw [e] at k
      obtain ⟨k1, k2⟩ := k
      have hd : downAdv z adv seen = .assign (2 * p + 2) (low z c) := by unfold downAdv; rw [e]; rfl
      obtain ⟨i1, i2, i3⟩ := cells_play S h t (S.assign σ (2 * p + 1) (low z c)).val (xs.set p c) (Function.update a (2 * p + 2) (low z c)) (none :: seen) (by rw [List.length_set, hl]) (vals_set hv k2)
        (by rw [PaperText.E.arr_update (by omega), ha]; exact set_twice z xs p c)
      have p1 : PaperText.XGap.play (botV (ofService S) z) cellsW adv (t + 1) σ xs (lessOne seen) = ⟨.edit (p, c), xs, none, 1 + (S.assign σ (2 * p + 1) (low z c)).cost⟩ ::
          PaperText.XGap.play (botV (ofService S) z) cellsW adv t (S.assign σ (2 * p + 1) (low z c)).val (xs.set p c) (lessOne (none :: seen)) := by
        refine (play_succ (botV (ofService S) z) cellsW adv t σ xs (lessOne seen)).trans ?_
        rw [e]; rfl
      have p2 : PaperText.E.play S (downAdv z adv) (t + 1) σ a seen = ⟨.assign (2 * p + 2) (low z c), a, none, (S.assign σ (2 * p + 1) (low z c)).cost⟩ ::
          PaperText.E.play S (downAdv z adv) t (S.assign σ (2 * p + 1) (low z c)).val (Function.update a (2 * p + 2) (low z c)) (none :: seen) := by
        rw [PaperText.E.play, hd]; rfl
      rw [p1, p2]
      refine ⟨fun R x hx l r hx' => ?_, ?_, fun x hx l r hx' => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · cases hx'
        · exact i1 (fun y hy => R y (List.mem_cons_of_mem _ hy)) x hx l r hx'
      · rw [times_assign, List.map_cons, ← i2, Nat.add_comm (S.assign σ (2 * p + 1) (low z c)).cost 1]; rfl
      · rcases List.mem_cons.1 hx with rfl | hx
        · cases hx'
        · obtain ⟨y, hy, r⟩ := i3 x hx l r hx'
          exact ⟨y, List.mem_cons_of_mem _ hy, r⟩
    | ask l r =>
      rw [e] at k
      obtain ⟨k1, k2⟩ := k
      have hd : downAdv z adv seen = .report (2 * l + 1) (2 * r + 2) := by unfold downAdv; rw [e]; rfl
      obtain ⟨i1, i2, i3⟩ := cells_play S h t σ xs a (some (S.ask σ (2 * l) (2 * r + 1)).val :: seen) hl hv ha
      have p1 : PaperText.XGap.play (botV (ofService S) z) cellsW adv (t + 1) σ xs (lessOne seen) = ⟨.ask l r, xs, some ((S.ask σ (2 * l) (2 * r + 1)).val - 1), 1 + ((S.ask σ (2 * l) (2 * r + 1)).cost + 0)⟩ ::
          PaperText.XGap.play (botV (ofService S) z) cellsW adv t σ xs (lessOne (some (S.ask σ (2 * l) (2 * r + 1)).val :: seen)) := by
        refine (play_succ (botV (ofService S) z) cellsW adv t σ xs (lessOne seen)).trans ?_
        rw [e]; rfl
      have p2 : PaperText.E.play S (downAdv z adv) (t + 1) σ a seen = ⟨.report (2 * l + 1) (2 * r + 2), a, some (S.ask σ (2 * l) (2 * r + 1)).val, (S.ask σ (2 * l) (2 * r + 1)).cost⟩ ::
          PaperText.E.play S (downAdv z adv) t σ a (some (S.ask σ (2 * l) (2 * r + 1)).val :: seen) := by
        rw [PaperText.E.play, hd]; rfl
      rw [p1, p2]
      refine ⟨fun R x hx l' r' hx' => ?_, ?_, fun x hx l' r' hx' => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · cases hx'
          have q := Option.some.inj (R _ List.mem_cons_self (2 * l + 1) (2 * r + 2) rfl)
          rw [← PaperText.E.rangeLis_eq (n := 2 * n) a (by omega) (by omega) (by omega), ha] at q
          have g := lis_twice hv k1 (by omega)
          rw [show 2 * l + 1 - 1 = 2 * l by omega, show 2 * r + 2 - 1 = 2 * r + 1 by omega, g] at q
          show some _ = some _
          rw [q]; rfl
        · exact i1 (fun y hy => R y (List.mem_cons_of_mem _ hy)) x hx l' r' hx'
      · rw [times_report, ← i2]; rfl
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨_, List.mem_cons_self, ⟨_, _, rfl⟩, by dsimp only; omega⟩
        · obtain ⟨y, hy, r⟩ := i3 x hx l' r' hx'
          exact ⟨y, List.mem_cons_of_mem _ hy, r⟩

theorem twiceS_spec (z : ℤ) : ∀ xs : Arr, (twiceS z xs).val = twice z xs ∧ (twiceS z xs).cost = xs.length + 1
  | [] => ⟨rfl, rfl⟩
  | c :: xs => by
    obtain ⟨a, b⟩ := twiceS_spec z xs
    exact ⟨by simp only [twiceS, val_bind, val_pure, a, twice], by simp only [twiceS, cost_bind, cost_tick, cost_pure, b, List.length_cons]; omega⟩

theorem sum_succ (L : List ℕ) (m : ℕ) : ((L.map (· + 1)).take m).sum ≤ (L.take m).sum + m := by
  rw [← List.map_take, List.sum_map_add]
  have : (L.take m).length ≤ m := by rw [List.length_take]; exact Nat.min_le_left _ _
  simpa using this

/-- **The state of the cells is the state of the integers.** -/
theorem cells_state (S : Service (List Bool)) : ∀ (t : ℕ) (σ : S.State) (xs : Arr) (seen : List (Option ℕ)) (seen' : List BelowHalf.Reply), seen'.map PaperText.E.ofReply = seen →
    cellState (botV (ofService S) z) adv t σ xs (lessOne seen) = (S.reach (PaperText.E.policy (downAdv z adv)) t σ seen').1
  | 0, _, _, _, _, _ => rfl
  | t + 1, σ, xs, seen, seen', hs => by
    have hp : PaperText.E.policy (downAdv z adv) seen' = some (PaperText.E.toReq (downOp z (adv (lessOne seen)))) := by unfold PaperText.E.policy downAdv; rw [hs]
    rw [BelowHalf.reach_some _ hp]
    refine (cellState_succ (botV (ofService S) z) adv t σ xs (lessOne seen)).trans ?_
    cases adv (lessOne seen) with
    | edit d => exact cells_state S t _ _ (none :: seen) _ (by rw [List.map_cons, hs]; rfl)
    | ask l r => exact cells_state S t _ _ (some _ :: seen) _ (by rw [List.map_cons, hs]; rfl)

/-- `(2n)^e ≤ 2^e' n^e`. -/
theorem two_pow_le {e : ℝ} (he : 0 ≤ e) (he' : e ≤ E) {n : ℕ} : (((2 * n : ℕ) : ℝ)) ^ e ≤ 2 ^ E * (n : ℝ) ^ e := by
  push_cast
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) he') (by positivity)

/-- **The bounds for the cells**, for any structure for `2n` integers. -/
theorem cells_of {Z : Sized} {B D a ε q : ℝ} {nb : ℕ} (hn : 1 ≤ n) (hB : 0 ≤ B) (hD : 0 ≤ D) (ha : 0 ≤ a) (ha' : a ≤ 1 + ε) (hε : 0 ≤ ε) (hq : 0 ≤ q) (hq' : q ≤ 1 + ε) (z : ℤ)
    (H : CurveBounds Z.S Z.stored B D nb (2 * n) (((2 * n : ℕ) : ℝ) ^ (1 + ε)) (((2 * n : ℕ) : ℝ) ^ a) (((2 * n : ℕ) : ℝ) ^ q)) {D' : ℝ} (hD' : D * 2 ^ (1 + ε) + 3 ≤ D') :
    CellBounds (botV (ofService Z.S) z) Z.holds z B D' nb n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ q) := by
  intro xs hl hv adv h
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n2 : (n : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by push_cast; linarith
  have x1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 + ε) := Real.one_le_rpow n1 (by linarith)
  have xa : (1 : ℝ) ≤ (n : ℝ) ^ a := Real.one_le_rpow n1 ha
  have xq : (1 : ℝ) ≤ (n : ℝ) ^ q := Real.one_le_rpow n1 hq
  have xn : (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
  have pX := mul_le_mul_of_nonneg_left (two_pow_le (e := 1 + ε) (E := 1 + ε) (n := n) (by linarith) le_rfl) hD
  have pU := mul_le_mul_of_nonneg_left (two_pow_le (e := a) (E := 1 + ε) (n := n) ha ha') hD
  have pQ := mul_le_mul_of_nonneg_left (two_pow_le (e := q) (E := 1 + ε) (n := n) hq hq') hD
  have gX := mul_le_mul_of_nonneg_right hD' (by linarith : 0 ≤ (n : ℝ) ^ (1 + ε))
  have gU := mul_le_mul_of_nonneg_right hD' (by linarith : 0 ≤ (n : ℝ) ^ a)
  have gQ := mul_le_mul_of_nonneg_right hD' (by linarith : 0 ≤ (n : ℝ) ^ q)
  obtain ⟨H1, H2⟩ := H (flat z xs) (downAdv z adv) (down_in h)
  have sv : ∀ w, ((botV (ofService Z.S) z).start w xs).val = (Z.S.start w (PaperText.E.arr (2 * n) (flat z xs))).val ∧ ((botV (ofService Z.S) z).start w xs).cost = n + 2 + (Z.S.start w (PaperText.E.arr (2 * n) (flat z xs))).cost := fun w => by
    obtain ⟨t1, t2⟩ := twiceS_spec z xs
    have e1 : ((botV (ofService Z.S) z).start w xs).val = (Z.S.start w (twiceS z xs).val).val := rfl
    have e2 : ((botV (ofService Z.S) z).start w xs).cost = 1 + ((twiceS z xs).cost + (Z.S.start w (twiceS z xs).val).cost) := rfl
    rw [e1, e2, t1, t2, hl, arr_flat hl]
    exact ⟨rfl, by omega⟩
  have both := fun w t => cells_play Z.S h t (Z.S.start w (PaperText.E.arr (2 * n) (flat z xs))).val xs (flat z xs) [] hl hv (arr_flat hl)
  refine ⟨fun t ht => ?_, fun w hw => ?_⟩
  · refine le_trans (sub_le_sub_left ?_ 1) ((H1 t (ht.trans (Real.rpow_le_rpow (by linarith) n2 hB))).trans (prob_more _ fun w R => ?_))
    · rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by linarith) n2 hB)
    · beta_reduce
      rw [(sv w).1]; exact (both w t).1 R
  · obtain ⟨s1, s2⟩ := H2 w hw
    refine ⟨?_, fun t => ?_⟩
    · rw [(sv w).2, Nat.cast_add, Nat.cast_add]
      push_cast at s1 pX ⊢
      linarith
    · obtain ⟨⟨M, m1, m2⟩, s3, s4⟩ := s2 t
      obtain ⟨-, b2, b3⟩ := both w t
      beta_reduce
      rw [(sv w).1]
      refine ⟨⟨M, by linarith, ?_⟩, fun x hx l r e => ?_, fun m => ?_⟩
      · rw [show cellState (botV (ofService Z.S) z) adv t (Z.S.start w (PaperText.E.arr (2 * n) (flat z xs))).val xs [] = (Z.S.reach (PaperText.E.policy (downAdv z adv)) t (Z.S.start w (PaperText.E.arr (2 * n) (flat z xs))).val []).1 from cells_state Z.S t _ xs [] [] rfl]
        exact m2
      · obtain ⟨y, hy, ⟨l', r', e'⟩, k⟩ := b3 x hx l r e
        have := s3 y hy l' r' e'
        rw [k, Nat.cast_add, Nat.cast_one]
        linarith
      · have c1 : ((editTimes (PaperText.XGap.play (botV (ofService Z.S) z) cellsW adv t (Z.S.start w (PaperText.E.arr (2 * n) (flat z xs))).val xs [])).take m).sum ≤
            ((PaperText.E.assignTimes (PaperText.E.play Z.S (downAdv z adv) t (Z.S.start w (PaperText.E.arr (2 * n) (flat z xs))).val (flat z xs) [])).take m).sum + m := by
          have := sum_succ (PaperText.E.assignTimes (PaperText.E.play Z.S (downAdv z adv) t (Z.S.start w (PaperText.E.arr (2 * n) (flat z xs))).val (flat z xs) [])) m
          rw [← b2] at this; exact this
        have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        have c2 := s4 m
        have c3 := mul_le_mul_of_nonneg_left pU m0
        have c4 : (m : ℝ) ≤ m * (n : ℝ) ^ a := le_mul_of_one_le_right m0 xa
        have c5 := mul_le_mul_of_nonneg_left gU m0
        refine (Nat.cast_le.2 c1).trans ?_
        rw [Nat.cast_add]
        linarith

/-- **The theorem for arrays with empty cells.** -/
theorem curve_cells_of {Φ : ℕ → Step} (h : CurveText Φ) : CurveCells Φ := by
  intro a ε B ha ha' hε hB
  obtain ⟨P, b, c, k, C, D, n₀, h⟩ := h a ε B ha ha' hε hB
  have D0 : 0 ≤ max D 0 := le_max_right _ _
  have c0 := curve_nonneg ha'
  have c1 : Rates.curve a ≤ 1 := max_le (by linarith) (by linarith)
  have p0 : 0 ≤ max D 0 * 2 ^ (1 + ε) := by positivity
  refine ⟨P, b, c, k, C, max D 0 * 2 ^ (1 + ε) + 3 + 64 * max D 0, n₀, fun n hn => ?_⟩
  obtain ⟨t, H⟩ := h (2 * n) (by omega)
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have l1 : 1 ≤ Real.logb 2 n := by rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; exact n2
  have l2 : Real.logb 2 ((2 * n : ℕ) : ℝ) = 1 + Real.logb 2 n := by push_cast; rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
  refine ⟨?_, fun z => cells_of (by omega) (by linarith) D0 ha.le (by linarith) hε.le (by linarith) (by linarith) z (H.more (le_max_left _ _) (by positivity) (by positivity) (by positivity)) (by linarith)⟩
  calc (tapeBits b (2 * n) : ℝ) ≤ D * Real.logb 2 ((2 * n : ℕ) : ℝ) ^ 6 := t
    _ ≤ max D 0 * (2 * Real.logb 2 n) ^ 6 := by
      rw [l2]
      exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by linarith) (by linarith) 6) (by positivity) D0
    _ = 64 * max D 0 * Real.logb 2 n ^ 6 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- **All three, from the parts of the step.** -/
theorem thm_curve : ThmCurve := fun Φ Ψ b₀ hP => by
  have h := curve_text_of Φ Ψ b₀ hP
  exact ⟨h, curve_third_of h, curve_cells_of h⟩

end RangeLIS.Curve.Top
