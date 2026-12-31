import RangeLIS.Machine.FinalNum
import RangeLIS.Machine.Problem

/-!
# A whole run against an adaptive policy, by certificates

* `costs`: every operation makes at most `2 (n + 2) Φ` counted steps, `Φ = Phi 153 n` (from `Worst.tradeoff`), which is below `lim` if `Big` holds. This is only for the condition `cost ≤ lim`; the
  bounds of the theorem come from `CorridorWorst`.
* `run_ok`: any two programs that are `Right`, any policy in range: from the state after the assignments `ops`, the next `m` operations give the right answers, within `t` steps for an assignment and
  `q` for a query. Here `AssignSafeStmt`, `QuerySafeStmt` are hypotheses.

Nothing about heaps and space here.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Top

open V RangeLIS.Corridor
open Final (Op Each Correct answer)

variable {σ : Setting} {n B E s : ℕ} {a₀ : _root_.RangeLIS.Arr}

/-! ### Everything is below the limit -/

theorem Big.steps (b : Big σ n B E s) : 2 * ((n + 2) * Phi 153 n) ≤ σ.lim := by
  refine le_trans ?_ b.room
  have h1 : n + 2 ≤ (n + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have h2 : Phi 153 n ≤ Phi 153 n ^ 2 := Nat.le_self_pow (by norm_num) _
  calc 2 * ((n + 2) * Phi 153 n) ≤ 2 ^ 20 * ((n + 2) ^ 4 * Phi 153 n ^ 2 * 1 * 1) := by
        rw [Nat.mul_one, Nat.mul_one]; exact Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul h1 h2)
    _ ≤ _ := by gcongr <;> omega

theorem Big.value (b : Big σ n B E s) : B ≤ σ.lim := by
  refine le_trans ?_ b.room
  have h1 : 1 ≤ (n + 2) ^ 4 * Phi 153 n ^ 2 := Nat.mul_pos (by positivity) (pow_pos (one_le_phi _ _) _)
  calc B ≤ 1 * (1 * (B + 2) * 1) := by omega
    _ ≤ _ := by gcongr <;> omega

theorem Big.fits (_ : Big σ n B E s) {z : ℤ} (h : z.natAbs ≤ σ.lim) : σ.fits z := σ.small z (h.trans σ.lim_le)

theorem Big.fits_value (b : Big σ n B E s) {y : ℤ} (h : |y| ≤ B) : σ.fits y := b.fits (le_trans (by rw [Int.abs_eq_natAbs] at h; exact_mod_cast h) b.value)

/-- Positions, and the period. -/
theorem Big.fits_pos (b : Big σ n B E s) {x : ℕ} (h : x ≤ n + 1) : σ.fits x := by
  have h1 : n + 2 ≤ (n + 2) * Phi 153 n := Nat.le_mul_of_pos_right _ (one_le_phi _ _)
  have := b.steps
  exact b.fits (by omega)

/-- **The counted steps of every operation**, in a form that fits `Big`. -/
theorem costs (hn : a₀.length = n) (hE : 1 ≤ E) (hE' : E ≤ n + 1) :
    (Worst.build corridor (Wrap.fixed E) (Worst.phiS 149) a₀).cost ≤ 2 * ((n + 2) * Phi 153 n) ∧ ∀ ops,
      (∀ l r, (Worst.query corridor (stateOf E a₀ ops) l r).cost ≤ 2 * ((n + 2) * Phi 153 n)) ∧
      ∀ x v, (Worst.assign corridor (stateOf E a₀ ops) x v).cost ≤ 2 * ((n + 2) * Phi 153 n) := by
  have h := Worst.tradeoff corridor_good (by norm_num : 2 ≤ 149) a₀ hn hE (Wrap.fixed_val E n) (Wrap.fixed_cost E n)
  have key : ∀ {x m : ℕ}, m ≤ x * Phi 153 n → x ≤ 2 * (n + 2) → m ≤ 2 * ((n + 2) * Phi 153 n) := fun h1 h2 => by
    rw [← Nat.mul_assoc]; exact h1.trans (Nat.mul_le_mul_right _ h2)
  refine ⟨key (h []).2.2.1 (by omega), fun ops => ⟨fun l r => key ((h ops).1 l r).2 ?_, fun x v => key ((h ops).2.2.2.1 x v) ?_⟩⟩
  · have := (h ops).2.1; omega
  · have := Nat.div_le_self n E; omega

/-- **Every operation is below the limit**: the hypothesis `cost ≤ lim` of the certificates, for preprocessing, queries and assignments. -/
theorem costs_lim (b : Big σ n B E s) (hn : a₀.length = n) : (Worst.build corridor (Wrap.fixed E) (Worst.phiS 149) a₀).cost ≤ σ.lim ∧ ∀ ops,
    (∀ l r, (Worst.query corridor (stateOf E a₀ ops) l r).cost ≤ σ.lim) ∧ ∀ x v, (Worst.assign corridor (stateOf E a₀ ops) x v).cost ≤ σ.lim :=
  let h := costs hn b.pos b.le
  ⟨h.1.trans b.steps, fun ops => ⟨fun l r => ((h.2 ops).1 l r).trans b.steps, fun x v => ((h.2 ops).2 x v).trans b.steps⟩⟩

/-- **`Big` is not empty**: for all `n`, `B`, `E`, `s` in range, with every constant `Q` for `Room`, on a machine of `Statement.lean`. (For the word size of the theorem: `setting_ok`.) -/
theorem big_exists (Q : ℕ) {n E : ℕ} (B s : ℕ) (hn : 1 ≤ n) (hE : 1 ≤ E) (hE' : E ≤ n + 1) : ∃ (L : ℕ) (σ : Setting), Sim.Matches σ ⟨L, []⟩ ∧ σ.Room Q ∧ Big σ n B E s := by
  obtain ⟨X, eX⟩ : ∃ X, X = 2 ^ 20 * ((n + 2) ^ 4 * Phi 153 n ^ 2 * (B + 2) * (s + 2)) := ⟨_, rfl⟩
  obtain ⟨m, em⟩ : ∃ m, m = X + Q + 200 := ⟨_, rfl⟩
  have h3 : m < 2 ^ m := Nat.lt_two_pow_self
  have hQ : (Q + 1) * (8 * m) ≤ 2 ^ (8 * m / 2 - 1) := by
    calc (Q + 1) * (8 * m) ≤ 2 ^ m * 2 ^ (m + 3) := Nat.mul_le_mul (by omega) (by rw [pow_add]; omega)
      _ = 2 ^ (2 * m + 3) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨σ, m1, m2, m3, m4, m5⟩ := Sim.exists_matches ⟨8 * m, []⟩ (show 1024 ≤ 8 * m by omega) (2 ^ (8 * m / 2)) 4 Q Nat.one_le_two_pow le_rfl
    (show 16 * 4 + 4 ≤ 8 * m by omega) hQ
  have e : σ.L = 8 * m := m1.word
  refine ⟨8 * m, σ, m1, m5, m2, m4, by rw [m3, e], hn, hE, hE', ?_⟩
  rw [m3, ← eX]
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

/-! ### The array and the operations -/

theorem ok_assign {x : ℕ} {v : Option ℤ} (h : (Op.assign x v).Ok n B) : x < n ∧ ∀ y, v = some y → |y| ≤ B := by
  cases v with
  | none => exact ⟨h, by rintro y ⟨⟩⟩
  | some y => exact ⟨h.1, by rintro _ ⟨⟩; exact h.2⟩

theorem OpsOk.snoc {ops : List (ℕ × Option ℤ)} {x : ℕ} {v : Option ℤ} (h : OpsOk n B ops) (h' : (Op.assign x v).Ok n B) : OpsOk n B (ops ++ [(x, v)]) := fun o ho => by
  rcases List.mem_append.1 ho with ho | ho
  · exact h o ho
  · rw [List.mem_singleton.1 ho]; exact ok_assign h'

theorem stateOf_snoc (ops : List (ℕ × Option ℤ)) (x : ℕ) (v : Option ℤ) :
    stateOf E a₀ (ops ++ [(x, v)]) = (Worst.assign corridor (stateOf E a₀ ops) x v).val := Worst.run_snoc a₀ ops (x, v)

theorem opsApply_snoc (ops : List (ℕ × Option ℤ)) (x : ℕ) (v : Option ℤ) :
    opsApply a₀ (ops ++ [(x, v)]) = Final.update (opsApply a₀ ops) (.assign x v) := by simp [opsApply, Final.update]

/-! ### The run -/

/-- **The next `m` operations.** `t`, `q`: bounds for the steps of the machine. -/
theorem run_ok {I P : V} {κ t q : ℕ} (R : Right I P κ σ) (b : Big σ n B E s) (hn : a₀.length = n) (hB : ∀ y, some y ∈ a₀ → |y| ≤ B)
    (hA : AssignSafeStmt) (hQ : QuerySafeStmt) {policy : List ℤ → Op} (ok : ∀ seen, (policy seen).Ok n B)
    (exact_ : ∀ ops l r, (Worst.query corridor (stateOf E a₀ ops) l r).val = rangeLis (opsApply a₀ ops) l r)
    (ht : ∀ ops x v, σ.L * (κ * ((Worst.assign corridor (stateOf E a₀ ops) x v).cost + 1)) ≤ t)
    (hq : ∀ ops l r, σ.L * (κ * ((Worst.query corridor (stateOf E a₀ ops) l r).cost + 1)) ≤ q) :
    ∀ (m : ℕ) (seen : List ℤ) (ops : List (ℕ × Option ℤ)) (d : V), ops.length + m ≤ s → OpsOk n B ops → StateR σ (stateOf E a₀ ops) d →
      ∃ es, Sim.EvRun σ P policy m d seen es ∧ Each t q es ∧ Correct answer (opsApply a₀ ops) es
  | 0, _, _, _, _, _, _ => ⟨[], rfl, fun _ h => by simp at h, trivial⟩
  | m + 1, seen, ops, d, hm, ho, hd => by
    have hk := ok seen
    have hc := (costs hn b.pos b.le).2 ops
    cases e : policy seen with
    | assign x v =>
      rw [e] at hk
      obtain ⟨hx, hv⟩ := ok_assign hk
      obtain ⟨d', h1, h2⟩ := R.assign _ x v d hd (b.fits_pos (by omega)) (fun y hy => b.fits_value (hv y hy))
        (hA σ n B E s a₀ ops x v b hn hB ho (by omega) hx hv) ((hc.2 x v).trans b.steps)
      rw [← stateOf_snoc] at h1
      obtain ⟨es, h3, h4, h5⟩ := run_ok R b hn hB hA hQ ok exact_ ht hq m (0 :: seen) _ d' (by simp; omega) (ho.snoc hk) h1
      refine ⟨⟨.assign x v, 0, t⟩ :: es, ⟨t, d', 0, es, by rw [e]; exact h2.mono (ht ops x v), by rw [e], h3⟩, ?_, ?_⟩
      · intro ev hev
        rcases List.mem_cons.1 hev with rfl | hev
        · exact le_rfl
        · exact h4 ev hev
      · rw [opsApply_snoc] at h5
        exact ⟨rfl, h5⟩
    | query l r =>
      rw [e] at hk
      have h2 := R.query _ l r d hd (b.fits_pos (by have := hk.1; omega)) (b.fits_pos (by have := hk.2; omega))
        (hQ σ n B E s a₀ ops l r b hn hB ho (by omega) hk.1 hk.2) ((hc.1 l r).trans b.steps)
      obtain ⟨es, h3, h4, h5⟩ := run_ok R b hn hB hA hQ ok exact_ ht hq m
        (((Worst.query corridor (stateOf E a₀ ops) l r).val : ℤ) :: seen) ops d (by omega) ho hd
      refine ⟨⟨.query l r, _, q⟩ :: es, ⟨q, d, _, es, by rw [e]; exact h2.mono (hq ops l r), by rw [e], h3⟩, ?_, ?_⟩
      · intro ev hev
        rcases List.mem_cons.1 hev with rfl | hev
        · exact le_rfl
        · exact h4 ev hev
      · refine ⟨?_, h5⟩
        change ((Worst.query corridor (stateOf E a₀ ops) l r).val : ℤ) = (answer (opsApply a₀ ops) (.query l r) : ℕ)
        rw [exact_, Final.answer_query]

end RangeLIS.Machine.Top
