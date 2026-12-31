import RangeLIS.Short.QueryInv
import RangeLIS.Short.PlanRoot

/-!
# lem:query: the outermost group

**Paper:** `sec:periods`, `sec:epochs`, `lem:query`.

* `root_steady`: each event has its own date.  `root_recent`: at most `D` events since the last save.
* `rootT_ok`: `ℓ_* = ⌈√(n/S)⌉`.  `root_score`: the extended transfer of the whole grid is the score.
* `root_sizes`: `n/S ≤ S R`, `S² R ≤ 2 n`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Query

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Truth Place rootPlace)
open RangeLIS.Curve.Above (aboveR aboveQ)
open RangeLIS.Curve.Text (L)
open DynLIS.CubeBlock.K3 (first first_range first_cost_le)
open DynLIS.CubeOuter (lg)
open WaveLIS (score)

variable {b : ℕ} {W : Truth} {N : Nums} {D e m : ℕ}

/-- A life with the commands of the root. -/
theorem root_cmd : ∀ {m : ℕ}, e + m ≤ W.es.length → ∀ k c, (rootCmds W.es D e m)[k]? = some c → c.1 = e + ((rootCmds W.es D e m).take (k + 1)).countP fun c => c.2.event?.isSome
  | m + 1, h, k, c, hk => by
    rw [rootCmds_succ (by omega)] at hk ⊢
    rcases Nat.lt_or_ge k (rootCmds W.es D e m).length with h1 | h1
    · rw [List.getElem?_append_left h1] at hk
      rw [List.take_append_of_le_length h1]
      exact root_cmd (by omega) k c hk
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [List.getElem?_append_right h1, Nat.add_sub_cancel_left] at hk
      rw [Nat.add_assoc, List.take_length_add_append, List.countP_append, rootCmds_events (by omega)]
      unfold rootStep at hk ⊢
      by_cases hd : (m + 1) % D = 0
      · rw [ite_eq_left hd] at hk ⊢
        match j, hk with
        | 0, hk => cases hk; simp [Cmd.event?]; omega
        | 1, hk => cases hk; simp [Cmd.event?]; omega
        | 2, hk => cases hk; simp [Cmd.event?]; omega
        | j + 3, hk => simp at hk
      · rw [ite_eq_right hd] at hk ⊢
        match j, hk with
        | 0, hk => cases hk; simp [Cmd.event?]; omega
        | j + 1, hk => simp at hk

theorem root_steady (h : e + m ≤ W.es.length) : Steady (rootLife N W D e m)
  | 0, _ => by rw [Life.date_zero]; simp [Life.events]
  | k + 1, hk => by
    obtain ⟨c, hc⟩ : ∃ c, (rootLife N W D e m).cs[k]? = some c := ⟨_, List.getElem?_eq_getElem hk⟩
    rw [Life.date_succ hc]
    exact root_cmd h k c hc

/-- The last save. -/
theorem root_last : ∀ {m : ℕ}, e + m ≤ W.es.length → (((rootCmds W.es D e m).filter fun c => c.2.isRenew).map Prod.fst).getLast?.getD e + m % D = e + m
  | 0, _ => by simp [rootCmds]
  | m + 1, h => by
    have ih := root_last (m := m) (by omega)
    rw [rootCmds_succ (by omega), List.filter_append, List.map_append]
    unfold rootStep
    by_cases hd : (m + 1) % D = 0
    · rw [ite_eq_left hd, hd]; simp [Cmd.isRenew]; omega
    · rw [ite_eq_right hd]
      have go : ¬ m % D + 1 = D := fun h => hd (mod_step.1 h)
      have e3 : (m + 1) % D = m % D + 1 := by
        rcases Nat.eq_zero_or_pos D with rfl | h
        · simp
        have h3 := Nat.mod_lt m h
        conv_lhs => rw [← Nat.div_add_mod m D, Nat.add_assoc, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by omega)
      have z : List.map Prod.fst (List.filter (fun c : ℕ × Cmd => c.2.isRenew) [(e + m + 1, Cmd.event W.es[e + m])]) = [] := rfl
      rw [z, List.append_nil, e3]
      omega

theorem root_recent (h : e + m ≤ W.es.length) (hD : 1 ≤ D) : (rootLife N W D e m).date (rootLife N W D e m).cs.length = e + m ∧ e + m - (rootLife N W D e m).saved (rootLife N W D e m).cs.length ≤ D ∧ ¬ (rootLife N W D e m).fin (rootLife N W D e m).cs.length := by
  refine ⟨?_, ?_, ?_⟩
  · rw [root_steady h _ le_rfl]
    unfold Life.events
    rw [List.take_length]
    exact congrArg (e + ·) (rootCmds_events h)
  · have l := root_last (D := D) h
    have : (rootLife N W D e m).saved (rootLife N W D e m).cs.length = (((rootCmds W.es D e m).filter fun c => c.2.isRenew).map Prod.fst).getLast?.getD e := by
      unfold Life.saved; rw [List.take_length]; rfl
    rw [this]
    have := Nat.mod_lt m hD
    omega
  · rintro ⟨d, f⟩
    rw [List.take_length] at f
    have pos : 0 < (rootLife N W D e m).cs.length := by
      rcases hl : (rootLife N W D e m).cs with _ | ⟨a, l⟩
      · rw [hl] at f; cases f
      · simp
    have g : (rootCmds W.es D e m)[(rootCmds W.es D e m).length - 1]? = some (d, .finish) := by rw [← List.getLast?_eq_getElem?]; exact f
    have := (rootCmds_finish h _ d g).1
    rw [List.getElem?_eq_none (by change 0 < (rootCmds W.es D e m).length at pos; omega)] at this
    cases this

/-! ### Numbers -/

theorem root_sizes {n S : ℕ} (hS : 1 ≤ S) (h : S ^ 2 ≤ n) : 1 ≤ aboveR n S ∧ n ≤ aboveR n S * S ^ 2 ∧ aboveR n S * S ^ 2 ≤ 2 * n := by
  have h0 : 0 < S ^ 2 := by positivity
  rw [aboveR_eq hS]
  refine ⟨(Nat.one_le_div_iff h0).2 (by omega), ?_, (Nat.div_mul_le_self _ _).trans (by omega)⟩
  have := Nat.lt_div_mul_add (a := n + S ^ 2 - 1) h0
  omega

/-- **`ℓ_* = ⌈√(n/S)⌉`.** -/
theorem rootT_ok {n S : ℕ} (hS : 1 ≤ S) (h : S ≤ n) : 1 ≤ (rootT n S).val ∧ n ≤ (rootT n S).val * (rootT n S).val * S ∧ (rootT n S).val ≤ aboveQ n S ∧ (rootT n S).cost ≤ 2 * lg n + 1 := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = aboveQ n S := ⟨_, rfl⟩
  have s0 : (0 : ℝ) < S := by exact_mod_cast hS
  have Qn : Q ≤ n := by rw [hQ]; exact (Curve.Above.Q_le hS h).2
  have Q1 : 1 ≤ Q := by
    rw [hQ]; exact Nat.one_le_ceil_iff.2 (lt_of_lt_of_le one_pos (Curve.Above.root_one hS h))
  have Q2 : n ≤ Q * Q * S := by
    have h1 : √((n : ℝ) / S) ≤ Q := by rw [hQ]; exact Nat.le_ceil _
    have h2 := (Real.sqrt_le_left (by positivity)).1 h1
    rw [div_le_iff₀ s0] at h2
    have : (n : ℝ) ≤ ((Q * Q * S : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  obtain ⟨p, hp⟩ : ∃ p : ℤ → Steps Bool, p = fun k => do tick; return decide ((n : ℤ) ≤ k * k * S) := ⟨_, rfl⟩
  have pv : ∀ k, (p k).val = true ↔ (n : ℤ) ≤ k * k * S := fun k => by rw [hp]; simp
  have up : DynLIS.CubeBlock.K3.Up 1 n p := fun i j h1 h2 h3 h4 => by
    rw [pv] at h4 ⊢
    exact h4.trans (mul_le_mul_of_nonneg_right (mul_le_mul h2 h2 (by omega) (by omega)) (by omega))
  have e : (rootT n S).val = (first 1 n p).val.toNat := by rw [hp]; rfl
  have c : (rootT n S).cost = (first 1 n p).cost := by rw [hp]; rfl
  obtain ⟨a1, a2⟩ := first_range p (show (1 : ℤ) ≤ n + 1 by omega)
  have a3 := (DynLIS.CubeBlock.K3.first_iff up (i := (Q : ℤ)) (by omega) (by omega)).1 ((pv _).2 (by exact_mod_cast Q2))
  have a4 := (pv _).1 ((DynLIS.CubeBlock.K3.first_iff up a1 (by omega)).2 le_rfl)
  have a5 := first_cost_le (p := p) (κ := 1) (N := n) (lo := 1) (hi := n) (by omega) fun i _ _ => by rw [hp]; simp
  rw [e, c]
  generalize (first 1 n p).val = v at a1 a2 a3 a4
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ v)
  rw [Int.toNat_natCast, ← hQ]
  exact ⟨by omega, by exact_mod_cast a4, by omega, by omega⟩

/-- **The score of the whole grid.** -/
theorem root_score (hW : W.Ok b) (e D : ℕ) {x z : ℤ} (h : Pairs (rootPlace W e) x z) : transAt W (rootPlace W e) D x z = (rootPlace W 0).score W D x z := by
  have h1 : transAt W (rootPlace W e) D x z = score (ptsOf W (rootPlace W e) D) ((rootPlace W e).a, x) ((rootPlace W e).b, z) := if_pos h.2.1
  rw [h1]
  refine (score_pop hW (Curve.Ind.file_one hW (I := rootPlace W e) D) fun c c1 c2 => ?_).trans rfl
  unfold Place.pop
  rw [Finset.mem_filter]
  refine and_iff_left ⟨⟨c1.1, c2.1⟩, lt_of_le_of_lt h.1 c1.2, c2.2.trans h.2.2⟩

end RangeLIS.Short.Query
