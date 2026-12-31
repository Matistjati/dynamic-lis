import RangeLIS.Curve.TProg
import RangeLIS.ProductIndex
import RangeLIS.CubeOuter.Contracts

/-!
# T5: the passes over lists (one element for each key, joining, a fold with an invariant)

**Paper:** `lem:dates`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open DynLIS.CubeOuter (lg)

variable {α β σ : Type}

theorem lg_one_le (n : ℕ) : 1 ≤ lg n := by unfold lg; omega

theorem le_two_pow_lg {m n : ℕ} (h : m ≤ n) : m ≤ 2 ^ lg n := by
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n + 2)
  unfold lg; rw [Nat.succ_eq_add_one] at this; omega

/-! ### One element for each key -/

theorem onceT_spec (key : α → ℕ) : ∀ L : List α, L.Pairwise (fun a b => key a ≤ key b) → let U := (onceT key L).val
    (∀ a ∈ U, a ∈ L) ∧ (∀ a ∈ L, ∃ b ∈ U, key b = key a) ∧ U.Pairwise (fun a b => key a < key b) ∧ U.length ≤ L.length ∧ (onceT key L).cost ≤ L.length + 1
  | [], _ => by simp [onceT]
  | [a], _ => by simp [onceT]
  | a :: b :: L, h => by
    have h1 := List.pairwise_cons.1 h
    obtain ⟨i1, i2, i3, i4, i5⟩ := onceT_spec key (b :: L) h1.2
    have hb : ∀ c ∈ (b :: L), key b ≤ key c := fun c hc => by
      rcases List.mem_cons.1 hc with rfl | hc
      · exact le_rfl
      · exact (List.pairwise_cons.1 h1.2).1 c hc
    have hab := h1.1 b List.mem_cons_self
    simp only [List.length_cons] at i4 i5
    by_cases e : key a = key b
    · simp only [onceT, val_bind, cost_bind, cost_tick, e, if_true, val_pure, cost_pure, List.length_cons]
      refine ⟨fun c hc => List.mem_cons_of_mem _ (i1 c hc), fun c hc => ?_, i3, by omega, by omega⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · obtain ⟨c', h3, h4⟩ := i2 b List.mem_cons_self
        exact ⟨c', h3, h4.trans e.symm⟩
      · exact i2 c hc
    · simp only [onceT, val_bind, cost_bind, cost_tick, e, if_false, val_pure, cost_pure, List.length_cons]
      refine ⟨fun c hc => ?_, fun c hc => ?_, List.pairwise_cons.2 ⟨fun c hc => ?_, i3⟩, by omega, by omega⟩
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (i1 c hc)
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨_, List.mem_cons_self, rfl⟩
        · obtain ⟨c', h3, h4⟩ := i2 c hc
          exact ⟨c', List.mem_cons_of_mem _ h3, h4⟩
      · have := hb c (i1 c hc); omega

/-- "deduplicate by sorting". -/
theorem uniqT_spec (key : α → ℕ) (L : List α) {n : ℕ} (hn : L.length ≤ n) : let U := (uniqT key L).val
    (∀ a ∈ U, a ∈ L) ∧ (∀ a ∈ L, ∃ b ∈ U, key b = key a) ∧ (U.map key).Nodup ∧ U.length ≤ L.length ∧ (uniqT key L).cost ≤ 16 * lg n * (L.length + 1) := by
  set le : α → α → Bool := fun a b => decide (key a ≤ key b) with hle
  have hv : (uniqT key L).val = (onceT key (msort le L.length L).1).val := by simp [uniqT, hle]
  have hs : (msort le L.length L).1.Pairwise (fun a b => key a ≤ key b) := by
    have := KP.msort_pairwise le (fun a b c => by simp only [hle, decide_eq_true_eq]; omega) (fun a b => by simp only [hle, Bool.or_eq_true, decide_eq_true_eq]; omega) L.length L le_rfl
    simpa [hle] using this
  have hp := msort_perm le L.length L
  obtain ⟨i1, i2, i3, i4, i5⟩ := onceT_spec key _ hs
  have hc : (uniqT key L).cost = L.length + 1 + (Charges.msortS le L.length L).cost + (onceT key (msort le L.length L).1).cost := by simp [uniqT, hle]; ring
  have c1 := Charges.msortS_cost le L.length L
  have c2 := msort_cost le L.length (lg n) L (le_two_pow_lg hn)
  have hl := lg_one_le n
  simp only
  rw [hv, hc]
  refine ⟨fun a ha => hp.mem_iff.1 (i1 a ha), fun a ha => i2 a (hp.mem_iff.2 ha), ?_, i4.trans hp.length_eq.le, ?_⟩
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact i3.imp fun h => h.ne
  · rw [hp.length_eq] at i5
    have e1 : 4 * L.length * lg n = 4 * (lg n * L.length) := by ring
    have e2 : 16 * lg n * (L.length + 1) = 16 * (lg n * L.length) + 16 * lg n := by ring
    have e3 : L.length ≤ lg n * L.length := Nat.le_mul_of_pos_left _ hl
    omega

/-! ### Joining, folding -/

theorem bindT_val (f : α → Steps (List β)) : ∀ L : List α, (bindT f L).val = L.flatMap fun a => (f a).val
  | [] => rfl
  | a :: L => by simp [bindT, bindT_val f L]

theorem bindT_cost (f : α → Steps (List β)) : ∀ L : List α, (bindT f L).cost = (L.map fun a => (f a).cost + (f a).val.length + 2).sum + 1
  | [] => rfl
  | a :: L => by simp [bindT, bindT_cost f L]; ring

/-- A fold keeps what each step keeps; the prices add up. -/
theorem foldT_spec (f : σ → α → Steps σ) (I : List α → σ → Prop) (c : α → ℕ) (L : List α)
    (step : ∀ (P : List α) (a : α) (s : σ), a ∈ L → I P s → I (P ++ [a]) (f s a).val ∧ (f s a).cost ≤ c a) :
    ∀ s, I [] s → I L (foldT f s L).val ∧ (foldT f s L).cost ≤ (L.map c).sum + L.length + 1 := by
  have key : ∀ (M P : List α), (∀ a ∈ M, a ∈ L) → ∀ s, I P s → I (P ++ M) (foldT f s M).val ∧ (foldT f s M).cost ≤ (M.map c).sum + M.length + 1 := by
    intro M
    induction M with
    | nil => intro P _ s hs; simpa [foldT] using hs
    | cons a M ih =>
      intro P hM s hs
      obtain ⟨h1, h2⟩ := step P a s (hM a List.mem_cons_self) hs
      obtain ⟨h3, h4⟩ := ih (P ++ [a]) (fun b hb => hM b (List.mem_cons_of_mem _ hb)) _ h1
      rw [List.append_assoc, List.singleton_append] at h3
      refine ⟨by simpa [foldT] using h3, ?_⟩
      simp only [foldT, cost_bind, cost_tick, val_bind, List.map_cons, List.sum_cons, List.length_cons]
      omega
  intro s hs
  simpa using key L [] (fun a h => h) s hs

/-! ### Sums over a part of a list -/

theorem sum_sublist_le {L M : List α} (h : L.Sublist M) (f : α → ℕ) : (L.map f).sum ≤ (M.map f).sum := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega

/-- Different members of a list have a sum that is at most that of the list. -/
theorem sum_subset_le {L M : List α} (hL : L.Nodup) (h : ∀ a ∈ L, a ∈ M) (f : α → ℕ) : (L.map f).sum ≤ (M.map f).sum := by
  classical
  obtain ⟨N, h1, h2⟩ := List.subperm_of_subset hL h
  rw [← (h1.map f).sum_eq]
  exact sum_sublist_le h2 f

end RangeLIS.Curve
