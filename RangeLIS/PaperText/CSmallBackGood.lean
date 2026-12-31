import RangeLIS.PaperText.CSmallBackStates
import RangeLIS.PaperText.CSmall

/-!
# Copies in the background: from the invariants to the list

* `states_rep`, `unpaid_le`: **on the event of `thm_cube_program`** (`AllCovW`: the pivots cover the point sets of the true history) every whole state of the run has the invariant `RepW` of `DBackEvent.lean`.  By it a job has at most `M+1` units left, so every `unpaid` is at most `g(M+1)`, where `g` is the budget of a round.
  `RepW` needs the prices of the operations, which are proved for right copies only; so for other outcomes nothing is proved about `unpaid`.
* `Enough.wst`: from `KeptW` (every outcome) to the list `wst`, with any bound `D` for the numbers `unpaid`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Sizes

open RangeLIS.PaperText Steps DynLIS.CubeOuter DynLIS.CubeOuter.Slow RangeLIS.Corridor Background

variable {Q b E B : ℕ} {c : Par} {hS : 1 ≤ c.S} {A : Arr}

/-! ### On the event of the theorem: `unpaid` -/

section
variable {τ b1 lam β B g : ℕ} {b2 : ℕ → ℕ → ℕ} {χ : Fin Q → ℕ}

/-- The states of one assignment: as `assignW_spec`, but for the state between the two events as well. -/
theorem assign_rep (h2S : 2 ≤ c.S) (hB1 : unitCost c * c.S ≤ B) (hB : ∀ D r, IsScale c.S c.M D → 2 * c.S ≤ D → r * D ≤ c.M → unitCost c * (c.S + (r + 1) * (1 + D / c.S)) ≤ B)
    (hg : IsBudget c Q (lgY c.Y) (unitCost c) B (cubeJobPrice c Q) g) {s : SkelW} (hs : SkInvW c s) {a : ℕ × ℤ} (h1 : 1 ≤ a.1) (h2 : a.1 ≤ c.n) (h3 : |a.2| ≤ c.U)
    (hcov : ∀ p ∈ (c.skAssignW s a).pairs, Covered c.S c.M c.Y p.1 χ p.2) {T : WSt c Q (cubeScores c hS) (cubeDict c)} (hT : RepW c χ (cubeScores c hS) (cubeDict c) (lgY c.Y) g s T) :
    ∀ T' ∈ eventStatesW χ (4 * c.S * Q + c.S + 2) g a T, ∃ s', RepW c χ (cubeScores c hS) (cubeDict c) (lgY c.Y) g s' T' := by
  obtain ⟨l1, l2⟩ := legal_one (s := s.toSkel) h1 h2 h3
  have eA : T.A[a.1]! = s.A a.1 := hT.main.cells.2 _ h1 h2
  intro T' m
  unfold Par.skAssignW at hcov
  unfold eventStatesW at m
  rw [eA] at m
  by_cases h : (s.A a.1).isSome
  · rw [ite_eq_left h] at hcov m
    obtain ⟨i1, i2, i3, i4, -⟩ := skEventW_inv h2S hs (l1 h).1
    have L2 : Legal c.n c.U (c.skEventW s a.1 none).A a.1 (some a.2) true := by rw [i4]; exact (l1 h).2
    obtain ⟨j1, j2, -⟩ := skEventW_inv h2S i1 L2
    obtain ⟨u1, -⟩ := eventW_spec (B := B) (β := cubeJobPrice c Q) h2S (Nat.succ_pos _) (lgY_ok _) hB1 hB hg (cubeRowBuilder c hS Q) hs (l1 h).1 (fun p hp => hcov p (j2 hp)) hT
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, u1⟩
    · obtain rfl := List.mem_singleton.1 m
      exact ⟨_, (eventW_spec (B := B) (β := cubeJobPrice c Q) h2S (Nat.succ_pos _) (lgY_ok _) hB1 hB hg (cubeRowBuilder c hS Q) i1 L2 hcov u1).1⟩
  · rw [ite_eq_right h] at hcov m
    obtain rfl := List.mem_singleton.1 m
    exact ⟨_, (eventW_spec (B := B) (β := cubeJobPrice c Q) h2S (Nat.succ_pos _) (lgY_ok _) hB1 hB hg (cubeRowBuilder c hS Q) hs (l2 h) hcov hT).1⟩

/-- **All whole states of the run are right**, on the event of `thm_cube_program`. -/
theorem states_rep (h2S : 2 ≤ c.S) (hB1 : unitCost c * c.S ≤ B) (hB : ∀ D r, IsScale c.S c.M D → 2 * c.S ≤ D → r * D ≤ c.M → unitCost c * (c.S + (r + 1) * (1 + D / c.S)) ≤ B)
    (hg : IsBudget c Q (lgY c.Y) (unitCost c) B (cubeJobPrice c Q) g) (hA : Small c.n c.U A) {adv : List ℕ → ℕ × ℤ} (hadv : IsAdv c.n c.U adv) {T0 : WSt c Q (cubeScores c hS) (cubeDict c)}
    (hT : RepW c χ (cubeScores c hS) (cubeDict c) (lgY c.Y) g (c.skInitW A) T0) :
    ∀ t, c.AllCovW A adv t χ → ∀ T ∈ statesW χ (4 * c.S * Q + c.S + 2) g T0 adv t, ∃ s, RepW c χ (cubeScores c hS) (cubeDict c) (lgY c.Y) g s T
  | 0, _, T, h => by obtain rfl := List.mem_singleton.1 h; exact ⟨_, hT⟩
  | t+1, hχ, T, h => by
    obtain ⟨-, -, s3, -⟩ := trueW_inv h2S hA hadv (t+1)
    have hχ' : c.AllCovW A adv t χ := fun p hp => hχ p (s3 t (Nat.le_succ t) hp)
    rcases List.mem_append.1 h with h | h
    · exact states_rep h2S hB1 hB hg hA hadv hT t hχ' T h
    · obtain ⟨w1, -⟩ := runW_spec (B := B) (lam := lgY c.Y) h2S (Nat.succ_pos _) (lgY_ok _) hB1 hB hg (cubeRowBuilder c hS Q) hA hadv hχ' hT
      obtain ⟨r1, r2⟩ := w1 t le_rfl
      obtain ⟨a1, a2, a3⟩ := hadv (c.trueW A adv t).2
      rw [r2] at h
      exact assign_rep h2S hB1 hB hg (trueW_inv h2S hA hadv t).1 a1 a2 a3 hχ r1 T h
end

/-- **"At the order `R = M+1`" and `R` never grows**: at most `g(M+1)` steps of the present piece are not paid. -/
theorem unpaid_le {τ b1 lam g : ℕ} {b2 : ℕ → ℕ → ℕ} {χ : Fin Q → ℕ} {Sc : Scores c.S c.M c.Y τ b1 b2} {Dc : Dict c.Y τ} {H : Hist} {f : ℕ → ℕ} {j : JobW Q Sc Dc} (h : JobInv c χ Sc Dc lam g H f j) : j.cur.unpaid ≤ g * (c.M + 1) := by
  obtain ⟨-, R, ⟨H0, f0, s, r, l, -, h2, -, -, h5⟩, h6⟩ := h
  have hr : r ≤ c.M + 1 := by rcases h6 with h | h <;> omega
  exact h2.2.trans (Nat.mul_le_mul_left g hr)

/-! ### From the invariant to the list -/

/-- The tree of the cells. -/
theorem row_small {f : ℕ → Option ℤ} : ∀ {d : ℕ} {r : Row} {lo : ℕ}, Row.Is d r lo f → (∀ i v, lo ≤ i → f i = some v → |v| ≤ (B : ℤ)) → 2 ^ d ≤ B → Words.row B r
  | 0, .cell o, lo, h, hf, _ => by
    have h : o = f lo := h
    subst h
    cases e : f lo with
    | none => trivial
    | some v => exact hf lo v le_rfl e
  | d+1, .pair _ l r, lo, ⟨rfl, h1, h2⟩, hf, hd => by
    have p : 2 ^ d ≤ 2 ^ (d+1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ d)
    exact ⟨by exact_mod_cast p.trans hd, row_small h1 hf (p.trans hd), row_small h2 (fun i v hi => hf i v (by omega)) (p.trans hd)⟩
  | 0, .pair _ _ _, _, h, _, _ => h.elim
  | _+1, .cell _, _, h, _, _ => h.elim

theorem Enough.slot (r : Enough B b (2 * c.M) E) {e : ℕ} (he : e ≤ E) : ∀ {s : Slot Q (cubeScores c hS) (cubeDict c)}, agedK b e s → slot B c hS Q s
  | ⟨_, _, _⟩, ⟨g1, g2, g3⟩ => by
    have rb := r.base; have ra := r.age
    dsimp only at g3
    exact ⟨r.copy he g1, g2.tree (by exact_mod_cast rb), by omega⟩

theorem Enough.item {m : ℕ} (r : Enough B b m E) : ∀ {it : Item (cubeDict c)}, itemK b it → item B it
  | .ext _ _ _ _ _, ⟨h1, h2, h3, h4⟩ => by have rb := r.base; exact ⟨h1.tree (by exact_mod_cast rb), h2.tree (by exact_mod_cast rb), by omega, by omega⟩
  | .loc _ (_, _) _, ⟨h1, h2, h3⟩ => by have rb := r.base; dsimp only at h2 h3; exact ⟨h1.tree (by exact_mod_cast rb), by omega, by omega⟩

/-- **A job**, with a bound for `unpaid`. -/
theorem Enough.job (r : Enough B b (2 * c.M) E) (hM : c.M + 2 ≤ b) (hq : qq c.S ≤ b) {D : ℕ∞} : ∀ {j : JobW Q (cubeScores c hS) (cubeDict c)}, jobG b E j → (j.cur.unpaid : ℕ∞) ≤ D → job B D c hS Q j
  | ⟨⟨res, un⟩, ⟨q, hd, len⟩, n⟩, ⟨⟨⟨e, h1, h2⟩, h3, _, h5⟩, h6⟩, hD => by
    have ra := r.age
    dsimp only at h1 h2 h3 h5 h6 hD
    exact ⟨⟨r.slot (by omega) h1, hD⟩, ⟨fun x hx => r.item (h3 x hx), by omega, by omega⟩, by omega⟩

/-- The job of the slot `0`, which is not used. -/
theorem job_default {D : ℕ∞} : job B D c hS Q (default : JobW Q (cubeScores c hS) (cubeDict c)) :=
  ⟨⟨⟨fun _ h => absurd h List.not_mem_nil, trivial, Nat.zero_le _⟩, by change ((0 : ℕ) : ℕ∞) ≤ D; simp⟩, ⟨fun x hx => by change x ∈ #[] at hx; simp at hx, Nat.zero_le _, Nat.zero_le _⟩, Nat.zero_le _⟩

/-- An element of an array has a number. -/
theorem mem_get {α : Type} [Inhabited α] {a : Array α} {x : α} (h : x ∈ a) : ∃ i < a.size, a[i]! = x := by
  obtain ⟨i, hi, e⟩ := Array.mem_iff_getElem.1 h
  exact ⟨i, hi, by rw [getElem!_pos a i hi]; exact e⟩

/-- **The state without the random numbers.** -/
theorem Enough.wst (r : Enough B b (2 * c.M) E) (hM : 2 * c.M + 2 ≤ b) (hq : qq c.S ≤ b) (hU : c.U ≤ B) (hA : Small c.n c.U A) {T : WSt c Q (cubeScores c hS) (cubeDict c)} (h : KeptW b E A T) {D : ℕ∞}
    (hD : ∀ j, 1 ≤ j → j ≤ c.n' → (T.jb[j]!.cur.unpaid : ℕ∞) ≤ D) : wst B D c hS Q T := by
  have rb := r.base
  have M1 : c.M ≠ 0 := (Nat.pow_pos hS).ne'
  have pw : 2 ^ rowH c ≤ 2 * c.M := by unfold rowH; rw [pow_succ]; have := Nat.pow_log_le_self 2 M1; omega
  have hU' : (c.U : ℤ) ≤ B := by exact_mod_cast hU
  obtain ⟨A0, tl, cp, rw0, jb⟩ := T
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hD
  refine ⟨fun i v e => ?_, fun t ht => (h3 t ht).tree (by exact_mod_cast rb), fun s hs => ?_, fun x hx => ?_, fun j hj => ?_⟩
  · have hi := (Array.getElem?_eq_some_iff.1 e).1
    have e' := getElem!_pos A0 i hi
    rw [Array.getElem?_eq_getElem hi] at e
    have e := e'.trans (Option.some.inj e)
    refine le_trans ?_ hU'
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · exact h2 v e
    · have hn : i ≤ c.n := by have := h1.1; omega
      exact hA i v i0 hn ((h1.2 i i0 hn).symm.trans e)
  · obtain ⟨i, -, rfl⟩ := mem_get hs
    exact r.slot le_rfl (h4 i)
  · obtain ⟨i, hi, rfl⟩ := mem_get hx
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · rw [h6]; trivial
    · refine row_small (h7 i i0 (by omega)) (fun p v hp e => ?_) (by omega)
      unfold rowCell at e
      split_ifs at e with hc
      exact (hA p v (by omega) hc.2 e).trans hU'
  · obtain ⟨i, hi, rfl⟩ := mem_get hj
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · rw [h9]; exact job_default
    · exact r.job (by omega) hq (h10 i i0 (by omega)) (hD i i0 (by omega))

end RangeLIS.PaperText.Cube.Sizes
