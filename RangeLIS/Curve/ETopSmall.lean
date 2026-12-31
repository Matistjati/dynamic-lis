import RangeLIS.Curve.ETopStatements
import RangeLIS.Curve.ETopTape

/-!
# Small `n`: the structure that computes from scratch is right and has constant costs

**Paper:** a statement of the longer text (`thm:main`), `sec:epochs`.

`scratch_ask`: value and steps of one query; **`scratch_bounds`**: `CurveBounds` for all `n < n₀`, with the constant `30 n₀ lg n₀`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Top

open Steps
open DynLIS.CubeOuter (lg)
open DynLIS.CubeOuter.O2 (Tails tails_nil)
open RangeLIS.BelowHalf.Odds (tapes card_tapes)
open RangeLIS.Headline (prob)
open RangeLIS.PaperText.E (Op Adversary AllRight assignTimes policy arr lisT rangeLis_eq)

theorem partT_spec (M : Array ℤ) (l : ℕ) : ∀ (k : ℕ) (acc : List ℤ), l + k ≤ M.size → (partT M l k acc).val = (M.toList.drop l).take k ++ acc ∧ (partT M l k acc).cost = k + 1
  | 0, acc, _ => ⟨rfl, rfl⟩
  | k + 1, acc, h => by
    obtain ⟨v, c⟩ := partT_spec M l k (M.getD (l + k) 0 :: acc) (by omega)
    have g : (M.toList.drop l)[k]? = some (M.getD (l + k) 0) := by
      rw [List.getElem?_drop, Array.getElem?_toList, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]; rfl
    refine ⟨?_, ?_⟩
    · simp only [partT, val_bind]
      rw [v, List.take_add_one, g, List.append_assoc]; rfl
    · simp only [partT, cost_bind, cost_tick]
      rw [c]; omega

theorem tailsT_spec {N : ℕ} : ∀ (L : List ℤ) {t : Ordnode ℤ} {L₀ : List ℤ}, Tails t L₀ → (L₀ ++ L).length ≤ N → Tails (tailsT L t).val (L₀ ++ L) ∧ (tailsT L t).cost ≤ L.length * (20 * lg N + 1) + 1
  | [], t, L₀, h, _ => ⟨by rw [List.append_nil]; exact h, by simp only [tailsT, cost_bind, cost_tick, cost_pure, List.length_nil]; omega⟩
  | z :: L, t, L₀, h, hN => by
    have e : L₀ ++ z :: L = L₀ ++ [z] ++ L := by rw [List.append_assoc]; rfl
    rw [e] at hN ⊢
    obtain ⟨i1, i2⟩ := tailsT_spec L (h.push z) hN
    have c := h.push_cost (N := N) (by rw [List.length_append, List.length_append] at hN; omega) z
    refine ⟨by simp only [tailsT, val_bind]; exact i1, ?_⟩
    have m : (L.length + 1) * (20 * lg N + 1) = L.length * (20 * lg N + 1) + (20 * lg N + 1) := Nat.succ_mul _ _
    simp only [tailsT, cost_bind, cost_tick, List.length_cons, m]
    omega

/-- **One query.** -/
theorem scratch_ask {n : ℕ} (A : ℕ → ℤ) {l r : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ r) (h3 : r ≤ n) : (scratch.ask (arr n A).toArray (l - 1) (r - 1)).val = lisT A l r := by
  have len : (arr n A).length = n := by simp [arr]
  obtain ⟨v, -⟩ := partT_spec (arr n A).toArray (l - 1) (r - 1 + 1 - (l - 1)) [] (by rw [List.size_toArray, len]; omega)
  rw [List.append_nil] at v
  have t := (tailsT_spec (partT (arr n A).toArray (l - 1) (r - 1 + 1 - (l - 1)) []).val tails_nil le_rfl).1.size
  have e : (scratch.ask (arr n A).toArray (l - 1) (r - 1)).val = Ordnode.size (tailsT (partT (arr n A).toArray (l - 1) (r - 1 + 1 - (l - 1)) []).val .nil).val := by
    show (do tick; if r - 1 < l - 1 then return 0 else _ : Steps ℕ).val = _
    simp only [val_bind]
    rw [if_neg (by omega)]; rfl
  rw [e, t, List.nil_append, v, ← rangeLis_eq A h1 h2 h3]
  have s : vals (seg ((arr n A).map some) (l - 1) (r - 1 + 1)) = ((arr n A).drop (l - 1)).take (r - 1 + 1 - (l - 1)) := by
    rw [seg, ← List.map_take, ← List.map_drop, vals, List.filterMap_map]
    change List.filterMap some _ = _
    rw [List.filterMap_some, List.drop_take]
  rw [rangeLis, s]
  rfl

/-- Every query takes at most `26 n lg n` steps, whatever it asks for. -/
theorem scratch_cost {n : ℕ} (hn : 1 ≤ n) (M : Array ℤ) (hM : M.size = n) (l r : ℕ) (hr : r < n) : (scratch.ask M l r).cost ≤ 26 * (n * lg n) := by
  have l1 : 1 ≤ lg n := Nat.le_add_left _ _
  have nl : n ≤ n * lg n := Nat.le_mul_of_pos_right _ l1
  show (do tick; if r < l then return 0 else _ : Steps ℕ).cost ≤ _
  simp only [cost_bind, cost_tick]
  split_ifs with c
  · rw [cost_pure]; omega
  · obtain ⟨v, k⟩ := partT_spec M l (r + 1 - l) [] (by omega)
    have t := (tailsT_spec (N := n) (partT M l (r + 1 - l) []).val tails_nil (by rw [v, List.nil_append, List.append_nil, List.length_take]; omega)).2
    have len : (partT M l (r + 1 - l) []).val.length ≤ n := by rw [v, List.append_nil, List.length_take]; omega
    have g := Nat.mul_le_mul_right (20 * lg n + 1) len
    have e : n * (20 * lg n + 1) = 20 * (n * lg n) + n := by ring
    simp only [cost_bind, cost_tick, cost_pure]
    omega

theorem lg_le {n m : ℕ} (h : n ≤ m) : lg n ≤ lg m := Nat.succ_le_succ (Nat.log_mono_right (by omega))

/-- The constant for small `n`. -/
noncomputable def scratchK (n₀ : ℕ) : ℝ := ((30 * (n₀ * lg n₀) : ℕ) : ℝ)

theorem play_report (S : BelowHalf.Service (List Bool)) {adv : Adversary} (t : ℕ) (σ : S.State) (a : ℕ → ℤ) {seen : List (Option ℕ)} {l r : ℕ} (e : adv seen = .report l r) : PaperText.E.play S adv (t + 1) σ a seen =
    ⟨.report l r, a, some (S.ask σ (l - 1) (r - 1)).val, (S.ask σ (l - 1) (r - 1)).cost⟩ :: PaperText.E.play S adv t σ a (some (S.ask σ (l - 1) (r - 1)).val :: seen) := by rw [PaperText.E.play, e]
theorem play_assign (S : BelowHalf.Service (List Bool)) {adv : Adversary} (t : ℕ) (σ : S.State) (a : ℕ → ℤ) {seen : List (Option ℕ)} {p : ℕ} {y : ℤ} (e : adv seen = .assign p y) : PaperText.E.play S adv (t + 1) σ a seen =
    ⟨.assign p y, a, none, (S.assign σ (p - 1) y).cost⟩ :: PaperText.E.play S adv t (S.assign σ (p - 1) y).val (Function.update a p y) (none :: seen) := by rw [PaperText.E.play, e]

/-- **Runs**: right answers, and the steps. -/
theorem scratch_play {n : ℕ} (hn : 1 ≤ n) {adv : Adversary} (valid : ∀ seen, (adv seen).In n) : ∀ (t : ℕ) (a : ℕ → ℤ) (seen : List (Option ℕ)), let L := PaperText.E.play scratch adv t (arr n a).toArray a seen
    AllRight L ∧ (∀ x ∈ L, ∀ l r, x.op = .report l r → x.steps ≤ 26 * (n * lg n)) ∧ ∀ m, ((assignTimes L).take m).sum ≤ m
  | 0, _, _ => ⟨(fun _ h => by cases h), (fun _ h => by cases h), fun m => by simp [PaperText.E.play, assignTimes]⟩
  | t + 1, a, seen => by
    have v := valid seen
    cases e : adv seen with
    | report l r =>
      rw [e] at v
      obtain ⟨v1, v2, v3⟩ := v
      have len : (arr n a).length = n := by simp [arr]
      obtain ⟨i1, i2, i3⟩ := scratch_play hn valid t a (some (scratch.ask (arr n a).toArray (l - 1) (r - 1)).val :: seen)
      have p : PaperText.E.play scratch adv (t + 1) (arr n a).toArray a seen = ⟨.report l r, a, some (scratch.ask (arr n a).toArray (l - 1) (r - 1)).val, (scratch.ask (arr n a).toArray (l - 1) (r - 1)).cost⟩ ::
          PaperText.E.play scratch adv t (arr n a).toArray a (some (scratch.ask (arr n a).toArray (l - 1) (r - 1)).val :: seen) := play_report scratch t (arr n a).toArray a e
      rw [p]
      refine ⟨fun x hx l' r' hx' => ?_, fun x hx l' r' hx' => ?_, i3⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · cases hx'; exact congrArg some (scratch_ask a v1 v2 v3)
        · exact i1 x hx l' r' hx'
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact scratch_cost hn _ (by rw [List.size_toArray, len]) _ _ (by omega)
        · exact i2 x hx l' r' hx'
    | assign p y =>
      rw [e] at v
      obtain ⟨i1, i2, i3⟩ := scratch_play hn valid t (Function.update a p y) (none :: seen)
      have st : (scratch.assign (arr n a).toArray (p - 1) y).val = (arr n (Function.update a p y)).toArray := by
        rw [PaperText.E.arr_update v.1]; exact List.setIfInBounds_toArray ..
      have q : PaperText.E.play scratch adv (t + 1) (arr n a).toArray a seen = ⟨.assign p y, a, none, 1⟩ :: PaperText.E.play scratch adv t (arr n (Function.update a p y)).toArray (Function.update a p y) (none :: seen) := by
        rw [← st]; exact play_assign scratch t (arr n a).toArray a e
      rw [q]
      refine ⟨fun x hx l' r' hx' => ?_, fun x hx l' r' hx' => ?_, fun m => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · cases hx'
        · exact i1 x hx l' r' hx'
      · rcases List.mem_cons.1 hx with rfl | hx
        · cases hx'
        · exact i2 x hx l' r' hx'
      · cases m with
        | zero => exact Nat.zero_le _
        | succ m =>
          have := i3 m
          show (1 :: List.take m (assignTimes _)).sum ≤ _
          rw [List.sum_cons]; omega

theorem scratch_state {n : ℕ} (adv : Adversary) : ∀ (t : ℕ) (M : Array ℤ) (seen : List BelowHalf.Reply), M.size = n → (scratch.reach (policy adv) t M seen).1.size = n
  | 0, _, _, h => h
  | t + 1, M, seen, h => by
    have hs : policy adv seen = some (PaperText.E.toReq (adv (seen.map PaperText.E.ofReply))) := rfl
    refine (congrArg (fun r : scratch.State × List (ℕ × ℤ) => Array.size (α := ℤ) r.1) (BelowHalf.reach_some scratch hs t M)).trans ?_
    cases adv (seen.map PaperText.E.ofReply) with
    | report l r => exact scratch_state adv t M _ h
    | assign p y => exact scratch_state adv t (M.setIfInBounds (p - 1) y) _ (by rw [Array.size_setIfInBounds, h])

theorem prob_all {Ω : Type} {space : Finset Ω} (h : space.Nonempty) {p : Ω → Prop} (hp : ∀ ω, p ω) : prob space p = 1 := by
  classical
  unfold prob
  rw [Finset.filter_true_of_mem fun ω _ => hp ω]
  exact div_self (by exact_mod_cast (Finset.card_pos.2 h).ne')

/-- **The theorem for `n < n₀`.** -/
theorem scratch_bounds {n n₀ nb : ℕ} (hn : 1 ≤ n) (h : n < n₀) (B : ℝ) {X U V : ℝ} (hX : 1 ≤ X) (hU : 1 ≤ U) (hV : 1 ≤ V) :
    CurveBounds scratch (Sized.stored ⟨scratch, fun σ M => σ.size + 1 ≤ M ∧ ∀ l r, r < n → σ.size + (scratch.ask σ l r).cost ≤ M⟩) B (scratchK n₀) nb n X U V := by
  intro A adv valid
  have g : n * lg n ≤ n₀ * lg n₀ := Nat.mul_le_mul h.le (lg_le h.le)
  have nl : n ≤ n * lg n := Nat.le_mul_of_pos_right _ (Nat.le_add_left _ _)
  have len : (arr n A).length = n := by simp [arr]
  have k1 : (1 : ℝ) ≤ scratchK n₀ := by unfold scratchK; exact_mod_cast (by omega : 1 ≤ 30 * (n₀ * lg n₀))
  have up : ∀ {x : ℕ} {Y : ℝ}, 1 ≤ Y → x ≤ 30 * (n₀ * lg n₀) → (x : ℝ) ≤ scratchK n₀ * Y := fun hY hx =>
    (show _ ≤ scratchK n₀ by unfold scratchK; exact_mod_cast hx).trans (le_mul_of_one_le_right (by linarith) hY)
  have ne : (tapes nb).Nonempty := Finset.card_pos.1 (by rw [card_tapes]; positivity)
  have run := fun t => scratch_play hn valid t A []
  refine ⟨fun t _ => ?_, fun w _ => ⟨up hX (by show (arr n A).length + 1 ≤ _; omega), fun t => ⟨?_, fun x hx l r e => up hV (((run t).2.1 x hx l r e).trans (by omega)), fun m => ?_⟩⟩⟩
  · have : (0 : ℝ) ≤ (n : ℝ) ^ (-B) := by positivity
    exact le_trans (by linarith) (prob_all ne fun w => (run t).1).ge
  · have s := scratch_state (n := n) adv t (arr n A).toArray [] (by rw [List.size_toArray, len])
    refine ⟨27 * (n * lg n), up hX (by omega), ?_, fun l r hr => ?_⟩
    · show (scratch.reach (policy adv) t (arr n A).toArray []).1.size + 1 ≤ _
      omega
    · show (scratch.reach (policy adv) t (arr n A).toArray []).1.size + (scratch.ask (scratch.reach (policy adv) t (arr n A).toArray []).1 l r).cost ≤ _
      have := scratch_cost hn _ s l r hr
      omega
  · have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have c : (((assignTimes (PaperText.E.play scratch adv t (arr n A).toArray A [])).take m).sum : ℝ) ≤ m := by exact_mod_cast (run t).2.2 m
    refine c.trans ?_
    calc (m : ℝ) ≤ m * U := le_mul_of_one_le_right m0 hU
      _ ≤ X + m * U := by linarith
      _ ≤ _ := le_mul_of_one_le_left (by nlinarith) k1

end RangeLIS.Curve.Top
