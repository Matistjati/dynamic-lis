import RangeLIS.PaperText.XGapDefs

/-!
# Requests that are fixed in advance are enough; and empty cells

* **`coupled`** (`Couple`): as long as all answers are right, an adversary sees the right answers, and these do not depend on the random bits.  So its requests are a list that is fixed in advance (`ideal`).
* **`bot_run`** (`BotStep`): `botV V b` on cells does what `V` does on twice as many integers.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap
open RangeLIS.Headline (prob)

theorem prob_up {Ω : Type} (space : Finset Ω) {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : prob space p ≤ prob space q := by
  classical
  unfold prob
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ fun ω _ hp => h ω hp)) (Nat.cast_nonneg _)

section runs
variable {τ α ε : Type} (V : Dyn τ α ε) (W : World α ε)

/-! ### Runs -/

theorem playOn_cons (σ : V.State) (a : α) (q : Op ε) (qs : List (Op ε)) :
    playOn V W σ a (q :: qs) = (serve V W σ a q).2.2 :: playOn V W (serve V W σ a q).1 (serve V W σ a q).2.1 qs := rfl

variable {V W} in
theorem playOn_edit {σ : V.State} {a : α} {e : ε} {qs : List (Op ε)} : playOn V W σ a (.edit e :: qs) = ⟨.edit e, a, none, (V.edit σ e).cost⟩ :: playOn V W (V.edit σ e).val (W.after a e) qs := rfl

variable {V W} in
theorem playOn_ask {σ : V.State} {a : α} {l r : ℕ} {qs : List (Op ε)} : playOn V W σ a (.ask l r :: qs) = ⟨.ask l r, a, some (V.ask σ l r).val, (V.ask σ l r).cost⟩ :: playOn V W σ a qs := rfl

/-- Every query of the run takes at most `B` steps. -/
def AsksLe (L : List (Done α ε)) (B : ℝ) : Prop := ∀ e ∈ L, ∀ l r, e.op = .ask l r → (e.steps : ℝ) ≤ B

section cons
variable {W} {L : List (Done α ε)} {a : α} {e : ε} {x : Option ℕ} {s l r : ℕ} {B : ℝ}

theorem right_edit : AllRight W (⟨.edit e, a, x, s⟩ :: L) ↔ AllRight W L := by
  simp [AllRight]

theorem right_ask : AllRight W (⟨.ask l r, a, x, s⟩ :: L) ↔ x = some (W.lis a l r) ∧ AllRight W L := by
  simp [AllRight]

theorem times_edit : editTimes (⟨.edit e, a, x, s⟩ :: L) = s :: editTimes L := rfl
theorem times_ask : editTimes (⟨.ask l r, a, x, s⟩ :: L) = editTimes L := rfl

theorem asks_edit : AsksLe (⟨.edit e, a, x, s⟩ :: L) B ↔ AsksLe L B := by
  simp [AsksLe]

theorem asks_ask : AsksLe (⟨.ask l r, a, x, s⟩ :: L) B ↔ (s : ℝ) ≤ B ∧ AsksLe L B := by
  simp [AsksLe]

end cons

theorem length_play (adv : Adv ε) : ∀ (t : ℕ) (σ : V.State) (a : α) (seen : List (Option ℕ)), (play V W adv t σ a seen).length = t
  | 0, _, _, _ => rfl
  | t + 1, σ, a, seen => by rw [play, List.length_cons, length_play adv t]

/-- A run is the run on the requests that were made. -/
theorem play_eq (adv : Adv ε) : ∀ (t : ℕ) (σ : V.State) (a : α) (seen : List (Option ℕ)), play V W adv t σ a seen = playOn V W σ a ((play V W adv t σ a seen).map Done.op)
  | 0, _, _, _ => rfl
  | t + 1, σ, a, seen => by
    have e : (serve V W σ a (adv seen)).2.2.op = adv seen := by cases adv seen <;> rfl
    simp only [play, List.map_cons, e]
    rw [playOn_cons, ← play_eq adv t]

theorem play_ok {Ok : Op ε → Prop} (adv : Adv ε) (h : ∀ seen, Ok (adv seen)) : ∀ (t : ℕ) (σ : V.State) (a : α) (seen : List (Option ℕ)), ∀ q ∈ (play V W adv t σ a seen).map Done.op, Ok q
  | 0, _, _, _, q, hq => by cases hq
  | t + 1, σ, a, seen, q, hq => by
    have e : (serve V W σ a (adv seen)).2.2.op = adv seen := by cases adv seen <;> rfl
    simp only [play, List.map_cons, e] at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h seen
    · exact play_ok adv h t _ _ _ q hq

/-- The requests of an adversary that sees the right answers. -/
def ideal (adv : Adv ε) : ℕ → α → List (Option ℕ) → List (Op ε)
  | 0, _, _ => []
  | t + 1, a, seen => match adv seen with
    | .edit e => .edit e :: ideal adv t (W.after a e) (none :: seen)
    | .ask l r => .ask l r :: ideal adv t a (some (W.lis a l r) :: seen)

theorem ideal_facts {Ok : Op ε → Prop} (adv : Adv ε) (h : ∀ seen, Ok (adv seen)) : ∀ (t : ℕ) (a : α) (seen : List (Option ℕ)), (ideal W adv t a seen).length = t ∧ ∀ q ∈ ideal W adv t a seen, Ok q
  | 0, _, _ => ⟨rfl, fun q hq => by cases hq⟩
  | t + 1, a, seen => by
    have hs := h seen
    rw [ideal]
    generalize adv seen = q at hs
    cases q with
    | edit e =>
      obtain ⟨h1, h2⟩ := ideal_facts adv h t (W.after a e) (none :: seen)
      exact ⟨by rw [List.length_cons, h1], fun q hq => (List.mem_cons.1 hq).elim (fun c => c ▸ hs) (h2 q)⟩
    | ask l r =>
      obtain ⟨h1, h2⟩ := ideal_facts adv h t a (some (W.lis a l r) :: seen)
      exact ⟨by rw [List.length_cons, h1], fun q hq => (List.mem_cons.1 hq).elim (fun c => c ▸ hs) (h2 q)⟩

/-- **If all answers to the ideal requests are right, these are the requests that the adversary makes.** -/
theorem play_ideal (adv : Adv ε) : ∀ (t : ℕ) (σ : V.State) (a : α) (seen : List (Option ℕ)), AllRight W (playOn V W σ a (ideal W adv t a seen)) →
    play V W adv t σ a seen = playOn V W σ a (ideal W adv t a seen)
  | 0, _, _, _, _ => rfl
  | t + 1, σ, a, seen, h => by
    rw [ideal] at h ⊢
    rw [play]
    cases k : adv seen with
    | edit e =>
      rw [k] at h
      simp only [playOn_cons, serve] at h ⊢
      rw [play_ideal adv t _ _ _ fun d hd => h d (List.mem_cons_of_mem _ hd)]
    | ask l r =>
      rw [k] at h
      simp only [playOn_cons, serve] at h ⊢
      have right : some (V.ask σ l r).val = some (W.lis a l r) := h _ List.mem_cons_self l r rfl
      rw [right, play_ideal adv t _ _ _ fun d hd => h d (List.mem_cons_of_mem _ hd)]

/-- The first `k` operations of one kind are those of a first part of the run. -/
theorem times_take (p : Done α ε → Bool) : ∀ (L : List (Done α ε)) (k : ℕ), ∃ m, ((L.filter p).map Done.steps).take k = ((L.take m).filter p).map Done.steps
  | [], k => ⟨0, by simp⟩
  | d :: L, 0 => ⟨0, by simp⟩
  | d :: L, k + 1 => by
    cases hd : p d with
    | true =>
      obtain ⟨m, hm⟩ := times_take p L k
      refine ⟨m + 1, ?_⟩
      simp only [List.take_succ_cons, List.filter_cons, hd, ite_true, List.map_cons]
      rw [hm]
    | false =>
      obtain ⟨m, hm⟩ := times_take p L (k + 1)
      refine ⟨m + 1, ?_⟩
      simp only [List.take_succ_cons, List.filter_cons, hd]
      exact hm

theorem editTimes_take (L : List (Done α ε)) (k : ℕ) : ∃ m, (editTimes L).take k = editTimes (L.take m) := times_take _ L k

theorem playOn_take : ∀ (qs : List (Op ε)) (m : ℕ) (σ : V.State) (a : α), (playOn V W σ a qs).take m = playOn V W σ a (qs.take m)
  | [], m, _, _ => by rw [List.take_nil]; exact List.take_nil
  | q :: qs, 0, _, _ => rfl
  | q :: qs, m + 1, σ, a => by rw [playOn_cons, List.take_succ_cons, List.take_succ_cons, playOn_cons, playOn_take qs m]

/-- **Right on fixed requests, so right against every adversary that sees the answers.** -/
theorem coupled {Init : α → Prop} {Ok : Op ε → Prop} {tapes : Finset τ} {T : ℕ} {δ P U Q : ℝ} (hU : 0 ≤ U) (F : Fixed V W Init Ok tapes T δ P U Q) : Against V W Init Ok tapes T δ P U Q where
  right a ha adv hadv t ht := by
    obtain ⟨h1, h2⟩ := ideal_facts W adv hadv t a []
    refine (F.right a ha _ h2 (h1.trans_le ht)).trans (prob_up _ fun ω h => ?_)
    rwa [play_ideal V W adv t _ a [] h]
  start := F.start
  edits ω hω a ha adv hadv t k := by
    obtain ⟨m, hm⟩ := editTimes_take (play V W adv t (V.start ω a).val a []) k
    have len : ((editTimes (play V W adv t (V.start ω a).val a [])).take k).length ≤ k := List.length_take_le _ _
    rw [hm, play_eq V W, playOn_take] at len ⊢
    refine (F.edits ω hω a ha _ fun q hq => play_ok V W adv hadv t _ a [] q (List.mem_of_mem_take hq)).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast len) hU
  asks ω hω a ha adv hadv t e he := by
    rw [play_eq V W] at he
    exact F.asks ω hω a ha _ (play_ok V W adv hadv t _ a []) e he

end runs

/-! ### Empty cells -/

section bot
variable {τ : Type} (V : Dyn τ (List ℤ) (ℕ × ℤ)) (b : ℤ)

theorem twiceS_spec : ∀ a : Arr, (twiceS b a).val = twice b a ∧ (twiceS b a).cost = a.length + 1
  | [] => ⟨rfl, rfl⟩
  | c :: a => by
    obtain ⟨h1, h2⟩ := twiceS_spec a
    simp only [twiceS, val_bind, val_pure, cost_bind, cost_tick, cost_pure, h1, h2, twice, List.length_cons, true_and]
    omega

theorem downB_ok {N : ℕ} {q : Op (ℕ × Option ℤ)} (h : CellsOk (b < ·) N q) : IntsOk (2 * N) (downB b q) := by
  cases q with
  | edit e => have := h.1; simp only [downB, IntsOk]; omega
  | ask l r => have := h.1; have := h.2; simp only [downB, IntsOk]; omega

theorem vals_set {ok : ℤ → Prop} {a : Arr} {p : ℕ} {c : Option ℤ} (h : Vals ok a) (hc : ∀ v, c = some v → ok v) : Vals ok (a.set p c) := fun v hv =>
  (List.mem_or_eq_of_mem_set hv).elim (h v) fun e => hc v e.symm

/-- What is compared: `L` is a run of `botV V b`, `L'` the run of `V`. -/
structure BotRel (B : ℝ) (L : List (Done Arr (ℕ × Option ℤ))) (L' : List (Done (List ℤ) (ℕ × ℤ))) : Prop where
  right : AllRight intsW L' → AllRight cellsW L
  number : (editTimes L).length = (editTimes L').length
  sum : (editTimes L).sum = (editTimes L').sum + (editTimes L').length
  asks : AsksLe L' B → AsksLe L (B + 1)

section rel
variable {B : ℝ} {L : List (Done Arr (ℕ × Option ℤ))} {L' : List (Done (List ℤ) (ℕ × ℤ))} {a : Arr} {A : List ℤ} {s s' l r l' r' x : ℕ}

theorem BotRel.edit (h : BotRel B L L') {e : ℕ × Option ℤ} {e' : ℕ × ℤ} (hs : s = s' + 1) : BotRel B (⟨.edit e, a, none, s⟩ :: L) (⟨.edit e', A, none, s'⟩ :: L') where
  right R := right_edit.2 (h.right (right_edit.1 R))
  number := by rw [times_edit, times_edit, List.length_cons, List.length_cons, h.number]
  sum := by rw [times_edit, times_edit, List.sum_cons, List.sum_cons, List.length_cons, h.sum, hs]; omega
  asks R := asks_edit.2 (h.asks (asks_edit.1 R))

theorem BotRel.ask (h : BotRel B L L') (hs : s = s' + 1) (hx : intsW.lis A l' r' = cellsW.lis a l r + 1) :
    BotRel B (⟨.ask l r, a, some (x - 1), s⟩ :: L) (⟨.ask l' r', A, some x, s'⟩ :: L') where
  right R := by
    obtain ⟨R1, R2⟩ := right_ask.1 R
    refine right_ask.2 ⟨?_, h.right R2⟩
    rw [Option.some.inj R1, hx]; rfl
  number := h.number
  sum := h.sum
  asks R := by
    obtain ⟨R1, R2⟩ := asks_ask.1 R
    refine asks_ask.2 ⟨?_, h.asks R2⟩
    rw [hs]; push_cast; linarith

end rel

/-- **The two runs together.** -/
theorem bot_run {N : ℕ} (B : ℝ) : ∀ (qs : List (Op (ℕ × Option ℤ))) (σ : V.State) (a : Arr), a.length = N → Vals (b < ·) a → (∀ q ∈ qs, CellsOk (b < ·) N q) →
    BotRel B (playOn (botV V b) cellsW σ a qs) (playOn V intsW σ (twice b a) (qs.map (downB b)))
  | [], _, _, _, _, _ => ⟨fun _ _ he => by (cases he), rfl, rfl, fun _ _ he => by (cases he)⟩
  | .edit c :: qs, σ, a, hN, ha, hq => by
    have hc := hq _ List.mem_cons_self
    have ih := bot_run B qs (V.edit σ (2 * c.1 + 1, low b c.2)).val (a.set c.1 c.2) (by rw [List.length_set, hN]) (vals_set ha hc.2) fun q h => hq q (List.mem_cons_of_mem _ h)
    have es : intsW.after (twice b a) (2 * c.1 + 1, low b c.2) = twice b (a.set c.1 c.2) := set_twice b a c.1 c.2
    rw [← es] at ih
    exact ih.edit (Nat.add_comm _ _)
  | .ask i j :: qs, σ, a, hN, ha, hq => by
    have hc : i ≤ j ∧ j < N := hq _ List.mem_cons_self
    have ih := bot_run B qs σ a hN ha fun q h => hq q (List.mem_cons_of_mem _ h)
    exact ih.ask (Nat.add_comm _ _) (lis_twice ha hc.1 (hN ▸ hc.2))

/-- **Empty cells for one assignment each.** -/
theorem bot_fixed {N : ℕ} {tapes : Finset τ} {T : ℕ} {δ P U Q : ℝ} (F : Fixed V intsW (fun A => A.length = 2 * N) (IntsOk (2 * N)) tapes T δ P U Q) :
    Fixed (botV V b) cellsW (fun a => a.length = N ∧ Vals (b < ·) a) (CellsOk (b < ·) N) tapes T δ (P + N + 2) (U + 1) (Q + 1) := by
  have sv : ∀ ω a, ((botV V b).start ω a).val = (V.start ω (twice b a)).val := fun ω a => by simp only [botV, val_bind, (twiceS_spec b a).1]
  have len : ∀ a : Arr, a.length = N → (twice b a).length = 2 * N := fun a h => by rw [length_twice, h]
  have ok : ∀ qs : List (Op (ℕ × Option ℤ)), (∀ q ∈ qs, CellsOk (b < ·) N q) → ∀ q ∈ qs.map (downB b), IntsOk (2 * N) q := fun qs h q hq => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact downB_ok b (h p hp)
  refine ⟨fun a ha qs hq hT => ?_, fun ω hω a ha => ?_, fun ω hω a ha qs hq => ?_, fun ω hω a ha qs hq => ?_⟩
  · refine (F.right _ (len a ha.1) _ (ok qs hq) (by rwa [List.length_map])).trans (prob_up _ fun ω h => ?_)
    rw [sv]
    exact (bot_run V b 0 qs _ a ha.1 ha.2 hq).right h
  · have h1 := F.start ω hω _ (len a ha.1)
    have h2 : ((botV V b).start ω a).cost = 1 + (N + 1) + (V.start ω (twice b a)).cost := by
      simp only [botV, val_bind, cost_bind, cost_tick, (twiceS_spec b a).1, (twiceS_spec b a).2, ha.1]; omega
    rw [h2]; push_cast; linarith
  · have h1 := F.edits ω hω _ (len a ha.1) _ (ok qs hq)
    obtain ⟨-, h2, h3, -⟩ := bot_run V b 0 qs (V.start ω (twice b a)).val a ha.1 ha.2 hq
    dsimp only at h1 ⊢
    rw [sv, h3, h2, Nat.cast_add, mul_add, mul_one]
    exact add_le_add h1 le_rfl
  · rw [sv]
    exact (bot_run V b Q qs (V.start ω (twice b a)).val a ha.1 ha.2 hq).asks (F.asks ω hω _ (len a ha.1) _ (ok qs hq))

end bot

end RangeLIS.PaperText.XGap
