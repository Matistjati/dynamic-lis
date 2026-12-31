import RangeLIS.PaperText.EAnswersRun
import RangeLIS.PaperText.EBelow

/-!
# `E*.lean`, part 39: the algorithm of the text answers right, with probability at least `1 - n^(-B)` (a section of an earlier version of the text, last paragraph; `thm:below` (a) for the text's own algorithm)
-/

namespace RangeLIS.PaperText.Below
open Finset

namespace Whole

open RangeLIS.Gap (slotN)
open RangeLIS.Headline (prob)
open E (arrAfter gridPts lisT Op Adversary)

/-! ### The sizes of the text -/

theorem exists_size (n : ℕ) : ∃ k, 1 ≤ k ∧ n ≤ (2 ^ k) ^ 9 := by
  refine ⟨n + 1, by omega, ?_⟩
  calc n ≤ 2 ^ (n + 1) := (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ ≤ (2 ^ (n + 1)) ^ 9 := Nat.le_self_pow (by norm_num) _

/-- **The sizes** (a section of an earlier version of the text): "We take `G = R³`, and `R` is the least power of two with `R ≥ 2` and `R³G² = R⁹ ≥ n`."  `X = slotN n` is the number of slots of the file. -/
def textPar (n : ℕ) : Par := ⟨2 ^ Nat.find (exists_size n), (2 ^ Nat.find (exists_size n)) ^ 3, n, slotN n⟩

theorem textPar_ok {n : ℕ} (hn : 1 ≤ n) : (textPar n).Ok := by
  obtain ⟨h1, h2⟩ := Nat.find_spec (exists_size n)
  obtain ⟨⟨f1, f2, -⟩, -⟩ := file_facts hn fun _ => 0
  refine ⟨Nat.le_self_pow (by omega) 2, le_rfl, ?_, hn, f1, f2⟩
  unfold textPar Par.S
  simp only
  generalize 2 ^ Nat.find (exists_size n) = R at h2
  exact h2.trans_eq (by ring)

/-! ### The run is the true history -/

section
variable {n : ℕ} {A : ℕ → ℤ}

/-- the adversary for `World`: there the newest answer is the last one -/
def advOf (adv : Adversary) (valid : ∀ seen, (adv seen).In n) (l : List (Option ℕ)) : {o : Op // o.In n} := ⟨adv l.reverse, valid _⟩

theorem events_in (hn : 1 ≤ n) (adv : List (Option ℕ) → {o : Op // o.In n}) : ∀ t, ∀ e ∈ (world n A).events adv t, EvIn (slotN n) n e
  | 0, _, h => by cases h
  | t + 1, e, h => by
    rcases List.mem_append.1 h with h | h
    · exact events_in hn adv t e h
    · change e ∈ evsOf n A _ _ at h
      revert h
      generalize adv ((world n A).hist adv t).2 = o
      obtain ⟨o, k⟩ := o
      cases o with
      | assign p y => exact fun h => (assign_points hn _ y k.1 k.2).2.2.1 e h
      | report l r => intro h; cases h

theorem events_prefix {Op Ans : Type} (W : World Op Ans) (adv : List Ans → Op) {s : ℕ} : ∀ {t : ℕ}, s ≤ t → ∃ r, W.events adv t = W.events adv s ++ r
  | 0, h => ⟨[], by rw [Nat.le_zero.1 h]; rfl⟩
  | t + 1, h => by
    rcases Nat.lt_or_ge t s with c | c
    · exact ⟨[], by rw [show s = t + 1 by omega, List.append_nil]⟩
    · obtain ⟨r, hr⟩ := events_prefix W adv c
      exact ⟨r ++ W.evs (W.hist adv t).1 (adv (W.hist adv t).2), by rw [← List.append_assoc, ← hr]; rfl⟩

variable {g : Par} {Q : ℕ} {χ : Fin Q → ℕ}

/-- One operation, if the answer to a report is right. -/
theorem operate_form (f : Asg g.n) (seen : List (Option ℕ)) (M : Mem g χ) (o : Op) (k : o.In g.n) (hread : ∀ l r, o = .report l r → M.read ((l : ℤ) - 1) r = lisT (arrAfter A f.1) l r) :
    operate o ((⟨fileAt g.n A f.1, M⟩ : Str g χ), arrAfter A f.1, seen.reverse) =
      ((⟨fileAt g.n A ((world g.n A).next f ⟨o, k⟩).1, ((world g.n A).evs f ⟨o, k⟩).foldl Mem.event M⟩ : Str g χ), arrAfter A ((world g.n A).next f ⟨o, k⟩).1,
        (seen ++ [(world g.n A).ans f ⟨o, k⟩]).reverse) := by
  rw [List.reverse_append]
  cases o with
  | assign h y =>
    change _ = ((⟨fileAt g.n A (f.1 ++ [(h, y)]), _⟩ : Str g χ), arrAfter A (f.1 ++ [(h, y)]), _)
    rw [fileAt_snoc, show arrAfter A (f.1 ++ [(h, y)]) = Function.update (arrAfter A f.1) h y by unfold arrAfter; rw [List.foldl_append]; rfl]
    rfl
  | report l r =>
    have := hread l r rfl
    change (_, _, some (M.read ((l : ℤ) - 1) r) :: _) = _
    rw [this]; rfl

/-- "by lem:piece, lem:route, lem:replay and (high-query) the next answer is right", in the true history: `es` are the events of `t` operations, all high rectangles are good while they are in use, in both grids. -/
theorem read_form (hg : g.Ok) (hX : g.X = slotN g.n) (A : ℕ → ℤ) (adv : List (Option ℕ) → {o : Op // o.In g.n}) {t s : ℕ} (hs : s ≤ t)
    (G1 : GoodHist χ g.X g.n ((world g.n A).pts (world g.n A).init) ((world g.n A).events adv t))
    (G2 : GoodHist χ g.X g.n (turn g.X g.n ((world g.n A).pts (world g.n A).init)) (((world g.n A).events adv t).map (Ev.turn g.X g.n))) {l r : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ r) (h3 : r ≤ g.n) :
    (((world g.n A).events adv s).foldl Mem.event (Mem.new g χ ((world g.n A).pts (world g.n A).init))).read ((l : ℤ) - 1) r = lisT (arrAfter A ((world g.n A).hist adv s).1.1) l r := by
  have ok := world_ok hg.pos A
  obtain ⟨rest, e⟩ := events_prefix (world g.n A) adv hs
  obtain ⟨o1, o2, -⟩ := ok.hist (adv := adv) s
  have fact := ((file_facts hg.pos A).2 _ ((world g.n A).hist adv s).1.2).1
  have grid : InGrid g.X g.n ((world g.n A).pts (world g.n A).init) := by
    rw [hX]; exact in_grid ((file_facts hg.pos A).2 [] fun _ h => by cases h).1.1
  have G1' := goodHist_take (s := rest) (by rw [← e]; exact G1)
  have G2' := goodHist_take (p := ((world g.n A).events adv s).map (Ev.turn g.X g.n)) (s := rest.map (Ev.turn g.X g.n)) (by rw [← List.map_append, ← e]; exact G2)
  rw [Mem.read_right hg ok.one o1 G1' G2' grid (fun e he => by rw [hX]; exact events_in hg.pos _ s e he) (by omega) (by omega) (by omega)]
  rw [← o2, E.eq_below_answer fact.1 fact.2 h1 h3, ch_same, hX]
  rfl

/-- **"The operations are those of the true history"**: the state of the run after `s` operations, by induction, "as long as they have been right". -/
theorem play_form (hg : g.Ok) (hX : g.X = slotN g.n) (A : ℕ → ℤ) {adv : Adversary} (valid : ∀ seen, (adv seen).In g.n) {t : ℕ}
    (G1 : GoodHist χ g.X g.n ((world g.n A).pts (world g.n A).init) ((world g.n A).events (advOf adv valid) t))
    (G2 : GoodHist χ g.X g.n (turn g.X g.n ((world g.n A).pts (world g.n A).init)) (((world g.n A).events (advOf adv valid) t).map (Ev.turn g.X g.n))) :
    ∀ s ≤ t, play g χ A adv s = ((⟨fileAt g.n A ((world g.n A).hist (advOf adv valid) s).1.1,
        ((world g.n A).events (advOf adv valid) s).foldl Mem.event (Mem.new g χ ((world g.n A).pts (world g.n A).init))⟩ : Str g χ),
      arrAfter A ((world g.n A).hist (advOf adv valid) s).1.1, ((world g.n A).hist (advOf adv valid) s).2.reverse)
  | 0, _ => by
    change (Str.start g χ A, A, []) = _
    unfold Str.start
    simp only
    rw [hX]; rfl
  | s + 1, hs => by
    have i1 := play_form hg hX A valid G1 G2 s (by omega)
    change operate (adv (play g χ A adv s).2.2) (play g χ A adv s) = _
    rw [i1]
    change operate (adv ((world g.n A).hist (advOf adv valid) s).2.reverse) _ = _
    have k := valid ((world g.n A).hist (advOf adv valid) s).2.reverse
    refine (operate_form ((world g.n A).hist (advOf adv valid) s).1 ((world g.n A).hist (advOf adv valid) s).2 _ _ k fun l r e => ?_).trans ?_
    · rw [e] at k; exact read_form hg hX A _ (by omega) G1 G2 k.1 k.2.1 k.2.2
    change _ = ((⟨_, ((world g.n A).events (advOf adv valid) s ++ _).foldl Mem.event _⟩ : Str g χ), _, _)
    rw [List.foldl_append]
    rfl
end

/-! ### The theorem -/

theorem pr_prob {Q b : ℕ} (p : Omega Q b → Prop) : Pr {χ | p χ} = prob univ p := by
  classical
  rw [Pr_eq]; unfold prob
  rw [show (univ : Finset (Omega Q b)).card = (2 ^ b) ^ Q by simp]

/-- the theorem for a natural number `B` and any sizes with (sizes) and `G ≥ R³` -/
theorem right_nat {g : Par} (hg : g.Ok) (hX : g.X = slotN g.n) (B : ℕ) (A : ℕ → ℤ) {adv : Adversary} (valid : ∀ seen, (adv seen).In g.n) {t : ℕ} (ht : t ≤ g.n ^ B) :
    1 - (g.n : ℝ) ^ (-(B : ℝ)) ≤ prob univ fun χ : Omega (QQ B g.n) (bits g.n) => AllRight g (num χ) A adv t := by
  have main := lem_below_history B g.n (slotN g.n) hg.pos (file_facts hg.pos A).1.2.1 (world g.n A) (world_ok hg.pos A) (advOf adv valid) t ht
  rw [← pr_prob]
  refine main.trans (Pr_mono fun χ hχ => ?_)
  rw [Set.mem_ofPred_eq] at hχ ⊢
  obtain ⟨G1, G2⟩ := goodHist_of_use hχ
  rw [← hX] at G1 G2
  intro s hs l r e
  have k := valid (play g (num χ) A adv s).2.2
  rw [e] at k
  rw [play_form hg hX A valid G1 G2 s hs.le]
  exact read_form hg hX A _ hs.le G1 G2 k.1 k.2.1 k.2.2

/-- **"Then all answers are right", with probability at least `1 - n^(-B)`, for the text's own algorithm** (a section of an earlier version of the text, last paragraph; part (a) of `thm:below`: "Consider any initial array, any adversary that chooses every
operation from the answers reported so far, and any number `t ≤ n^B` of operations. With probability at least `1 - n^(-B)` all answers are right.")

The algorithm is `play (textPar n) χ`: the file of lem:file (`buildS`, `assignS`); epochs of `E` events, also in the middle of an assignment, each with its snapshot, the outer partition with `P = S²`, `V = H`; a small piece for each leaf;
`Q` layers with two routes each for each high rectangle; two routes, saved states and a log for each low rectangle (`EAnswersDefs.lean`); a query goes down the tree to its term and reads it by the rule of its kind (`Epoch.read`).
The random numbers are `Q = 8(3B+12)b` numbers of `b = ⌈log₂ 64(n+2)⌉` bits, drawn once at the beginning, uniform and independent; all high rectangles of both levels and both grids use the same ones.
`B` is real; "We may assume that `B` is an integer": the numbers are those for `⌈B⌉`.
Differences: at five places a value that the text reads from a structure is taken from its definition: (1), (2) the short transfers and the legs in a leaf of the outer level; (3) the start profiles of the routes; (4) the values of terms and pivots inside the pieces of a route;
(5) `T₀`, ranks and layers at the birth of a partition. The top of `EAnswersDefs.lean` says for each which theorem covers the structure of the text. In case (1), a pair in a leaf or a low rectangle of the small piece of an outer leaf, the answer is right by definition.
So nothing is said here about the time: see `thm_below` (the program of the library) and `lem_piece_time`; `lem_route_event` and `lem_replay` count piece operations.
The limits for the steps ("If another computation exceeds its limit, we stop it") are not in this algorithm: in the good case, which is the one counted here, "no limit is reached". An adversary with coins: `text_answers_coins`, `text_answers_mixture`. -/
theorem _root_.RangeLIS.PaperText.text_answers (B : ℝ) (_ : 1 ≤ B) {n : ℕ} (hn : 1 ≤ n) (A : ℕ → ℤ) (adv : Adversary) (valid : ∀ seen, (adv seen).In n) (t : ℕ) (ht : (t : ℝ) ≤ (n : ℝ) ^ B) :
    1 - (n : ℝ) ^ (-B) ≤ prob univ fun χ : Omega (QQ ⌈B⌉₊ n) (bits n) => AllRight (textPar n) (num χ) A adv t := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have Bc : B ≤ ⌈B⌉₊ := Nat.le_ceil B
  have ht' : t ≤ n ^ ⌈B⌉₊ := by
    have : (t : ℝ) ≤ ((n ^ ⌈B⌉₊ : ℕ) : ℝ) := by
      push_cast; rw [← Real.rpow_natCast]; exact ht.trans (Real.rpow_le_rpow_of_exponent_le n1 Bc)
    exact_mod_cast this
  exact (sub_le_sub_left (Real.rpow_le_rpow_of_exponent_le n1 (neg_le_neg Bc)) 1).trans (right_nat (textPar_ok hn) rfl ⌈B⌉₊ A valid ht')

/-- **The same for an adversary with coins**: "one with random decisions of its own is a mixture of such functions".  It draws `c` from a finite set, uniformly and independently of the random numbers of the structure, and then plays `adv c`. -/
theorem _root_.RangeLIS.PaperText.text_answers_coins (B : ℝ) (hB : 1 ≤ B) {n : ℕ} (hn : 1 ≤ n) (A : ℕ → ℤ) {Γ : Type*} (coins : Finset Γ) (ne : coins.Nonempty) (adv : Γ → Adversary)
    (valid : ∀ c ∈ coins, ∀ seen, (adv c seen).In n) (t : ℕ) (ht : (t : ℝ) ≤ (n : ℝ) ^ B) :
    1 - (n : ℝ) ^ (-B) ≤ prob (coins ×ˢ (univ : Finset (Omega (QQ ⌈B⌉₊ n) (bits n)))) fun x => AllRight (textPar n) (num x.2) A (adv x.1) t :=
  E.prob_coins (p := fun c χ => AllRight (textPar n) (num χ) A (adv c) t) ne _ fun c hc => text_answers B hB hn A (adv c) (valid c hc) t ht

/-- The same for any mixture of finitely many adversaries, with weights `w c`: the probability of "all answers are right" is the sum of `w c · Pr(all right against adv c)`. -/
theorem _root_.RangeLIS.PaperText.text_answers_mixture (B : ℝ) (hB : 1 ≤ B) {n : ℕ} (hn : 1 ≤ n) (A : ℕ → ℤ) {Γ : Type*} (coins : Finset Γ) (w : Γ → ℝ) (w0 : ∀ c ∈ coins, 0 ≤ w c)
    (w1 : ∑ c ∈ coins, w c = 1) (adv : Γ → Adversary) (valid : ∀ c ∈ coins, ∀ seen, (adv c seen).In n) (t : ℕ) (ht : (t : ℝ) ≤ (n : ℝ) ^ B) :
    1 - (n : ℝ) ^ (-B) ≤ ∑ c ∈ coins, w c * prob univ fun χ : Omega (QQ ⌈B⌉₊ n) (bits n) => AllRight (textPar n) (num χ) A (adv c) t := by
  calc 1 - (n : ℝ) ^ (-B) = ∑ c ∈ coins, w c * (1 - (n : ℝ) ^ (-B)) := by rw [← sum_mul, w1, one_mul]
    _ ≤ _ := sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (text_answers B hB hn A (adv c) (valid c hc) t ht) (w0 c hc)

/-! ### The statement says something -/

/-- The first answer: for the adversary that asks for `LIS(A[l..r])` at once, `AllRight` says that the structure that was just built answers this number. -/
example (g : Par) {Q : ℕ} (χ : Fin Q → ℕ) (A : ℕ → ℤ) (l r : ℕ) (h : AllRight g χ A (fun _ => .report l r) 1) : (Str.start g χ A).ask l r = lisT A l r := h 0 one_pos l r rfl

/-- The answer after an assignment is the one for the new array. -/
example (g : Par) {Q : ℕ} (χ : Fin Q → ℕ) (A : ℕ → ℤ) (h l r : ℕ) (y : ℤ) (H : AllRight g χ A (fun seen => if seen = [] then .assign h y else .report l r) 2) :
    ((Str.start g χ A).assign h y).ask l r = lisT (Function.update A h y) l r := H 1 (by norm_num) l r rfl

/-- there are such adversaries, for every `n ≥ 1` -/
example {n : ℕ} (hn : 1 ≤ n) : ∀ seen : List (Option ℕ), (if seen = [] then Op.assign 1 7 else Op.report 1 n).In n := fun seen => by
  split_ifs
  · exact ⟨le_rfl, hn⟩
  · exact ⟨le_rfl, hn, le_rfl⟩

end Whole
end RangeLIS.PaperText.Below
