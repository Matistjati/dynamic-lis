import RangeLIS.CubeSpace.Final
import RangeLIS.CubeOuter.SizeWords

/-!
# On a good tape every job is cheap

The conditions `StartSafe`, `StepSafe` ask that a job that is ordered costs at most `lim` steps, because its counter has to fit into a word. On a bad tape nothing is known about this. Here it is proved for the tapes
on which `WholeLIS` claims something: those that support the history of the run (`Fixed.Supports`; `prob_supports`: probability at least `1 - n^(-e)`). No machine occurs in this file.

There are four kinds of jobs. The bounds are explicit, in the unit `unitE` = the budget of one round:
* a block is built again (`make_cheap`): `(M + 1) unitE`;
* a logged event is done on the new copy (`item_cheap`), the log is turned around (`flip_cheap`): `u unitE`, if the job needs at most `u` more rounds; `u ≤ M + 1` between the events (`slot_rounds`), and an event adds at most
  `T + M / T + 1`;
* the next chain is built (`renew_first`, `renew_cheap`): `jobE`.

`states_ok`: on such a tape, after each number `i ≤ s` of assignments, the state satisfies the hypotheses of these lemmas, for the chain that answers and for the one that catches up.

NOT said: that these bounds are below `lim`; for this `lim` has to be chosen (`SizeNumbers.lean` has bounds for the budgets). Nothing about the sizes of other numbers.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Jobs

open Steps DirectLIS WaveLIS DynLIS.CubeOuter DynLIS.CubeOuter.Slow
open DynLIS.CubeOuter.O7 (Known TailOk bd big Blocks)
open DynLIS.CubeOuter.Space (Base Fits Along after Ok Inv renewS nextS jobE renewS_cost length_ops ops_append ops_snoc startE reached)
open RangeLIS.Corridor (Later)
open DynLIS (applyOps)
open DynLIS.CubeOuter.Words (BlockT)

variable {β : Type} {M R : ℕ} {O : Blocks β M R} {inv : ℕ → ℤ → ℤ → BlockInv β M R} {P₁ P₂ : Price} {T c N B k E F d u : ℕ} {ω : Tape (Shared.Scale M) R} {A : Finset Arr} {a : Arr} {P : β → Prop} {j : Job β}

/-! ### The jobs of a block -/

theorem item_cheap (q : JobOk O T N B k F P j u) {g : Stage β} (hg : j.now.take? = some g) {e : Item} {rest : List Item} (hr : g.rest = e :: rest) : (itemS O N B k g.st e rest).cost ≤ u * F := by
  obtain ⟨g', r, h1, h2, h3⟩ := q
  obtain rfl := Space.take_eq h1 hg
  rw [hr, List.cons_append] at h2
  rw [hr, need_cons] at h3
  have : (itemS O N B k g.st e rest).cost = (applyS O N B k e g.st).cost := by simp [itemS]
  rw [this]
  exact h2.1.trans (Nat.mul_le_mul_right F (by omega))

theorem flip_cheap (hF : 2 ≤ F) (q : JobOk O T N B k F P j u) {e : Item} {back : List Item} (hb : j.back = e :: back) (st : β) : (flipS st (e :: back)).cost ≤ u * F := by
  obtain ⟨g, r, -, -, h3⟩ := q
  rw [hb] at h3
  simp only [List.length_cons] at h3
  have h : (back.length + 1) * 2 ≤ u * F := Nat.mul_le_mul (by omega) hF
  simp only [flipS, cost_bind, cost_pure, (turnS_ok (e :: back) []).2, List.length_cons]
  omega

/-- A round keeps the hypothesis of the two lemmas, with the same `u`, whatever it pays. -/
theorem round_keeps (hT : 1 ≤ T) (hF : 2 ≤ F) (q : JobOk O T N B k F P j u) : JobOk O T N B k F P (roundS O N B k E j).val u :=
  (roundS_ok hT hF (p := 0) (Nat.zero_le _) (by simp) q).1

theorem make_cheap (S : Rig O inv P₁ P₂ T c N B ω A F d) (ha : Known A N B a) {t : Ordnode ℤ} (ht : TailOk a (bd N M k) t) {row : Row} (hr : Row.Is d row (k * M) (cellsOf a ((k + 1) * M))) :
    (makeS O ω N B k row t).cost ≤ (M + 1) * F := (S.make_ok ha ht hr).2.2

/-- Between the events the job of a block needs at most `M + 1` more rounds, if the budget is at least a unit. -/
theorem slot_rounds {s : Slot β} (h : Slow.SlotOk O inv T N B ω A E F d a k s) (hE : F ≤ E) : JobOk O T N B k F (fun st => O7.SlotOk inv T N B ω A a k ⟨st, s.seen⟩) s.job (M + 1) := by
  obtain ⟨u, h1, h2⟩ := h.job
  exact h1.mono (fun _ h => h) ((h2 hE).trans (Nat.sub_le _ _))

/-! ### The job of the outer structure -/

section
variable {γ : Type} {C : ChainOps γ M R} {G Q : Price} {a₀ : Arr} {past old new : List Op} {W : Space.State γ} {op : Op}

theorem renew_first (S : Base C P₁ G T c N B ω A) (h₀ : Fits N B a₀) (ha : a₀ ∈ A) : (renewS C ω B a₀ []).cost ≤ jobE G N M B R c := by
  rw [renewS_cost, List.reverse_nil, h₀.len, List.length_nil]
  have := S.start_ok h₀ ha
  change (C.start B ω a₀).cost + _ + _ + _ ≤ _
  unfold jobE; omega

/-- **The job that the last assignment of a period orders**, in the form in which `Space.stepS.Safe` asks for it. -/
theorem renew_cheap (S : Base C P₁ G T c N B ω A) (h : Inv C G Q c N B ω a₀ past old new W) (h₀ : Fits N B a₀) (hB : ∀ o ∈ past ++ old ++ new ++ [op], |o.2| ≤ B)
    (hA : Along A a₀ (past ++ old ++ new ++ [op])) (last : W.age + 1 = 2 * M) {ring : Array Op} {g : γ} {b : Arr} (hn : (nextS C ω W.B W.budget W.age ring W.next).val = .running g b) :
    (renewS C ω W.B b (op :: W.log)).cost ≤ jobE G N M B R c := by
  have hM : 1 ≤ M := by have := S.ht; have := S.tm; omega
  have age := h.age
  have e := h.late (by omega)
  rw [e] at hn
  simp only [nextS, val_bind, val_pure, Space.Next.running.injEq] at hn
  obtain ⟨-, rfl⟩ := hn
  have l : applyOps (applyOps a₀ (past ++ old)) (op :: W.log).reverse = applyOps a₀ (past ++ old ++ new ++ [op]) := by
    rw [h.log, List.reverse_cons, List.reverse_reverse, ← ops_append]; congr 1; simp
  have fit : Fits N B (applyOps a₀ (past ++ old ++ new ++ [op])) := h₀.ops hB
  have start := S.start_ok fit (Along.drop (ys := []) (by rwa [List.append_nil])).head
  rw [renewS_cost, l, h.bound, length_ops, h₀.len, h.log, List.length_cons, List.length_reverse]
  unfold jobE; omega

end

/-! ### All states of a run on a good tape -/

/-- One unit of work of a block, and the budget of a round of `cubeSlow`: `2^300 (R + 1)² lg^44 (N + M + B + 3)` (`cube_budget`). -/
def unitE (N M B R : ℕ) : ℕ := Slow.budget cubePrice (big N M B) R 1

abbrev blocks (T M R : ℕ) := O7.Blocks.of (blockAt M R T 1)

theorem base_of (ht : 5 ≤ T) (tm : T ≤ M) (tape : Fixed.Supports T 1 N A ω) : Base (cubeSlow T M R) ⟨26 * 2 ^ 299 + 344, 44⟩ startPrice T 1 N B ω A :=
  ⟨cube_worst T M R, cube_start T M R, ht, tm, le_rfl, tape⟩

theorem rig_of (ht : 5 ≤ T) (tm : T ≤ M) (tape : Fixed.Supports T 1 N A ω) :
    ∃ inv, Rig (blocks T M R) inv block_good.1 block_good.2.1 T 1 N B ω A (unitE N M B R) (height M) := by
  obtain ⟨inv, h⟩ := block_good.2.2 M R T 1
  exact ⟨inv, Slow.rig cube_enough ⟨ht, tm, fun n l r => (h n l r).1, fun n l r => (h n l r).2, coverStmt, tape⟩⟩

variable {a₀ : Arr}

/-- A chain that was started for an array of the run and has got assignments of the run is right. -/
theorem chain_good {O : Blocks β M R} (S : Rig O inv P₁ P₂ T c N B ω A F d) (K : Price) : ∀ (xs : List Op) (a : Arr) (g : Chain β), Known A N B a → Good O inv T N B ω A E F d a g → (∀ o ∈ xs, |o.2| ≤ B) →
    Along A a xs → Good O inv T N B ω A E F d (applyOps a xs) (after (slowOps O K T c) ω g xs)
  | [], _, _, _, hg, _, _ => hg
  | o :: xs, a, g, ha, hg, hB, hA => by
    have h2 := Along.head hA.2.2
    have ho := hB o List.mem_cons_self
    obtain ⟨g1, -, -⟩ := S.assignS_ok ha hg hA.2.1 h2 ho
    exact chain_good S K xs (DirectLIS.apply a o) _ (ha.set h2 (by simpa using ho)) g1 (fun o' m => hB o' (List.mem_cons_of_mem _ m)) hA.2.2

/-- As it occurs in a state of `cubeSpace`: started after `xs`, given `ys`. -/
theorem slow_good {inv} (S : Rig (blocks T M R) inv block_good.1 block_good.2.1 T 1 N B ω A (unitE N M B R) (height M)) (h₀ : Fits N B a₀) {xs ys : List Op} (hB : ∀ o ∈ xs ++ ys, |o.2| ≤ B) (hA : Along A a₀ (xs ++ ys)) :
    Good (blocks T M R) inv T N B ω A (unitE N M B R) (unitE N M B R) (height M) (applyOps a₀ (xs ++ ys)) (after (cubeSlow T M R) ω ((cubeSlow T M R).start B ω (applyOps a₀ xs)).val ys) := by
  have fit : Fits N B (applyOps a₀ xs) := h₀.ops fun o m => hB o (List.mem_append_left _ m)
  have known : Known A N B (applyOps a₀ xs) := ⟨(Along.drop hA).head, fit.len, fit.val⟩
  rw [ops_append]
  exact chain_good S cubePrice ys _ _ known (Slow.startS_ok cube_enough cubePrice S.set known).1 (fun o m => hB o (List.mem_append_right _ m)) (Along.drop hA)

/-- What is known of the state after the assignments `ops`. -/
structure StateOk (T M R N B : ℕ) (ω : Tape (Shared.Scale M) R) (A : Finset Arr) (a₀ : Arr) (ops : List Op) (W : Space.State (Chain BlockT)) : Prop where
  ok : Ok (cubeSlow T M R) startPrice startPrice 1 N B ω a₀ ops W
  vals : ∀ o ∈ ops, |o.2| ≤ B
  along : Along A a₀ ops

theorem states {adv : Adversary} (S : Base (cubeSlow T M R) ⟨26 * 2 ^ 299 + 344, 44⟩ startPrice T 1 N B ω A) (h₀ : Fits N B a₀) (hB : ∀ h, |(adv h).2| ≤ B) :
    ∀ (s : ℕ) (ops : List Op) (W : Space.State (Chain BlockT)) (h : List ℕ), StateOk T M R N B ω A a₀ ops W → Fixed.history adv (applyOps a₀ ops) h s ⊆ A →
    StateOk T M R N B ω A a₀ (ops ++ (reached (cubeSpace T M R) adv ω s W h).2) (reached (cubeSpace T M R) adv ω s W h).1
  | 0, ops, W, _, hW, _ => by simpa [reached] using hW
  | s + 1, ops, W, h, hW, hH => by
    rw [Fixed.history] at hH
    have h1 : clear (applyOps a₀ ops) (adv h).1 ∈ A := hH (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have rest : Fixed.history adv (DirectLIS.apply (applyOps a₀ ops) (adv h)) (DynLIS.lis (vals (DirectLIS.apply (applyOps a₀ ops) (adv h))) :: h) s ⊆ A :=
      fun _ m => hH (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m))
    have hA' : Along A a₀ (ops ++ [adv h]) := hW.along.snoc h1 (rest (Fixed.head_history _ _ _ _))
    have hO' : ∀ o ∈ ops ++ [adv h], |o.2| ≤ B := fun o m => by
      rcases List.mem_append.1 m with m | m
      · exact hW.vals o m
      · rw [List.mem_singleton.1 m]; exact hB h
    obtain ⟨g1, g2, -⟩ := hW.ok.step S h₀ hO' hA'
    rw [← ops_snoc] at rest
    have e : (cubeSpace T M R).step ω W (adv h) = Space.stepS (cubeSlow T M R) ω W (adv h) := rfl
    have ih := states S h₀ hB s (ops ++ [adv h]) _ _ ⟨g1, hO', hA'⟩ rest
    have g3 : (Space.stepS (cubeSlow T M R) ω W (adv h)).val.2 = DynLIS.lis (vals (applyOps a₀ (ops ++ [adv h]))) := g2
    rw [← g3, ← e, List.append_assoc, List.singleton_append] at ih
    exact ih

theorem history_mono (adv : Adversary) : ∀ (i s : ℕ) (a : Arr) (h : List ℕ), i ≤ s → Fixed.history adv a h i ⊆ Fixed.history adv a h s
  | 0, 0, _, _, _ => subset_rfl
  | 0, s + 1, a, h, _ => by rw [Fixed.history]; exact Finset.singleton_subset_iff.2 (Fixed.head_history adv a h (s + 1))
  | i + 1, s + 1, a, h, hs => by
    rw [Fixed.history, Fixed.history]
    exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (history_mono adv i s _ _ (Nat.le_of_succ_le_succ hs)))

/-- **On a tape that supports the history of the run, every state of the run is right**: after `i ≤ s` assignments of `cubeSpace`. -/
theorem states_ok (ht : 5 ≤ T) (tm : T ≤ M) {adv : Adversary} (hB : Within B adv a₀) (s : ℕ) (tape : Fixed.Supports T 1 a₀.length (Fixed.history adv a₀ [] s) ω) {i : ℕ} (hi : i ≤ s) :
    let r := reached (cubeSpace T M R) adv ω i ((cubeSpace T M R).start B ω a₀).val []
    StateOk T M R a₀.length B ω (Fixed.history adv a₀ [] s) a₀ r.2 r.1 := by
  have S : Base (cubeSlow T M R) ⟨26 * 2 ^ 299 + 344, 44⟩ startPrice T 1 a₀.length B ω (Fixed.history adv a₀ [] s) := base_of ht tm tape
  have h₀ : Fits a₀.length B a₀ := ⟨rfl, hB.1⟩
  have ha := Fixed.head_history adv a₀ [] s
  have g := (Space.startS_ok (Q := startPrice) S h₀ ha).1
  have := states (T := T) (R := R) S h₀ hB.2 i [] _ [] ⟨⟨[], [], [], rfl, g⟩, by simp, ha⟩ (history_mono adv i s a₀ [] hi)
  rw [List.nil_append] at this
  exact this

end RangeLIS.Machine.Jobs
