module

public import RangeLIS.CubeSpace.Worst
public import RangeLIS.CubeOuter.SlowMain

/-!
# Building again in the background: the memory

The measure is the second one of `COST_MODEL.md`, as `Renew.memory` in `RangeLIS/Renew.lean`: the steps spent on what is stored. One step
makes at most a constant number of cells, so everything that is stored at some moment has at most a constant times as many cells as the steps in
which it was made.

**`ledger`** runs beside the program and is not used by it. It adds up the steps of the present period, of the one before, and of the one before
that. A period ends when the state says so (`age = 0` after the assignment).

**`Recent`: the ledger counts everything that is stored.** This is a part of the final theorem, for every moment of the run. There is a date,
`past`, fewer than `4M` assignments ago, such that
* the state holds nothing but what preprocessing made and what comes from the array of that date and the assignments since. `Stored` says so
  for each of its fields: what answers *is* `O`, started from that array and given those assignments, and so on, by equations; and each cell of the
  array for the log is `(0, 0)`, as preprocessing made it, or holds one of those assignments;
* the ledger is at least the sum of the steps of **all** assignments since that date.

So a program that keeps something older as data, or whose periods end without a new structure, does not satisfy it.

**By reading** is left:
* one step makes at most a constant number of cells, and a `Later` holds no more than the steps paid for it have made;
* **closures hold nothing older.** Equations between values do not show what a closure keeps alive: a function that also holds an old array, and
  does not use it, is *equal* to one that does not hold it. So no statement about values can exclude a program that hides old data in this way. This
  one does not: `spaceOps` is written for every type `γ`, so it can only pass on what `O` has made, and put nothing into it. The only closure that it
  makes itself is the job, `renewS`, and that reads the table of random words, the bound, and the two lists that are stored beside it. And `O` is
  given nothing but the table, the bound, an array and assignments, so what it makes can only hold these and what it made since its own start.
  (`cubeSlow` has closures, for instance in the strips and in the jobs.)

The ledger has one period more than `Recent` needs. It is for the `O` that was replaced last: it may be freed in parts during the next period.

`ledger_ok`: on a tape that supports the history the ledger is at most `6M` times the bound `rateE` for one assignment, plus three times what is
done at once when a job is late (at most once in a period). `recent_ok`: `Recent` holds. Both for every budget `Q`; together: `any_budget`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Space

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps
open RangeLIS.Corridor (Later)

variable {γ : Type} {M R : ℕ}

/-- The steps of the present period, of the one before, and of the one before that. -/
structure Ledger where
  now : ℕ
  last : ℕ
  older : ℕ

def Ledger.total (m : Ledger) : ℕ := m.now + m.last + m.older

/-- One assignment of `cost` steps, after which the state is `W`. -/
def Ledger.add (m : Ledger) (cost : ℕ) (W : State γ) : Ledger :=
  if W.age = 0 then ⟨0, m.now + cost, m.last⟩ else ⟨m.now + cost, m.last, m.older⟩

/-- The ledger after the run `play E adv ω s W h`, if it was `m` before. -/
def ledger (E : ChainOps (State γ) M R) (adv : Adversary) (ω : Tape (Shared.Scale M) R) : ℕ → State γ → List ℕ → Ledger → Ledger
  | 0, _, _, m => m
  | s + 1, W, h, m =>
    let o := E.step ω W (adv h)
    ledger E adv ω s o.val.1 (o.val.2 :: h) (m.add o.cost o.val.1)

/-- The state after the run `play E adv ω s W h`, and its assignments, the first one first. -/
def reached (E : ChainOps (State γ) M R) (adv : Adversary) (ω : Tape (Shared.Scale M) R) : ℕ → State γ → List ℕ → State γ × List Op
  | 0, W, _ => (W, [])
  | s + 1, W, h =>
    let o := E.step ω W (adv h)
    let r := reached E adv ω s o.val.1 (o.val.2 :: h)
    (r.1, adv h :: r.2)

/-- Every cell of the array `ring` is `(0, 0)`, as preprocessing made it, or holds an assignment of `ops`. -/
def Young (ring : Array Op) (ops : List Op) : Prop := ∀ u, ring.getD u (0, 0) = (0, 0) ∨ ring.getD u (0, 0) ∈ ops

/-- **What is stored.** The assignments so far are `past`, then `old`, then `new`, from the array `a₀` on, and `W₀` is the state after
preprocessing. Each field of the state `W`: -/
structure Stored (O : ChainOps γ M R) (ω : Tape (Shared.Scale M) R) (B : ℕ) (a₀ : Arr) (W₀ : State γ) (past old new : List Op) (W : State γ) :
    Prop where
  /-- two numbers -/
  numbers : W.B = W₀.B ∧ W.budget = W₀.budget
  /-- What answers is `O`, started from the array after `past` and given the assignments since. -/
  serve : W.serve = after O ω (O.start B ω (applyOps a₀ past)).val (old ++ new)
  /-- The next one is a job that is `renewS`, of which `k` steps are not paid, for the array after `past` and the list `old`; or it is `O`, started
  from the array after `past` and `old` and given some of the assignments since. -/
  next : (∃ k, W.next = .making ⟨(renewS O ω B (applyOps a₀ past) old.reverse).val, k⟩ (applyOps a₀ past) old.reverse) ∨
    ∃ done, done <+: new ∧ W.next = .running (after O ω (O.start B ω (applyOps a₀ (past ++ old))).val done) (applyOps a₀ (past ++ old))
  log : W.log = new.reverse
  /-- the array that preprocessing made for the log -/
  ring : W.ring.size = W₀.ring.size
  /-- and nothing in it is older -/
  young : Young W.ring (old ++ new)
  age : W.age = new.length

/-- **What is stored is young, and the ledger counts it.** After the first `s` assignments of the run from the array `a₀` there is a date, `past`,
fewer than `4M` assignments ago, such that everything stored comes from the array of that date and the assignments since (`Stored`), and the ledger
is at least the sum of the steps of all assignments since. -/
def Recent (O : ChainOps γ M R) (E : ChainOps (State γ) M R) (adv : Adversary) (ω : Tape (Shared.Scale M) R) (B : ℕ) (a₀ : Arr) (s : ℕ) : Prop :=
  let W₀ := (E.start B ω a₀).val
  ∃ past old new, past ++ old ++ new = (reached E adv ω s W₀ []).2 ∧ (old ++ new).length < 4 * M ∧
    Stored O ω B a₀ W₀ past old new (reached E adv ω s W₀ []).1 ∧
    ((costs E adv ω s W₀ []).drop past.length).sum ≤ (ledger E adv ω s W₀ [] ⟨0, 0, 0⟩).total

variable {O : ChainOps γ M R} {ω : Tape (Shared.Scale M) R} {A : Finset Arr} {P F Q : Price} {T c N B : ℕ} {a₀ : Arr}

/-- The clock: an assignment ends the period, and then it was number `2M` of it, or it is one more. -/
theorem Ok.clock {ops : List Op} {W : State γ} (h : Ok O F Q c N B ω a₀ ops W) (op : Op) :
    W.age < 2 * M ∧ ((stepS O ω W op).val.1.age = 0 ∨ (stepS O ω W op).val.1.age = W.age + 1) := by
  obtain ⟨past, old, new, -, h⟩ := h
  refine ⟨h.age ▸ h.short, ?_⟩
  simp only [stepS, val_bind]
  split_ifs
  · split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact Or.inr rfl

/-- What the ledger can hold, if an assignment takes at most `S` steps, and number `M` of a period `L` more. -/
def Holds (M S L : ℕ) (m : Ledger) (W : State γ) : Prop :=
  m.now ≤ W.age * S + (if W.age < M then 0 else L) ∧ m.last ≤ 2 * M * S + L ∧ m.older ≤ 2 * M * S + L

theorem Holds.add {S L cost : ℕ} {m : Ledger} {W W' : State γ} (h : Holds M S L m W) (hc : cost ≤ S + (if W.age + 1 = M then L else 0))
    (h1 : W.age < 2 * M) (h2 : W'.age = 0 ∨ W'.age = W.age + 1) : Holds M S L (m.add cost W') W' := by
  obtain ⟨a, b, d⟩ := h
  have e : m.now + cost ≤ (W.age + 1) * S + (if W.age + 1 < M then 0 else L) := by
    rw [Nat.add_mul, Nat.one_mul]
    split_ifs at * <;> omega
  unfold Ledger.add
  split_ifs with z
  · refine ⟨Nat.zero_le _, e.trans (Nat.add_le_add (Nat.mul_le_mul_right _ h1) ?_), b⟩
    split_ifs <;> omega
  · exact ⟨by rw [h2.resolve_left z]; exact e, b, d⟩

theorem Holds.total {S L : ℕ} {m : Ledger} {W : State γ} (h : Holds M S L m W) (h1 : W.age < 2 * M) : m.total ≤ 6 * M * S + 3 * L := by
  obtain ⟨a, b, d⟩ := h
  have e : W.age * S ≤ 2 * M * S := Nat.mul_le_mul_right _ h1.le
  have : 6 * M * S = 2 * M * S + 2 * M * S + 2 * M * S := by ring
  unfold Ledger.total
  split_ifs at a <;> omega

/-- **The memory, for every budget `Q`.** -/
theorem ledger_ok (S : Base O P F T c N B ω A) (h₀ : Fits N B a₀) {adv : Adversary} (hB : ∀ h, |(adv h).2| ≤ B) :
    ∀ (s : ℕ) (ops : List Op) (W : State γ) (h : List ℕ) (m : Ledger), Ok O F Q c N B ω a₀ ops W → (∀ o ∈ ops, |o.2| ≤ B) → Along A a₀ ops →
    Fixed.history adv (applyOps a₀ ops) h s ⊆ A → Holds M (rateE P Q T N M B R c) (lateE F Q N M B R c) m W →
    (ledger (spaceOps O Q c) adv ω s W h m).total ≤ 6 * M * rateE P Q T N M B R c + 3 * lateE F Q N M B R c
  | 0, _, _, _, _, hW, _, _, _, hm => hm.total (hW.clock (0, 0)).1
  | s + 1, ops, W, h, m, hW, hO, hA, hH, hm => by
    rw [Fixed.history] at hH
    have h1 : clear (applyOps a₀ ops) (adv h).1 ∈ A := hH (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have rest : Fixed.history adv (DirectLIS.apply (applyOps a₀ ops) (adv h)) (lis (vals (DirectLIS.apply (applyOps a₀ ops) (adv h))) :: h) s ⊆ A :=
      fun _ m => hH (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m))
    have hA' : Along A a₀ (ops ++ [adv h]) := hA.snoc h1 (rest (Fixed.head_history _ _ _ _))
    have hO' : ∀ o ∈ ops ++ [adv h], |o.2| ≤ B := fun o m => by
      rcases List.mem_append.1 m with m | m
      · exact hO o m
      · rw [List.mem_singleton.1 m]; exact hB h
    obtain ⟨g1, g2, g3⟩ := hW.step S h₀ hO' hA'
    obtain ⟨c1, c2⟩ := hW.clock (adv h)
    rw [← ops_snoc] at rest
    have ih := ledger_ok S h₀ hB s (ops ++ [adv h]) _ _ _ g1 hO' hA' rest (hm.add g3 c1 c2)
    rw [← g2] at ih
    exact ih

theorem young_start (n : ℕ) : Young (List.replicate n ((0, 0) : Op)).toArray [] := fun u => Or.inl (by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_replicate]; split_ifs <;> rfl)

theorem young_write {ring : Array Op} {ops : List Op} (y : Young ring ops) (i : ℕ) (op : Op) :
    Young (ring.setIfInBounds i op) (ops ++ [op]) := fun u => by
  have := y u
  rw [Array.getD_eq_getD_getElem?] at this
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  split_ifs
  · exact Or.inr (by simp)
  · exact Or.inl rfl
  · exact this.imp_right fun m => List.mem_append_left _ m

/-- One assignment: `Young` stays true, for `old ++ new` within a period, and for the new `old` when one ends. -/
theorem Inv.young {past old new : List Op} {W : State γ} (h : Inv O F Q c N B ω a₀ past old new W) (y : Young W.ring (old ++ new)) (op : Op) :
    Young (stepS O ω W op).val.1.ring (old ++ (new ++ [op])) ∧
    ((stepS O ω W op).val.1.age = 0 → Young (stepS O ω W op).val.1.ring (new ++ [op])) := by
  have e : (stepS O ω W op).val.1.ring = W.ring.setIfInBounds W.age op := by
    simp only [stepS, val_bind, val_writeA]
    split_ifs
    · split <;> rfl
    · rfl
  rw [e]
  refine ⟨by rw [← List.append_assoc]; exact young_write y _ _, fun z => ?_⟩
  have full : new.length + 1 = 2 * M := by
    by_contra full
    simp only [stepS, val_bind, val_writeA, h.age, full, ↓reduceIte, val_pure] at z
    omega
  intro u
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hu : W.age = u
  · subst hu
    have := h.size
    rw [ite_eq_left rfl]
    split_ifs
    · exact Or.inr (by simp)
    · exact Or.inl rfl
  · rw [ite_eq_right hu]
    by_cases lt : u < new.length
    · have := h.ring u lt
      rw [Array.getD_eq_getD_getElem?] at this
      rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
      exact Or.inr (List.mem_append_left _ (List.getElem_mem lt))
    · refine Or.inl ?_
      rw [Array.getElem?_eq_none (by have := h.size; have := h.age; omega)]
      rfl

theorem Inv.stored {past old new : List Op} {W : State γ} (h : Inv O F Q c N B ω a₀ past old new W) (W₀ : State γ) (h1 : W₀.B = B)
    (h2 : W₀.budget = share Q N M B R c) (h3 : W₀.ring.size = 2 * M) (y : Young W.ring (old ++ new)) :
    Stored O ω B a₀ W₀ past old new W := by
  refine ⟨⟨h.bound.trans h1.symm, h.budget.trans h2.symm⟩, h.serve, ?_, h.log, h.size.trans h3.symm, y, h.age⟩
  by_cases e : new.length < M
  · obtain ⟨⟨r, k⟩, e1, e2, -⟩ := h.early e
    refine Or.inl ⟨k, ?_⟩
    rw [e1, renewS_val, List.reverse_reverse, ← ops_append]
    exact congrArg (fun r => Next.making (Later.mk r k) _ _) e2
  · exact Or.inr ⟨_, List.take_prefix _ _, h.late (not_lt.1 e)⟩

/-- **The state and the ledger, for every budget `Q`.** `cs` are the steps of the assignments before, one number for each, and the ledger `m` has
those of `new` as `now` and those of `old` as `last`. Then this is so after the run too. -/
theorem reached_ok (S : Base O P F T c N B ω A) (h₀ : Fits N B a₀) {adv : Adversary} (hB : ∀ h, |(adv h).2| ≤ B) :
    ∀ (s : ℕ) (past old new : List Op) (W : State γ) (h : List ℕ) (m : Ledger) (cs : List ℕ), Inv O F Q c N B ω a₀ past old new W →
    Young W.ring (old ++ new) →
    (∀ o ∈ past ++ old ++ new, |o.2| ≤ B) → Along A a₀ (past ++ old ++ new) → Fixed.history adv (applyOps a₀ (past ++ old ++ new)) h s ⊆ A →
    cs.length = (past ++ old ++ new).length → (cs.drop (past ++ old).length).sum = m.now → (cs.drop past.length).sum = m.now + m.last →
    let r := reached (spaceOps O Q c) adv ω s W h
    ∃ past' old' new', past' ++ old' ++ new' = past ++ old ++ new ++ r.2 ∧ Inv O F Q c N B ω a₀ past' old' new' r.1 ∧
      Young r.1.ring (old' ++ new') ∧
      ((cs ++ costs (spaceOps O Q c) adv ω s W h).drop past'.length).sum =
        (ledger (spaceOps O Q c) adv ω s W h m).now + (ledger (spaceOps O Q c) adv ω s W h m).last
  | 0, past, old, new, W, h, m, cs, hW, hy, _, _, _, _, _, e2 => ⟨past, old, new, by simp [reached], hW, hy, by simpa [costs, ledger] using e2⟩
  | s + 1, past, old, new, W, h, m, cs, hW, hy, hO, hA, hH, l, e1, e2 => by
    rw [Fixed.history] at hH
    have h1 : clear (applyOps a₀ (past ++ old ++ new)) (adv h).1 ∈ A := hH (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have rest : Fixed.history adv (DirectLIS.apply (applyOps a₀ (past ++ old ++ new)) (adv h))
        (lis (vals (DirectLIS.apply (applyOps a₀ (past ++ old ++ new)) (adv h))) :: h) s ⊆ A :=
      fun _ m => hH (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m))
    have hA' : Along A a₀ (past ++ old ++ new ++ [adv h]) := hA.snoc h1 (rest (Fixed.head_history _ _ _ _))
    have hO' : ∀ o ∈ past ++ old ++ new ++ [adv h], |o.2| ≤ B := fun o m => by
      rcases List.mem_append.1 m with m | m
      · exact hO o m
      · rw [List.mem_singleton.1 m]; exact hB h
    obtain ⟨g1, g2, -⟩ := hW.step S h₀ hO' hA'
    obtain ⟨y1, y2⟩ := hW.young hy (adv h)
    rw [← ops_snoc, ← g2] at rest
    have short := hW.short
    have long : ∀ k ≤ cs.length, ((cs ++ [(stepS O ω W (adv h)).cost]).drop k).sum = (cs.drop k).sum + (stepS O ω W (adv h)).cost := fun k hk => by
      rw [List.drop_append_of_le_length hk, List.sum_append]; simp
    simp only [List.length_append] at l e1 e2
    have shape : past ++ old ++ (new ++ [adv h]) = past ++ old ++ new ++ [adv h] := by simp
    rcases g1 with g1 | g1
    · have z : (stepS O ω W (adv h)).val.1.age ≠ 0 := by rw [g1.age]; simp
      obtain ⟨p, o, n, q1, q2, qy, q3⟩ := reached_ok S h₀ hB s past old (new ++ [adv h]) _ _
        (m.add (stepS O ω W (adv h)).cost (stepS O ω W (adv h)).val.1) (cs ++ [(stepS O ω W (adv h)).cost]) g1 y1
        (by rw [shape]; exact hO') (by rw [shape]; exact hA') (by rw [shape]; exact rest) (by simp [l]; omega)
        (by rw [List.length_append, long _ (by omega), e1]; unfold Ledger.add; rw [ite_eq_right z])
        (by rw [long _ (by omega), e2]; unfold Ledger.add; rw [ite_eq_right z]; simp only; omega)
      refine ⟨p, o, n, by rw [q1]; simp [reached]; rfl, q2, qy, ?_⟩
      rw [List.append_assoc] at q3
      exact q3
    · have z : (stepS O ω W (adv h)).val.1.age = 0 := by rw [g1.age]; rfl
      have shape' : past ++ old ++ (new ++ [adv h]) ++ [] = past ++ old ++ new ++ [adv h] := by simp
      obtain ⟨p, o, n, q1, q2, qy, q3⟩ := reached_ok S h₀ hB s (past ++ old) (new ++ [adv h]) [] _ _
        (m.add (stepS O ω W (adv h)).cost (stepS O ω W (adv h)).val.1)
        (cs ++ [(stepS O ω W (adv h)).cost]) g1 (by rw [List.append_nil]; exact y2 z)
        (by rw [shape']; exact hO') (by rw [shape']; exact hA') (by rw [shape']; exact rest) (by simp [l]; omega)
        (by rw [List.drop_eq_nil_of_le (by simp [l]; omega)]; unfold Ledger.add; rw [ite_eq_left z]; rfl)
        (by rw [List.length_append, long _ (by omega), e1]; unfold Ledger.add; rw [ite_eq_left z]; simp only; omega)
      refine ⟨p, o, n, by rw [q1]; simp [reached]; rfl, q2, qy, ?_⟩
      rw [List.append_assoc] at q3
      exact q3

/-- **What is stored is young, and the ledger counts it, for every budget `Q`.** -/
theorem recent_ok (S : Base O P F T c N B ω A) (h₀ : Fits N B a₀) {adv : Adversary} (hB : ∀ h, |(adv h).2| ≤ B) {s : ℕ}
    (hA : Fixed.history adv a₀ [] s ⊆ A) : Recent O (spaceOps O Q c) adv ω B a₀ s := by
  have ha := hA (Fixed.head_history adv a₀ [] s)
  have g := (startS_ok (Q := Q) S h₀ ha).1
  have y : Young (startS O Q c B ω a₀).val.ring ([] ++ []) := by
    simp only [startS, val_bind, val_replicateL, val_toArrayL, val_pure]; exact young_start _
  obtain ⟨past, old, new, q1, q2, qy, q3⟩ := reached_ok S h₀ hB s [] [] [] _ [] ⟨0, 0, 0⟩ [] g y (by simp) ha hA rfl rfl rfl
  refine ⟨past, old, new, q1, ?_, q2.stored _ g.bound g.budget g.size qy, ?_⟩
  · have := q2.short; have := q2.shortOld; rw [List.length_append]; omega
  · rw [List.nil_append] at q3
    exact q3.trans_le (Nat.le_add_right _ _)

/-- **For every budget `Q`:** all answers are right, the ledger stays below a bound that depends on `Q` only through the budget, and it counts all
that is stored. -/
theorem any_budget (good : ChainWorst O P T c) (first : ChainStart O F T c) (Q : Price) {adv : Adversary} {s : ℕ} (ht : 5 ≤ T) (tm : T ≤ M)
    (hc : 1 ≤ c) (hB : Within B adv a₀) (ok : Fixed.Supports T c a₀.length (Fixed.history adv a₀ [] s) ω) :
    let E := spaceOps O Q c
    (play E adv ω s (E.start B ω a₀).val []).1 = truth adv a₀ [] s ∧
    (ledger E adv ω s (E.start B ω a₀).val [] ⟨0, 0, 0⟩).total ≤ 6 * M * rateE P Q T a₀.length M B R c + 3 * jobE F a₀.length M B R c ∧
    Recent O E adv ω B a₀ s := by
  have S : Base O P F T c a₀.length B ω (Fixed.history adv a₀ [] s) := ⟨good, first, ht, tm, hc, ok⟩
  have h₀ : Fits a₀.length B a₀ := ⟨rfl, hB.1⟩
  have ha := Fixed.head_history adv a₀ [] s
  have g : Ok O F Q c a₀.length B ω a₀ [] _ := ⟨_, _, _, rfl, (startS_ok (Q := Q) S h₀ ha).1⟩
  refine ⟨(run_ok S h₀ hB.2 s [] _ [] g (by simp) ha (fun _ m => m)).1, ?_, recent_ok S h₀ hB.2 fun _ m => m⟩
  exact (ledger_ok S h₀ hB.2 s [] _ [] ⟨0, 0, 0⟩ g (by simp) ha (fun _ m => m) ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (lateE_le _ _ _ _ _ _ _)) _)

end DynLIS.CubeOuter.Space

namespace RangeLIS.Headline

open DynLIS.CubeOuter DirectLIS

variable {γ : Type} {M R : ℕ}

/-- **The memory** after `s` assignments of the run `cubeRun E B a₀ policy T words s`: the steps of preprocessing (with one for every random bit)
and those of the periods in which what is stored was made, with one period more (see the head of this file). -/
def cubeMemory (E : ChainOps (Space.State γ) M R) (B : ℕ) (a₀ : Arr) (policy : List ℕ → ℕ × ℤ) {w : ℕ} (T : ℕ) (words : Fin R → Fin (2 ^ w)) (s : ℕ) :
    ℕ :=
  cubePrep E B a₀ T words +
    (Space.ledger E policy (DynLIS.Headline.ranks T M words) s (E.start B (DynLIS.Headline.ranks T M words) a₀).val [] ⟨0, 0, 0⟩).total

/-- **What is promised of a run of `s` assignments:** what `FineEach` says (all lengths are right, preprocessing takes at most `prep` steps, every
single assignment at most `rate`), and after each of them, and before the first, the memory is at most `space`, and it counts everything that is
stored (`Space.Recent`). `O` is the structure that `E` builds again and again. -/
def FineSpace (O : ChainOps γ M R) (E : ChainOps (Space.State γ) M R) (B : ℕ) (a₀ : Arr) (policy : List ℕ → ℕ × ℤ) (s : ℕ) (prep rate space : ℝ)
    {w : ℕ} (T : ℕ) (words : Fin R → Fin (2 ^ w)) : Prop :=
  FineEach E B a₀ policy s prep rate T words ∧
  ∀ s' ≤ s, (cubeMemory E B a₀ policy T words s' : ℝ) ≤ space ∧ Space.Recent O E policy (DynLIS.Headline.ranks T M words) B a₀ s'

theorem FineSpace.mono {O : ChainOps γ M R} {E : ChainOps (Space.State γ) M R} {B : ℕ} {a₀ : Arr} {policy : List ℕ → ℕ × ℤ} {s : ℕ}
    {p p' t t' m m' : ℝ} {w T : ℕ} {words : Fin R → Fin (2 ^ w)} (h : FineSpace O E B a₀ policy s p t m T words) (hp : p ≤ p') (ht : t ≤ t')
    (hm : m ≤ m') : FineSpace O E B a₀ policy s p' t' m' T words :=
  ⟨h.1.mono hp ht, fun s' hs => ⟨(h.2 s' hs).1.trans hm, (h.2 s' hs).2⟩⟩

end RangeLIS.Headline
