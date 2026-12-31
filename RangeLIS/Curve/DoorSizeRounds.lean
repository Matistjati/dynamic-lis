import RangeLIS.Curve.HRounds

/-!
# The doubled number `λ` stays small (H4)

**Paper:** `sec:formal`, "The size of the numbers".

"Double `λ` on each provisional offer tying the largest value and repeat until none ties it."  `λ` is the only number of the program that is doubled without a limit in the text of the program (`rounds`, `HTree.lean`), so its bound is a theorem and not visible there.

| here | says |
|---|---|
| `Turn` | one round that does not end: the largest value is attained by a provisional offer |
| `Turns` | some rounds, one after the other |
| `turn_ok` | what is known of the trials (`RoundOk`) stays true in a round |
| **`turns_lam`** | after any number of rounds each `λ ≤ 2β+1`, so `λ < 2^L`.  `β`: the bound (3) for its layer, `2^L`: larger than the numbers of the group |

**Condition**: the group is a good one (`Group.Ok`, `Reads.Good`), that is, a good tape.  For other tapes there is only the limit of steps.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.Steps

variable {ι σ : Type} {G : Group ι} {E : Reads ι σ} {I : ι → σ → (ℤ → ℤ) → Prop} {F : ℕ} {pr t L : ℕ}

/-- The largest value of a round. -/
def best (E : Reads ι σ) (bx : ι → LayerBox) (L : ℕ) (j : ℤ) (o : Option ℤ) (ts : List (Trial ι σ)) : Option ℤ :=
  (topL Offer.val (ts.map fun T => (offer E bx L j T).val) o).val

/-- **A round that does not end** makes `ts'` from `ts`. -/
def Turn (E : Reads ι σ) (bx : ι → LayerBox) (L : ℕ) (j : ℤ) (o : Option ℤ) (ts ts' : List (Trial ι σ)) : Prop :=
  (∃ T ∈ ts, some (offer E bx L j T).val.val = best E bx L j o ts ∧ ¬(offer E bx L j T).val.pass) ∧ ts' = ts.map (next E bx L j (best E bx L j o ts))

/-- Some rounds. -/
def Turns (E : Reads ι σ) (bx : ι → LayerBox) (L : ℕ) (j : ℤ) (o : Option ℤ) : List (Trial ι σ) → List (Trial ι σ) → Prop := Relation.ReflTransGen (Turn E bx L j o)

/-- The target `O_i` is attained by a trial or known. -/
def Cover (G : Group ι) (i : ℤ) (o : Option ℤ) (ts : List (Trial ι σ)) : Prop :=
  o = some (G.O i) ∨ ∃ T ∈ ts, ∃ p, T.ask.lo ≤ p ∧ p ≤ T.ask.hi ∧ Real G T.toJob p = G.O i

/-- **One round.** -/
theorem turn_ok (h : G.Ok t) (hE : E.Good G I F pr) {i : ℤ} {β : ι → ℕ} {o : Option ℤ} {ts ts' : List (Trial ι σ)} (H : ∀ T ∈ ts, RoundOk G I L i β T) (cov : Cover G i o ts)
    (s : Turn E G.box L (G.j i) o ts ts') : (∀ T ∈ ts', RoundOk G I L i β T) ∧ Cover G i o ts' := by
  obtain ⟨-, rfl⟩ := s
  obtain ⟨v1, v2, -, -⟩ := topL_spec Offer.val (ts.map fun T => (offer E G.box L (G.j i) T).val) o
  have off := fun T hT => offer_spec h hE (H T hT).ok (H T hT).size
  have ge : ∃ m, best E G.box L (G.j i) o ts = some m ∧ G.O i ≤ m := by
    rcases cov with c | ⟨T, hT, p, p1, p2, p3⟩
    · exact v1 _ c
    · obtain ⟨m, m1, m2⟩ := v2 _ (List.mem_map_of_mem hT)
      have := (off T hT).2.1 p p1 p2
      rw [(H T hT).nm] at this
      exact ⟨m, m1, by rw [← p3]; exact this.trans m2⟩
  obtain ⟨m, hm, mO⟩ := ge
  refine ⟨fun T' hT' => ?_, ?_⟩
  · obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hT'
    have R := H T hT
    unfold next
    split_ifs with q
    · have low : T.lam ≤ β T.ask.c := by
        have := off T hT
        rw [R.nm] at this
        obtain ⟨p, p1, p2, p3, p4⟩ := this.2.2.2.1 (by simpa using q.2)
        have q1 := q.1
        rw [hm, Option.some.injEq] at q1
        have := R.bound T.lam p p1 p2 (by rw [R.nm]; exact p3) (by omega)
        omega
      have := R.pos
      exact ⟨R.ok.lam _, R.nm, R.size, by show 1 ≤ 2 * T.lam; omega, by show 2 * T.lam ≤ 2 * β T.ask.c + 1; omega, R.big, R.bound⟩
    · exact R
  · rcases cov with c | ⟨T, hT, p, p1, p2, p3⟩
    · exact Or.inl c
    · refine Or.inr ⟨_, List.mem_map_of_mem hT, p, ?_⟩
      rw [(next_job G.box (G.j i) _ T).1]; exact ⟨p1, p2, p3⟩

/-- **`λ` in every round of a request**: at most `2β+1`, and below `2^L`. -/
theorem turns_lam (h : G.Ok t) (hE : E.Good G I F pr) {i : ℤ} {β : ι → ℕ} {o : Option ℤ} {ts ts' : List (Trial ι σ)} (H : ∀ T ∈ ts, RoundOk G I L i β T) (cov : Cover G i o ts)
    (s : Turns E G.box L (G.j i) o ts ts') : ∀ T ∈ ts', T.lam ≤ 2 * β T.ask.c + 1 ∧ T.lam < 2 ^ L := by
  have key : (∀ T ∈ ts', RoundOk G I L i β T) ∧ Cover G i o ts' := by
    induction s with
    | refl => exact ⟨H, cov⟩
    | tail _ s ih => exact turn_ok h hE ih.1 ih.2 s
  intro T hT
  have R := key.1 T hT
  have := R.lam; have := R.big
  exact ⟨R.lam, by omega⟩

/-- **The program makes these rounds and no others**: it ends, or goes on with a `Turn`. -/
theorem rounds_turn (bx : ι → LayerBox) (j : ℤ) (o : Option ℤ) (n : ℕ) (ts : List (Trial ι σ)) (same : ∀ T ∈ ts, (offer E bx L j T).val.T = T) :
    ((¬∃ T ∈ ts, some (offer E bx L j T).val.val = best E bx L j o ts ∧ ¬(offer E bx L j T).val.pass) ∧ (rounds E bx L j o (n + 1) ts).val.1 = (best E bx L j o ts).getD 0) ∨
      ∃ ts', Turn E bx L j o ts ts' ∧ (rounds E bx L j o (n + 1) ts).val = (rounds E bx L j o n ts').val := by
  have nx : ((ts.map fun T => (offer E bx L j T).val).map fun x => if some x.val = best E bx L j o ts ∧ ¬x.pass then { x.T with lam := 2 * x.T.lam } else x.T) = ts.map (next E bx L j (best E bx L j o ts)) := by
    rw [List.map_map]
    refine List.map_congr_left fun T hT => ?_
    show (if some (offer E bx L j T).val.val = best E bx L j o ts ∧ ¬(offer E bx L j T).val.pass then _ else _) = _
    rw [same T hT]; rfl
  by_cases q : ∃ T ∈ ts, some (offer E bx L j T).val.val = best E bx L j o ts ∧ ¬(offer E bx L j T).val.pass
  · refine Or.inr ⟨_, ⟨q, rfl⟩, ?_⟩
    rw [← nx]
    simp only [rounds, val_bind, val_ite]
    split_ifs with e
    · exfalso
      simp only [val_traverseL, val_filterL] at e
      obtain ⟨T, hT, q1, q2⟩ := q
      have := List.isEmpty_iff.1 e
      rw [List.filter_eq_nil_iff] at this
      exact this _ (List.mem_map_of_mem hT) (decide_eq_true ⟨q1, q2⟩)
    · simp only [val_traverseL, val_mapL]; rfl
  · refine Or.inl ⟨q, ?_⟩
    simp only [rounds, val_bind, val_ite]
    split_ifs with e
    · simp only [val_pure, val_traverseL]; rfl
    · exfalso
      refine e ?_
      simp only [val_traverseL, val_filterL]
      rw [List.isEmpty_iff, List.filter_eq_nil_iff]
      intro x hx e
      obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hx
      exact q ⟨T, hT, of_decide_eq_true e⟩

end RangeLIS.Curve.High
