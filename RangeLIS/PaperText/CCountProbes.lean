import RangeLIS.PaperText.CBands

/-! # Counts, 1: the number of probes of `External` and `Local`

The procedures of `CAlg.lean` once more, now with a counter: `Asked α` is a value together with the number of probes that were asked on the way, and `ask` is the
only way to look at a probe. `externalA_val`, `localA_val`: the values are those of `external` and `localI`. This counts probes; it is no running time.
"Each round makes `Õ(1)` probes, and so does each of the `O(S)` bands." -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

/-- A value, and the number of probes that were asked on the way to it. -/
structure Asked (α : Type) where
  val : α
  n : ℕ

instance : Monad Asked where
  pure a := ⟨a, 0⟩
  bind m f := ⟨(f m.val).val, m.n + (f m.val).n⟩

namespace Asked
variable {α β : Type}
theorem val_pure (a : α) : (pure a : Asked α).val = a := rfl
theorem n_pure (a : α) : (pure a : Asked α).n = 0 := rfl
theorem val_bind (m : Asked α) (f : α → Asked β) : (m >>= f).val = (f m.val).val := rfl
theorem n_bind (m : Asked α) (f : α → Asked β) : (m >>= f).n = m.n + (f m.val).n := rfl
end Asked

variable {Q : ℕ}

/-- One probe. -/
noncomputable def ask (C : View Q) (z : ℕ) : Asked (Ans Q) := ⟨probe C z, 1⟩

/-- The binary search `bs`; every question may ask probes. -/
def bsA (p : ℕ → Asked Bool) : ℕ → ℕ → ℕ → Asked ℕ
  | 0, _, hi => pure hi
  | n+1, lo, hi => if lo < hi then do
        let b ← p ((lo+hi)/2)
        if b then bsA p n lo ((lo+hi)/2) else bsA p n ((lo+hi)/2+1) hi
      else pure hi

theorem bsA_val {p : ℕ → Asked Bool} {P : ℕ → Prop} [DecidablePred P] (h : ∀ y, (p y).val = true ↔ P y) :
    ∀ n lo hi, (bsA p n lo hi).val = bs P n lo hi := by
  intro n; induction n with
  | zero => intro lo hi; rfl
  | succ n ih =>
    intro lo hi; unfold bsA bs
    by_cases h1 : lo < hi
    · rw [ite_eq_left h1, ite_eq_left h1, Asked.val_bind]
      by_cases h2 : P ((lo+hi)/2)
      · rw [ite_eq_left ((h _).2 h2), ite_eq_left h2, ih]
      · rw [ite_eq_right (mt (h _).1 h2), ite_eq_right h2, ih]
    · rw [ite_eq_right h1, ite_eq_right h1]; rfl

theorem bsA_n {p : ℕ → Asked Bool} {k : ℕ} (h : ∀ y, (p y).n ≤ k) : ∀ n lo hi, (bsA p n lo hi).n ≤ n * k := by
  intro n; induction n with
  | zero => intro lo hi; exact Nat.zero_le _
  | succ n ih =>
    intro lo hi; unfold bsA
    split_ifs with h1
    · rw [Asked.n_bind, add_mul, one_mul, add_comm]
      refine Nat.add_le_add ?_ (h _)
      split_ifs <;> exact ih _ _
    · exact Nat.zero_le _

/-- A question that asks one probe. -/
noncomputable def look (C : View Q) (p : ℕ → Ans Q → Bool) (z : ℕ) : Asked Bool := do
  let r ← ask C z
  pure (p z r)

/-! ## External -/

/-- `External`, the returned interval, with the counter. -/
noncomputable def externalA (C : View Q) (x1 x2 : ℕ) : Asked (Option (ℕ × ℕ)) := do
  let a ← bsA (look C fun _ r => decide (x1 ≤ r.lo)) (lgY C.Y) 0 (C.Y + 1)
  let b ← bsA (look C fun _ r => decide (x2 < r.hi)) (lgY C.Y) 0 (C.Y + 1)
  pure (if a < b then some (a, b - 1) else none)

/-- **"Both sets are found by binary search with `Õ(1)` probes in the higher state."** -/
theorem externalA_spec (C : View Q) (x1 x2 : ℕ) : (externalA C x1 x2).val = external C x1 x2 ∧ (externalA C x1 x2).n ≤ 2 * lgY C.Y := by
  constructor
  · unfold externalA external
    simp only [Asked.val_bind, Asked.val_pure]
    rw [bsA_val (P := fun z => x1 ≤ (probe C z).lo) fun y => by simp [look, ask, Asked.val_bind, Asked.val_pure],
      bsA_val (P := fun z => x2 < (probe C z).hi) fun y => by simp [look, ask, Asked.val_bind, Asked.val_pure]]
  · unfold externalA
    simp only [Asked.n_bind, Asked.n_pure]
    have h1 := bsA_n (p := look C fun _ r => decide (x1 ≤ r.lo)) (k := 1) (fun y => le_rfl) (lgY C.Y) 0 (C.Y + 1)
    have h2 := bsA_n (p := look C fun _ r => decide (x2 < r.hi)) (k := 1) (fun y => le_rfl) (lgY C.Y) 0 (C.Y + 1)
    omega

/-! ## The walk -/

open Classical in
noncomputable def walkEndA (L : View Q) (v : Piv Q) (q : ℕ) : Asked ℕ := do
  let e ← bsA (look L fun y r => decide (¬ sndVal L.M L.P L.K L.f v.2.1 y v.2.2.2 = r.val)) (lgY L.Y) (q+1) (v.2.1.2 + 1)
  pure (e - 1)

noncomputable def walkRoundA (U L : View Q) (k q : ℕ) : Asked (Option (Finset ℕ × ℕ)) := do
  let r ← ask L q
  if k ≤ r.lo then pure none
  else match r.piv with
    | some v => do
      let q' ← walkEndA L v q
      pure (some ({q, q'} ∪ walkI U L v q q', q' + 1))
    | none => pure (some (∅, walkShort L q + 1))

noncomputable def walkA (U L : View Q) (k : ℕ) : ℕ → ℕ → Asked (Finset ℕ)
  | 0, _ => pure ∅
  | n+1, q => if L.Y < q then pure ∅ else do
      let r ← walkRoundA U L k q
      match r with
      | none => pure ∅
      | some (t, q') => do
        let t' ← walkA U L k n q'
        pure (t ∪ t')

theorem walkEndA_spec (L : View Q) (v : Piv Q) (q : ℕ) : (walkEndA L v q).val = walkEnd L v q ∧ (walkEndA L v q).n ≤ lgY L.Y := by
  constructor
  · unfold walkEndA walkEnd
    simp only [Asked.val_bind, Asked.val_pure]
    rw [bsA_val (P := fun y => ¬ sndVal L.M L.P L.K L.f v.2.1 y v.2.2.2 = (probe L y).val) fun y => by
      simp [look, ask, Asked.val_bind, Asked.val_pure]]
  · unfold walkEndA
    simp only [Asked.n_bind, Asked.n_pure]
    have h1 := bsA_n (p := look L fun y r => decide (¬ sndVal L.M L.P L.K L.f v.2.1 y v.2.2.2 = r.val)) (k := 1) (fun y => le_rfl) (lgY L.Y) (q+1) (v.2.1.2 + 1)
    rw [Nat.add_zero]; rwa [Nat.mul_one] at h1

theorem walkRoundA_spec (U L : View Q) (k q : ℕ) : (walkRoundA U L k q).val = walkRound U L k q ∧ (walkRoundA U L k q).n ≤ lgY L.Y + 1 := by
  unfold walkRoundA walkRound
  simp only [Asked.val_bind, Asked.n_bind, ask]
  by_cases h : k ≤ (probe L q).lo
  · rw [ite_eq_left h, ite_eq_left h]; exact ⟨rfl, by change 1 + 0 ≤ _; omega⟩
  · rw [ite_eq_right h, ite_eq_right h]
    rcases (probe L q).piv with _ | v
    · exact ⟨rfl, by change 1 + 0 ≤ _; omega⟩
    · have e := walkEndA_spec L v q
      dsimp only; rw [Asked.val_bind, Asked.n_bind, Asked.val_pure, Asked.n_pure, e.1]
      exact ⟨rfl, by omega⟩

theorem card_walkI (U L : View Q) (v : Piv Q) (q q' : ℕ) : #(walkI U L v q q') ≤ 1 := card_le_one.2 fun a ha b hb => by
  obtain ⟨a1, a2, a3⟩ := mem_filter.1 ha; obtain ⟨b1, b2, b3⟩ := mem_filter.1 hb
  exact le_antisymm (a3 b b1 b2) (b3 a a1 a2)

/-- The walk asks `1 + lg` probes in each round, and gives at most three columns to test. -/
theorem walkA_spec (U L : View Q) (k : ℕ) : ∀ n q, (walkA U L k n q).val = walk U L k n q ∧ (walkA U L k n q).n ≤ walkLen U L k n q * (lgY L.Y + 1) ∧
    #(walk U L k n q) ≤ 3 * walkLen U L k n q := by
  intro n; induction n with
  | zero => intro q; exact ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩
  | succ n ih =>
    intro q; unfold walkA walk walkLen
    by_cases h : L.Y < q
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]; exact ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩
    rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, Asked.val_bind, Asked.n_bind]
    obtain ⟨e1, e2⟩ := walkRoundA_spec U L k q
    rw [e1]
    have hc : ∀ t q', walkRound U L k q = some (t, q') → #t ≤ 3 := fun t q' h1 => by
      unfold walkRound at h1; split_ifs at h1
      rcases hp : (probe L q).piv with _ | v <;> rw [hp] at h1 <;> simp only [Option.some.injEq, Prod.mk.injEq] at h1 <;> rw [← h1.1]
      · simp
      · have a := card_union_le {q, walkEnd L v q} (walkI U L v q (walkEnd L v q)); have b := card_walkI U L v q (walkEnd L v q)
        have d := card_le_two (a := q) (b := walkEnd L v q); omega
    rcases hr : walkRound U L k q with _ | ⟨t, q'⟩
    · exact ⟨rfl, by change _ + 0 ≤ 1 * _; omega, Nat.zero_le _⟩
    · obtain ⟨i1, i2, i3⟩ := ih q'
      have := hc t q' hr
      dsimp only; rw [Asked.val_bind, Asked.n_bind, Asked.val_pure, Asked.n_pure, i1]
      refine ⟨rfl, by rw [add_mul]; omega, (card_union_le _ _).trans (by omega)⟩

end RangeLIS.PaperText.Cube
