module

public import RangeLIS.CubeOuter.ChainPass

/-!
# The chain of blocks: the clock, and one assignment

Proofs. `renewS_ok`: a block is built again only if `T < 2 u + 4`, where `u` is the number of events since it was built. `assignS_ok`: one assignment
leaves a right state and the right answer, and every block can bear one more assignment. **Amortised steps:** `events` counts the events since the
last build, over all blocks. A build costs at most `debtE` for each event of its block (`build_paid`: `T ≤ 5 u`, so `M + 1 ≤ 5 u (M / T + 1)`), and
an assignment adds at most two events. So the steps of an assignment and `debtE * events` after it are together at most `debtE * events` before it
and a fixed amount.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O7

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps
open RangeLIS.SqrtAlg (getD_set_eq' getD_set_ne')

variable {β : Type} {M R : ℕ} {O : Blocks β M R} {inv : ℕ → ℤ → ℤ → BlockInv β M R} {P₁ P₂ : Price} {T c N B : ℕ}
  {ω : Tape (Shared.Scale M) R} {A : Finset Arr} {a a' : Arr}

/-! ### Changed arrays -/

theorem Known.set (h : Known A N B a) {x : ℕ} {u : Option ℤ} (hA : a.set x u ∈ A) (hu : ∀ v ∈ u, |v| ≤ B) : Known A N B (a.set x u) := by
  refine ⟨hA, by rw [List.length_set]; exact h.len, fun v hv => ?_⟩
  have mem : ∀ {b : Arr}, v ∈ vals b ↔ some v ∈ b := by intro b; simp [vals]
  rcases List.mem_or_eq_of_mem_set (mem.1 hv) with q | q
  · exact h.val v (mem.2 q)
  · exact hu v q.symm

/-! ### The events since the last build -/

def events (K : ℕ) (ss : Array (Option (Slot β))) : ℕ := ∑ j ∈ Finset.range K, usedOf ss j

theorem events_add {K k : ℕ} (hk : k < K) {ss ss' : Array (Option (Slot β))} (h : ∀ j, usedOf ss' j = usedOf ss j + if j = k then 1 else 0) :
    events K ss' = events K ss + 1 := by
  unfold events
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, Finset.sum_ite_eq' _ k, ite_eq_left (Finset.mem_range.2 hk)]

theorem events_zero {K k : ℕ} (hk : k < K) {ss ss' : Array (Option (Slot β))} (h : ∀ j, usedOf ss' j = if j = k then 0 else usedOf ss j) :
    events K ss' + usedOf ss k = events K ss := by
  have e := Finset.sum_erase_add (Finset.range K) (usedOf ss) (Finset.mem_range.2 hk)
  have e' := Finset.sum_erase_add (Finset.range K) (usedOf ss') (Finset.mem_range.2 hk)
  rw [h k, ite_eq_left rfl, Nat.add_zero, Finset.sum_congr rfl fun j hj => (h j).trans (ite_eq_right (Finset.ne_of_mem_erase hj))] at e'
  unfold events
  rw [← e', e]

/-- The steps of a build. -/
def buildE (P₁ : Price) (n M R c : ℕ) : ℕ := P₁.unit n (kap n) * (R + 1) * (c + 1) * (M + 1) + M + 1

/-- What an event pays for the next build of its block. -/
def debtE (P₁ : Price) (n T M R c : ℕ) : ℕ := 5 * (P₁.unit n (kap n) * (R + 1) * (c + 1) + 3) * (M / T + 1)

theorem build_paid (P₁ : Price) (n R c : ℕ) {M u : ℕ} (ht : 5 ≤ T) (hu : T < 2 * u + 4) :
    buildE P₁ n M R c + 2 ≤ debtE P₁ n T M R c * u := by
  have h1 := Nat.lt_mul_div_succ M (show 0 < T by omega)
  have h2 : T * (M / T + 1) ≤ 5 * u * (M / T + 1) := Nat.mul_le_mul_right _ (by omega)
  unfold buildE debtE
  generalize P₁.unit n (kap n) * (R + 1) * (c + 1) = U
  calc U * (M + 1) + M + 1 + 2 ≤ (U + 3) * (M + 1) := by rw [Nat.add_mul]; omega
    _ ≤ (U + 3) * (5 * u * (M / T + 1)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

namespace Setting

variable (S : Setting O inv P₁ P₂ T c N B ω A)
include S

/-- Building one block, from the cells and the tails before it. -/
theorem buildS_ok (ha : Known A N B a) {k : ℕ} {t : Ordnode ℤ} (ht : TailOk a (bd N M k) t) :
    let r := buildS O ω B a.toArray k t
    r.val.2 = strip a (bd N M k) (bd N M (k + 1)) ∧ SlotOk inv T N B ω A a k r.val.1 ∧ r.val.1.used = 0 ∧
      r.cost ≤ buildE P₁ (big N M B) M R c := by
  have hs : a.toArray.size = N := by simpa using ha.len
  obtain ⟨p1, p2⟩ := pointsS_ok a M k
  rw [ha.len] at p1
  obtain ⟨b1, b2⟩ := S.build_ok ha ht
  simp only [buildS, val_bind, cost_bind, val_pure, cost_pure, hs, p1, p2]
  exact ⟨trivial, b1, trivial, by unfold buildE; omega⟩

theorem renewS_ok (ha : Known A N B a) {g : Chain β} (h : Good inv T N B ω A a g) {k : ℕ} (hk : k ≤ N / M) :
    let r := renewS O T ω g k
    Good inv T N B ω A a r.val ∧
      (((∀ j, usedOf r.val.slots j = usedOf g.slots j) ∧ 2 * usedOf g.slots k + 4 ≤ T ∧ r.cost ≤ 2) ∨
        ((∀ j, usedOf r.val.slots j = if j = k then 0 else usedOf g.slots j) ∧ T < 2 * usedOf g.slots k + 4 ∧
          r.cost ≤ buildE P₁ (big N M B) M R c + 2)) := by
  obtain ⟨s, hs, hs'⟩ := h.all.slots k hk
  have us : usedOf g.slots k = s.used := by unfold usedOf; rw [hs]; rfl
  have hsize := h.all.ssize
  have ht : TailOk a (bd N M k) (g.tails.getD k .nil) := by simpa using h.all.tails k (by omega)
  by_cases hc : T < 2 * s.used + 4
  · obtain ⟨-, b2, b3, b4⟩ := S.buildS_ok ha ht
    simp only [renewS, hs, hc, ↓reduceIte, h.bound, h.cells, val_bind, cost_bind, cost_tick, val_writeA, cost_writeA, val_pure, cost_pure, us]
    refine ⟨⟨rfl, rfl, h.all.tsize, (Array.size_setIfInBounds ..).trans hsize, h.all.tails, fun j hj => ?_⟩,
      Or.inr ⟨fun j => ?_, trivial, by omega⟩⟩
    · by_cases q : j = k
      · subst q; exact ⟨_, getD_set_eq' _ (by omega) _ _, by simpa using b2⟩
      · rw [getD_set_ne' _ (Ne.symm q)]; exact h.all.slots j hj
    · rw [usedOf_set (by omega), b3]
  · simp only [renewS, hs, hc, ↓reduceIte, val_bind, cost_bind, cost_tick, val_pure, cost_pure, us]
    exact ⟨h, Or.inl ⟨fun _ => trivial, by omega, by omega⟩⟩

theorem lastS_ok (ha : Known A N B a) {g : Chain β} (h : Good inv T N B ω A a g) :
    (lastS M g).val = lis (vals a) ∧ (lastS M g).cost = 1 := by
  have hs : g.cells.size = N := by rw [h.cells]; simpa using ha.len
  have ht : TailOk a (bd N M (N / M + 1)) (g.tails.getD (N / M + 1) .nil) := by simpa using h.all.tails _ le_rfl
  refine ⟨?_, rfl⟩
  simp only [lastS, hs, val_bind, val_pure]
  rw [size_eq_card ht.valid, ht.eq, bd_last S.one_le, tailsAt, before_all (by rw [ha.len]), lis_eq_card_patience]

/-- The old point leaves. -/
theorem leaveS_ok (ha : Known A N B a) {g : Chain β} (h : Good inv T N B ω A a g) {x : ℕ} (hx : x < N) (hA : a.set x none ∈ A)
    (hu : 2 * usedOf g.slots (x / M) + 2 ≤ T) :
    let r := leaveS O g x
    Good inv T N B ω A (a.set x none) r.val ∧
      (∃ d ≤ 1, ∀ j, usedOf r.val.slots j = usedOf g.slots j + if j = x / M then d else 0) ∧ r.cost ≤ eventE P₁ P₂ (big N M B) T N M R c := by
  have cell : g.cells.getD x none = present a x := by
    rw [h.cells, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
    unfold present
    cases a[x]? <;> rfl
  cases hp : present a x with
  | none =>
    have e : a.set x none = a := absent hp
    simp only [leaveS, cell, hp, val_pure, cost_pure]
    rw [e]
    exact ⟨h, ⟨0, Nat.zero_le _, fun j => by simp⟩, Nat.zero_le _⟩
  | some v =>
    obtain ⟨p1, p2⟩ := point_before hp
    obtain ⟨r1, r2, r3⟩ := S.eventS_ok ha (ha.set hA (by simp)) h hx (ha.val v (value_mem p1)) (add := false) hu rfl ⟨p1, p2⟩
    simp only [leaveS, cell, hp]
    exact ⟨r1, ⟨1, le_rfl, r2⟩, r3⟩

/-- The amount for one assignment. -/
def stepE (P₁ P₂ : Price) (n T N M R c : ℕ) : ℕ := 2 * eventE P₁ P₂ n T N M R c + 2 * debtE P₁ n T M R c + 4

/-- **One assignment.** -/
theorem assignS_ok (ha : Known A N B a) {g : Chain β} (h : Good inv T N B ω A a g) (hu : ∀ j, 2 * usedOf g.slots j + 4 ≤ T) {op : Op}
    (h1 : clear a op.1 ∈ A) (h2 : DirectLIS.apply a op ∈ A) (hv : |op.2| ≤ B) :
    let r := assignS O T ω g op
    Good inv T N B ω A (DirectLIS.apply a op) r.val.1 ∧ (∀ j, 2 * usedOf r.val.1.slots j + 4 ≤ T) ∧ r.val.2 = lis (vals (DirectLIS.apply a op)) ∧
      r.cost + debtE P₁ (big N M B) T M R c * events (N / M + 1) r.val.1.slots ≤
        debtE P₁ (big N M B) T M R c * events (N / M + 1) g.slots + stepE P₁ P₂ (big N M B) T N M R c := by
  obtain ⟨x, v⟩ := op
  simp only at h1 h2 hv
  have hsz : g.cells.size = N := by rw [h.cells]; simpa using ha.len
  by_cases hx : x < N
  · have hk : x / M ≤ N / M := Nat.div_le_div_right hx.le
    obtain ⟨a1, ⟨d, hd, a2⟩, a3⟩ := S.leaveS_ok ha h hx h1 (by have := hu (x / M); omega)
    have k1 : Known A N B (clear a x) := ha.set h1 (by simp)
    have e : DirectLIS.apply a (x, v) = (clear a x).set x (some v) := by simp [DirectLIS.apply, assign, clear]
    have k2 : Known A N B (DirectLIS.apply a (x, v)) := ha.set h2 (by simpa using hv)
    have hz := point_after (a := clear a x) (i := x) (by rw [k1.len]; exact hx) v
    rw [show clear (clear a x) x = clear a x by simp [clear]] at hz
    obtain ⟨b1, b2, b3⟩ := S.eventS_ok k1 k2 a1 hx hv (add := true) (by rw [a2]; have := hu (x / M); split_ifs <;> omega) e
      (by rw [e]; exact hz)
    obtain ⟨c1, c2⟩ := S.renewS_ok k2 b1 hk
    obtain ⟨d1, d2⟩ := S.lastS_ok k2 c1
    have e1 : events (N / M + 1) (leaveS O g x).val.slots ≤ events (N / M + 1) g.slots + 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hd with rfl | rfl
      · exact (Finset.sum_congr rfl fun j _ => (a2 j).trans (by simp)).trans_le (Nat.le_succ _)
      · exact (events_add (by omega) a2).le
    have e2 := events_add (show x / M < N / M + 1 by omega) b2
    simp only [assignS, hsz, hx, ↓reduceIte, val_bind, cost_bind, cost_tick, val_pure, cost_pure, d1, d2]
    refine ⟨c1, fun j => ?_, trivial, ?_⟩
    · rcases c2 with ⟨q1, q2, -⟩ | ⟨q1, -, -⟩
      · rw [q1]
        by_cases q : j = x / M
        · rw [q]; exact q2
        · rw [b2, a2, ite_eq_right q, ite_eq_right q]; exact hu j
      · rw [q1]
        split_ifs with q
        · have := S.ht; omega
        · rw [b2, a2, ite_eq_right q, ite_eq_right q]; exact hu j
    · unfold stepE
      generalize hW : debtE P₁ (big N M B) T M R c = W at *
      have w1 : W * events (N / M + 1) (eventS O (leaveS O g x).val true x v).val.slots ≤ W * events (N / M + 1) g.slots + 2 * W := by
        rw [e2]
        calc _ ≤ W * (events (N / M + 1) g.slots + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
          _ = _ := by ring
      rcases c2 with ⟨q1, -, q3⟩ | ⟨q1, q2, q3⟩
      · have : events (N / M + 1) (renewS O T ω (eventS O (leaveS O g x).val true x v).val (x / M)).val.slots =
            events (N / M + 1) (eventS O (leaveS O g x).val true x v).val.slots := Finset.sum_congr rfl fun j _ => q1 j
        rw [this]; omega
      · have w2 := build_paid P₁ (big N M B) R c (M := M) S.ht q2
        rw [hW] at w2
        have w3 := events_zero (show x / M < N / M + 1 by omega) q1
        rw [← w3, Nat.mul_add] at w1
        omega
  · have e : DirectLIS.apply a (x, v) = a := List.set_eq_of_length_le (by rw [ha.len]; omega)
    obtain ⟨d1, d2⟩ := S.lastS_ok ha h
    simp only [assignS, hsz, hx, ↓reduceIte, val_bind, cost_bind, cost_tick, val_pure, cost_pure, d1, d2]
    rw [e]
    exact ⟨h, hu, rfl, by unfold stepE; omega⟩

end Setting

end DynLIS.CubeOuter.O7
