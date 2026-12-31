module

public import RangeLIS.CubeOuter.SlowPass
public import RangeLIS.CubeOuter.ChainGood

/-!
# The contract with a bound for every single assignment; one assignment; preprocessing

`costs`: the steps of each assignment of a run, in order. `ChainWorst` is the contract of the chain (`ChainGood` in `Blocks.lean`) with a bound
for **each** assignment in place of the bounds for sums.

Proofs. `assignS_ok`: an assignment is at most two events. `blocksS_ok`: preprocessing builds one copy of each block and orders the next one. The
run and the prices are in `SlowRun.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps

/-- The steps of each assignment of the run `play O adv ω s g h`. -/
def costs {γ : Type} {M R : ℕ} (O : ChainOps γ M R) (adv : Adversary) (ω : Tape (Shared.Scale M) R) : ℕ → γ → List ℕ → List ℕ
  | 0, _, _ => []
  | s + 1, g, h =>
    let o := O.step ω g (adv h)
    o.cost :: costs O adv ω s o.val.1 (o.val.2 :: h)

/-- On every tape that supports the history all answers are right, and **every single assignment** is cheap. -/
def ChainWorst {γ : Type} {M R : ℕ} (O : ChainOps γ M R) (P : Price) (T c : ℕ) : Prop :=
  ∀ (adv : Adversary) (a₀ : Arr) (s B : ℕ) (ω : Tape (Shared.Scale M) R), 5 ≤ T → T ≤ M → 1 ≤ c → Within B adv a₀ →
    Fixed.Supports T c a₀.length (Fixed.history adv a₀ [] s) ω → let N := a₀.length; let n := N + M + B + 3
    (O.start B ω a₀).cost ≤ P.unit n 0 * (R + 1) * (c + 1) * (N + M) ∧
    (play O adv ω s (O.start B ω a₀).val []).1 = truth adv a₀ [] s ∧
    ∀ t ∈ costs O adv ω s (O.start B ω a₀).val [], t ≤ P.unit n 0 * (R + 1) ^ 2 * (c + 1) * (T + N / M + M / T + 1)

namespace Slow

open O7 (bd readS Blocks blockOf Known TailOk big kap strip buildE rowE tailOk_nil bd_zero bd_last
  tailsAt before_all replay_ok' strip_length width)
open RangeLIS.SqrtAlg (replayS)

variable {β : Type} {M R : ℕ} {O : Blocks β M R} {inv : ℕ → ℤ → ℤ → BlockInv β M R} {P₁ P₂ : Price} {T c N B E F d : ℕ}
  {ω : Tape (Shared.Scale M) R} {A : Finset Arr} {a : Arr}

namespace Rig

variable (S : Rig O inv P₁ P₂ T c N B ω A F d)
include S

/-! ### One assignment -/

theorem lastS_ok (ha : Known A N B a) {g : Chain β} (h : Good O inv T N B ω A E F d a g) :
    (lastS M g).val = lis (vals a) ∧ (lastS M g).cost = 1 := by
  have hs : g.cells.size = N := by rw [h.cells]; simpa using ha.len
  have ht : TailOk a (bd N M (N / M + 1)) (g.tails.getD (N / M + 1) .nil) := by simpa using h.all.tails _ le_rfl
  refine ⟨?_, rfl⟩
  simp only [lastS, hs, val_bind, val_pure]
  rw [size_eq_card ht.valid, ht.eq, bd_last S.set.one_le, tailsAt, before_all (by rw [ha.len]), lis_eq_card_patience]

/-- The old point leaves. -/
theorem leaveS_ok (ha : Known A N B a) {g : Chain β} (h : Good O inv T N B ω A E F d a g) {x : ℕ} (hx : x < N) (hA : a.set x none ∈ A) :
    let r := leaveS O T ω g x
    Good O inv T N B ω A E F d (a.set x none) r.val ∧ r.cost ≤ eventE (big N M B) T N M E F := by
  have cell : g.cells.getD x none = present a x := by
    rw [h.cells, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
    unfold present
    cases a[x]? <;> rfl
  cases hp : present a x with
  | none =>
    have e : a.set x none = a := absent hp
    simp only [leaveS, cell, hp, val_pure, cost_pure]
    rw [e]
    exact ⟨h, Nat.zero_le _⟩
  | some v =>
    obtain ⟨p1, p2⟩ := point_before hp
    simp only [leaveS, cell, hp]
    exact S.eventS_ok ha (ha.set hA (by simp)) h hx (ha.val v (O7.value_mem p1)) (add := false) rfl ⟨p1, p2⟩

/-- The bound for one assignment. -/
def stepE (n T N M E F : ℕ) : ℕ := 2 * eventE n T N M E F + 2

/-- **One assignment.** -/
theorem assignS_ok (ha : Known A N B a) {g : Chain β} (h : Good O inv T N B ω A E F d a g) {op : Op}
    (h1 : clear a op.1 ∈ A) (h2 : DirectLIS.apply a op ∈ A) (hv : |op.2| ≤ B) :
    let r := assignS O T ω g op
    Good O inv T N B ω A E F d (DirectLIS.apply a op) r.val.1 ∧ r.val.2 = lis (vals (DirectLIS.apply a op)) ∧
      r.cost ≤ stepE (big N M B) T N M E F := by
  obtain ⟨x, v⟩ := op
  simp only at h1 h2 hv
  have hsz : g.cells.size = N := by rw [h.cells]; simpa using ha.len
  by_cases hx : x < N
  · obtain ⟨a1, a3⟩ := S.leaveS_ok ha h hx h1
    have k1 : Known A N B (clear a x) := ha.set h1 (by simp)
    have e : DirectLIS.apply a (x, v) = (clear a x).set x (some v) := by simp [DirectLIS.apply, assign, clear]
    have k2 : Known A N B (DirectLIS.apply a (x, v)) := ha.set h2 (by simpa using hv)
    have hz := point_after (a := clear a x) (i := x) (by rw [k1.len]; exact hx) v
    rw [show clear (clear a x) x = clear a x by simp [clear]] at hz
    obtain ⟨b1, b3⟩ := S.eventS_ok k1 k2 a1 hx hv (add := true) e (by rw [e]; exact hz)
    obtain ⟨d1, d2⟩ := S.lastS_ok k2 b1
    simp only [assignS, hsz, hx, ↓reduceIte, val_bind, cost_bind, cost_tick, val_pure, cost_pure, d1, d2]
    exact ⟨b1, trivial, by unfold stepE; omega⟩
  · have e : DirectLIS.apply a (x, v) = a := List.set_eq_of_length_le (by rw [ha.len]; omega)
    obtain ⟨d1, d2⟩ := S.lastS_ok ha h
    simp only [assignS, hsz, hx, ↓reduceIte, val_bind, cost_bind, cost_tick, val_pure, cost_pure, d1, d2]
    rw [e]
    exact ⟨h, rfl, by unfold stepE; omega⟩

/-! ### Preprocessing -/

theorem blocksS_ok (ha : Known A N B a) : ∀ (cnt k : ℕ) (t : Ordnode ℤ), TailOk a (bd N M k) t →
    let r := blocksS O ω B d (2 ^ d) a.toArray cnt k t
    r.val.length = cnt ∧ r.cost ≤ cnt * (rowE P₁ (big N M B) M R c + 8 * M) + 1 ∧
      ∀ j < cnt, ∃ s t', r.val[j]? = some (some s, t') ∧ SlotOk O inv T N B ω A E F d a (k + j) s ∧ TailOk a (bd N M (k + j + 1)) t'
  | 0, k, t, _ => ⟨rfl, by simp [blocksS], fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | cnt + 1, k, t, ht => by
    have hs : a.toArray.size = N := by simpa using ha.len
    obtain ⟨w1, w2⟩ := rowS_ok a ((k + 1) * M) d (k * M)
    have hp := row_points S.room w1
    rw [ha.len] at hp
    obtain ⟨-, l2⟩ := listS_ok d _ (k * M) [] w1
    obtain ⟨b1, b2⟩ := S.set.build_ok (k := k) ha ht
    have hl := strip_length (a := a) (M := M) (k := k)
    rw [ha.len] at hl
    obtain ⟨c1, c2⟩ := replay_ok' (n := big N M B) ht (width k).1 hl (by rw [ha.len]; unfold big; omega)
    obtain ⟨r1, r2, r3⟩ := blocksS_ok ha cnt (k + 1) _ c1
    have five := S.five
    have slim := S.slim
    have new : SlotOk O inv T N B ω A E F d a k
        ⟨((blockOf O N B k).build ω (readS t) (strip a (bd N M k) (bd N M (k + 1)))).val, (rowS a.toArray ((k + 1) * M) d (2 ^ d) (k * M)).val, 0,
          orderS O ω N B k (rowS a.toArray ((k + 1) * M) d (2 ^ d) (k * M)).val t⟩ :=
      ⟨w1, by simp only; omega, ⟨0, Nat.zero_le _, b1⟩, ⟨_, S.order_ok ha ht w1, fun _ => le_rfl⟩⟩
    simp only [blocksS, val_bind, cost_bind, cost_tick, val_mapL, cost_mapL, val_pure, cost_pure, hs, hp]
    refine ⟨by rw [List.length_cons, r1], ?_, fun j hj => ?_⟩
    · rw [add_one_mul cnt]
      generalize cnt * (rowE P₁ (big N M B) M R c + 8 * M) = X at *
      rw [pow_succ] at w2 l2
      unfold rowE buildE
      omega
    · cases j with
      | zero => exact ⟨_, _, rfl, new, c1⟩
      | succ j =>
        obtain ⟨s, t', q1, q2, q4⟩ := r3 j (by omega)
        exact ⟨s, t', by simpa using q1, by rw [show k + (j + 1) = k + 1 + j by omega]; exact q2,
          by rw [show k + (j + 1) + 1 = k + 1 + j + 1 by omega]; exact q4⟩

end Rig

end Slow

end DynLIS.CubeOuter
