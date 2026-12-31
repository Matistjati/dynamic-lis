import RangeLIS.CubeSpace.Inv

/-!
# The lengths of the lists in a state of `cubeSpace`

`Shape N M W`: the lists and the array in the state `W` have the lengths that they should have, and the clock says whether the next structure is in the making. This is true for every structure `O` inside, on every tape
and for every budget; only `1 ≤ M` is needed. `Shape.clock`: after an assignment the clock is 0 if it was the last one of a period, and else one more.

Not said: anything about the values in the lists, or about `O`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeRoom

open Steps DirectLIS DynLIS.CubeOuter DynLIS.CubeOuter.Space
open RangeLIS.Corridor (Later)

variable {γ : Type} {M R N : ℕ} {O : ChainOps γ M R} {ω : Tape (Shared.Scale M) R} {W : State γ}

/-- The next structure, at the clock `age`. -/
def NextShape (N M age : ℕ) : Next γ → Prop
  | .making job a log => age < M ∧ job.result.2.length = N ∧ a.length = N ∧ log.length ≤ 2 * M
  | .running _ a => M ≤ age ∧ a.length = N

structure Shape (N M : ℕ) (W : State γ) : Prop where
  next : NextShape N M W.age W.next
  log : W.log.length = W.age
  ring : W.ring.size = 2 * M
  age : W.age < 2 * M

theorem renew_length (O : ChainOps γ M R) (ω : Tape (Shared.Scale M) R) (B : ℕ) {a : DynLIS.Arr} (ha : a.length = N) (log : List Op) :
    (renewS O ω B a log).val.2.length = N := by
  rw [renewS_val]
  exact (length_ops _ _).trans ha

theorem NextShape.next {age J B : ℕ} {ring : Array Op} {nx : Next γ} (h : NextShape N M age nx) : NextShape N M (age + 1) (nextS O ω B J age ring nx).val := by
  cases nx with
  | making job a log =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have keep : (job.work J).val.result = job.result := rfl
    simp only [nextS, val_bind]
    split_ifs with q
    · split
      · rename_i g a' e
        have e' : (job.work J).val.result = (g, a') := by
          unfold Later.take? at e
          split_ifs at e
          exact Option.some.inj e
        rw [keep] at e'
        rw [e'] at h2
        exact ⟨q.ge, h2⟩
      · exact ⟨q.ge, renew_length O ω B h3 log⟩
    · exact ⟨by omega, h2, h3, h4⟩
  | running g a => exact ⟨Nat.le_succ_of_le h.1, h.2⟩

/-- **One assignment**, and the clock. -/
theorem Shape.step (hM : 1 ≤ M) (h : Shape N M W) (o : Op) :
    Shape N M (stepS O ω W o).val.1 ∧ (stepS O ω W o).val.1.age = if W.age + 1 = 2 * M then 0 else W.age + 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have r : (W.ring.setIfInBounds W.age o).size = 2 * M := by rw [Array.size_setIfInBounds, h3]
  have n := h1.next (O := O) (ω := ω) (J := W.budget) (B := W.B) (ring := W.ring.setIfInBounds W.age o)
  have l : (o :: W.log).length = W.age + 1 := by rw [List.length_cons, h2]
  simp only [stepS, val_bind, val_writeA]
  split_ifs with q
  · split
    · rename_i g a e
      rw [e] at n
      exact ⟨⟨⟨hM, renew_length O ω _ n.2 _, n.2, by omega⟩, rfl, r, show 0 < 2 * M by omega⟩, rfl⟩
    · rename_i job a log e
      rw [e] at n
      have := n.1
      omega
  · exact ⟨⟨n, l, r, show W.age + 1 < 2 * M by omega⟩, rfl⟩

/-- **Preprocessing.** -/
theorem Shape.start (hM : 1 ≤ M) (Q : Price) (c B : ℕ) {a : DynLIS.Arr} (ha : a.length = N) : Shape N M (startS O Q c B ω a).val := by
  simp only [startS, val_bind, val_replicateL, val_toArrayL, val_pure]
  exact ⟨⟨hM, renew_length O ω B ha [], ha, by simp⟩, rfl, by simp, show 0 < 2 * M by omega⟩

theorem Shape.start_age (Q : Price) (c B : ℕ) (a : DynLIS.Arr) : (startS O Q c B ω a).val.age = 0 := by
  simp only [startS, val_bind, val_replicateL, val_toArrayL, val_pure]

end RangeLIS.Machine.CubeRoom
