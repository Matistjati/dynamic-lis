import RangeLIS.PaperText.FTimeDefs
import RangeLIS.BelowHalf.Final

/-!
# "Space" and "All outcomes" (a section of an earlier version of the text)

These two paragraphs are about the whole structure.  The statements here are those of the library for its program `rangeLisS` (the same algorithm, with the limits), in the words of the text.
The algorithm that `E*.lean` assembles from the lemmas of the text has no limits.
-/

namespace RangeLIS.PaperText.Below
open RangeLIS RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame
open RangeLIS.BelowHalf.Guard (stopS meterS)
open RangeLIS.BelowHalf.Scale (side)
open RangeLIS.PivotAlg (lg)

/-- "If another computation exceeds its limit, we stop it": a stopped computation never makes more than `k + 1` steps, it returns nothing if it needs more than `k`, and
"In the good case no limit is reached": otherwise the result is the same, with one step more. -/
theorem stop_rule {α : Type} (k : ℕ) (m : Steps α) :
    (stopS k m).cost ≤ k + 1 ∧ (k < m.cost → (stopS k m).val = none) ∧ (m.cost ≤ k → (stopS k m).val = some m.val ∧ (stopS k m).cost = m.cost + 1) :=
  ⟨Guard.stopS_le k m, fun h => by rw [Guard.stopS_val]; exact ite_eq_right (not_le.2 h), Guard.stopS_enough⟩

/-- "After an event or an epoch was stopped, we keep only the file, and every query is answered with `0` from then on."  `live` is the sampled structure of the present epoch. -/
theorem after_stop (O : EpochOps) (F : Frame O.State) (h : F.live = none) : (∀ z, (pushF O F z).val.live = none) ∧ ∀ i j, (askF O F i j).val = 0 :=
  ⟨fun z => by simp only [pushF, h]; rfl, fun i j => by simp only [askF, h]; rfl⟩

/-- An event that exceeds its limit is stopped, and then nothing of the sampled structure is kept. -/
theorem event_stopped (O : EpochOps) (F : Frame O.State) (z : Phase) {x : O.State} (h : F.live = some x) (hc : F.credit + F.U < (O.push F.env x z.head z.fill).cost) :
    (pushF O F z).val.live = none := by
  have : (meterS (F.credit + F.U) (O.push F.env x z.head z.fill)).val = none := by
    rw [(Guard.meterS_spec _ _).1]; exact ite_eq_right (not_le.2 hc)
  simp only [pushF, h, val_bind, this]; rfl

/-- "A query that is stopped answers `0` and changes nothing." -/
theorem query_stopped (O : EpochOps) (F : Frame O.State) (i j : ℕ) {x : O.State} (h : F.live = some x) (hc : F.Q < (O.ask F.env x i j).cost) : (askF O F i j).val = 0 := by
  have := (stop_rule F.Q (O.ask F.env x i j)).2.1 hc
  simp only [askF, h, val_bind, this]; rfl

theorem query_keeps {τ : Type} (S : Service τ) (σ : S.State) (l r : ℕ) : (S.serve σ (.ask l r)).val.1 = σ := rfl

/-- **"All outcomes."**  For every outcome `bits` of the random bits, every array and every policy (which sees all answers), with `C = polylog n` (`bigC K e a c` depends on the exponents only) and `S = side
n ^ 4`: "the preprocessing takes at most `C(n)n` steps", "the events of an epoch, with the start of the next epoch, at most `C(n)S` on average, in each prefix", "a query at most `C(n)S`". Differences:
the average is over the assignments of each prefix of the history, not over the events of an epoch.  `K`, `e` give the limits. -/
theorem all_outcomes {K : ℕ} (hK : 2 ^ 28 ≤ K) (e a c : ℕ) (A : List ℤ) (hA : 0 < A.length) (bits : List Bool) :
    let C := Account.bigC K e a c * lg A.length ^ (e + 2); let S := side A.length ^ 4
    ((rangeLisS K e a c).start bits A).cost ≤ C * A.length ∧ ∀ π : Policy, π.Valid A.length → ∀ s : ℕ, let L := (rangeLisS K e a c).play bits A π s
      (∀ i, updSteps (L.take i) ≤ numUpd (L.take i) * (C * S)) ∧ ∀ x ∈ askSteps L, x ≤ C * S := by
  obtain ⟨h1, h2⟩ := final_resources hK e a c A hA bits
  exact ⟨h1, fun π hπ s => (h2 π hπ s).1⟩

/-- **"Space."**  For every outcome and every policy, after any number `s` of operations: "Everything else that exists at some moment … was written since the start of the last epoch, or by the present
query".  `m.now + m.last` are the steps since the start of the last epoch and of the one before; `arrays` are the words of the file, its copy, and the random numbers.  All together are at most `C n` words
(first line), also with the steps of any query (second line), while the file is changed in one assignment (third line), and "in the middle of an assignment, which may have more than `E` events: then a new
epoch begins during the assignment" (fourth line: after the events `zs` of this assignment, during the event `z`).
Differences: one epoch more is counted than the text says is needed; words are counted by steps ("A step writes `O(1)` words").  That each word has `O(log n)` bits is `stored_small` of the library. -/
theorem space_any {K : ℕ} (hK : 2 ^ 28 ≤ K) (e a c : ℕ) (A : List ℤ) (hA : 0 < A.length) (bits : List Bool) (π : Policy) (hπ : π.Valid A.length) (s : ℕ) :
    let C := Account.bigC K e a c * lg A.length ^ (e + 2); let R := rangeLisS K e a c; let r := R.reach π s (R.start bits A).val []
    ∃ (F : Frame epochS.State) (m : Ledger), r.1.2 = F ∧
      (F, m) = goF epochS (filePhases (buildS A).val r.2) (startF epochS K e a c bits A.length (buildS A).val.own).val ⟨(startF epochS K e a c bits A.length (buildS A).val.own).cost, 0⟩ ∧
      arrays r.1.1 F + (m.now + m.last) ≤ C * A.length ∧
      (∀ l r', arrays r.1.1 F + (m.now + m.last) + (R.ask r.1 l r').cost ≤ C * A.length) ∧
      (∀ p v, p < A.length → arrays r.1.1 F + (m.now + m.last) + (assignS r.1.1 p v).cost ≤ C * A.length) ∧
      ∀ p v, p < A.length → ∀ zs z, zs ++ [z] <+: (assignS r.1.1 p v).val.2 → let h := goF epochS zs F m
        arrays r.1.1 h.1 + (h.2.now + h.2.last) + (assignS r.1.1 p v).cost + (pushF epochS h.1 z).cost ≤ C * A.length := by
  obtain ⟨-, h2⟩ := final_resources hK e a c A hA bits
  obtain ⟨-, g, M⟩ := h2 π hπ s
  have fr := M.frame
  refine ⟨g.1, g.2, fr, M.led, by rw [← fr]; exact M.size, fun l r' => by rw [← fr]; exact M.during.ask l r', fun p v hp => by rw [← fr]; exact M.during.file p v hp, fun p v hp zs z hz => ?_⟩
  rw [← fr]; exact M.during.phase p v hp zs z hz

end RangeLIS.PaperText.Below
