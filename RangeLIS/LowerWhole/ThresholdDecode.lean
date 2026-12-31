module

public import RangeLIS.LowerWhole.ThresholdScale
public import RangeLIS.LowerWhole.MasksVotes

/-!
# Using only the promised threshold guarantees

The extra assignment to initialise the cache is part of the promised script. Both
the build bound and the total bound charge this assignment. Decode the bit at the
single assignment responsible for a given report, without conditioning on earlier answers.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace RThreshold

variable (D : RThreshold)

def restore (K r : ℕ) := if r = 1 then K else K - 1

theorem decoded (K h : ℕ) (ω : D.Coin h) : ∀ (ws : Writes) (s : D.State),
    (D.decode.inst h ω).exec (K, s) ws =
      (((D.inst K h ω).exec s ws).1.map (restore K), ((D.inst K h ω).exec s ws).2)
  | [], _ => rfl
  | (p, y) :: ws, s => by
    have ih := decoded K h ω ws (D.assign s p y).1.2
    have es := congrArg Prod.snd ih
    exact Prod.ext (congrArg (restore K (D.assign s p y).1.1 :: ·) (congrArg Prod.fst ih))
      (congrArg ((D.assign s p y).2 + ·) es)

theorem restore_get {K : ℕ} {a : List ℤ} {ws : Writes} (ht : TwoLengths K a ws) (j : ℕ) :
    (((lengthsA a ws)[j]?).map (indicatorK K)).map (restore K) = (lengthsA a ws)[j]? := by
  cases h : (lengthsA a ws)[j]? with
  | none => rfl
  | some l =>
    obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.mp h
    have hc := ht.2.2 l (List.mem_cons_of_mem _ (e ▸ List.getElem_mem hl))
    have := ht.1
    simp only [Option.map_some, restore, indicatorK]
    split <;> simp only [ite_true, zero_ne_one, ite_false, Option.some.injEq] <;> omega

variable {D} {a : List ℤ} {ops : List WOp} {h : ℕ}

/-- Marginal correctness on a single promised script. -/
theorem correct (hd : D.RCorrect) (ht : TwoLengths (key a) a (asg₀ a ops))
    (hne : a ≠ []) (hs : SmallArr a) (hl : a.length ≤ h) (ho : ops.length ≤ h)
    (hv : WholeOps a.length ops) (j : ℕ) (hj : j < nReport ops) :
    2 / 3 ≤ pr (fun x : D.decode.toRW.Coin h =>
      (((D.decode.toRW.inst h x).exec (D.decode.toRW.build h x a).1 ops).2.1[j]?).map id =
        ((lengths a ops)[j]?).map id) := by
  have hn := length_eq_nums ops
  have hw : (asg₀ a ops).length = nAssign ops + 1 := by rw [asg₀, List.length_cons, asg_length]
  have hx := hd (key a) (h + 1) a _ ht hs (by omega) (by omega) (small_asg hne hs hv)
    (before ops j) (by have := before_le ops j; omega)
  refine hx.trans (Counting.mono ?_)
  intro ω hω
  let T := D.decode.inst (h + 1) ω
  change ((T.toW.exec (T.toW.build a).1 ops).2.1[j]?).map id = _
  rw [(toW_exec T a ops).1, lengths_auto hne, pick_get _ _ _ _ hj, pick_get _ _ _ _ hj]
  · have e := D.decoded (key a) (h + 1) ω (asg₀ a ops) (D.build (key a) (h + 1) ω a).1
    change T.exec (T.build a).1 (asg₀ a ops) = _ at e
    rw [e, List.getElem?_map, hω, restore_get ht]
  · rw [lengthsA_length, hw]; omega
  · rw [auto_length, hw]; omega

/-- Cost including the initial self-assignment. -/
theorem total {cP KP c : ℝ} {U : ℕ → ℝ} (hd : D.RCost cP KP U)
    (hc : ∀ N : ℕ, 1 ≤ N → U N ≤ c * (N : ℝ) ^ (1 : ℝ))
    (ht : TwoLengths (key a) a (asg₀ a ops))
    (hne : a ≠ []) (hs : SmallArr a) (hl : a.length ≤ h) (ho : ops.length ≤ h)
    (hv : WholeOps a.length ops) :
    ex (fun ω : D.decode.toRW.Coin h => ((D.decode.toRW.build h ω a).2 : ℝ) +
      (((D.decode.toRW.inst h ω).exec (D.decode.toRW.build h ω a).1 ops).2.2 : ℝ)) ≤
      (|KP| + |c|) * (a.length : ℝ) ^ max cP 1 + nAssign ops * U a.length + nReport ops * 0 := by
  have hn := length_eq_nums ops
  have hw : (asg₀ a ops).length = nAssign ops + 1 := by rw [asg₀, List.length_cons, asg_length]
  have hx := hd (key a) (h + 1) a _ ht hs (by omega) (by omega) (small_asg hne hs hv)
  rw [hw] at hx
  refine le_trans (le_of_eq (congrArg ex ?_))
    (hx.trans (extra_le hc (List.length_pos_iff.mpr hne)))
  funext ω
  let T := D.decode.inst (h + 1) ω
  have e := D.decoded (key a) (h + 1) ω (asg₀ a ops) (D.build (key a) (h + 1) ω a).1
  change T.exec (T.build a).1 (asg₀ a ops) = _ at e
  have t := (toW_exec T a ops).2
  rw [e] at t
  exact_mod_cast t

theorem promised (b : Block) (vs : List Vector) :
    TwoLengths (key (thresholdProg.init b)) (thresholdProg.init b)
      (asg₀ (thresholdProg.init b) (thresholdProg.all b vs)) := by
  rw [show key (thresholdProg.init b) = b.level from b.protected_key Block.zeros b.last b.lastLine]
  exact b.threshold_promise vs

theorem on_script {cP KP c : ℝ} {U : ℕ → ℝ} (hd : D.RCorrect) (ht : D.RCost cP KP U)
    (hc : ∀ N : ℕ, 1 ≤ N → U N ≤ c * (N : ℝ) ^ (1 : ℝ))
    (b : Block) (vs : List Vector) (hl : (thresholdProg.init b).length ≤ h)
    (ho : (thresholdProg.all b vs).length ≤ h) :
    Voting.On D.decode.toRW h thresholdProg.mod (thresholdProg.init b) (thresholdProg.all b vs)
      (max cP 1) (|KP| + |c|) U (fun _ => 0) where
  build := by
    have e := total ht hc (promised b []) (thresholdProg_good.ne b) (thresholdProg_good.small b) hl
      (Nat.zero_le _) (all_small thresholdProg_good b [])
    simpa only [Prog.all, List.flatMap_nil, WLStruct.exec, nAssign, nReport, Nat.cast_zero,
      zero_mul, add_zero] using e
  total := total ht hc (promised b vs) (thresholdProg_good.ne b) (thresholdProg_good.small b) hl ho
    (all_small thresholdProg_good b vs)
  correct := correct hd (promised b vs) (thresholdProg_good.ne b) (thresholdProg_good.small b) hl ho
    (all_small thresholdProg_good b vs)

end RThreshold
end RangeLIS.Lower.Whole
