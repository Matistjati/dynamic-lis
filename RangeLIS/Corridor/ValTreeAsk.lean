module

public import RangeLIS.Corridor.ValTree
public import RangeLIS.SqrtAlgBal
public import RangeLIS.Corridor.FrozenKer

/-!
# `AskStmt`

A query is one pair of heights `x ≤ z` at the root. Without edits the snapshot kernel answers, otherwise one present path without neighbours
(`paths_one`), whose score is `T w x z` for the present word `w` (`IsNow.pair`). The path is found by `nodeSweep` at the root, which is not one of
the four procedures of a height: so the theorem takes `SweepStmt` as a hypothesis.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

namespace V7

open Steps

variable {C : Type}

/-! ### The fan-out -/

theorem two_le_fanout (n : ℕ) : 2 ≤ (fanout n).val := by
  have h : ∀ s : ℕ, 1 ≤ (twoS s).val := fun s => by
    induction s with
    | zero => exact le_rfl
    | succ s ih => simp only [twoS, val_bind, val_pure]; omega
  obtain ⟨s, hs⟩ : ∃ s, (fanout n).val = 2 * (twoS s).val := ⟨_, rfl⟩
  have := h s
  omega

/-! ### One path -/

theorem log2S_one : (log2S 1).val = 0 := by rw [(SqrtAlg.log2S_spec 1).1]; rfl

/-- One ask is one midpoint without neighbours. -/
theorem paths_one (V : Lvl C) (b : Block C) (rev : Bool) (a : Ask) {p : Path}
    (h : (V.sweep b rev [⟨a, none, none⟩]).val = [p]) : (paths V b rev [a]).val = [p] := by
  have h1 : (log2S [a].toArray.size).val = 0 := log2S_one
  have h2 : midOf [a].toArray (List.replicate [a].toArray.size (default : Path)).toArray (0, [a].toArray.size - 1) = ⟨a, none, none⟩ := by
    simp [midOf, spanMid]
  have h3 : (pathGo V b rev [a].toArray (0 + 1) [(0, [a].toArray.size - 1)] (List.replicate [a].toArray.size (default : Path)).toArray).val
      = [p].toArray := by
    simp only [pathGo, val_bind, val_mapL, List.map_cons, List.map_nil, h2, h, List.isEmpty_cons,
      Bool.false_eq_true, ↓reduceIte]
    simp [writeMids, spanMid]
  simp only [paths, val_bind, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, val_toArrayL, val_replicateL, h1]
  exact congrArg (fun r : Array Path => (cellsA r default 1 []).val) h3

theorem pairJob_eq (S : Split) (x z : ℕ) : pairJob x z = (mkJob S (pairReq x z)).val := by
  have h1 : (log2S (pairReq x z).runs.length).val = 0 := log2S_one
  simp only [mkJob, val_bind, val_lenL, h1]
  rfl

theorem askOK_pair {n : ℕ} (b : Block C) {x z : ℕ} (h : x ≤ z) (hz : z ≤ n) : AskOK n b false ⟨pairJob x z, x⟩ :=
  ⟨⟨⟨le_rfl, le_rfl, h, h⟩, le_rfl, hz, rfl, rfl, le_rfl⟩, le_rfl, le_rfl, pairJob_eq _ x z⟩

/-- The score of the path of a single pair, when nothing follows the block. -/
theorem _root_.RangeLIS.Corridor.Alg.IsNow.pair {n : ℕ} {v : View} {x z : ℕ} {p : Path} (h : IsNow n v false ⟨pairJob x z, x⟩ p)
    (hxz : x ≤ z) (hv : v.post = []) : p.score = T v.new x z := by
  have h1 : p.score = opt (fun w => T v.new x w + (T v.post w z + runAt [⟨z, z, 0⟩] w)) (max x z) z := h.2.2
  rw [h1, max_eq_right hxz, opt_self, hv, T_nil]
  simp [runAt]

/-! ### The answer -/

/-- A window beyond the grid. -/
theorem T_clip {n : ℕ} {w : Word} (h : OnGrid n w) (x z : ℕ) : T w (min x n) (min z n) = T w x z := by
  have e : w.filter (fun h => decide (min x n < h ∧ h ≤ min z n)) = w.filter fun h => decide (x < h ∧ h ≤ z) :=
    List.filter_congr fun a ha => by
      have := h.2 a ha
      rw [decide_eq_decide]
      omega
  rw [T, T, e]

theorem rootPair_val {n j : ℕ} (hS : SweepGood n (NodeIs n (Is n j)) (nodeSweep (ops n j) n)) {b : Node (Blk j)} {v : View}
    (hb : NodeIs n (Is n j) b v) (hv : v.post = []) {x z : ℕ} (hxz : x ≤ z) (hz : z ≤ n) : (rootPair n j b x z).val = T v.new x z := by
  by_cases hd : b.d = 0
  · have h1 : v.old = v.new := diff_eq (by have := hb.1.diff; rwa [← hb.1.d, hd] at this)
    have h2 : b.ker = (kerBuild v.old).val := hb.1.ker false
    simp only [rootPair, val_bind, ite_eq_left hd, h2, kerAt_val, h1]
  · have h1 := hS b v hb false [⟨⟨pairJob x z, x⟩, none, none⟩] (fun m hm => by
        rw [List.mem_singleton.1 hm]
        exact ⟨askOK_pair b hxz hz, fun _ h => by simp at h, fun _ h => by simp at h⟩) (List.pairwise_singleton _ _)
    obtain ⟨p, ps, h2, h3, h4⟩ := List.forall₂_cons_left_iff.1 h1
    rw [List.forall₂_nil_left_iff.1 h3] at h4
    have h5 := paths_one (lvlNode (ops n j) n) b false ⟨pairJob x z, x⟩ h4
    simp only [rootPair, val_bind, ite_eq_right hd, h5]
    exact h2.pair hxz hv

end V7

open V7 Steps

/-- **`AskStmt`.** Every query is right if the procedures of all heights and the sweep over the children of a node are. -/
theorem askStmt (hS : SweepStmt) : AskStmt := fun hO a ch hn hl l r => by
  obtain ⟨v, h1, -, h3, h4, -, h6⟩ := editedStmt (fanout a.length).val a ch (two_le_fanout _) hn hl
  have e : (corridor.build a).val = (buildK (fanout a.length).val a).val := rfl
  rw [e]
  generalize (buildK (fanout a.length).val a).val = S at *
  have hlen : (opsApply a ch).length = a.length := length_opsApply a ch
  have hT : (rangeLis (opsApply a ch) l r : ℤ) = T v.new (min l a.length) (min (r + 1) a.length) := by
    rw [arrayStmt, h4, T_clip (hlen ▸ grid_wordOf _)]
  change (ask S ch l r).val = _
  simp only [ask, val_bind, h6]
  by_cases hz : min (r + 1) a.length ≤ min l a.length
  · rw [T_empty _ hz] at hT
    simp only [ite_eq_left hz, val_pure]
    exact_mod_cast hT.symm
  · simp only [ite_eq_right hz, val_bind, val_pure]
    have h7 := rootPair_val (hS _ _ _ _ (hO a.length S.j)).1 h1 h3 (not_le.1 hz).le (min_le_right _ _)
    rw [h7, ← hT, Int.toNat_natCast]

end RangeLIS.Corridor.Alg
