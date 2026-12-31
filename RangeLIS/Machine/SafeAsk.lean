import RangeLIS.Machine.SafeAskPut
import RangeLIS.Machine.RecFinal

/-!
# Word-size conditions of a query (12): the query

`query_safe`: **every number that the query of the deterministic range-LIS program computes fits**, in every state that a sequence of assignments reaches, if three numbers are at most
`2 ^ (L - 1)`: `6 n + 8`, twice the cost of this query, and `r + 1`. The last one is exact: `r + 1` is computed. No bound for the values of the array and none for the number of assignments.

Why the cost: the lists that occur in a query have no bound in the library, but a counted program that makes or walks a list pays for its length, so every length is at most the cost.

What this does NOT say: that the numbers of the state itself fit (they are not computed by the query; the machine certificate asks this of the encoded state, `StateR`), or that `l` fits.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps RangeLIS.Corridor RangeLIS.Corridor.Alg C.RangeLIS C.RangeLIS.Steps C.RangeLIS.Corridor C.RangeLIS.Corridor.Alg

variable {σ : Setting} {n c : ℕ}

/-- The score of one pair of heights at the root. -/
theorem rootPair_safe (hB : Ample σ n c) {j : ℕ} {b : Node (Blk j)} {v : Alg.View} (hb : NodeIs n (Is n j) b v) {x z : ℕ} (hxz : x ≤ z) (hz : z ≤ n)
    (hc : (rootPair n j b x z).cost ≤ c) : rootPair.Safe σ n j b x z := by
  refine ⟨fun _ => kerAt_safe (frame_kerOK hb.1 false) (by have := hB.num; omega) _ _, fun hd => ?_⟩
  simp only [rootPair, hd, cost_bind, cost_tick, ite_false] at hc
  exact paths_safe hB (node_level n j) (lvlNode_safe hB j (opsSafe hB j)) (show Is n (j + 1) b v from hb)
    (fun a ha => by rw [List.mem_singleton.1 ha]; exact V7.askOK_pair b hxz hz) (List.pairwise_singleton _ _)
    (fun a ha => by rw [List.mem_singleton.1 ha]; exact pairAsk_light x z) (by omega)

/-- A question to one snapshot with changed cells. -/
theorem ask_safe (a : _root_.RangeLIS.Arr) (hB : Ample σ a.length c) {ch : List (ℕ × Option ℤ)} (hd : (ch.map Prod.fst).Nodup) (hc : ∀ c ∈ ch, c.1 < a.length) {l r : ℕ}
    (hr : r + 1 ≤ 2 ^ (σ.L - 1)) (h : (ask (build a).val ch l r).cost ≤ c) : ask.Safe σ (build a).val ch l r := by
  obtain ⟨v, h1, -, -, -, -, h6⟩ := editedStmt (fanout a.length).val a ch (V7.two_le_fanout _) hd hc
  have he := edited_safe a hB.num hd hc
  have e : (build a).val = (buildK (fanout a.length).val a).val := rfl
  rw [e] at he h ⊢
  generalize (buildK (fanout a.length).val a).val = S at *
  refine ⟨Setting.nat hr, fun _ _ _ _ _ => he, ?_⟩
  rintro _ rfl _ rfl hz _ rfl
  simp only [ask, hz, cost_bind, cost_tick, ite_false] at h
  rw [h6] at h hz ⊢
  exact rootPair_safe hB h1 (by omega) (min_le_right _ _) (by omega)

/-- **The query is safe** in every state that assignments reach. `per`: any policy for the period. -/
theorem query_safe (a₀ : _root_.RangeLIS.Arr) {E : ℕ} (hE : 1 ≤ E) {per : ℕ → Steps ℕ} (hp : (per a₀.length).val = E) (ops : List (ℕ × Option ℤ)) (l r : ℕ)
    (h1 : 6 * a₀.length + 8 ≤ 2 ^ (σ.L - 1)) (h2 : 2 * (Worst.query corridor (Worst.run corridor per (Worst.phiS 149) a₀ ops) l r).cost ≤ 2 ^ (σ.L - 1))
    (h3 : r + 1 ≤ 2 ^ (σ.L - 1)) : QuerySafe σ (Worst.run corridor per (Worst.phiS 149) a₀ ops) l r := by
  have I := Worst.run_inv corridor_good a₀ hE hp (Worst.phiS_val 149 _) ops
  generalize Worst.run corridor per (Worst.phiS 149) a₀ ops = W at *
  refine ⟨mapL_safe σ fun _ _ => trivial, ?_⟩
  rintro _ rfl
  set s := opsApply a₀ (ops.take (Worst.served E ops)) with hs
  have hn : s.length = a₀.length := Wrap.length_ops _ _
  have hi : W.inst = (build s).val := I.inst
  have hm : ((mapL (fun x => (x, W.arr.getD x none)) W.lists.old).val.map Prod.fst) = W.lists.old := by
    rw [val_mapL, List.map_map]; exact List.map_id _
  change ask.Safe σ W.inst (mapL (fun x => (x, W.arr.getD x none)) W.lists.old).val l r
  rw [hi]
  refine ask_safe (c := (Worst.query corridor W l r).cost) s ⟨hn ▸ h1, h2⟩ (by rw [hm]; exact I.lists.nodupOld) (fun c hc => ?_) h3 ?_
  · have h : c.1 ∈ W.lists.old := by rw [← hm]; exact List.mem_map_of_mem hc
    rw [hn]; exact (Wrap.mem_touched.1 ((I.lists.memOld c.1).1 h)).1
  · rw [← hi]
    change _ ≤ (queryT (WState.of W) l r).cost
    simp only [queryT, cost_bind, cost_tick]
    exact Nat.le_add_left _ _ |>.trans (Nat.le_add_left _ _)

end RangeLIS.Machine
