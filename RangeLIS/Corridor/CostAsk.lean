module

public import RangeLIS.Corridor.CostAskTree

/-!
# The steps of a query (`AskCostStmt`)

`edited_cost`: the tree with the edits of `e` changed cells costs at most `U K (1 + e)`, with room for the kernel read and the calls. For the
number of children of the snapshot tree `FanStmt` is used on the query without changes, which copies the root. Then `ask` is one
snapshot read, or one call of `paths` with one ask at a root with `d ≤ 2 e` edits, and `query_arith` adds up.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

open Steps

namespace W7

/-! ### The snapshot tree has few children everywhere -/

theorem fan_of_isF {n K M : ℕ} : ∀ (j : ℕ) (b : Blk j) (v : View), IsF n K M j b v → Fan K j b
  | 0, _, _, _ => trivial
  | j + 1, b, v, h => by
    obtain ⟨⟨-, us, h1, h2, -⟩, h3, -⟩ := h
    have h4 : List.length (α := Blk j) b.body = v.k := by rw [View.k, h2, List.length_map]; exact h1.length_eq
    refine ⟨h4.trans_le h3, fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    exact fan_of_isF j _ _ ((List.forall₂_iff_get.mp h1).2 i hi (h1.length_eq ▸ hi))

theorem putKids_nil {C : Type} (f : Block C → ℕ → List Chg → Steps (Block C)) : ∀ (bs : List (Block C)) (o : ℕ),
    (putKids f bs o []).val = bs
  | [], _ => rfl
  | b :: bs, o => by simp [putKids, cutChgs, putKids_nil f bs]

theorem edited_nil (S : Snap) : (edited S []).val.body = S.root.body := by
  have h : (edited S []).val.body = (putKids (put S.n S.j) S.root.body 0 []).val := rfl
  rw [h]
  exact putKids_nil _ _ _

theorem fan_root (hE : EditedStmt) (hF : FanStmt) {K : ℕ} (hK : 2 ≤ K) (a : Arr) :
    Fan K ((buildK K a).val.j + 1) (buildK K a).val.root := by
  obtain ⟨v, hv, -⟩ := hE K a [] hK (by simp) (by simp)
  have h := fan_of_isF _ _ _ (hF K a [] v.d v hK le_rfl hv)
  unfold Fan at h ⊢
  rw [edited_nil] at h
  exact h

theorem keys_size (K : ℕ) (a : Arr) : (buildK K a).val.keys.size ≤ a.length := by
  have h := RangeLIS.BlockCapCost.cellPts_length_le a.toArray a.length 0
  simpa [buildK, msort_length] using h

/-! ### The edited tree -/

theorem changes_le {a : Arr} {ch : List (ℕ × Option ℤ)} (h1 : (ch.map Prod.fst).Nodup) (h2 : ∀ c ∈ ch, c.1 < a.length) :
    ch.length ≤ a.length := by
  have h := (h1.subperm (l₂ := List.range a.length) fun i hi => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (h2 c hc)).length_le
  simpa using h

/-- The sum of the parts of `edited`. -/
theorem edited_arith {D K s e j l : ℕ} (hD : 12 ≤ D) (hK : 2 ≤ K) (hs : 1200 ≤ s) (hj : j ≤ D) (hl : 2 * l + 2 ≤ D) :
    (1 + ((2 * l + 3) * e + 1) + (2 * e + 1) + (4 * (2 * e) * (l + 1) + 1) +
      ((17 * s + j * (2 * K + 5)) * (2 * e) + 2 * (2 * e) + 2 * K + 3)) + s + 4 ≤ 4 * D ^ 2 * s * K * (1 + e) := by
  have hX : 48 * (D * K * s) ≤ 4 * D ^ 2 * s * K := by
    calc 48 * (D * K * s) = 4 * 12 * (D * K * s) := by ring
      _ ≤ 4 * D * (D * K * s) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hD)
      _ = 4 * D ^ 2 * s * K := by ring
  have h1 : 24 * s ≤ D * K * s := Nat.mul_le_mul_right _ (Nat.mul_le_mul hD hK)
  have h2 : D * K * 1200 ≤ D * K * s := Nat.mul_le_mul_left _ hs
  have h3 : D * 2 ≤ D * K := Nat.mul_le_mul_left _ hK
  have h4 : 12 * K ≤ D * K := Nat.mul_le_mul_right _ hD
  have h5 : j * (2 * K + 5) ≤ D * (5 * K) := Nat.mul_le_mul hj (by omega)
  have h6 : D * (5 * K) = 5 * (D * K) := by ring
  have hA : (2 * l + 3) + 2 + 8 * (l + 1) + 2 * (17 * s + j * (2 * K + 5)) + 4 ≤ 4 * D ^ 2 * s * K := by omega
  have hB : 2 * K + s + 11 ≤ 4 * D ^ 2 * s * K := by omega
  have hA' := Nat.mul_le_mul_right e hA
  calc _ = ((2 * l + 3) + 2 + 8 * (l + 1) + 2 * (17 * s + j * (2 * K + 5)) + 4) * e + (2 * K + s + 11) := by ring
    _ ≤ 4 * D ^ 2 * s * K * e + 4 * D ^ 2 * s * K := Nat.add_le_add hA' hB
    _ = _ := by ring

/-- : the edited tree costs at most `U K (1 + e)`; here with room for a kernel read. -/
theorem edited_cost (hE : EditedStmt) (hF : FanStmt) {K D : ℕ} {a : Arr} {ch : List (ℕ × Option ℤ)} (hK : 2 ≤ K)
    (h1 : (ch.map Prod.fst).Nodup) (h2 : ∀ c ∈ ch, c.1 < a.length) (hp : ParOK a.length K (2 * a.length) D)
    (hj : (buildK K a).val.j + 2 ≤ D) :
    (edited (buildK K a).val ch).cost + sig a.length + 4 ≤ unitU a.length D * K * (1 + ch.length) := by
  obtain ⟨-, -, -, -, -, -, hn⟩ := hE K a ch hK h1 h2
  have hfan := fan_root hE hF hK a
  have hkey := keys_size K a
  have he := changes_le h1 h2
  have hl := two_le_lg a.length
  have hlt := lt_two_pow_lg a.length
  have hDl := hp.Dlg
  set S := (buildK K a).val
  have c1 := mkChgs_cost S.arr S.keys ch
  have c2 := mkChgs_length S.arr S.keys ch
  set cs := (mkChgs S.arr S.keys ch).val with hcs
  have c3 := msort_cost chgLe cs.length (lg a.length + 1) cs (by rw [pow_succ]; omega)
  have c4 := msort_length chgLe cs.length cs
  have c5 := put_node_cost (n := a.length) hfan 0 (cs := (msort chgLe cs.length cs).1) (by omega) fun c hc => put_cost S.j c hc
  rw [c4] at c5
  have hlog : Nat.log 2 (S.keys.size + 1) + 1 ≤ lg a.length := Nat.succ_le_succ (Nat.log_mono_right (by omega))
  have m1 : (2 * Nat.log 2 (S.keys.size + 1) + 5) * ch.length ≤ (2 * lg a.length + 3) * ch.length :=
    Nat.mul_le_mul_right _ (by omega)
  have m2 : 4 * cs.length * (lg a.length + 1) ≤ 4 * (2 * ch.length) * (lg a.length + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 c2)
  have m3 : putC a.length K S.j * cs.length ≤ putC a.length K S.j * (2 * ch.length) := Nat.mul_le_mul_left _ c2
  have key := edited_arith (e := ch.length) (l := lg a.length) hp.D12 hK (sig_ge a.length) (show S.j ≤ D by omega) (by omega)
  have e1 : (edited S ch).cost = 1 + (mkChgs S.arr S.keys ch).cost + (cs.length + 1) + (msort chgLe cs.length cs).2 +
      (put S.n (S.j + 1) S.root 0 (msort chgLe cs.length cs).1).cost := by
    simp only [edited, cost_bind, cost_tick, cost_lenL, val_lenL, cost_ofPair, val_ofPair, ← hcs]
    ring
  rw [e1, hn]
  unfold unitU
  refine le_trans ?_ key
  unfold putC at m3 c5
  omega

/-! ### The question at the root -/

theorem askOK_pair {C : Type} {n : ℕ} (b : Block C) (rev : Bool) {x z : ℕ} (hxz : x ≤ z) (hz : z ≤ n) :
    AskOK n b rev ⟨pairJob x z, x⟩ := by
  refine ⟨⟨⟨le_rfl, le_rfl, hxz, hxz⟩, le_rfl, hz, rfl, rfl, le_rfl⟩, le_rfl, le_rfl, ?_⟩
  simp [mkJob, mkSel, pairJob, pairReq]

theorem word_le {n : ℕ} {w : Word} (h : OnGrid n w) : w.length ≤ n := by
  have h1 := (h.1.subperm (l₂ := List.range' 1 n) fun i hi => by
    have := h.2 i hi
    exact List.mem_range'_1.mpr (by omega)).length_le
  simpa using h1

theorem rootPair_cost {n K M D F j : ℕ} {b : Node (Blk j)} {v : View} (hb : NodeF n K M (IsF n K M j) b v)
    (hP : PathsCost n (2 ^ (D - 2)) K (unitU n D) D F (NodeF n K M (IsF n K M j)) (lvlNode (ops n j) n)) {x z : ℕ} (hxz : x ≤ z)
    (hz : z ≤ n) :
    (rootPair n j b x z).cost ≤ 1 + sig n + (unitU n D * K * (13 * 1 + 21 * D * v.d) + 2 * D * F * v.d) := by
  have hf := hb.1.1
  by_cases h : b.d = 0
  · have h1 : b.ker = (kerBuild v.old).val := hf.ker false
    have h2 : v.old.length ≤ n := word_le ⟨(List.nodup_append.mp (List.nodup_append.mp hf.grid.1).1).2.1, fun i hi =>
      hf.grid.2 i (by simp [hi])⟩
    have h3 : (kerAt b.ker x z).cost ≤ sig n := by
      rw [h1]
      refine (kerAt_cost v.old x z).trans (Nat.mul_le_mul_left _ ((lg_mono h2).trans ?_))
      exact Nat.le_self_pow (by norm_num) _
    simp only [rootPair, h, ite_true, cost_bind, cost_tick]
    omega
  · have h1 := hP b v hb (by have := hf.d; omega) false [⟨pairJob x z, x⟩] (fun a ha => by
      rw [List.mem_singleton.mp ha]; exact askOK_pair b false hxz hz) (by simp) (by simpa using Nat.one_le_two_pow)
    have e : (rootPair n j b x z).cost = 1 + (paths (lvlNode (ops n j) n) b false [⟨pairJob x z, x⟩]).cost := by
      simp only [rootPair, h, ite_false, cost_bind, cost_tick]
      split <;> rfl
    rw [e]
    simp only [List.length_singleton] at h1
    omega

end W7

/-- : the steps of a query with `e` changed cells. -/
theorem askCostStmt (hE : EditedStmt) (hF : FanStmt) : AskCostStmt := by
  intro K a ch D hK h1 h2 hp hj hP l r
  have hed := W7.edited_cost hE hF hK h1 h2 hp hj
  have he := W7.changes_le h1 h2
  obtain ⟨v, hv, -, -, -, hd, hn⟩ := hE K a ch hK h1 h2
  have hb := hF K a ch (2 * a.length) v hK (hd.trans (Nat.mul_le_mul_left 2 he)) hv
  have key := query_arith (K := K) (U := unitU a.length D) (fS D (unitU a.length D * K) (buildK K a).val.j)
    (aS ((buildK K a).val.j + 1)) hp.D12 hd (two_le_aS _)
  refine le_trans ?_ key
  simp only [ask, cost_bind, cost_tick, cost_ite, cost_pure, hn]
  split_ifs with hz
  · omega
  · have := W7.rootPair_cost hb hP (x := min l a.length) (z := min (r + 1) a.length) (by omega) (min_le_right _ _)
    omega

end RangeLIS.Corridor.Alg
