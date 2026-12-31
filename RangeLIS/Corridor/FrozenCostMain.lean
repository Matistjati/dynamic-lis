module

public import RangeLIS.Corridor.FrozenVal
public import RangeLIS.Corridor.FrozenCost

/-!
# Corridors, static structures: the steps of the selector

With `m = |u| + |v|`, for all words and all arguments, worst case (no hypothesis on transfers is needed for the steps):
* `splitBuild_cost`: `splitBuild u v` costs at most `cF (m + 1) lg(m)³` steps;
* `splitBest_cost`: `splitBest (splitBuild u v) x y lo hi` costs at most `cF lg(m)²` steps.
-/

@[expose] public section

namespace RangeLIS.Corridor

open Steps SqrtAlg

variable {cs : Array ℕ} {A B : Ker} {K H N : ℕ}

theorem swRise_cost (hB : Asks B K) (j k : ℕ) : (swRise cs B j k).cost ≤ 2 * K + 1 := by
  have h1 := hB (cs.getD k 0) (cs.getD j 0)
  have h2 := hB (cs.getD k 0) (cs.getD (j + 1) 0)
  simp only [swRise, cost_bind, cost_tick, cost_pure]
  omega

/-- The steps of one version. -/
def Vs (K H N : ℕ) : ℕ := (Nat.log 2 N + 1) * (2 * K + 2) + 2 * H * (Lk K H N + 2) + 3

theorem swVersions_cost (hA : Asks A K) (hB : Asks B K) {M : ℕ} (hM : M < N) : ∀ (cnt j : ℕ) (t : SwTree), j + cnt ≤ M →
    depth t ≤ H → (swVersions cs A B M cnt j t).cost ≤ cnt * Vs K H N + 1 ∧
      (swVersions cs A B M cnt j t).val.length = cnt ∧ ∀ t' ∈ (swVersions cs A B M cnt j t).val, depth t' ≤ H
  | 0, _, _, _, _ => by simp [swVersions]
  | cnt + 1, j, t, hj, ht => by
    have h1 : (TreeAlg.searchS (swRise cs B j) 0 (j + 1)).cost ≤ (Nat.log 2 N + 1) * (2 * K + 2) + 1 :=
      (TreeAlg.searchS_spec (swRise cs B j) 0 (j + 1) (2 * K + 1) N (fun k _ _ => swRise_cost hB j k) (by omega)).2
    obtain ⟨h2, h3⟩ := swRepair_cost (cs := cs) hA hB (j + 1) (TreeAlg.searchS (swRise cs B j) 0 (j + 1)).val (j + 1) t 0 M ht hM
    rw [← h3] at ht
    obtain ⟨h4, h5, h6⟩ := swVersions_cost hA hB hM cnt (j + 1) _ (by omega) ht
    rw [h3] at ht
    have h7 : borders (TreeAlg.searchS (swRise cs B j) 0 (j + 1)).val (j + 1) 0 M * depth t * (Lk K H N + 2) ≤
        2 * H * (Lk K H N + 2) := by gcongr; exact borders_le _ _ _ _
    simp only [swVersions, cost_bind, cost_tick, cost_pure, val_bind, val_pure, List.length_cons, h5]
    refine ⟨?_, trivial, fun t' ht' => ?_⟩
    · rw [Nat.add_mul, Nat.one_mul]
      have e : Vs K H N = (Nat.log 2 N + 1) * (2 * K + 2) + 2 * H * (Lk K H N + 2) + 3 := rfl
      omega
    · rcases List.mem_cons.1 ht' with rfl | h
      · rw [h3]; exact ht
      · exact h6 t' h

/-! ### The query -/

theorem swVisit_cost (hA : Asks A K) (hB : Asks B K) (i j p q : ℕ) : ∀ (t : SwTree) (a b : ℕ), depth t ≤ H →
    (swVisit cs A B i j p q t a b).cost ≤ borders p (q + 1) a b * depth t * (H + 2 * K + 4) + (H + 2 * K + 3)
  | .leaf, a, b, _ => by
    have h1 := swScore_cost (cs := cs) hA hB i a j
    simp only [swVisit, cost_bind, cost_tick, cost_ite, cost_pure]
    split_ifs <;> omega
  | .node cut l r, a, b, hd => by
    have h1 := swArg_cost (.node cut l r) a b i
    have h2 := swScore_cost (cs := cs) hA hB i (swArg (.node cut l r) a b i).val j
    simp only [swVisit, cost_bind, cost_tick, cost_ite, cost_pure]
    split_ifs with c1 c2
    · omega
    · omega
    · simp only [depth] at hd
      have a1 := swVisit_cost hA hB i j p q l a ((a + b) / 2) (by omega)
      have b1 := swVisit_cost hA hB i j p q r ((a + b) / 2 + 1) b (by omega)
      have hn : 1 ≤ borders p (q + 1) a b := by unfold borders; split_ifs <;> omega
      have g1 : borders p (q + 1) a ((a + b) / 2) * depth l * (H + 2 * K + 4) ≤
          borders p (q + 1) a ((a + b) / 2) * max (depth l) (depth r) * (H + 2 * K + 4) := by gcongr; omega
      have g2 : borders p (q + 1) ((a + b) / 2 + 1) b * depth r * (H + 2 * K + 4) ≤
          borders p (q + 1) ((a + b) / 2 + 1) b * max (depth l) (depth r) * (H + 2 * K + 4) := by gcongr; omega
      have := descend hn (borders_split p (q + 1) a b) (le_refl (max (depth l) (depth r) + 1))
        (a1.trans (Nat.add_le_add_right g1 _)) (b1.trans (Nat.add_le_add_right g2 _))
      simp only [depth]
      omega

theorem swRank_cost {M : ℕ} (hs : cs.size = M + 1) (x : ℕ) : (swRank cs x).cost ≤ lg M + 1 := by
  have h1 := bsearch_probes (fun k => decide (x < cs.getD k 0)) 0 cs.size
  have h2 := log_lt_lg (m := cs.size - 0) (n := M) (by omega)
  simp only [swRank, cost_bind, cost_tick, cost_ofPair, cost_pure]
  omega

/-! ### The two bounds -/

variable (u v : Word)

theorem asks_left : Asks (kerBuild u).val (13 * lg (u ++ v).length) := fun x z =>
  (kerAt_cost' u x z).trans (Nat.mul_le_mul_left _ (lg_le_lg (by rw [List.length_append]; omega)))

theorem asks_right : Asks (kerBuild v).val (13 * lg (u ++ v).length) := fun x z =>
  (kerAt_cost' v x z).trans (Nat.mul_le_mul_left _ (lg_le_lg (by rw [List.length_append]; omega)))

theorem Lk_le {l N : ℕ} (hl : 2 ≤ l) (hN : Nat.log 2 N + 1 ≤ l) : Lk (13 * l) l N + 2 ≤ 58 * l ^ 2 := by
  have h : (Nat.log 2 N + 1) * (4 * (13 * l) + 2 * l + 6) ≤ l * (4 * (13 * l) + 2 * l + 6) := Nat.mul_le_mul_right _ hN
  unfold Lk
  nlinarith

theorem Vs_le {l N : ℕ} (hl : 2 ≤ l) (hN : Nat.log 2 N + 1 ≤ l) : Vs (13 * l) l N ≤ 130 * l ^ 3 := by
  have h : (Nat.log 2 N + 1) * (2 * (13 * l) + 2) ≤ l * (2 * (13 * l) + 2) := Nat.mul_le_mul_right _ hN
  have h1 : 2 * l * (Lk (13 * l) l N + 2) ≤ 2 * l * (58 * l ^ 2) := Nat.mul_le_mul_left _ (Lk_le hl hN)
  have h2 : 4 ≤ l ^ 2 := by nlinarith
  have h3 : 2 * l ^ 2 ≤ l ^ 3 := by rw [pow_succ l 2, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hl
  have h4 : 4 * l ≤ l ^ 3 := by rw [pow_succ l 2]; exact Nat.mul_le_mul_right _ h2
  unfold Vs
  nlinarith

theorem depth_getD {L : List SwTree} (h : ∀ t ∈ L, depth t ≤ H) (j : ℕ) : depth (L.toArray.getD j .leaf) ≤ H := by
  rw [getD_toList, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge j L.length with hj | hj
  · rw [List.getElem?_eq_getElem hj]
    exact h _ (List.getElem_mem hj)
  · rw [List.getElem?_eq_none hj]
    exact Nat.zero_le _

/-- The candidates of the words `u`, `v`. -/
def candOf (u v : Word) : Array ℕ := (0 :: (msort (fun x y : ℕ => decide (x ≤ y)) (u ++ v).length (u ++ v)).1).toArray

theorem first_cost : (swBuild (candOf u v) (kerBuild u).val (kerBuild v).val 0 0 (u ++ v).length).cost ≤
      (u ++ v).length * (Lk (13 * lg (u ++ v).length) (lg (u ++ v).length) ((u ++ v).length + 1) + 2) + 1 ∧
    depth (swBuild (candOf u v) (kerBuild u).val (kerBuild v).val 0 0 (u ++ v).length).val ≤ lg (u ++ v).length :=
  swBuild_cost (asks_left u v) (asks_right u v) 0 _ 0 _ (by have := lt_pow_lg (u ++ v).length; omega) le_rfl
    (Nat.zero_le _) (by omega)

/-- The trees are not deeper than `lg m`. -/
theorem splitBuild_shape : ∃ trees, (splitBuild u v).val = ⟨candOf u v, (kerBuild u).val, (kerBuild v).val, trees⟩ ∧
    ∀ j, depth (trees.getD j .leaf) ≤ lg (u ++ v).length := by
  have h0 := (first_cost u v).2
  have h1 := (swVersions_cost (cs := candOf u v) (asks_left u v) (asks_right u v) (Nat.lt_succ_self (u ++ v).length) (u ++ v).length 0 _
    (by omega) h0).2.2
  exact ⟨_, rfl, depth_getD fun t ht => (List.mem_cons.1 ht).elim (fun e => e ▸ h0) (h1 t)⟩

/-- **Build**: at most `cF (m + 1) lg(m)³` steps, `m = |u| + |v|`, for all words. -/
theorem splitBuild_cost : (splitBuild u v).cost ≤ cF * (u.length + v.length + 1) * lg (u.length + v.length) ^ 3 := by
  have hm : (u ++ v).length = u.length + v.length := List.length_append
  have hl := lg_ge_two (u ++ v).length
  have hN := log_lt_lg (m := (u ++ v).length + 1) (n := (u ++ v).length) (by omega)
  obtain ⟨h0, h0'⟩ := first_cost u v
  obtain ⟨h1, h2, -⟩ := swVersions_cost (cs := candOf u v) (asks_left u v) (asks_right u v) (Nat.lt_succ_self (u ++ v).length)
    (u ++ v).length 0 _ (by omega) h0'
  have h3 := msort_cost (fun x y : ℕ => decide (x ≤ y)) (u ++ v).length (lg (u ++ v).length) (u ++ v)
    (by have := lt_pow_lg (u ++ v).length; omega)
  have h4 := msort_length (fun x y : ℕ => decide (x ≤ y)) (u ++ v).length (u ++ v)
  have k1 := kerBuild_cost' u
  have k2 := kerBuild_cost' v
  have l1 := Nat.pow_le_pow_left (lg_le_lg (show u.length ≤ (u ++ v).length by omega)) 2
  have l2 := Nat.pow_le_pow_left (lg_le_lg (show v.length ≤ (u ++ v).length by omega)) 2
  have k1' := Nat.mul_le_mul_left (u.length + 1) l1
  have k2' := Nat.mul_le_mul_left (v.length + 1) l2
  have b1 := Nat.mul_le_mul_left (u ++ v).length (Lk_le hl hN)
  have b2 := Nat.mul_le_mul_left (u ++ v).length (Vs_le hl hN)
  have e : (splitBuild u v).cost = 1 + ((kerBuild u).cost + ((kerBuild v).cost + (u.length + 1 + ((u ++ v).length + 1 +
      ((msort (fun x y : ℕ => decide (x ≤ y)) (u ++ v).length (u ++ v)).2 +
      ((msort (fun x y : ℕ => decide (x ≤ y)) (u ++ v).length (u ++ v)).1.length + 1 + 1 +
      ((swBuild (candOf u v) (kerBuild u).val (kerBuild v).val 0 0 (u ++ v).length).cost +
      ((swVersions (candOf u v) (kerBuild u).val (kerBuild v).val (u ++ v).length (u ++ v).length 0
        (swBuild (candOf u v) (kerBuild u).val (kerBuild v).val 0 0 (u ++ v).length).val).cost +
      ((swVersions (candOf u v) (kerBuild u).val (kerBuild v).val (u ++ v).length (u ++ v).length 0
        (swBuild (candOf u v) (kerBuild u).val (kerBuild v).val 0 0 (u ++ v).length).val).val.length + 1 + 1))))))))) := rfl
  rw [e, h2, h4, ← hm]
  clear e h2 h4
  generalize Lk (13 * lg (u ++ v).length) (lg (u ++ v).length) ((u ++ v).length + 1) = X at *
  generalize Vs (13 * lg (u ++ v).length) (lg (u ++ v).length) ((u ++ v).length + 1) = Y at *
  generalize lg (u ++ v).length = l at *
  generalize (u ++ v).length = m at *
  have q2 : 4 ≤ l ^ 2 := by nlinarith
  have q3 : 2 * l ^ 2 ≤ l ^ 3 := by rw [pow_succ l 2, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hl
  have q4 : 4 * l ≤ l ^ 3 := by rw [pow_succ l 2]; exact Nat.mul_le_mul_right _ q2
  have r1 : (m + 1) * (2 * l ^ 2) ≤ (m + 1) * l ^ 3 := Nat.mul_le_mul_left _ q3
  have r2 : m * (4 * l) ≤ m * l ^ 3 := Nat.mul_le_mul_left _ q4
  have r3 : (m + 1) * 8 ≤ (m + 1) * l ^ 3 := Nat.mul_le_mul_left _ (by omega)
  have s1 : (u.length + 1) * l ^ 2 + (v.length + 1) * l ^ 2 = (m + 1) * l ^ 2 + l ^ 2 := by rw [hm]; ring
  have s2 : (m + 1) * (2 * l ^ 2) = 2 * ((m + 1) * l ^ 2) := by ring
  have s3 : m * (58 * l ^ 2) = 58 * (m * l ^ 2) := by ring
  have s4 : m * (130 * l ^ 3) = 130 * (m * l ^ 3) := by ring
  have s5 : (m + 1) * l ^ 3 = m * l ^ 3 + l ^ 3 := by ring
  have s6 : (m + 1) * l ^ 2 = m * l ^ 2 + l ^ 2 := by ring
  have s7 : 4 * m * l = m * (4 * l) := by ring
  rw [mul_assoc cF]
  unfold cF
  omega

/-- **Ask**: at most `cF lg(m)²` steps, `m = |u| + |v|`, for all words and all arguments, worst case. -/
theorem splitBest_cost (x y lo hi : ℕ) :
    (splitBest (splitBuild u v).val x y lo hi).cost ≤ cF * lg (u.length + v.length) ^ 2 := by
  obtain ⟨trees, he, ht⟩ := splitBuild_shape u v
  have hs := (cand_mk u v).size
  change (candOf u v).size = _ at hs
  have hr := swRank_cost hs
  have hl := lg_ge_two (u ++ v).length
  have hq := fun i j p q => swVisit_cost (cs := candOf u v) (H := lg (u ++ v).length) (asks_left u v) (asks_right u v)
    i j p q (trees.getD j .leaf) 0 ((candOf u v).size - 1) (ht j)
  have hq' : ∀ i j p q, (swVisit (candOf u v) (kerBuild u).val (kerBuild v).val i j p q (trees.getD j .leaf) 0
      ((candOf u v).size - 1)).cost ≤ 2 * lg (u ++ v).length * (27 * lg (u ++ v).length + 4) +
        (27 * lg (u ++ v).length + 3) := fun i j p q => by
    refine (hq i j p q).trans ?_
    have h1 := ht j
    have h2 := borders_le p (q + 1) 0 ((candOf u v).size - 1)
    have e1 : lg (u ++ v).length + 2 * (13 * lg (u ++ v).length) = 27 * lg (u ++ v).length := by ring
    rw [e1]
    gcongr
  rw [he, ← List.length_append (as := u) (bs := v)]
  have h1 := hr x
  have h2 := hr y
  have h3 := hr (max lo x)
  have h4 := hr (min hi y)
  have h5 := hq' (swRank (candOf u v) x).val (swRank (candOf u v) y).val (swRank (candOf u v) (max lo x)).val
    (swRank (candOf u v) (min hi y)).val
  simp only [splitBest, cost_bind, cost_tick, cost_ite, cost_pure]
  generalize (swVisit (candOf u v) (kerBuild u).val (kerBuild v).val (swRank (candOf u v) x).val (swRank (candOf u v) y).val
    (swRank (candOf u v) (max lo x)).val (swRank (candOf u v) (min hi y)).val
    (trees.getD (swRank (candOf u v) y).val .leaf) 0 ((candOf u v).size - 1)).val = r
  generalize lg (u ++ v).length = l at *
  have q2 : 2 * l ≤ l ^ 2 := by nlinarith
  have q3 : 2 * l * (27 * l + 4) = 54 * l ^ 2 + 8 * l := by ring
  unfold cF
  split_ifs
  · omega
  · rcases r with _ | ⟨s, k⟩ <;> simp only [cost_pure] <;> omega

end RangeLIS.Corridor
