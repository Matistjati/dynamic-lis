module

public import RangeLIS.Corridor.CostBuildFan

/-!
# `BuildCostStmt`

`qq n = cF * lg n ^ 3` pays for one key in one static structure. With `w` keys below a parent, each child costs at most
`3 * qq n * (w + 1)` (`cost_sealKids`), so the parent costs `(children + 1)` times that (`cost_nodePre`). The words of all blocks of a
height have `m ≤ n` keys together (`words_level`) and there are at most `2 m + 1` blocks, so a height costs `10 * qq n * (K + 1) * (n + 1)`
(`cost_level`). There are at most `D` heights.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

open Steps

namespace W8

variable {C α : Type}

/-- Steps for one key in one static structure. -/
def qq (n : ℕ) : ℕ := cF * lg n ^ 3

theorem qq_ge (n : ℕ) : 2400 ≤ qq n := by
  have := Nat.pow_le_pow_left (two_le_lg n) 3
  unfold qq cF; omega

theorem cost_kerBuild {n : ℕ} {w : Word} (h : lg w.length ≤ lg n) : (kerBuild w).cost ≤ qq n * (w.length + 1) := by
  refine (kerBuild_cost w).trans ?_
  have h1 : lg w.length ^ 2 ≤ lg n ^ 3 :=
    (Nat.pow_le_pow_left h 2).trans (Nat.pow_le_pow_right (by have := two_le_lg n; omega) (by norm_num))
  calc _ ≤ cF * (w.length + 1) * lg n ^ 3 := Nat.mul_le_mul_left _ h1
    _ = _ := by unfold qq; ring

theorem cost_splitBuild {n m : ℕ} {u v : Word} (h : u.length + v.length ≤ m) (hm : m ≤ n) :
    (splitBuild u v).cost ≤ qq n * (m + 1) := by
  refine (splitBuild_cost u v).trans ?_
  calc _ ≤ cF * (m + 1) * lg n ^ 3 := by
        have := lg_mono (h.trans hm)
        gcongr
    _ = _ := by unfold qq; ring

theorem cost_flipS (n : ℕ) : ∀ w acc : Word, (flipS n w acc).cost = w.length + 1
  | [], _ => rfl
  | h :: w, acc => by simp only [flipS, cost_bind, cost_tick, cost_flipS n w, List.length_cons]; omega

theorem length_flipS (n : ℕ) (w : Word) : (flipS n w []).val.length = w.length := by
  rw [V7.val_flipS, List.append_nil, flip, List.length_reverse, List.length_map]

/-! ### One parent -/

/-- The number of keys below some blocks. -/
def keysOf (bs : List (Pre C)) : ℕ := (bs.flatMap Pre.word).length

theorem keysOf_cons (b : Pre C) (bs : List (Pre C)) : keysOf (b :: bs) = b.word.length + keysOf bs := by
  simp [keysOf]

theorem word_sealKids (n : ℕ) : ∀ (bs : List (Pre C)) (p : Word), (sealKids n bs p).val.word = bs.flatMap Pre.word
  | [], _ => rfl
  | b :: bs, p => by
    simp only [sealKids, val_bind, val_pure, val_appendL, word_sealKids n bs, List.flatMap_cons]

theorem cost_sealKids {n m : ℕ} (hm : m ≤ n) : ∀ (bs : List (Pre C)) (p : Word), p.length + keysOf bs ≤ m →
    (sealKids n bs p).cost ≤ bs.length * (3 * (qq n * (m + 1))) + 1
  | [], _, _ => by simp [sealKids]
  | b :: bs, p, h => by
    rw [keysOf_cons] at h
    have ih := cost_sealKids hm bs (p ++ b.word) (by rw [List.length_append]; omega)
    have hw : (sealKids n bs (p ++ b.word)).val.word.length = keysOf bs := by rw [word_sealKids]; rfl
    have h1 := cost_splitBuild (u := b.word) (v := (sealKids n bs (p ++ b.word)).val.word) (m := m) (by omega) hm
    have h2 := cost_splitBuild (u := (flipS n b.word []).val) (v := (flipS n p []).val) (m := m)
      (by rw [length_flipS, length_flipS]; omega) hm
    have h3 : 2400 * (m + 1) ≤ qq n * (m + 1) := Nat.mul_le_mul_right _ (qq_ge n)
    simp only [sealKids, cost_bind, cost_tick, cost_pure, cost_appendL, val_appendL, cost_flipS, List.length_cons, add_mul, one_mul]
    omega

theorem word_nodePre (n : ℕ) (bs : List (Pre C)) : (nodePre n bs).val.word = bs.flatMap Pre.word := word_sealKids n bs []

theorem cost_nodePre {n : ℕ} (bs : List (Pre C)) (h : keysOf bs ≤ n) :
    (nodePre n bs).cost ≤ (bs.length + 1) * (3 * (qq n * (keysOf bs + 1))) := by
  have h1 := cost_sealKids h bs [] (by simp)
  have hw : (sealKids n bs []).val.word.length = keysOf bs := by rw [word_sealKids]; rfl
  have h2 := cost_kerBuild (n := n) (w := (sealKids n bs []).val.word) (lg_mono (hw.trans_le h))
  have h3 := cost_kerBuild (n := n) (w := (flipS n (sealKids n bs []).val.word []).val)
    (lg_mono ((length_flipS _ _).trans_le (hw.trans_le h)))
  have h4 : 2400 * (keysOf bs + 1) ≤ qq n * (keysOf bs + 1) := Nat.mul_le_mul_right _ (qq_ge n)
  rw [length_flipS] at h3
  rw [hw] at h2 h3
  simp only [nodePre, cost_bind, cost_tick, cost_pure, cost_flipS, hw, add_mul, one_mul]
  omega

theorem cost_mkRoot {n : ℕ} (b : Pre C) (h : b.word.length ≤ n) : (mkRoot n b).cost ≤ 3 * (qq n * (n + 1)) := by
  have h1 := cost_splitBuild (u := b.word) (v := []) (m := n) (by simpa using h) le_rfl
  have h2 := cost_splitBuild (u := (flipS n b.word []).val) (v := []) (m := n) (by rw [length_flipS]; simpa using h) le_rfl
  have h3 : 2400 * (n + 1) ≤ qq n * (n + 1) := Nat.mul_le_mul_right _ (qq_ge n)
  simp only [mkRoot, cost_bind, cost_tick, cost_pure, cost_flipS]
  omega

/-! ### One height -/

theorem cost_chunks {K : ℕ} : ∀ (fuel : ℕ) (l : List α), (chunks K fuel l).cost ≤ (chunks K fuel l).val.length * (2 * K + 3) + 2
  | 0, _ => by simp [chunks]
  | fuel + 1, [] => by simp [chunks]
  | fuel + 1, x :: l => by
    have ih := cost_chunks (K := K) fuel ((x :: l).drop K)
    rw [val_chunks_cons, List.length_cons, add_mul, one_mul]
    have e : (chunks K (fuel + 1) (x :: l)).cost = 1 + ((K + 1) + ((K + 1) + (chunks K fuel ((x :: l).drop K)).cost)) := by
      simp [chunks]
    omega

/-- All parents of a height: `q` parents, `s` keys. -/
theorem cost_parents {n K : ℕ} : ∀ cs : List (List (Pre C)), (∀ c ∈ cs, c.length ≤ K) → keysOf cs.flatten ≤ n →
    (traverseL (nodePre n) cs).cost ≤ (K + 1) * (3 * (qq n * (keysOf cs.flatten + cs.length))) + cs.length + 1
  | [], _, _ => by simp [traverseL]
  | c :: cs, h, hn => by
    have e : keysOf (c :: cs).flatten = keysOf c + keysOf cs.flatten := by simp [keysOf]
    rw [e] at hn ⊢
    have ih := cost_parents (n := n) (K := K) cs (fun c hc => h c (List.mem_cons_of_mem _ hc)) (by omega)
    have h1 : (nodePre n c).cost ≤ (K + 1) * (3 * (qq n * (keysOf c + 1))) :=
      (cost_nodePre c (by omega)).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (h c List.mem_cons_self)))
    have e2 : (K + 1) * (3 * (qq n * (keysOf c + keysOf cs.flatten + (cs.length + 1)))) =
        (K + 1) * (3 * (qq n * (keysOf c + 1))) + (K + 1) * (3 * (qq n * (keysOf cs.flatten + cs.length))) := by ring
    simp only [traverseL, cost_bind, cost_tick, cost_pure, List.length_cons]
    omega

theorem flatten_cutL {K : ℕ} (hK : 1 ≤ K) (n j : ℕ) (l : List (Pre LeafBody)) : (cutL n K j l).flatten = (level n K j l).val :=
  (V7.chunks_spec hK _ _ le_rfl).1

theorem words_parents (n : ℕ) (cs : List (List (Pre C))) :
    (cs.map fun c => (nodePre n c).val).flatMap Pre.word = cs.flatten.flatMap Pre.word := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.map_cons, List.flatMap_cons, ih, word_nodePre, List.flatten_cons, List.flatMap_append]

theorem words_level {K : ℕ} (hK : 1 ≤ K) (n : ℕ) (l : List (Pre LeafBody)) : ∀ j,
    (level n K j l).val.flatMap Pre.word = l.flatMap Pre.word
  | 0 => rfl
  | j + 1 => by
    rw [← words_level hK n l j, ← flatten_cutL hK n j l]
    exact (congrArg (List.flatMap Pre.word) (val_level_succ n K j l)).trans (words_parents n _)

theorem up_le {K m : ℕ} (hK : 1 ≤ K) : up K m ≤ m := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · exact (Nat.div_eq_of_lt (by omega)).le
  · refine Nat.div_le_of_le_mul ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hK
    obtain ⟨m', rfl⟩ : ∃ m', m = 1 + m' := ⟨m - 1, by omega⟩
    have : (1 + k) * (1 + m') = 1 + k + m' + k * m' := by ring
    omega

theorem length_level_le {K : ℕ} (hK : 1 ≤ K) (n : ℕ) (l : List (Pre LeafBody)) : ∀ j, (level n K j l).val.length ≤ l.length
  | 0 => le_rfl
  | j + 1 => by
    have h := length_level_le hK n l j
    rw [length_level hK] at h ⊢
    rw [Function.iterate_succ_apply']
    exact (up_le hK).trans h

/-- `m ≤ n` keys in at most `2 n + 1` leaves. -/
theorem cost_level {n K : ℕ} (hK : 1 ≤ K) {l : List (Pre LeafBody)} (h1 : keysOf l ≤ n) (h2 : l.length ≤ 2 * n + 1) : ∀ j,
    (level n K j l).cost ≤ j * (10 * (qq n * ((K + 1) * (n + 1)))) + 1
  | 0 => by simp [level]
  | j + 1 => by
    have ih := cost_level hK h1 h2 j
    have hk : keysOf (cutL n K j l).flatten = keysOf l := by
      rw [flatten_cutL hK, keysOf, words_level hK]; rfl
    have hm := (length_level_le hK n l j).trans h2
    have hq : (cutL n K j l).length ≤ 2 * n + 1 := by
      have := (length_level_le hK n l (j + 1)).trans h2
      rwa [show (level n K (j + 1) l).val.length = (cutL n K j l).length from
        (congrArg List.length (val_level_succ n K j l)).trans (List.length_map _)] at this
    have hc := cost_chunks (K := K) (level n K j l).val.length (level n K j l).val
    have hp := cost_parents (n := n) (K := K) (cutL n K j l) (chunks_le _ _) (hk.trans_le h1)
    rw [hk] at hp
    have e : (level n K (j + 1) l).cost = 1 + ((level n K j l).cost + (((level n K j l).val.length + 1) +
        ((chunks K (level n K j l).val.length (level n K j l).val).cost + (traverseL (nodePre n) (cutL n K j l)).cost))) := by
      simp only [level, cost_bind, cost_tick, cost_lenL, val_lenL]; rfl
    have hc' : (cutL n K j l).length * (2 * K + 3) ≤ (2 * n + 1) * (2 * K + 3) := Nat.mul_le_mul_right _ hq
    have hp' : (K + 1) * (3 * (qq n * (keysOf l + (cutL n K j l).length))) ≤ (K + 1) * (3 * (qq n * (3 * (n + 1)))) := by
      gcongr; omega
    have e1 : (K + 1) * (3 * (qq n * (3 * (n + 1)))) = 9 * (qq n * ((K + 1) * (n + 1))) := by ring
    have h3 : 2400 * ((K + 1) * (n + 1)) ≤ qq n * ((K + 1) * (n + 1)) := Nat.mul_le_mul_right _ (qq_ge n)
    have e2 : (2 * n + 1) * (2 * K + 3) + (2 * K + 1) = 4 * ((K + 1) * (n + 1)) + 2 * n := by ring
    have e3 : (K + 1) * (n + 1) = K * n + K + n + 1 := by ring
    change _ ≤ (cutL n K j l).length * (2 * K + 3) + 2 at hc
    rw [e, add_mul, one_mul]
    omega

theorem cost_leafPre {n : ℕ} {w : Word} (h : w.length ≤ 1) : (leafPre n w).cost ≤ 5 * qq n := by
  have hl : ∀ u : Word, u.length ≤ 1 → (kerBuild u).cost ≤ qq n * 2 := fun u hu =>
    (cost_kerBuild (n := n) ((lg_mono hu).trans (two_le_lg n))).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hu))
  have h1 := hl w h
  have h2 := hl (flipS n w []).val ((length_flipS n w).trans_le h)
  have := qq_ge n
  simp only [leafPre, cost_bind, cost_tick, cost_pure, cost_flipS]
  omega

theorem cost_leaves (n : ℕ) : ∀ ps : List Pt, (leaves n ps).cost ≤ (ps.length + 1) * (11 * qq n)
  | [] => by
    have h := cost_leafPre (n := n) (w := []) (by simp)
    have := qq_ge n
    simp only [leaves, cost_bind, cost_tick, cost_pure, List.length_nil]
    omega
  | p :: ps => by
    have h := cost_leafPre (n := n) (w := []) (by simp)
    have h' := cost_leafPre (n := n) (w := [p.1 + 1]) (by simp)
    have ih := cost_leaves n ps
    have := qq_ge n
    simp only [leaves, cost_bind, cost_tick, cost_pure, List.length_cons]
    rw [add_mul (ps.length + 1), one_mul]
    omega

theorem keysOf_leaves (n : ℕ) : ∀ ps : List Pt, keysOf (leaves n ps).val = ps.length
  | [] => rfl
  | p :: ps => by
    have e : (leaves n (p :: ps)).val = (leafPre n []).val :: (leafPre n [p.1 + 1]).val :: (leaves n ps).val := by
      simp only [leaves, val_bind, val_pure]
    have e1 : ∀ w : Word, (leafPre n w).val.word = w := fun _ => rfl
    rw [e, keysOf_cons, keysOf_cons, keysOf_leaves n ps, e1, e1, List.length_nil, List.length_singleton, List.length_cons]
    omega

/-- Sorting. -/
theorem cost_sort {m n : ℕ} (hm : m ≤ n) (ps : List Pt) (h : ps.length = m) : (msort keyLe m ps).2 ≤ 4 * n * lg n + 1 := by
  have h1 : m ≤ 2 ^ lg n := by have := lt_two_pow_lg n; omega
  refine (msort_cost keyLe m (lg n) ps (h.trans_le h1)).trans ?_
  rw [h]; gcongr

end W8

open W8

/-- The build with `m` present cells, from its parts. -/
theorem W8.cost_all {n K D m : ℕ} (hK : 2 ≤ K) (hD : 12 ≤ D) (hL : 6 * lg n ≤ D) (hm : m ≤ n) (ps : List Pt) (hp : ps.length = m)
    (hj : (heightS K (2 * m + 1) (2 * m + 1)).val + 2 ≤ D) :
    let H := heightS K (2 * m + 1) (2 * m + 1)
    let bs := level n K H.val (leaves n ps).val
    6 * (n + 1) + (4 * n * lg n + 1) + (leaves n ps).cost + H.cost + bs.cost + (nodePre n bs.val).cost + (mkRoot n (nodePre n bs.val).val).cost ≤
      (n + 1) * (unitU n D * D ^ 2 * K) := by
  intro H bs
  have hK1 : 1 ≤ K := by omega
  have k1 : keysOf (leaves n ps).val ≤ n := by rw [keysOf_leaves, hp]; exact hm
  have k2 : (leaves n ps).val.length ≤ 2 * n + 1 := by rw [length_leaves, hp]; omega
  have k3 : keysOf bs.val = m := by rw [keysOf, words_level hK1]; exact (keysOf_leaves n ps).trans hp
  have k4 : bs.val.length ≤ K := by
    rw [length_level hK1, length_leaves, hp]; exact heightS_stop hK _ _ le_rfl
  have c1 := cost_leaves n ps
  have c2 := cost_heightS K (2 * m + 1) (2 * m + 1)
  have c3 := cost_level hK1 k1 k2 H.val
  have c4 : (nodePre n bs.val).cost ≤ (K + 1) * (3 * (qq n * (n + 1))) := by
    refine (cost_nodePre bs.val (k3.trans_le hm)).trans ?_
    rw [k3]; gcongr
  have c5 := cost_mkRoot (n := n) (nodePre n bs.val).val (by rw [word_nodePre]; exact k3.trans_le hm)
  -- everything in units of `X = qq n * ((K + 1) * (n + 1))`
  set X := qq n * ((K + 1) * (n + 1)) with hX
  have q0 := qq_ge n
  have x1 : 3 * (qq n * (n + 1)) ≤ X := by
    have : 3 * (qq n * (n + 1)) = qq n * (3 * (n + 1)) := by ring
    rw [this, hX]; gcongr; omega
  have x2 : (K + 1) * (3 * (qq n * (n + 1))) = 3 * X := by rw [hX]; ring
  have x3 : (ps.length + 1) * (11 * qq n) ≤ 4 * X := by
    calc _ ≤ (n + 1) * (11 * qq n) := by rw [hp]; gcongr
      _ ≤ 4 * (3 * (qq n * (n + 1))) := Nat.le.intro (k := (n + 1) * qq n) (by ring)
      _ ≤ _ := Nat.mul_le_mul_left _ x1
  have x4 : 2400 * (n + 1) ≤ X := (Nat.mul_le_mul_right _ q0).trans (by omega)
  have x5 : 4 * n * lg n ≤ 2 * X := by
    have h1 : lg n ≤ qq n := by
      have : lg n ^ 1 ≤ lg n ^ 3 := Nat.pow_le_pow_right (by have := two_le_lg n; omega) (by norm_num)
      rw [pow_one] at this; unfold qq cF; omega
    calc 4 * n * lg n ≤ 4 * n * qq n := by gcongr
      _ ≤ 2 * (3 * (qq n * (n + 1))) := Nat.le.intro (k := 2 * n * qq n + 6 * qq n) (by ring)
      _ ≤ 2 * X := Nat.mul_le_mul_left _ x1
  have x6 : (H.val + 2) * (10 * X) ≤ D * (10 * X) := Nat.mul_le_mul_right _ hj
  rw [add_mul] at x6
  have x7 : D * (10 * X) ≤ (n + 1) * (unitU n D * D ^ 2 * K) := by
    have d1 : 144 ≤ D ^ 2 := Nat.pow_le_pow_left hD 2
    have d2 : (10 * (K + 1)) * lg n ≤ (20 * K) * D := Nat.mul_le_mul (by omega) (by omega)
    calc D * (10 * X) = cF * lg n ^ 2 * (n + 1) * D * ((10 * (K + 1)) * lg n) := by rw [hX]; unfold qq; ring
      _ ≤ cF * lg n ^ 2 * (n + 1) * D * ((20 * K) * D) := Nat.mul_le_mul_left _ d2
      _ = cF * lg n ^ 2 * (n + 1) * D ^ 2 * K * 20 := by ring
      _ ≤ cF * lg n ^ 2 * (n + 1) * D ^ 2 * K * (4 * D ^ 2) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by unfold unitU sig; ring
  refine le_trans ?_ x7
  change H.cost ≤ _ at c2
  change bs.cost ≤ _ at c3
  omega

/-- **`BuildCostStmt`.** -/
theorem buildCostStmt : BuildCostStmt := fun K a D hK hP hj => by
  have hs : a.toArray.size = a.length := rfl
  have hm := BlockCapCost.cellPts_length_le a.toArray a.toArray.size 0
  have h := W8.cost_all (n := a.toArray.size) hK hP.D12 hP.Dlg hm (msort keyLe (cellPts a.toArray 0 a.toArray.size).val.length
    (cellPts a.toArray 0 a.toArray.size).val).1 (msort_length _ _ _) hj
  have h2 := cost_sort hm (cellPts a.toArray 0 a.toArray.size).val rfl
  change _ ≤ (a.toArray.size + 1) * (unitU a.toArray.size D * D ^ 2 * K)
  refine le_trans ?_ h
  simp only [buildK, cost_bind, cost_tick, cost_pure, cost_toArrayL, val_toArrayL, BlockCapCost.cellPts_cost, cost_lenL, val_lenL, val_mapL,
    cost_mapL, cost_ofPair, val_ofPair, List.length_map, msort_length]
  omega

end RangeLIS.Corridor.Alg
