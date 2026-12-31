module

public import RangeLIS.Corridor.CostSpec
public import RangeLIS.Corridor.ValTreeBuild
public import RangeLIS.SqrtAlgBal

/-!
# `HeightStmt`, `FanStmt`, `FanoutStmt`

* `up K m`: the number of groups of at most `K` among `m` blocks. `heightS` applies it until at most `K` are left (`heightS_stop`), and
  the number of blocks of height `j` is `(up K)^[j]` of the number of leaves (`length_level`).
* `FanB K j`: no node below has more than `K` children. The snapshot has this, `put` keeps it, and it turns `Is` into `IsF`.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

open Steps

namespace W8

variable {C α : Type}

/-! ### The height -/

/-- The number of pieces when `m` cells are cut into pieces of `K`. -/
def up (K m : ℕ) : ℕ := (m + K - 1) / K

theorem val_heightS (K fuel m : ℕ) :
    (heightS K (fuel + 1) m).val = if m ≤ K then 0 else (heightS K fuel (up K m)).val + 1 := by
  simp only [heightS, val_bind, val_ite, val_pure, up]

theorem heightS_lt {K : ℕ} : ∀ fuel m : ℕ, (heightS K fuel m).val = 0 ∨ K ^ (heightS K fuel m).val < m
  | 0, _ => Or.inl rfl
  | fuel + 1, m => by
    rw [val_heightS]
    split_ifs with h
    · exact Or.inl rfl
    · right
      have h1 : K * up K m ≤ m + K - 1 := Nat.mul_div_le _ _
      rcases heightS_lt fuel (up K m) with h0 | h0
      · rw [h0, zero_add, pow_one]; omega
      · have h2 : K * (K ^ (heightS K fuel (up K m)).val + 1) ≤ K * up K m := Nat.mul_le_mul_left _ h0
        rw [mul_add, mul_one] at h2
        rw [pow_succ, mul_comm]; omega

/-- With enough fuel at most `K` blocks are left. -/
theorem heightS_stop {K : ℕ} (hK : 2 ≤ K) : ∀ fuel m : ℕ, m ≤ fuel → (up K)^[(heightS K fuel m).val] m ≤ K
  | 0, m, h => by
    have : m = 0 := by omega
    subst this
    exact Nat.zero_le _
  | fuel + 1, m, h => by
    rw [val_heightS]
    split_ifs with h0
    · exact h0
    · rw [Function.iterate_succ_apply]
      refine heightS_stop hK fuel _ (Nat.div_le_of_le_mul ?_)
      have h1 : 2 ≤ fuel := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hK
      obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le h1
      have : (2 + k) * (2 + f) = 4 + 2 * k + 2 * f + k * f := by ring
      omega

theorem cost_heightS (K : ℕ) : ∀ fuel m : ℕ, (heightS K fuel m).cost ≤ fuel + 1
  | 0, _ => le_rfl
  | fuel + 1, m => by
    have := cost_heightS K fuel ((m + K - 1) / K)
    simp only [heightS, cost_bind, cost_tick, cost_ite, cost_pure]
    split_ifs <;> omega

/-! ### Pieces and levels -/

theorem val_chunks_cons (K fuel : ℕ) (x : α) (l : List α) :
    (chunks K (fuel + 1) (x :: l)).val = (x :: l).take K :: (chunks K fuel ((x :: l).drop K)).val := by
  simp [chunks]

theorem up_sub {K m : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m) : up K (m - K) + 1 = up K m := by
  have e : up K m = (m - 1) / K + 1 := by
    rw [up, show m + K - 1 = m - 1 + K by omega, Nat.add_div_right _ (by omega)]
  rw [e, up]
  rcases Nat.lt_or_ge m K with h | h
  · rw [Nat.div_eq_of_lt (by omega : m - K + K - 1 < K), Nat.div_eq_of_lt (by omega : m - 1 < K)]
  · rw [show m - K + K - 1 = m - 1 by omega]

theorem length_chunks {K : ℕ} (hK : 1 ≤ K) : ∀ (fuel : ℕ) (l : List α), l.length ≤ fuel →
    (chunks K fuel l).val.length = up K l.length
  | 0, l, h => by
    rw [List.eq_nil_of_length_eq_zero (by omega : l.length = 0)]
    exact (Nat.div_eq_of_lt (by simp; omega)).symm
  | fuel + 1, [], _ => (Nat.div_eq_of_lt (by simp; omega)).symm
  | fuel + 1, x :: l, h => by
    rw [val_chunks_cons, List.length_cons, length_chunks hK fuel _ (by rw [List.length_drop]; omega), List.length_drop]
    exact up_sub hK (by simp)

theorem chunks_le {K : ℕ} : ∀ (fuel : ℕ) (l : List α), ∀ c ∈ (chunks K fuel l).val, c.length ≤ K
  | 0, _, _, h => absurd h List.not_mem_nil
  | fuel + 1, [], _, h => absurd h List.not_mem_nil
  | fuel + 1, x :: l, c, h => by
    rw [val_chunks_cons] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact List.length_take_le _ _
    · exact chunks_le fuel _ c h

/-- The pieces of one height. -/
def cutL (n K j : ℕ) (l : List (Pre LeafBody)) : List (List (Pre (Body j))) :=
  (chunks K (level n K j l).val.length (level n K j l).val).val

theorem val_level_succ (n K j : ℕ) (l : List (Pre LeafBody)) :
    (level n K (j + 1) l).val = (cutL n K j l).map fun c => (nodePre n c).val := by
  simp only [level, val_bind, val_lenL]
  exact val_traverseL _ _

theorem length_level {K : ℕ} (hK : 1 ≤ K) (n : ℕ) (l : List (Pre LeafBody)) : ∀ j, (level n K j l).val.length = (up K)^[j] l.length
  | 0 => rfl
  | j + 1 => by
    refine (congrArg List.length (val_level_succ n K j l)).trans ((List.length_map _).trans ?_)
    rw [cutL, length_chunks hK _ _ le_rfl, length_level hK n l j, Function.iterate_succ_apply']

theorem length_leaves (n : ℕ) : ∀ ps : List Pt, (leaves n ps).val.length = 2 * ps.length + 1
  | [] => rfl
  | p :: ps => by
    simp only [leaves, val_bind, val_pure, List.length_cons, length_leaves n ps]; omega

/-! ### The number of children -/

/-- No node below has more than `K` children. -/
def FanB (K : ℕ) : (j : ℕ) → Body j → Prop
  | 0, _ => True
  | j + 1, l => (show List (Blk j) from l).length ≤ K ∧ ∀ b ∈ (show List (Blk j) from l), FanB K j b.body

theorem sealKids_body (n : ℕ) : ∀ (bs : List (Pre C)) (p : Word), (sealKids n bs p).val.list.map Block.body = bs.map Pre.body
  | [], _ => rfl
  | b :: bs, p => by
    simp only [sealKids, val_bind, val_pure, List.map_cons, sealKids_body n bs]

theorem nodePre_fan {n K j : ℕ} {bs : List (Pre (Body j))} (h : bs.length ≤ K) (hb : ∀ b ∈ bs, FanB K j b.body) :
    FanB K (j + 1) (nodePre n bs).val.body := by
  have e := sealKids_body n bs []
  change (sealKids n bs []).val.list.length ≤ K ∧ ∀ b ∈ (sealKids n bs []).val.list, FanB K j b.body
  refine ⟨?_, fun b hm => ?_⟩
  · rw [← List.length_map (f := Block.body), e, List.length_map]; exact h
  · have : b.body ∈ bs.map Pre.body := e ▸ List.mem_map_of_mem hm
    obtain ⟨b', h1, h2⟩ := List.mem_map.1 this
    exact h2 ▸ hb b' h1

theorem level_fan {K : ℕ} (hK : 1 ≤ K) (n : ℕ) (l : List (Pre LeafBody)) : ∀ j, ∀ b ∈ (level n K j l).val, FanB K j b.body
  | 0, _, _ => trivial
  | j + 1, b, hb => by
    rw [val_level_succ] at hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    refine nodePre_fan (chunks_le _ _ c hc) fun b hb => level_fan hK n l j b ?_
    have := List.sublist_flatten_of_mem hc
    rw [cutL, (V7.chunks_spec hK _ _ le_rfl).1] at this
    exact this.subset hb

theorem buildK_fan {K : ℕ} (hK : 2 ≤ K) (a : Arr) : FanB K ((buildK K a).val.j + 1) (buildK K a).val.root.body := by
  have key : ∀ (n m : ℕ) (ps : List Pt), ps.length = m →
      FanB K ((heightS K (2 * m + 1) (2 * m + 1)).val + 1)
        (nodePre n (level n K (heightS K (2 * m + 1) (2 * m + 1)).val (leaves n ps).val).val).val.body := fun n m ps hm => by
    refine nodePre_fan ?_ (level_fan (by omega) n _ _)
    rw [length_level (by omega), length_leaves, hm]
    exact heightS_stop hK _ _ le_rfl
  exact key _ _ _ (msort_length _ _ _)

/-- Edits below the root change no list of children in length. -/
theorem putKids_all {f : Block C → ℕ → List Chg → Steps (Block C)} (P : Block C → Prop) (hf : ∀ b o cs, P b → P (f b o cs).val) :
    ∀ (bs : List (Block C)) (o : ℕ) (cs : List Chg), (∀ b ∈ bs, P b) →
      (putKids f bs o cs).val.length = bs.length ∧ ∀ b ∈ (putKids f bs o cs).val, P b
  | [], _, _, _ => ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | b :: bs, o, cs, h => by
    have hb := h b List.mem_cons_self
    obtain ⟨h1, h2⟩ := putKids_all P hf bs (o + b.cnt) (cutChgs (o + b.cnt) cs).val.2 fun b hb => h b (List.mem_cons_of_mem _ hb)
    have key : ∃ b', P b' ∧ (putKids f (b :: bs) o cs).val =
        b' :: (putKids f bs (o + b.cnt) (cutChgs (o + b.cnt) cs).val.2).val := by
      by_cases hc : (cutChgs (o + b.cnt) cs).val.1.isEmpty = true
      · exact ⟨b, hb, by simp only [putKids, val_bind, hc, ite_true, val_pure]⟩
      · exact ⟨_, hf b o (cutChgs (o + b.cnt) cs).val.1 hb, by simp only [putKids, val_bind, ite_eq_right hc, val_pure]⟩
    obtain ⟨b', h3, e⟩ := key
    rw [e]
    refine ⟨by rw [List.length_cons, List.length_cons, h1], fun c hc => ?_⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h3
    · exact h2 c hc

theorem put_fan {n K : ℕ} : ∀ (j : ℕ) (b : Blk j) (o : ℕ) (cs : List Chg), FanB K j b.body → FanB K j (put n j b o cs).val.body
  | 0, _, _, _, _ => trivial
  | j + 1, b, o, cs, h => by
    obtain ⟨h1, h2⟩ := putKids_all (f := put n j) (fun b => FanB K j b.body) (fun b o cs => put_fan j b o cs)
      (show List (Blk j) from b.body) o cs h.2
    exact ⟨h1.trans_le h.1, h2⟩

theorem forall₂_imp_mem {β : Type} {R R' : α → β → Prop} {l : List α} {us : List β} (h : List.Forall₂ R l us)
    (hR : ∀ a ∈ l, ∀ u ∈ us, R a u → R' a u) : List.Forall₂ R' l us := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons (hR _ List.mem_cons_self _ List.mem_cons_self h)
      (ih fun a ha u hu => hR a (List.mem_cons_of_mem _ ha) u (List.mem_cons_of_mem _ hu))

theorem isF_of_is {n K M : ℕ} : ∀ (j : ℕ) (b : Blk j) (v : View), Is n j b v → FanB K j b.body → v.d ≤ M → IsF n K M j b v
  | 0, _, _, h, _, hd => ⟨h, hd⟩
  | j + 1, b, v, ⟨F, us, hS, hk, hs, hw⟩, hf, hd => by
    refine ⟨⟨F, us, forall₂_imp_mem hS fun b hb u hu h => isF_of_is j b u h (hf.2 b hb) ?_, hk, hs, hw⟩, ?_, hd⟩
    · exact ((List.le_sum_of_mem (List.mem_map_of_mem hu)).trans_eq hs).trans hd
    · rw [View.k, hk, List.length_map, ← hS.length_eq]; exact hf.1

end W8

open W8

/-- **`HeightStmt`.** -/
theorem heightStmt : HeightStmt := fun K a _ => by
  have key : ∀ m : ℕ, m ≤ a.length → (heightS K (2 * m + 1) (2 * m + 1)).val = 0 ∨
      K ^ (heightS K (2 * m + 1) (2 * m + 1)).val < 2 * a.length + 1 := fun m hm =>
    (heightS_lt _ _).imp_right fun h => h.trans_le (by omega)
  exact key _ (BlockCapCost.cellPts_length_le a.toArray a.toArray.size 0)

/-- **`FanStmt`.** -/
theorem fanStmt : FanStmt := fun _ a _ _ v hK hd h => isF_of_is _ _ v h (put_fan _ _ _ _ (buildK_fan hK a)) hd

theorem W8.cost_twoS : ∀ s : ℕ, (twoS s).val = 2 ^ s ∧ (twoS s).cost = s + 1
  | 0 => ⟨rfl, rfl⟩
  | s + 1 => by
    obtain ⟨h1, h2⟩ := W8.cost_twoS s
    simp only [twoS, val_bind, val_pure, cost_bind, cost_tick, cost_pure, h1, h2]
    exact ⟨by ring, by omega⟩

/-- **`FanoutStmt`.** -/
theorem fanoutStmt : FanoutStmt := fun n => by
  have e1 : (log2S (n + 2)).val + 1 = lg n := by rw [(SqrtAlg.log2S_spec _).1]; rfl
  have e2 : (log2S (lg n + 2)).val + 1 = lg (lg n) := by rw [(SqrtAlg.log2S_spec _).1]; rfl
  have c1 : (log2S (n + 2)).cost = lg n := (SqrtAlg.log2S_spec _).2
  have c2 : (log2S (lg n + 2)).cost = lg (lg n) := (SqrtAlg.log2S_spec _).2
  simp only [fanout, val_bind, cost_bind, cost_tick, e1, e2, c1, c2, (W8.cost_twoS _).1, (W8.cost_twoS _).2, SqrtAlg.rootS_val, true_and]
  have h1 := two_le_lg n
  have h2 := lg_lg_le n
  have h3 := SqrtAlg.rootS_cost (lg n * lg (lg n) - 1)
  have h4 := Nat.log_le_self 2 (lg n * lg (lg n) - 1 + 1)
  have h5 := Nat.sqrt_le_self (lg n * lg (lg n) - 1)
  have h6 : lg n * lg (lg n) ≤ 2 * lg n ^ 2 := by
    calc _ ≤ lg n * (2 * lg n) := Nat.mul_le_mul_left _ h2
      _ = _ := by ring
  have h7 : 2 * lg n ≤ lg n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ h1
  have h8 : cF * lg n ^ 2 * 1 ≤ cF * lg n ^ 2 * (n + 1) := Nat.mul_le_mul_left _ (by omega)
  rw [mul_one, cF] at h8
  rw [cF]
  omega

end RangeLIS.Corridor.Alg
