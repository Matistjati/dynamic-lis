module

public import RangeLIS.Corridor.CostArith

/-!
# The steps of the edits (`mkChgs`, `putLeaf`, `putKids`, `put`)

`Fan K j b`: no node of `b` has more than `K` children. A block of height `j` with `m ≥ 1` edits is made anew in at most
`(17 sig n + j (2 K + 5)) m` steps (`put_cost`): a leaf makes two kernels of at most `m` heights, a node copies its list of children,
and only children with edits are entered, so the edits of the children are together those of the node.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.W7

open Steps

variable {C : Type}

/-- No node has more than `K` children. -/
def Fan (K : ℕ) : (j : ℕ) → Blk j → Prop
  | 0, _ => True
  | j + 1, b => (show List (Blk j) from b.body).length ≤ K ∧ ∀ c ∈ (show List (Blk j) from b.body), Fan K j c

/-! ### The list of edits -/

theorem rankS_cost (keys : Array Key) (k : Key) : (rankS keys k).cost ≤ Nat.log 2 (keys.size + 1) + 2 := by
  have h := bsearch_probes_le (fun i => decide (k ≤ keys.getD i k)) (lo := 0) (hi := keys.size) (N := keys.size) (by omega)
  simp only [rankS, cost_bind, cost_tick, cost_ofPair]
  omega

theorem mkChgs_cost (A : Array (Option ℤ)) (keys : Array Key) : ∀ ch : List (ℕ × Option ℤ),
    (mkChgs A keys ch).cost ≤ (2 * Nat.log 2 (keys.size + 1) + 5) * ch.length + 1
  | [] => by simp [mkChgs]
  | (p, v) :: ch => by
    have ih := mkChgs_cost A keys ch
    have h := rankS_cost keys
    have e : (2 * Nat.log 2 (keys.size + 1) + 5) * ((p, v) :: ch).length =
        (2 * Nat.log 2 (keys.size + 1) + 5) * ch.length + (2 * Nat.log 2 (keys.size + 1) + 5) := by
      rw [List.length_cons, Nat.mul_succ]
    rw [e]
    cases v with
    | none =>
      cases hA : A.getD p none with
      | none => simp only [mkChgs, hA, cost_bind, cost_tick, cost_pure]; omega
      | some u =>
        have h1 := h (key (p, u))
        simp only [mkChgs, hA, cost_bind, cost_tick, cost_pure]; omega
    | some y =>
      have h2 := h (key (p, y))
      cases hA : A.getD p none with
      | none => simp only [mkChgs, hA, cost_bind, cost_tick, cost_pure]; omega
      | some u =>
        have h1 := h (key (p, u))
        simp only [mkChgs, hA, cost_bind, cost_tick, cost_pure]; omega

theorem mkChgs_length (A : Array (Option ℤ)) (keys : Array Key) : ∀ ch : List (ℕ × Option ℤ),
    (mkChgs A keys ch).val.length ≤ 2 * ch.length
  | [] => by simp [mkChgs]
  | (p, v) :: ch => by
    have ih := mkChgs_length A keys ch
    cases v <;> cases hA : A.getD p none <;>
      simp only [mkChgs, hA, val_bind, val_pure, List.length_cons] <;> omega

/-! ### A leaf -/

theorem flipS_len (n : ℕ) : ∀ w acc : Word, (flipS n w acc).val.length = w.length + acc.length ∧ (flipS n w acc).cost = w.length + 1
  | [], _ => by simp [flipS]
  | h :: w, acc => by
    have ih := flipS_len n w ((n + 1 - h) :: acc)
    simp only [flipS, val_bind, cost_bind, cost_tick, List.length_cons] at ih ⊢
    omega

theorem comeS_len : ∀ cs : List Chg, (comeS cs).val.length ≤ cs.length ∧ (comeS cs).cost = cs.length + 1
  | [] => by simp [comeS]
  | c :: cs => by
    have ih := comeS_len cs
    cases h : c.ins <;> simp only [comeS, h, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_cons] <;> omega

theorem lg_two_mul (n : ℕ) : lg (2 * n) ≤ 2 * lg n := by
  have h1 := lt_two_pow_lg n
  have h2 := two_le_lg n
  refine (lg_le_of_lt (e := lg n + 1) ?_).trans (by omega)
  rw [pow_succ]
  omega

/-- A kernel over at most `m` heights, `1 ≤ m ≤ 2 n`. -/
theorem ker_cost {n m : ℕ} {w : Word} (hw : w.length ≤ m) (hm : 1 ≤ m) (hmn : m ≤ 2 * n) : (kerBuild w).cost ≤ 8 * sig n * m := by
  have h1 : lg w.length ≤ 2 * lg n := (lg_mono (hw.trans hmn)).trans (lg_two_mul n)
  calc (kerBuild w).cost ≤ cF * (w.length + 1) * lg w.length ^ 2 := kerBuild_cost w
    _ ≤ cF * (2 * m) * (2 * lg n) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left h1 2)
    _ = 8 * sig n * m := by unfold sig; ring

theorem sig_ge (n : ℕ) : 1200 ≤ sig n := by
  have h1 := two_le_lg n
  have h2 : 4 ≤ lg n ^ 2 := by nlinarith
  unfold sig cF
  omega

theorem putLeaf_cost {n : ℕ} (b : Leaf) {cs : List Chg} (h1 : 1 ≤ cs.length) (h2 : cs.length ≤ 2 * n) :
    (putLeaf n b cs).cost + 1 ≤ 17 * sig n * cs.length := by
  have c1 := comeS_len cs
  have c2 := flipS_len n (comeS cs).val []
  have k1 := ker_cost (n := n) c1.1 h1 h2
  have k2 := ker_cost (n := n) (w := (flipS n (comeS cs).val []).val) (m := cs.length) (by simpa [c2.1] using c1.1) h1 h2
  have h3 : 1200 * cs.length ≤ sig n * cs.length := Nat.mul_le_mul_right _ (sig_ge n)
  have e1 : 17 * sig n * cs.length = 17 * (sig n * cs.length) := by ring
  have e2 : 8 * sig n * cs.length = 8 * (sig n * cs.length) := by ring
  rw [e1]
  rw [e2] at k1 k2
  simp only [putLeaf, cost_bind, cost_tick, cost_lenL, cost_pure]
  omega

/-! ### A node -/

theorem cutChgs_len (e : ℕ) : ∀ cs : List Chg, (cutChgs e cs).val.1.length + (cutChgs e cs).val.2.length = cs.length ∧
    (cutChgs e cs).cost = (cutChgs e cs).val.1.length + 1
  | [] => by simp [cutChgs]
  | c :: cs => by
    have ih := cutChgs_len e cs
    by_cases h : c.leaf < e
    · simp only [cutChgs, h, ite_true, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_cons]
      omega
    · simp [cutChgs, h]

/-- The children, if a child with `m ≥ 1` edits costs at most `P m`. -/
theorem putKids_cost {f : Block C → ℕ → List Chg → Steps (Block C)} {P Q : ℕ} : ∀ (bs : List (Block C)) (o : ℕ) (cs : List Chg),
    cs.length ≤ Q → (∀ b ∈ bs, ∀ o cs, 1 ≤ cs.length → cs.length ≤ Q → (f b o cs).cost ≤ P * cs.length) →
    (putKids f bs o cs).cost ≤ P * cs.length + cs.length + 2 * bs.length + 1
  | [], _, _, _, _ => by simp [putKids]
  | b :: bs, o, cs, hQ, hf => by
    have h1 := cutChgs_len (o + b.cnt) cs
    set u := cutChgs (o + b.cnt) cs with hu
    have ih := putKids_cost bs (o + b.cnt) u.val.2 (by omega) fun b' hb' => hf b' (List.mem_cons_of_mem _ hb')
    have h2 : P * cs.length = P * u.val.1.length + P * u.val.2.length := by rw [← Nat.mul_add, h1.1]
    by_cases h : u.val.1 = []
    · have h3 : u.val.1.length = 0 := by rw [h]; rfl
      simp only [putKids, cost_bind, cost_tick, cost_pure, val_pure, ← hu, h, List.isEmpty_nil, ite_true, List.length_cons]
      rw [h3] at h1 h2
      omega
    · have h3 := hf b List.mem_cons_self o u.val.1 (List.length_pos_iff.mpr h) (by omega)
      simp only [putKids, cost_bind, cost_tick, cost_pure, ← hu, List.isEmpty_iff, h, ite_false, List.length_cons]
      omega

/-- Steps per edit of a block of height `j`. -/
def putC (n K j : ℕ) : ℕ := 17 * sig n + j * (2 * K + 5)

/-- A node, with or without edits. -/
theorem put_node_cost {n K j : ℕ} {b : Blk (j + 1)} (hb : Fan K (j + 1) b) (o : ℕ) {cs : List Chg} (h2 : cs.length ≤ 2 * n)
    (hc : ∀ c, Fan K j c → ∀ o cs, 1 ≤ cs.length → cs.length ≤ 2 * n → (put n j c o cs).cost ≤ putC n K j * cs.length) :
    (put n (j + 1) b o cs).cost ≤ putC n K j * cs.length + 2 * cs.length + 2 * K + 3 := by
  have h3 := putKids_cost (f := put n j) (P := putC n K j) (Q := 2 * n) b.body o cs h2
    fun c h => hc c (hb.2 c h)
  have h4 : List.length (α := Blk j) b.body ≤ K := hb.1
  simp only [put, cost_bind, cost_tick, cost_lenL, cost_pure]
  omega

/-- **The steps of a block with edits.** -/
theorem put_cost {n K : ℕ} : ∀ (j : ℕ) (b : Blk j), Fan K j b → ∀ (o : ℕ) (cs : List Chg), 1 ≤ cs.length → cs.length ≤ 2 * n →
    (put n j b o cs).cost ≤ putC n K j * cs.length
  | 0, b, _, o, cs, h1, h2 => by
    have h := putLeaf_cost (n := n) b h1 h2
    simp only [put, putC, cost_bind, cost_tick, Nat.zero_mul, Nat.add_zero]
    omega
  | j + 1, b, hb, o, cs, h1, h2 => by
    have h := put_node_cost hb o h2 fun c hc => put_cost j c hc
    have e : putC n K (j + 1) * cs.length = putC n K j * cs.length + (2 * K + 5) * cs.length := by unfold putC; ring
    have h3 : (2 * K + 3) * 1 ≤ (2 * K + 3) * cs.length := Nat.mul_le_mul_left _ h1
    have e2 : (2 * K + 5) * cs.length = (2 * K + 3) * cs.length + 2 * cs.length := by ring
    omega

end RangeLIS.Corridor.Alg.W7
