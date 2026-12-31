import RangeLIS.PaperText.BLevel

set_option linter.style.longLine false

/-!
# Section "Screening": lem:test, lem:screen, and the leaves (Section 16 of paper 1)

Test is `test (lvlAt n (j+1))` of the library, and Screen is `screenWith` of it: `(ops n (j+1)).screen`. The groups that Screen has in round `i` are
`groupsAt` (library: `V8.spansAt`); a group is given by the places of its first and its last box in the list.
-/

namespace RangeLIS.PaperText.B

open RangeLIS.Corridor RangeLIS.Corridor.Alg

/-- Test at a node of level `j`. -/
def testAt (n j : ℕ) (b : Blk j) (rev : Bool) : List Box → Steps (List (Option ℤ)) := test (lvlAt n j) b rev

/-- The groups of round `i` of Screen for the list `bs`: in round `0` one group with all boxes; the groups of round `i+1` are the halves of the groups
with at least two boxes for whose hull Test failed. (`V8.spansAt_succ`, `halves`.) -/
def groupsAt (n j : ℕ) (b : Blk j) (rev : Bool) (bs : List Box) (i : ℕ) : List (ℕ × ℕ) :=
  V8.spansAt (testAt n j b rev) bs.toArray i [(0, bs.length - 1)]

/-- The hull of the group `s`: from the first box to the last one. -/
def hullAt (bs : List Box) (s : ℕ × ℕ) : Box := hullOf bs.toArray s

theorem batch_of {n : ℕ} {bs : List Box} (ho : OrderedBoxes bs) (hb : ∀ q ∈ bs, q.Good ∧ q.z1 ≤ n) : V8.Batch n bs :=
  ⟨hb, ho.pairwise fun q hq => (hb q hq).1⟩

/-- The halves of a group with `s` boxes, `⌊N/m⌋ ≤ s ≤ ⌈N/m⌉`, for the next power `2m`. -/
theorem half_sizes {N m s t : ℕ} (hm : 1 ≤ m) (h1 : N / m ≤ s) (h2 : s ≤ (N + m - 1) / m) (h3 : s / 2 ≤ t) (h4 : t ≤ (s + 1) / 2) :
    N / (m * 2) ≤ t ∧ t ≤ (N + m * 2 - 1) / (m * 2) := by
  constructor
  · rw [← Nat.div_div_eq_div_mul]; exact (Nat.div_le_div_right h1).trans h3
  · rw [Nat.le_div_iff_mul_le (by omega)]
    have h5 := (Nat.le_div_iff_mul_le (by omega)).1 h2
    have h6 : t * 2 ≤ s + 1 := by omega
    have h7 := Nat.mul_le_mul_right m h6
    have e : t * (m * 2) = t * 2 * m := by ring
    rw [e]
    rw [Nat.add_mul, one_mul] at h7
    omega

end RangeLIS.PaperText.B

namespace RangeLIS.PaperText

open RangeLIS.Corridor RangeLIS.Corridor.Alg B

variable {n j : ℕ} {b : Blk (j + 1)} {v : Alg.View}

/-- lem:test. "The answers of Test are correct, and at most `(2u_j+2)d` boxes fail." The node has level `j+1` and `d ≥ 1` edits, as in the whole
section; `none` = fails. A correct answer `c` means `Δ = c` on the box. Difference: none. -/
theorem lem_test (h : Is n (j + 1) b v) (hd : 1 ≤ v.d) (rev : Bool) (bs : List Box) (ho : OrderedBoxes bs) (hb : ∀ q ∈ bs, q.Good ∧ q.z1 ≤ n) :
    List.Forall₂ (fun q o => ∀ c, o = some c → Const (dl n v rev) q c) bs (testAt n (j + 1) b rev bs).val ∧
    (testAt n (j + 1) b rev bs).val.countP Option.isNone ≤ (2 * u j + 2) * v.d := by
  obtain ⟨K, M, D, F, H, hF, hl⟩ := exists_ctx h bs.length
  have hq := batch_of ho hb
  refine ⟨V8.test_right factsStmt canonOptStmt V5.agree_good H.good H.pathsG hF rev bs hq, ?_⟩
  rw [List.countP_eq_length_filter]
  exact W5.test_open H.good H.pathsG H.lvl hF hd rev hq hl

/-- lem:screen. "thm:contract (a) holds for the node. In every round Test gets at most `u_{j+1}d` hulls, and there are at most `⌊log₂N⌋+2` rounds for
a list of `N ≥ 1` boxes." The parts: (1) the contract; (2) the hulls of a round are an ordered list of boxes, and at most `u_{j+1}d`; (3) no group is
left for round `⌊log₂N⌋+2` (the first round is round `0`). Difference: none. -/
theorem lem_screen (h : Is n (j + 1) b v) (hd : 1 ≤ v.d) (rev : Bool) (bs : List Box) (hN : 1 ≤ bs.length) (ho : OrderedBoxes bs)
    (hb : ∀ q ∈ bs, q.Good ∧ q.z1 ≤ n) :
    (List.Forall₂ (fun q o => ∀ c, o = some c → Const (dl n v rev) q c) bs ((ops n (j + 1)).screen b rev bs).val ∧
      ((ops n (j + 1)).screen b rev bs).val.countP Option.isNone ≤ u (j + 1) * v.d) ∧
    (∀ i, ((groupsAt n (j + 1) b rev bs i).map (hullAt bs)).length ≤ u (j + 1) * v.d ∧
      OrderedBoxes ((groupsAt n (j + 1) b rev bs i).map (hullAt bs)) ∧
      ∀ q ∈ (groupsAt n (j + 1) b rev bs i).map (hullAt bs), q.Good ∧ q.z1 ≤ n) ∧
    groupsAt n (j + 1) b rev bs (Nat.log 2 bs.length + 2) = [] ∧
    ∀ i, ∀ s ∈ groupsAt n (j + 1) b rev bs i, s.1 ≤ s.2 ∧ s.2 < bs.length ∧
      bs.length / 2 ^ i ≤ s.2 + 1 - s.1 ∧ s.2 + 1 - s.1 ≤ (bs.length + 2 ^ i - 1) / 2 ^ i := by
  have hq := batch_of ho hb
  have hU : V8.Few n ((2 * u j + 2) * v.d) (testAt n (j + 1) b rev) := fun hs hh _ => by
    have := lem_test h hd rev hs hh.2.isChain hh.1
    rw [List.countP_eq_length_filter] at this
    exact ⟨this.1.length_eq.symm, this.2⟩
  have hs := V8.spansOK_start (N := bs.length) (by omega)
  have ok := V8.spansAt_ok hU hq hs (by simp)
  have e2 : 2 * ((2 * u j + 2) * v.d) = u (j + 1) * v.d := by rw [u]; ring
  have hsize : ∀ i, ∀ s ∈ groupsAt n (j + 1) b rev bs i, bs.length / 2 ^ i ≤ s.2 + 1 - s.1 ∧ s.2 + 1 - s.1 ≤ (bs.length + 2 ^ i - 1) / 2 ^ i := by
    intro i
    induction i with
    | zero => intro s hs; simp only [groupsAt, V8.spansAt, List.mem_singleton] at hs; subst hs; simp; omega
    | succ i ih =>
      intro s hs
      rw [groupsAt, V8.spansAt_succ, V8.val_halves] at hs
      obtain ⟨t, ht, hs⟩ := List.mem_flatMap.1 hs
      have ht' : t.1 ∈ groupsAt n (j + 1) b rev bs i := (List.of_mem_zip ht).1
      obtain ⟨k1, k2⟩ := ih t.1 ht'
      have k3 := (ok i).1.1 t.1 ht'
      have hm : Alg.spanMid t.1 = (t.1.1 + t.1.2) / 2 := rfl
      rw [pow_succ]
      unfold V8.halvesOf at hs
      split_ifs at hs with hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> refine half_sizes (Nat.one_le_two_pow) k1 k2 ?_ ?_ <;> simp only [hm] <;> omega
      · cases hs
  refine ⟨thm_contract_a h rev bs ho hb, fun i => ⟨?_, ?_, ?_⟩, ?_, fun i s hs' => ⟨((ok i).1.1 s hs').1, ((ok i).1.1 s hs').2, hsize i s hs'⟩⟩
  · rw [List.length_map]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have : 1 * 1 ≤ u (j + 1) * v.d := Nat.mul_le_mul (by have := two_le_u (j + 1); omega) hd
      simpa [groupsAt, V8.spansAt] using this
    · exact (V8.spansAt_le hU hq hs (by simp) hi).trans e2.le
  · exact (hq.hull (ok i).1).2.isChain
  · exact (hq.hull (ok i).1).1
  · rw [groupsAt, V8.spansAt_succ]
    refine V8.halves_single fun t ht => ?_
    have ht' : t.1 ∈ groupsAt n (j + 1) b rev bs (Nat.log 2 bs.length + 1) := (List.of_mem_zip ht).1
    have k1 := (hsize _ _ ht').2
    have k2 := (ok (Nat.log 2 bs.length + 1)).1.1 t.1 ht'
    have k3 : bs.length < 2 ^ (Nat.log 2 bs.length + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have k4 : (bs.length + 2 ^ (Nat.log 2 bs.length + 1) - 1) / 2 ^ (Nat.log 2 bs.length + 1) < 2 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).2 (by omega)
    omega

/-- Proof of lem:screen: "All feasible pairs of a box are feasible pairs of the hull. So the answers are correct." -/
theorem screen_hull {bs : List Box} (ho : OrderedBoxes bs) (hb : ∀ q ∈ bs, q.Good ∧ q.z1 ≤ n) {s : ℕ × ℕ} (h2 : s.2 < bs.length) {i : ℕ}
    (h3 : s.1 ≤ i) (h4 : i ≤ s.2) {f : ℕ → ℕ → ℤ} {c : ℤ} (hc : Const f (hullAt bs s) c) : Const f (bs[i]'(h4.trans_lt h2)) c := by
  have hq := batch_of ho hb
  have m1 := hq.mono h3 (h4.trans_lt h2)
  have m2 := hq.mono h4 h2
  rw [V8.boxAt_eq (h4.trans_lt h2)] at m1 m2
  intro x z a1 a2 a3 a4 a5
  have e : hullAt bs s = ⟨(V8.boxAt bs s.1).x0, (V8.boxAt bs s.2).x1, (V8.boxAt bs s.1).z0, (V8.boxAt bs s.2).z1⟩ := rfl
  rw [e] at hc
  refine hc x z ?_ ?_ ?_ ?_ a5 <;> simp only <;> omega

/-! ### Leaves (sec:leaf) -/

/-- "`T(x,z)` does not increase in `x` and does not decrease in `z`. So on a box `[x₀,x₁] × [z₀,z₁]` it is largest at `(x₀,z₁)`. If `x₁ ≤ z₀`, it is
smallest at `(x₁,z₀)`. If `x₁ > z₀`, then the box contains the pair `(x₁,x₁)`, where `T = 0`. So we compare two values and decide exactly whether
`Δ` is constant." -/
theorem leaf_box (w : Word) {q : Box} (hq : q.Good) :
    (∀ x z, q.x0 ≤ x → x ≤ q.x1 → q.z0 ≤ z → z ≤ q.z1 → x ≤ z → (if q.x1 ≤ q.z0 then T w q.x1 q.z0 else 0) ≤ T w x z ∧ T w x z ≤ T w q.x0 q.z1) ∧
    ((∃ c, Const (T w) q c) ↔ T w q.x0 q.z1 = if q.x1 ≤ q.z0 then T w q.x1 q.z0 else 0) := by
  have hT := isTransfer_T w
  have h1 : ∀ x z, q.x0 ≤ x → x ≤ q.x1 → q.z0 ≤ z → z ≤ q.z1 → x ≤ z →
      (if q.x1 ≤ q.z0 then T w q.x1 q.z0 else 0) ≤ T w x z ∧ T w x z ≤ T w q.x0 q.z1 := fun x z a1 a2 a3 a4 a5 => by
    have m1 : T w x z ≤ T w q.x0 z := EditsAux.left_anti hT z a1
    have m2 : T w q.x0 z ≤ T w q.x0 q.z1 := EditsAux.right_mono hT _ a4
    refine ⟨?_, m1.trans m2⟩
    split_ifs with hc
    · have m3 : T w q.x1 q.z0 ≤ T w x q.z0 := EditsAux.left_anti hT _ a2
      have m4 : T w x q.z0 ≤ T w x z := EditsAux.right_mono hT _ a3
      exact m3.trans m4
    · have m3 : T w x x ≤ T w x z := EditsAux.right_mono hT _ a5
      rwa [hT.diag x x le_rfl] at m3
  obtain ⟨g1, g2, g3, g4⟩ := hq
  refine ⟨h1, fun ⟨c, hc⟩ => ?_, fun e => ⟨T w q.x0 q.z1, fun x z a1 a2 a3 a4 a5 => ?_⟩⟩
  · rw [hc q.x0 q.z1 le_rfl g1 g2 le_rfl (g1.trans g4)]
    split_ifs with hx
    · exact (hc q.x1 q.z0 g1 le_rfl le_rfl g2 hx).symm
    · rw [← hc q.x1 q.x1 g1 le_rfl (by omega) g4 le_rfl, hT.diag _ _ le_rfl]
  · have := h1 x z a1 a2 a3 a4 a5
    rw [← e] at this
    exact le_antisymm this.2 this.1

/-- "By lem:count (b) at most `2d = u_0 d` boxes are undecided" by Screen at a leaf, and its answers are right. -/
theorem leaf_screen {b : Blk 0} (h : Is n 0 b v) (rev : Bool) (bs : List Box) (ho : OrderedBoxes bs) (hb : ∀ q ∈ bs, q.Good ∧ q.z1 ≤ n) :
    List.Forall₂ (fun q o => ∀ c, o = some c → Const (dl n v rev) q c) bs (leafScreen b rev bs).val ∧
    (leafScreen b rev bs).val.countP Option.isNone ≤ 2 * v.d := thm_contract_a h rev bs ho hb

end RangeLIS.PaperText
