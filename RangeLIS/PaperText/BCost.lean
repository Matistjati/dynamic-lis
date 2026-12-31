import RangeLIS.PaperText.BContract

set_option linter.style.longLine false

/-!
# lem:recursion (Section 18 of paper 1), and (eq:height) for the trees of the library

Times are the numbers of steps of the cost model of the library, for the procedures of the library. From `Corridor/Good.lean` (`opsCostStmt`,
`rootPathsStmt_of`) with `D = 8L`: `2^(D-2) = 2^(8L-2)` is the longest list, and `D` bounds the rounds.
-/

namespace RangeLIS.PaperText.B

open RangeLIS.Corridor RangeLIS.Corridor.Alg

/-- `c₁`, `c₂`, `c₃`; `cF` is the constant of the static structures of the library. -/
def c₁ : ℕ := 512 * cF
def c₂ : ℕ := 3072
def c₃ : ℕ := 168
/-- `W = c₁ L⁴`. -/
noncomputable def Wt (n : ℕ) : ℕ := c₁ * L n ^ 4
/-- `F_j` of lem:recursion. -/
noncomputable def Ft (n j : ℕ) : ℕ := F c₂ (L n) (Kt n) (Wt n) j

theorem unit_eq (n : ℕ) : 2 * unitU n (8 * L n) = Wt n := by
  unfold unitU sig Wt c₁; rw [← L_eq]; ring

theorem fS_le_Ft (n j : ℕ) : fS (8 * L n) (unitU n (8 * L n) * Kt n) j ≤ Ft n j := by
  have e := unit_eq n
  unfold Ft
  rw [← e]
  induction j with
  | zero => simp only [fS, F, c₂, u, aS]; exact le_of_eq (by ring)
  | succ j ih =>
    simp only [fS, F, c₂, ← u_eq]
    calc _ ≤ 12 * (8 * L n) ^ 2 * (F c₂ (L n) (Kt n) (2 * unitU n (8 * L n)) j + 8 * (unitU n (8 * L n) * Kt n) * u (j + 1)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right ih _)
      _ ≤ 12 * (8 * L n) ^ 2 * (4 * F c₂ (L n) (Kt n) (2 * unitU n (8 * L n)) j + 8 * (unitU n (8 * L n) * Kt n) * u (j + 1)) := by
          gcongr; omega
      _ = _ := by unfold c₂; ring

/-- "It remains to check the lengths of the lists … `32ud ≤ 2^(3L+8) ≤ 2^(8L-2)`", with `u ≤ u_{J+1}` and `d ≤ 2n`. -/
theorem lengths_ok {n J : ℕ} (hJ : J * expK n ≤ L n) :
    u (J + 1) ≤ 2 ^ (2 * L n + 2 + 2) ∧ (∀ j ≤ J, u j ≤ 2 ^ (2 * L n + 2)) ∧
      ∀ j ≤ J, ∀ d ≤ 2 * n, 32 * u j * d ≤ 2 ^ (3 * L n + 8) ∧ 2 ^ (3 * L n + 8) ≤ 2 ^ (8 * L n - 2) := by
  obtain ⟨hq, -, -, -, -⟩ := height_steps hJ
  have hL := lg_bounds n
  rw [← L_eq] at hL
  have h1 : 1 ≤ expK n := by
    have : ⌊Real.sqrt ((L n : ℝ) * ell n)⌋₊ ≤ expK n := Nat.floor_le_ceil _
    omega
  have hJL : J ≤ L n := (Nat.le_mul_of_pos_right J h1).trans hJ
  have hu : ∀ j, u j ≤ 2 ^ (2 * j + 2) := fun j => (eq_uj j).trans_eq (by rw [show 2 * j + 2 = 2 * (j + 1) by ring, pow_mul]; norm_num)
  have hu' : ∀ j ≤ J, u j ≤ 2 ^ (2 * L n + 2) := fun j hj => (hu j).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine ⟨(hu _).trans (Nat.pow_le_pow_right (by norm_num) (by omega)), hu', fun j hj d hd => ⟨?_, Nat.pow_le_pow_right (by norm_num) (by omega)⟩⟩
  have hd' : d ≤ 2 ^ (L n + 1) := by rw [pow_succ]; omega
  calc 32 * u j * d ≤ 2 ^ 5 * 2 ^ (2 * L n + 2) * 2 ^ (L n + 1) := Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (hu' j hj)) hd'
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; ring

theorem parOK (n : ℕ) : ParOK n (Kt n) (2 * n) (8 * L n) := by
  have hL := lg_bounds n
  rw [← L_eq] at hL
  refine ⟨Nat.pow_pos (by norm_num), by omega, by rw [← L_eq]; omega, ?_⟩
  have : 2 ^ L n ≤ 2 ^ (8 * L n - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem side_ok {n J j : ℕ} (hJ : J * expK n ≤ L n) (hj : j ≤ J) : 2 * (4 * aC j + 8) * (2 * n) ≤ 2 ^ (8 * L n - 2) := by
  obtain ⟨-, -, h⟩ := lengths_ok hJ
  have h1 := h j hj (2 * n) le_rfl
  refine le_trans (Nat.mul_le_mul_right _ ?_) (h1.1.trans h1.2)
  have h2 : aC j ≤ aS j := by
    cases j with
    | zero => exact le_rfl
    | succ j => simp only [aC, aS]; omega
  have := two_le_u j
  rw [← u_eq] at h2
  omega

end RangeLIS.PaperText.B

namespace RangeLIS.PaperText

open RangeLIS.Corridor RangeLIS.Corridor.Alg B

/-- lem:recursion (a). "There are constants `c₁`, `c₂` and `c₃` such that the following holds with `W = c₁L⁴` and `F_0 = c₂L² KW u_0`,
`F_{j+1} = c₂L²(KW u_{j+1} + F_j)`. A call of Screen, Ends or Gains at a node of level `j ≤ J` with `d` edits takes at most `W(1+N+H) + F_j d`
time." "`N` is the number of boxes, requests or asks, and `H` the number of runs of all functions `δ` in the input and of all functions in the
output. For Screen, `H = 0`. We consider only lists with at most `2^(8L-2)` elements." `IsF n K M j b v`: `b` stands for the node `v`, and no node
below has more than `K` children or `M` edits; here `K = 2^⌈√(L ℓ)⌉` and `M = 2n`, as in the text. Of the height `J` only (eq:height) is used.
Difference: none in the statement. The library's proof has other constants inside. -/
theorem lem_recursion_a {n J j : ℕ} (hJ : J * expK n ≤ L n) (hj : j ≤ J) {b : Blk j} {v : Alg.View} (h : IsF n (Kt n) (2 * n) j b v) (rev : Bool) :
    (∀ bs, OrderedBoxes bs → (∀ q ∈ bs, q.Good ∧ q.z1 ≤ n) → bs.length ≤ 2 ^ (8 * L n - 2) →
      ((ops n j).screen b rev bs).cost ≤ Wt n * (1 + bs.length + 0) + Ft n j * v.d) ∧
    (∀ qs : List (Req × ℕ), OrderedBoxes (qs.map fun a => a.1.box) → (∀ a ∈ qs, AskIn n a) → qs.length ≤ 2 ^ (8 * L n - 2) →
      ((ops n j).points b rev qs).cost ≤ Wt n * (1 + qs.length + (qs.map fun a => a.1.runs.length).sum) + Ft n j * v.d) ∧
    (∀ qs : List Req, OrderedBoxes (qs.map Req.box) → (∀ q ∈ qs, ReqOK n q) → qs.length ≤ 2 ^ (8 * L n - 2) →
      ((ops n j).profiles b rev qs).cost ≤
        Wt n * (1 + qs.length + ((qs.map fun q => q.runs.length).sum + (((ops n j).profiles b rev qs).val.map List.length).sum)) + Ft n j * v.d) := by
  have hc := opsCostStmt n (Kt n) (2 * n) (8 * L n) (parOK n) j (side_ok hJ hj)
  have hF := Nat.mul_le_mul_right v.d (fS_le_Ft n j)
  have hU := unit_eq n
  refine ⟨fun bs ho hb hl => ?_, fun qs ho hq hl => ?_, fun qs ho hq hl => ?_⟩
  · refine (hc.screen b v h rev bs ⟨hb, ho.pairwise fun q hq => (hb q hq).1, hl⟩).1.trans (Nat.add_le_add ?_ hF)
    rw [← hU, Nat.add_zero]; exact Nat.mul_le_mul_right _ (by omega)
  · have hb : ∀ q ∈ qs.map (fun a => a.1.box), q.Good ∧ q.z1 ≤ n := fun q hq' => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq'
      exact ⟨(hq a ha).1.1, (hq a ha).1.2.1.trans (hq a ha).1.2.2.1⟩
    refine (hc.points b v h rev qs hq ⟨hb, ho.pairwise fun q hq => (hb q hq).1, by simpa using hl⟩).trans (Nat.add_le_add ?_ hF)
    rw [← hU, supply, List.map_map]; exact le_of_eq rfl
  · have hb : ∀ q ∈ qs.map Req.box, q.Good ∧ q.z1 ≤ n := fun q hq' => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq'
      exact ⟨(hq a ha).1, (hq a ha).2.1.trans (hq a ha).2.2.1⟩
    refine (hc.profiles b v h rev qs hq ⟨hb, ho.pairwise fun q hq => (hb q hq).1, by simpa using hl⟩).trans (Nat.add_le_add ?_ hF)
    rw [← hU, supply, returned]; exact le_of_eq (by ring)

/-- lem:recursion (b). "A call of Paths with `N` asks at a node of level `j+1` with `0 ≤ j ≤ J` and `d ≥ 1` edits, whose request selectors are
known, takes at most `c₃(KW(N+Ld) + L F_j d)` time." Difference: none. -/
theorem lem_recursion_b {n J j : ℕ} (hJ : J * expK n ≤ L n) (hj : j ≤ J) {b : Blk (j + 1)} {v : Alg.View}
    (h : IsF n (Kt n) (2 * n) (j + 1) b v) (hd : 1 ≤ v.d) (rev : Bool) (as : List (Req × ℕ)) (ho : OrderedAsks as) (ha : ∀ a ∈ as, AskIn n a)
    (hl : as.length ≤ 2 ^ (8 * L n - 2)) :
    (pathsAt n (j + 1) b rev (as.map (withSel b rev))).cost ≤
      c₃ * (Kt n * Wt n * (as.length + L n * v.d) + L n * Ft n j * v.d) := by
  have hR : RootPathsStmt := rootPathsStmt_of (bisectStmt factsStmt) (sweepStmt factsStmt kidsStmt jobStmt) (nodeCertsStmt factsStmt kidsStmt)
    opsStmt opsCostStmt (nodeCostStmt jobCostStmt) bisectCostStmt
  have hw := fun a ha' => withSel_ok (b := b) (v := v) h.1.1 rev (ha a ha')
  have hle : (as.map (withSel b rev)).Pairwise Ask.Le := by
    rw [List.pairwise_map]
    refine (List.Pairwise.and_mem.1 (ho.pairwise ha)).imp ?_
    rintro a a' ⟨m, m', h2, h3⟩
    unfold Ask.Le
    have e1 := (hw a m).2; have e2 := (hw a' m').2
    exact h3.imp (fun e => ⟨e1.trans (e.trans e2.symm), h2⟩) fun e => by
      have e1' : (withSel b rev a).job.box = a.1.box := congrArg Req.box e1
      have e2' : (withSel b rev a').job.box = a'.1.box := congrArg Req.box e2
      rw [e1', e2']; exact e
  have h1 := hR n (Kt n) (2 * n) (8 * L n) (parOK n) j (side_ok hJ hj) b v h hd rev (as.map (withSel b rev))
    (fun a ha' => by obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha'; exact (hw c hc).1) hle (by simpa using hl)
  rw [List.length_map] at h1
  refine h1.trans ?_
  have hF := fS_le_Ft n j
  have hU := unit_eq n
  generalize unitU n (8 * L n) = U at *
  generalize fS (8 * L n) (U * Kt n) j = f at *
  rw [← hU]
  calc U * Kt n * (13 * as.length + 21 * (8 * L n) * v.d) + 2 * (8 * L n) * f * v.d
      ≤ U * Kt n * (336 * as.length + 336 * L n * v.d) + 168 * L n * Ft n j * v.d := by
        refine Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (Nat.mul_le_mul_right _ ?_)))
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul ?_ hF)) <;> omega
    _ = c₃ * (Kt n * (2 * U) * (as.length + L n * v.d) + L n * Ft n j * v.d) := by unfold c₃; ring

/-- `c₁ > 0`; the constants are explicit numbers that do not depend on `n`, `J`, `j`, the node or the lists. -/
theorem lem_recursion_constants : c₁ = 512 * cF ∧ c₂ = 3072 ∧ c₃ = 168 := ⟨rfl, rfl, rfl⟩

/-- (eq:height) for the tree that the library builds, with the same `K`: "`J⌈√(L ℓ)⌉ ≤ L`". So the hypothesis of lem:recursion and lem:height
holds for the trees of the structure. -/
theorem eq_height_tree (a : RangeLIS.Arr) : (fanout a.length).val = Kt a.length ∧
    (buildK (fanout a.length).val a).val.j * expK a.length ≤ L a.length := by
  set n := a.length with hn
  have hL := lg_bounds n
  rw [← L_eq] at hL
  have hpos : 1 ≤ L n * ell n := Nat.mul_pos (by omega) (by unfold ell; omega)
  have hk : Nat.sqrt (lg n * lg (lg n) - 1) + 1 = expK n := by
    rw [← ell_eq, ← L_eq]
    generalize hm : L n * ell n = m at hpos
    have e : ((L n : ℝ) * ell n) = (m : ℝ) := by rw [← hm]; push_cast; rfl
    unfold expK
    rw [e]
    symm
    rw [Nat.ceil_eq_iff (by omega)]
    have h1 := Nat.sqrt_le (m - 1)
    have h2 := Nat.lt_succ_sqrt (m - 1)
    constructor
    · refine (Real.lt_sqrt (by positivity)).2 ?_
      have : Nat.sqrt (m - 1) ^ 2 < m := by rw [pow_two]; omega
      simpa using (by exact_mod_cast this : ((Nat.sqrt (m - 1) : ℕ) : ℝ) ^ 2 < m)
    · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have : m ≤ (Nat.sqrt (m - 1) + 1) ^ 2 := by rw [pow_two]; simp only [Nat.succ_eq_add_one] at h2; omega
      exact_mod_cast this
  have hf : (fanout n).val = Kt n := by rw [(fanoutStmt n).1, hk]; rfl
  refine ⟨hf, ?_⟩
  rw [hf]
  have h1 : 1 ≤ expK n := by omega
  have h2K : 2 ≤ Kt n := Nat.le_self_pow (by omega) 2
  rcases heightStmt (Kt n) a h2K with h | h
  · rw [h]; omega
  · have h3 : 2 ^ (expK n * (buildK (Kt n) a).val.j) < 2 ^ (L n + 1) := by
      rw [pow_mul]
      refine lt_of_lt_of_le h ?_
      rw [pow_succ]; omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h3
    rw [mul_comm]; omega

/-- The hypotheses of lem:recursion hold for the tree of every array with every list of changes: with `K = Kt n`, `M = 2n` and the height `J` of the tree. -/
theorem isF_real (a : RangeLIS.Arr) (ch : List (ℕ × Option ℤ)) (h1 : (ch.map Prod.fst).Nodup) (h2 : ∀ c ∈ ch, c.1 < a.length) :
    ∃ (J : ℕ) (b : Blk (J + 1)) (v : Alg.View), J * expK a.length ≤ L a.length ∧ IsF a.length (Kt a.length) (2 * a.length) (J + 1) b v ∧
      v.new = wordOf (RangeLIS.opsApply a ch) := by
  obtain ⟨e1, e2⟩ := eq_height_tree a
  rw [e1] at e2
  have h2K : 2 ≤ Kt a.length := by
    have : 1 ≤ expK a.length := by
      unfold expK; exact Nat.one_le_iff_ne_zero.2 (by
        have : 0 < Real.sqrt ((L a.length : ℝ) * ell a.length) := Real.sqrt_pos.2 (by unfold L ell; positivity)
        exact (Nat.ceil_pos.2 this).ne')
    exact Nat.le_self_pow (by omega) 2
  obtain ⟨v, h, -, -, h3, h4, -⟩ := editedStmt (Kt a.length) a ch h2K h1 h2
  have hl : ch.length ≤ a.length := by
    have := (List.subperm_of_subset h1 (l₂ := List.range a.length) (fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact List.mem_range.2 (h2 c hc))).length_le
    simpa using this
  exact ⟨_, _, v, e2, fanStmt _ a ch _ v h2K (by omega) h, h3⟩

end RangeLIS.PaperText
