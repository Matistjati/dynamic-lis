module

public import RangeLIS.CubeOuter.TreeRepair

/-!
# Row trees: the steps, and `treeGood : ∃ P, TreeGood treeOps treeInv P`

With `H` the height, `κ` the cost of one entry and `N` a bound on the sizes of the (at most two) column arrays:

* a question costs at most `H + 1 + κ` (`ask_cost`), a search for a switch `lg N` comparisons of two questions for each array (`least_cost`),
  so a new node costs at most `nodeCost N H κ` (`join_cost`);
* `build` makes less than `n` inner nodes (`grow_cost`);
* `repair` makes at most one new node for each mark and each level (`repair_cost`): a mark lies in the range of at most one node of a level.

The invariant `treeInv m rows t`: the tree has the rows `rows`, is fine for `m` (or empty), and has height at most `lg rows.length`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open RangeLIS RangeLIS.Steps CubeBlock

namespace O1

variable {m m₀ : ℤ → ℤ → Option ℤ} {rows : List ℤ} {cs : List (Array ℤ)} {e : ℤ → ℤ → Steps (Option ℤ)} {κ N H : ℕ}

theorem ask_cost {t : RowTree} {j : ℤ} (tie : Bool) (he : ∀ v ∈ t.rows, (e v j).cost ≤ κ) : (ask e tie t j).cost ≤ t.height + 1 + κ := by
  induction t with
  | nil => simp [ask]; omega
  | leaf v =>
    have := he v (by simp [RowTree.rows])
    simp only [ask, cost_bind, cost_tick, cost_pure, RowTree.height]; omega
  | node lo hi s w l r il ir =>
    have a := il fun v hv => he v (by simp [RowTree.rows_node, hv])
    have b := ir fun v hv => he v (by simp [RowTree.rows_node, hv])
    simp only [ask, cost_bind, cost_tick, cost_ite, RowTree.height]
    split_ifs <;> omega

theorem test_cost {l r : RowTree} {j : ℤ} (tie : Bool) (hl : ∀ v ∈ l.rows, (e v j).cost ≤ κ) (hr : ∀ v ∈ r.rows, (e v j).cost ≤ κ)
    (h1 : l.height ≤ H) (h2 : r.height ≤ H) : (test e tie l r j).cost ≤ 2 * (H + 1 + κ) := by
  have a := ask_cost tie hl
  have b := ask_cost tie hr
  simp only [test, cost_bind, cost_pure]; omega

theorem least_cost {p : ℤ → Steps Bool} {q : ℕ} (cs : List (Array ℤ)) (hN : ∀ a ∈ cs, a.size ≤ N) (hp : ∀ c ∈ colsOf cs, (p c).cost ≤ q) :
    (least p cs).cost ≤ cs.length * (lg N * (q + 1) + 2) + 1 := by
  induction cs with
  | nil => simp [least]
  | cons a cs ih =>
    have h1 := ih (fun b hb => hN b (by simp [hb])) fun c ⟨b, hb, hc⟩ => hp c ⟨b, by simp [hb], hc⟩
    have h2 : (K3.first 0 ((a.size : ℤ) - 1) fun i => p (a.getD i.toNat 0)).cost ≤ lg N * (q + 1) + 1 :=
      K3.first_cost_le (by have := hN a (by simp); omega) fun i i1 i2 => by
        have hi : i.toNat < a.size := by omega
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
        exact hp _ ⟨a, by simp, by simp⟩
    simp only [least, cost_bind, cost_tick, cost_pure, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- The steps of one new node. -/
def nodeCost (N H κ : ℕ) : ℕ := 2 * (2 * (lg N * (2 * (H + 1 + κ) + 1) + 2) + 1)

theorem join_cost {l r : RowTree} (h2 : cs.length ≤ 2) (hN : ∀ a ∈ cs, a.size ≤ N) (hl : ∀ v ∈ l.rows, ∀ j ∈ colsOf cs, (e v j).cost ≤ κ)
    (hr : ∀ v ∈ r.rows, ∀ j ∈ colsOf cs, (e v j).cost ≤ κ) (h1 : l.height ≤ H) (h2' : r.height ≤ H) :
    (join e cs l r).cost ≤ nodeCost N H κ := by
  have key : ∀ tie, (least (test e tie l r) cs).cost ≤ 2 * (lg N * (2 * (H + 1 + κ) + 1) + 2) + 1 := fun tie =>
    (least_cost cs hN fun c hc => test_cost tie (fun v hv => hl v hv c hc) (fun v hv => hr v hv c hc) h1 h2').trans (by gcongr)
  have a := key false
  have b := key true
  simp only [join, cost_bind, cost_pure, nodeCost]; omega

theorem grow_cost (h : Seen m rows cs e) (h2 : cs.length ≤ 2) (hN : ∀ a ∈ cs, a.size ≤ N) (hc : ∀ v ∈ rows, ∀ j ∈ colsOf cs, (e v j).cost ≤ κ)
    (n : ℕ) (rs : List ℤ) (hn : n ≤ rs.length) (hs : rs.Sublist rows) (hH : n ≤ 2 ^ H) :
    (grow e cs n rs).cost ≤ (nodeCost N H κ + 2) * n + 1 ∧ (0 < n → (grow e cs n rs).cost + (nodeCost N H κ + 1) ≤ (nodeCost N H κ + 2) * n) := by
  induction n using Nat.strong_induction_on generalizing rs with
  | _ n ih =>
    suffices key : (n = 0 → (grow e cs n rs).cost ≤ 1) ∧ (0 < n → (grow e cs n rs).cost + (nodeCost N H κ + 1) ≤ (nodeCost N H κ + 2) * n) by
      refine ⟨?_, key.2⟩
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · have := key.1 h0; omega
      · have := key.2 h0; omega
    by_cases hn2 : 2 ≤ n
    · refine ⟨fun h0 => by omega, fun _ => ?_⟩
      have hs' : (rs.drop (n / 2)).Sublist rows := (List.drop_sublist _ _).trans hs
      have hl' : n - n / 2 ≤ (rs.drop (n / 2)).length := by rw [List.length_drop]; omega
      have a := (ih (n / 2) (by omega) rs (by omega) hs (by omega)).2 (by omega)
      have b := (ih (n - n / 2) (by omega) (rs.drop (n / 2)) hl' hs' (by omega)).2 (by omega)
      obtain ⟨a1, a2, -, a4⟩ := grow_spec h (n / 2) rs (by omega) hs
      obtain ⟨-, b2, -, b4⟩ := grow_spec h (n - n / 2) (rs.drop (n / 2)) hl' hs'
      have hrow : ∀ v ∈ rs, v ∈ rows := fun v hv => hs.subset hv
      have c : (join e cs (grow e cs (n / 2) rs).val.1 (grow e cs (n - n / 2) (rs.drop (n / 2))).val.1).cost ≤ nodeCost N H κ :=
        join_cost h2 hN (fun v hv => hc v (hrow v (List.mem_of_mem_take (a2 ▸ hv))))
          (fun v hv => hc v (hrow v (List.mem_of_mem_drop (List.mem_of_mem_take (b2 ▸ hv))))) (a4 H (by omega)) (b4 H (by omega))
      have e1 : (nodeCost N H κ + 2) * n = (nodeCost N H κ + 2) * (n / 2) + (nodeCost N H κ + 2) * (n - n / 2) := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [grow_two hn2]
      simp only [a1, e1]
      omega
    · rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact ⟨fun _ => by rw [grow_zero], fun h0 => by omega⟩
      · obtain rfl : n = 1 := by omega
        rcases rs with _ | ⟨v, rest⟩
        · simp at hn
        · exact ⟨fun h0 => by omega, fun _ => by rw [grow_one]; simp only; omega⟩

theorem inside_split {a b c d : ℤ} (h : b < c) (ms : List ℤ) : (inside a b ms).length + (inside c d ms).length ≤ ms.length := by
  induction ms with
  | nil => simp [inside]
  | cons x xs ih =>
    simp only [inside, List.filter_cons, decide_eq_true_eq] at ih ⊢
    split_ifs <;> simp only [List.length_cons] <;> omega

theorem repair_cost (h2 : cs.length ≤ 2) (hN : ∀ a ∈ cs, a.size ≤ N) (hc : ∀ v ∈ rows, ∀ j ∈ colsOf cs, (e v j).cost ≤ κ)
    (h : Seen m rows cs e) {all : List ℤ} (hm : Marked m₀ m rows all) {t : RowTree} (ht : Fine m₀ t) (hs : ∀ v ∈ t.rows, v ∈ rows)
    (marks : List ℤ) (hk : ∀ b ∈ all, t.lo < b → b ≤ t.hi → b ∈ marks) (hH : t.height ≤ H) :
    (repair e cs marks t).cost ≤ marks.length + 2 +
      (nodeCost N H κ + 6) * (t.height * (inside t.lo t.hi marks).length) := by
  induction t generalizing marks with
  | nil => simp [repair]; omega
  | leaf v => simp [repair]; omega
  | node lo hi s w l r il ir =>
    have ht' := ht
    obtain ⟨hl, hr, rfl, rfl, lt, -⟩ := ht
    have bl := hl.bounds
    have br := hr.bounds
    simp only [RowTree.rows_node, List.mem_append, RowTree.lo_node, RowTree.hi_node, RowTree.height] at hs hk hH ⊢
    rw [repair_node]
    set ms := inside l.lo r.hi marks with hms
    split_ifs with hemp
    · simp only; omega
    · have hpos : 1 ≤ ms.length := by
        rcases hx : ms with _ | ⟨b, bs⟩
        · simp [hx] at hemp
        · simp
      have kl : ∀ b ∈ all, l.lo < b → b ≤ l.hi → b ∈ ms := fun b hb h1 h2 => by
        exact mem_inside.2 ⟨hk b hb h1 (by omega), h1, by omega⟩
      have kr : ∀ b ∈ all, r.lo < b → b ≤ r.hi → b ∈ ms := fun b hb h1 h2 => by
        exact mem_inside.2 ⟨hk b hb (by omega) h2, by omega, h2⟩
      have a := il hl (fun v hv => hs v (Or.inl hv)) ms kl (by omega)
      have b := ir hr (fun v hv => hs v (Or.inr hv)) ms kr (by omega)
      obtain ⟨-, a2, a3, -⟩ := repair_spec h hm hl (fun v hv => hs v (Or.inl hv)) ms kl
      obtain ⟨-, b2, b3, -⟩ := repair_spec h hm hr (fun v hv => hs v (Or.inr hv)) ms kr
      have c : (join e cs (repair e cs ms l).val (repair e cs ms r).val).cost ≤ nodeCost N H κ :=
        join_cost h2 hN (fun v hv => hc v (hs v (Or.inl (a2 ▸ hv)))) (fun v hv => hc v (hs v (Or.inr (b2 ▸ hv)))) (by omega) (by omega)
      have split := inside_split (a := l.lo) (b := l.hi) (c := r.lo) (d := r.hi) (by omega) ms
      generalize (inside l.lo l.hi ms).length = fl at a split
      generalize (inside r.lo r.hi ms).length = fr at b split
      set K := nodeCost N H κ + 6 with hK
      have e1 : K * (l.height * fl) + K * (r.height * fr) ≤ K * (max l.height r.height * ms.length) := by
        rw [← Nat.mul_add]
        refine Nat.mul_le_mul_left _ ?_
        calc _ ≤ max l.height r.height * fl + max l.height r.height * fr := by gcongr <;> omega
          _ = max l.height r.height * (fl + fr) := by ring
          _ ≤ _ := by gcongr
      have e2 : K * ((1 + max l.height r.height) * ms.length) = K * ms.length + K * (max l.height r.height * ms.length) := by ring
      have e3 : nodeCost N H κ + 6 * ms.length ≤ K * ms.length := by
        rw [hK, Nat.add_mul]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hpos) _
      rw [e2]; simp only; omega

/-- The unit of all bounds. -/
def price : K3.Cheap fun n κ => 2 * (nodeCost n (lg n) κ + 6) * (lg n + 1) := by
  unfold nodeCost; cheap

end O1

/-- The tree has the rows `rows`, all its switches are right for `m`, and it is balanced. -/
def treeInv (m : ℤ → ℤ → Option ℤ) (rows : List ℤ) (t : RowTree) : Prop :=
  t.rows = rows ∧ (rows = [] ∧ t = .nil ∨ O1.Fine m t) ∧ t.height ≤ lg rows.length

open O1 in
def treeGood : {P // TreeGood treeOps treeInv P} := by
  obtain ⟨P, hP⟩ := price
  refine ⟨P, fun m₀ m rows t ⟨h1, h2, h3⟩ hm => ⟨h1, h2.imp_right fun h => ?_, h3⟩, fun N κ m rows hN =>
    ⟨fun cs e hst hrd h2 hcs => ?_, fun e t j tie ht hrd => ?_⟩⟩
  · subst h1
    exact fine_congr h hm.1 fun v hv v' hv' hvv => hm.2 v hv v' hv' hvv (by simp)
  · have hseen : Seen m rows cs e := ⟨hst, fun a ha => (hcs a ha).1, fun v hv j hj => (hrd v hv j hj).1⟩
    have hN' : ∀ a ∈ cs, a.size ≤ N := fun a ha => (hcs a ha).2
    have hc : ∀ v ∈ rows, ∀ j ∈ colsOf cs, (e v j).cost ≤ κ := fun v hv j hj => (hrd v hv j hj).2
    have hlg : rows.length ≤ 2 ^ lg N := by have := K3.lt_two_pow_lg N; omega
    have hu := hP N κ
    have h1u : nodeCost N (lg N) κ + 6 ≤ P.unit N κ := le_trans (by nlinarith [Nat.zero_le (nodeCost N (lg N) κ), Nat.zero_le (lg N)]) hu
    refine ⟨⟨?_, ?_⟩, fun m₀ t marks ht hm _ => ?_⟩
    · obtain ⟨-, a2, a3, a4⟩ := grow_spec hseen rows.length rows le_rfl (List.Sublist.refl _)
      rw [List.take_length] at a2
      refine ⟨a2, a3.imp (fun h => ⟨List.length_eq_zero_iff.1 h.1, h.2⟩) And.right, a4 _ ?_⟩
      have := K3.lt_two_pow_lg rows.length; omega
    · have := (grow_cost hseen h2 hN' hc rows.length rows le_rfl (List.Sublist.refl _) hlg).1
      simp only [treeOps, build, cost_bind, cost_lenL, val_lenL, cost_pure]
      calc _ ≤ (nodeCost N (lg N) κ + 6) * (rows.length + 1) := by nlinarith
        _ ≤ _ := by gcongr
    · obtain ⟨h1, h2', h3⟩ := ht
      have h3' : t.height ≤ lg N := h3.trans (K3.lg_mono hN)
      rcases h2' with ⟨rfl, rfl⟩ | hf
      · refine ⟨⟨rfl, Or.inl ⟨rfl, rfl⟩, by simp [treeOps, repair, RowTree.height]⟩, ?_⟩
        simp only [treeOps, repair, cost_bind, cost_tick, cost_pure]
        exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
      · have hs : ∀ v ∈ t.rows, v ∈ rows := fun v hv => h1 ▸ hv
        obtain ⟨b1, b2, b3, -⟩ := repair_spec hseen hm hf hs marks fun b hb _ _ => hb
        refine ⟨⟨b2.trans h1, Or.inr b1, b3 ▸ h3⟩, ?_⟩
        have hcost := repair_cost h2 hN' hc hseen hm hf hs marks (fun b hb _ _ => hb) h3'
        have hf' : (inside t.lo t.hi marks).length ≤ marks.length := List.length_filter_le _ _
        calc _ ≤ _ := hcost
          _ ≤ marks.length + 2 + (nodeCost N (lg N) κ + 6) * (lg N * marks.length) := by gcongr
          _ ≤ 2 * (nodeCost N (lg N) κ + 6) * (lg N + 1) * (marks.length + 1) := by
            generalize nodeCost N (lg N) κ = K
            generalize lg N = L
            generalize marks.length = x
            nlinarith [Nat.zero_le (K * L * x), Nat.zero_le (K * L), Nat.zero_le (K * x), Nat.zero_le (L * x)]
          _ ≤ _ := by gcongr
  · obtain ⟨h1, h2, h3⟩ := ht
    have h3' : t.height ≤ lg N := h3.trans (K3.lg_mono hN)
    subst h1
    refine ⟨?_, ?_⟩
    · rcases h2 with ⟨h2, rfl⟩ | hf
      · exact fun v hv => by simp [RowTree.rows] at hv
      · exact ask_extreme hf fun v hv => (hrd v hv j rfl).1
    · have := ask_cost (κ := κ) tie (t := t) (j := j) (e := e) fun v hv => (hrd v hv j rfl).2
      have h1u : lg N + 1 + κ ≤ P.unit N κ := by
        refine le_trans ?_ (hP N κ)
        have a : 1 ≤ lg N := K3.one_le_lg N
        unfold nodeCost
        nlinarith [Nat.zero_le (lg N * κ), Nat.zero_le (lg N * lg N), Nat.zero_le (lg N * lg N * κ), Nat.zero_le (lg N * (lg N * lg N))]
      exact (this.trans (by omega)).trans h1u

end DynLIS.CubeOuter
