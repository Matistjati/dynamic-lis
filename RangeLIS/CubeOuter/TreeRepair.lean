module

public import RangeLIS.CubeOuter.TreeVal

/-!
# Row trees: `join`, `build` and `repair` give fine trees

* `join_fine`: the switches found by `least` are right.
* `grow_spec`: `grow n rows` returns a fine tree of the first `n` rows, of logarithmic height, and the other rows.
* `fine_congr`: a tree stays fine when any two of its rows keep their difference in every column.
* `repair_spec`: after a change with the given marks the repaired tree is fine for the new matrix, with the same rows and the same height.
  The marks need not be sorted.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open RangeLIS RangeLIS.Steps CubeBlock

namespace O1

variable {m m₀ : ℤ → ℤ → Option ℤ} {rows : List ℤ} {cs : List (Array ℤ)} {e : ℤ → ℤ → Steps (Option ℤ)}

/-- What `join`, `build` and `repair` know about the matrix and how it is read. -/
structure Seen (m : ℤ → ℤ → Option ℤ) (rows : List ℤ) (cs : List (Array ℤ)) (e : ℤ → ℤ → Steps (Option ℤ)) : Prop where
  stair : Staircase m rows (colsOf cs)
  sorted : ∀ a ∈ cs, a.toList.Pairwise (· < ·)
  read : ∀ v ∈ rows, ∀ j ∈ colsOf cs, (e v j).val = m v j

theorem join_fine (h : Seen m rows cs e) {l r : RowTree} (hl : Fine m l) (hr : Fine m r) (sl : ∀ v ∈ l.rows, v ∈ rows)
    (sr : ∀ v ∈ r.rows, v ∈ rows) (lt : l.hi < r.lo) : Fine m (join e cs l r).val := by
  have bl := hl.bounds
  have br := hr.bounds
  have hLR : ∀ i ∈ l.rows, ∀ k ∈ r.rows, i < k := fun i hi k hk => by
    have := bl.2.2.2 i hi; have := br.2.2.2 k hk; omega
  have key : ∀ (tie : Bool) (j : ℤ), reached (least (test e tie l r) cs).val j = true ↔ RightWins m tie l.rows r.rows j := by
    intro tie j
    rw [least_spec (q := RightWins m tie l.rows r.rows) cs h.sorted (fun a ha c hc => ?_)
      (fun c c' hc w => rightWins_mono h.stair sl sr hLR hc w) j]
    · exact rightWins_cols h.stair (colsOf_finite cs) sl sr hLR j
    · have hc := mem_colsOf ha hc
      exact beats_iff (ask_extreme hl fun v hv => h.read v (sl v hv) c hc) (ask_extreme hr fun v hv => h.read v (sr v hv) c hc)
  refine ⟨hl, hr, rfl, rfl, lt, fun tie j => ?_⟩
  cases tie
  · exact key false j
  · exact key true j

theorem join_rows (l r : RowTree) : (join e cs l r).val.rows = l.rows ++ r.rows := rfl
theorem join_height (l r : RowTree) : (join e cs l r).val.height = 1 + max l.height r.height := rfl

/-! ### `build` -/

theorem grow_two {n : ℕ} (h : 2 ≤ n) (rs : List ℤ) : grow e cs n rs =
    let p := grow e cs (n / 2) rs
    let q := grow e cs (n - n / 2) p.val.2
    let t := join e cs p.val.1 q.val.1
    ⟨(t.val, q.val.2), 1 + (p.cost + (q.cost + t.cost))⟩ := by
  rw [grow.eq_def, dite_eq_left h]; rfl

theorem grow_zero (rs : List ℤ) : grow e cs 0 rs = ⟨(.nil, rs), 1⟩ := by
  rw [grow.eq_def]; rfl

theorem grow_one (v : ℤ) (rs : List ℤ) : grow e cs 1 (v :: rs) = ⟨(.leaf v, rs), 1⟩ := by
  rw [grow.eq_def]; rfl

theorem grow_spec (h : Seen m rows cs e) (n : ℕ) (rs : List ℤ) (hn : n ≤ rs.length) (hs : rs.Sublist rows) :
    let out := (grow e cs n rs).val
    out.2 = rs.drop n ∧ out.1.rows = rs.take n ∧ (n = 0 ∧ out.1 = .nil ∨ 0 < n ∧ Fine m out.1) ∧ ∀ k, n ≤ 2 ^ k → out.1.height ≤ k := by
  induction n using Nat.strong_induction_on generalizing rs with
  | _ n ih =>
    by_cases h2 : 2 ≤ n
    · obtain ⟨a1, a2, a3, a4⟩ := ih (n / 2) (by omega) rs (by omega) hs
      have hs' : (rs.drop (n / 2)).Sublist rows := (List.drop_sublist _ _).trans hs
      obtain ⟨b1, b2, b3, b4⟩ := ih (n - n / 2) (by omega) (rs.drop (n / 2)) (by rw [List.length_drop]; omega) hs'
      rw [← a1] at b1 b2 b3 b4
      rw [grow_two h2]
      simp only
      generalize (grow e cs (n / 2) rs).val = p at *
      generalize (grow e cs (n - n / 2) p.2).val = q at *
      have hp := (a3.resolve_left (by omega)).2
      have hq := (b3.resolve_left (by omega)).2
      have hrows : p.1.rows ++ q.1.rows = rs.take n := by
        rw [a2, b2, a1, ← List.take_add]; congr 1; omega
      have hsub : (p.1.rows ++ q.1.rows).Sublist rows := hrows ▸ (List.take_sublist _ _).trans hs
      have hpw := h.stair.sorted.sublist hsub
      refine ⟨?_, by rw [join_rows, hrows], Or.inr ⟨by omega, ?_⟩, fun k hk => ?_⟩
      · rw [b1, a1, List.drop_drop]; congr 1; omega
      · exact join_fine h hp hq (fun v hv => hsub.subset (List.mem_append_left _ hv)) (fun v hv => hsub.subset (List.mem_append_right _ hv))
          ((List.pairwise_append.1 hpw).2.2 _ hp.bounds.2.1 _ hq.bounds.1)
      · rcases k with _ | k
        · rw [pow_zero] at hk; omega
        · rw [pow_succ] at hk
          have := a4 k (by omega)
          have := b4 k (by omega)
          simp only [join_height]; omega
    · rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp [grow_zero, RowTree.rows, RowTree.height]
      · obtain rfl : n = 1 := by omega
        rcases rs with _ | ⟨v, rest⟩
        · simp at hn
        · simp [grow_one, RowTree.rows, RowTree.height, Fine]

/-! ### `repair` -/

/-- The rows `v` and `v'` are feasible in the same columns and keep their difference. -/
def Kept (m₀ m : ℤ → ℤ → Option ℤ) (v v' : ℤ) : Prop :=
  ∀ j x y x' y', m₀ v j = some x → m₀ v' j = some y → m v j = some x' → m v' j = some y' → y - x = y' - x'

theorem rightWins_kept {L R : List ℤ} {tie : Bool} {j : ℤ} (hn : ∀ v, v ∈ L ∨ v ∈ R → ∀ j, m₀ v j = none ↔ m v j = none)
    (hd : ∀ i ∈ L, ∀ k ∈ R, Kept m₀ m i k) (w : RightWins m₀ tie L R j) : RightWins m tie L R j := by
  obtain ⟨k, hk, y, hy, b⟩ := w
  obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.1 (mt (hn k (Or.inr hk) j).2 (by simp [hy]))
  refine ⟨k, hk, y', hy', fun i hi x' hx' => ?_⟩
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (mt (hn i (Or.inl hi) j).1 (by simp [hx']))
  have := hd i hi k hk j x y x' y' hx hy hx' hy'
  rcases b i hi x hx with c | ⟨c, t⟩
  · left; omega
  · exact Or.inr ⟨by omega, t⟩

theorem fine_congr {t : RowTree} (h : Fine m₀ t) (hn : ∀ v ∈ t.rows, ∀ j, m₀ v j = none ↔ m v j = none)
    (hd : ∀ v ∈ t.rows, ∀ v' ∈ t.rows, v ≤ v' → Kept m₀ m v v') : Fine m t := by
  induction t with
  | nil => exact h.elim
  | leaf v => trivial
  | node lo hi s w l r il ir =>
    obtain ⟨hl, hr, e1, e2, lt, sw⟩ := h
    simp only [RowTree.rows_node, List.mem_append] at hn hd
    refine ⟨il hl (fun v hv => hn v (Or.inl hv)) (fun v hv v' hv' => hd v (Or.inl hv) v' (Or.inl hv')),
      ir hr (fun v hv => hn v (Or.inr hv)) (fun v hv v' hv' => hd v (Or.inr hv) v' (Or.inr hv')), e1, e2, lt, fun tie j => ?_⟩
    have hle : ∀ i ∈ l.rows, ∀ k ∈ r.rows, i ≤ k := fun i hi k hk => by
      have := hl.bounds.2.2.2 i hi; have := hr.bounds.2.2.2 k hk; omega
    have hK : ∀ i ∈ l.rows, ∀ k ∈ r.rows, Kept m₀ m i k := fun i hi k hk => hd i (Or.inl hi) k (Or.inr hk) (hle i hi k hk)
    rw [sw]
    refine ⟨rightWins_kept hn hK, rightWins_kept (fun v hv j => (hn v hv j).symm) fun i hi k hk j x y x' y' a b c d => ?_⟩
    exact (hK i hi k hk j x' y' x y c d a b).symm

/-- The marks in the range of a node. -/
def inside (lo hi : ℤ) (marks : List ℤ) : List ℤ := marks.filter fun b => decide (lo < b ∧ b ≤ hi)

theorem mem_inside {lo hi b : ℤ} {marks : List ℤ} : b ∈ inside lo hi marks ↔ b ∈ marks ∧ lo < b ∧ b ≤ hi := by simp [inside]

theorem repair_node (marks : List ℤ) (lo hi : ℤ) (s w : Option ℤ) (l r : RowTree) : repair e cs marks (.node lo hi s w l r) =
    if (inside lo hi marks).isEmpty then ⟨.node lo hi s w l r, marks.length + 2⟩ else
      let l' := repair e cs (inside lo hi marks) l
      let r' := repair e cs (inside lo hi marks) r
      let t := join e cs l'.val r'.val
      ⟨t.val, marks.length + 2 + l'.cost + r'.cost + t.cost⟩ := by
  have ext : ∀ x y : Run RowTree, x.val = y.val → x.cost = y.cost → x = y := by rintro ⟨_, _⟩ ⟨_, _⟩ rfl rfl; rfl
  rw [repair]
  by_cases h : (inside lo hi marks).isEmpty = true
  · have h' : (filterL (fun b => decide (lo < b ∧ b ≤ hi)) marks).val.isEmpty = true := h
    rw [ite_eq_left h]
    apply ext
    · simp only [val_bind]; rw [ite_eq_left h']; rfl
    · simp only [cost_bind]; rw [ite_eq_left h']; simp only [cost_tick, cost_filterL, cost_pure]; omega
  · have h' : ¬ (filterL (fun b => decide (lo < b ∧ b ≤ hi)) marks).val.isEmpty = true := h
    rw [ite_eq_right h]
    apply ext
    · simp only [val_bind]; rw [ite_eq_right h']; rfl
    · simp only [cost_bind]; rw [ite_eq_right h']; simp only [cost_bind, cost_tick, cost_filterL, val_filterL, inside]; omega

theorem repair_spec (h : Seen m rows cs e) {all : List ℤ} (hm : Marked m₀ m rows all) {t : RowTree} (ht : Fine m₀ t)
    (hs : ∀ v ∈ t.rows, v ∈ rows) (marks : List ℤ) (hk : ∀ b ∈ all, t.lo < b → b ≤ t.hi → b ∈ marks) :
    let out := (repair e cs marks t).val
    Fine m out ∧ out.rows = t.rows ∧ out.height = t.height ∧ out.lo = t.lo ∧ out.hi = t.hi := by
  induction t generalizing marks with
  | nil => exact ht.elim
  | leaf v => exact ⟨trivial, rfl, rfl, rfl, rfl⟩
  | node lo hi s w l r il ir =>
    have hb := ht.bounds
    simp only [repair_node]
    split_ifs with hc
    · refine ⟨fine_congr ht (fun v hv => hm.1 v (hs v hv)) fun v hv v' hv' hvv' => ?_, rfl, rfl, rfl, rfl⟩
      refine hm.2 v (hs v hv) v' (hs v' hv') hvv' fun b hb' hbv => ?_
      have b1 := hb.2.2.2 v hv
      have b2 := hb.2.2.2 v' hv'
      have := hk b hb' (by omega) (by omega)
      simp only [RowTree.lo_node, RowTree.hi_node] at b1 b2
      have hin := mem_inside.2 ⟨this, (by omega : lo < b), (by omega : b ≤ hi)⟩
      rw [List.isEmpty_iff.1 hc] at hin
      simp at hin
    · obtain ⟨hl, hr, rfl, rfl, lt, -⟩ := ht
      simp only [RowTree.rows_node, List.mem_append, RowTree.lo_node, RowTree.hi_node] at hs hk
      have bl := hl.bounds
      have br := hr.bounds
      obtain ⟨a1, a2, a3, a4, a5⟩ := il hl (fun v hv => hs v (Or.inl hv)) (inside l.lo r.hi marks)
        fun b hb h1 h2 => mem_inside.2 ⟨hk b hb h1 (by omega), h1, by omega⟩
      obtain ⟨b1, b2, b3, b4, b5⟩ := ir hr (fun v hv => hs v (Or.inr hv)) (inside l.lo r.hi marks)
        fun b hb h1 h2 => mem_inside.2 ⟨hk b hb (by omega) h2, by omega, h2⟩
      refine ⟨join_fine h a1 b1 (fun v hv => hs v (Or.inl (a2 ▸ hv))) (fun v hv => hs v (Or.inr (b2 ▸ hv))) (by rw [a5, b4]; exact lt), ?_, ?_,
        a4, b5⟩
      · simp only [join_rows, a2, b2]; rfl
      · simp only [join_height, a3, b3]; rfl

end O1

end DynLIS.CubeOuter
