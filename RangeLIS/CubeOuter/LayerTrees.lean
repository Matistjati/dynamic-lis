module

public import RangeLIS.CubeOuter.LayerScene

/-!
# One layer of pivots: the calls of the row trees

`TreeGood` applied to the two matrices of a layer, once for all operations. `first_tree`: build and repair of a tree over row values, with the
pivots as columns. `second_tree`: the same for the tree over the pivots, with all values the window ever had as columns; its reader computes the
weight of a pivot at every reading (`secondE_ok`), so its price contains the price of a weight. `W` in `Weigh` are the weights; the matrix depends
on them only at the numbers of the pivots.

`score_pts`: a rectangle inside the window sees the points of the window only, so the stored parts, which know only these, speak about the block.
`LayerInv` is the invariant of a layer.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O3

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps CubeBlock

variable {σ τ : Type} {n κ : ℕ} {l r : ℤ} {w : Win} {V : Finset ℤ} {D : ℤ → ℤ} {X Z : Grid} {ps : List Point} {base news : List ℤ}
  {d : ℤ → Steps ℤ} {p q : Point} {t : ℕ} {O : LegOps σ} {E : TreeOps τ} {einv : (ℤ → ℤ → Option ℤ) → List ℤ → τ → Prop} {PL PT : Price}
  {f : Front σ τ} {W : ℕ → ℤ}

/-! ### The points of the window -/

theorem mem_pts {z : Point} : z ∈ w.pts X l r ↔ z ∈ X ∧ l < z.1 ∧ z.1 ≤ r ∧ w.Holds z.2 := by
  simp [Win.pts, and_assoc]

theorem pts_pts : w.pts (w.pts X l r) l r = w.pts X l r := by simp [Win.pts, List.filter_filter]

theorem sorted_pts (h : Sorted X) : Sorted (w.pts X l r) := h.filter _

theorem score_pts (h1 : l ≤ p.1) (h2 : ∀ a ∈ w.a, a ≤ p.2) (h3 : q.1 ≤ r) (h4 : ∀ b ∈ w.b, q.2 ≤ b) :
    score (w.pts X l r) p q = score X p q := by
  unfold score Win.pts
  rw [List.filter_filter]
  congr 3
  apply List.filter_congr
  intro z _
  simp only [WaveLIS.interior, Bool.and_eq_left_iff_imp, decide_eq_true_eq, Bool.and_eq_true]
  rintro ⟨a, b, c, e⟩
  exact ⟨⟨by omega, by omega⟩, fun x hx => (h2 x hx).trans_lt b, fun x hx => e.trans (h4 x hx)⟩

theorem entry_pts {i : ℤ} (h2 : ∀ a ∈ w.a, a ≤ i) (h3 : q.1 ≤ r) (h4 : ∀ b ∈ w.b, q.2 ≤ b) :
    entry D (w.pts X l r) l i q = entry D X l i q := by
  unfold entry
  rw [score_pts (p := (l, i)) le_rfl h2 h3 h4]

theorem isBest_pts {g : ℤ} (h3 : q.1 ≤ r) (h4 : ∀ b ∈ w.b, q.2 ≤ b) : IsBest w.a D (w.pts X l r) l q g ↔ IsBest w.a D X l q g := by
  unfold IsBest Winner
  constructor
  · rintro ⟨i, ⟨⟨a, b⟩, c⟩, e⟩
    refine ⟨i, ⟨⟨a, b⟩, fun i' a' b' => ?_⟩, by rw [← e, entry_pts a h3 h4]⟩
    have := c i' a' b'
    rwa [entry_pts a h3 h4, entry_pts a' h3 h4] at this
  · rintro ⟨i, ⟨⟨a, b⟩, c⟩, e⟩
    refine ⟨i, ⟨⟨a, b⟩, fun i' a' b' => ?_⟩, by rw [← e, entry_pts a h3 h4]⟩
    rw [entry_pts a h3 h4, entry_pts a' h3 h4]
    exact c i' a' b'

theorem ends_best {a : Option ℤ} {g : Found} (h : Ends a V D Z l q g) : IsBest a D Z l q g.value := ⟨_, h.1, h.2.2.1⟩

/-! ### Weights, and the second matrix -/

/-- `W` are the weights of the pivots. -/
def Weigh (w : Win) (D : ℤ → ℤ) (Z : Grid) (l : ℤ) (ps : List Point) (W : ℕ → ℤ) : Prop :=
  ∀ (t : ℕ) p, ps[t]? = some p → IsBest w.a D Z l p (W t)

theorem weigh_ex (hE : EndsStmt) (h : Scene n l r w V D Z ps base news) : ∃ W, Weigh w D Z l ps W := by
  have : ∀ t : ℕ, ∃ g : ℤ, ∀ p, ps[t]? = some p → IsBest w.a D Z l p g := by
    intro t
    cases e : ps[t]? with
    | none => exact ⟨0, fun p hp => by cases hp⟩
    | some p =>
      obtain ⟨g, hg⟩ := hE w.a V D Z l p h.prof h.sorted fun x hx => ((h.piv p (List.mem_of_getElem? e)).2.1.1 x hx).le
      exact ⟨g.value, fun p' hp' => by cases hp'; exact ends_best hg⟩
  choose W hW using this
  exact ⟨W, hW⟩

/-- Price of an entry of `t2`. -/
def cS (PL PT : Price) (n κ : ℕ) : ℕ := cW PL PT n κ + PL.unit n 0 + 1

theorem secondE_ok (hT : TreeGood E einv PT) (hR : RowsStmt) (h : Scene n l r w V D Z ps base news)
    (hf : Sees O einv PL n l r w D Z ps base news f) (hd : Reads D d κ) (hW : Weigh w D Z l ps W) {v : ℤ} (hv : v ∈ nums ps.length) {j : ℤ}
    (hj : ∀ b ∈ w.b, j ≤ b) :
    (secondE O E d f v j).val = secondM W Z r w ps v j ∧ (secondE O E d f v j).cost ≤ cS PL PT n κ := by
  obtain ⟨t, ht, rfl⟩ := mem_nums.1 hv
  have e := List.getElem?_eq_getElem ht
  have hp := h.piv _ (List.getElem_mem ht)
  rw [secondM_at e, clamp_eq hj]
  simp only [secondE, Int.toNat_natCast, at_arr hf.arr, e, val_bind, cost_bind, cost_tick, cS]
  split_ifs with k
  · obtain ⟨a, b⟩ := (hf.legs t _ e).2 j k ⟨fun x hx => (hp.2.1.1 x hx).le, hj⟩
    obtain ⟨c, c'⟩ := weight_ok hT hR h hf hd e
    simp only [val_bind, cost_bind, val_pure, cost_pure, a, S5.isBest_unique (ends_best c) (hW t _ e)]
    exact ⟨trivial, by omega⟩
  · simp only [val_pure, cost_pure]; exact ⟨trivial, by omega⟩

/-! ### Build and repair -/

/-- What `TreeGood` gives for one matrix `m`: build, and repair of a tree that was right for another matrix. -/
def Makes (E : TreeOps τ) (einv : (ℤ → ℤ → Option ℤ) → List ℤ → τ → Prop) (m : ℤ → ℤ → Option ℤ) (rows : List ℤ) (cs : List (Array ℤ)) (e : Entry)
    (c : ℕ) : Prop :=
  (einv m rows (E.build e cs rows).val ∧ (E.build e cs rows).cost ≤ c * (rows.length + 1)) ∧
  ∀ m₀ t marks, einv m₀ rows t → Marked m₀ m rows marks → marks.Pairwise (· ≤ ·) →
    einv m rows (E.repair e cs marks t).val ∧ (E.repair e cs marks t).cost ≤ c * (marks.length + 1)

theorem nums_lt (k : ℕ) : (nums k).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp fun h => by exact_mod_cast h

theorem nums_length (k : ℕ) : (nums k).length = k := by simp

/-- Price of one node of `t1` or `n1`. -/
def c1 (PL PT : Price) (n κ : ℕ) : ℕ := PT.unit (2 * n + 1) (cF PL n κ)

theorem first_tree (hT : TreeGood E einv PT) (h : Scene n l r w V D Z ps base news) {g : σ} {A : Array Point}
    (hg : LegReads O PL n l r g w Z ps) (hA : A = ps.toArray) (hd : Reads D d κ) {rows : List ℤ} (hr : rows.Pairwise (· < ·))
    (hv : ∀ v ∈ rows, v ∈ V) {numA : Array ℤ} (hn : numA.toList = nums ps.length) :
    Makes E einv (firstM D Z l ps) rows [numA] (firstE O d g A) (c1 PL PT n κ) := by
  have hc : colsOf [numA] = {t : ℤ | 0 ≤ t ∧ t < ps.length} := by
    ext v
    simp only [colsOf, List.mem_singleton, exists_eq_left, hn, Set.mem_ofPred_eq, mem_nums]
    constructor
    · rintro ⟨t, ht, rfl⟩; omega
    · rintro ⟨a, b⟩; exact ⟨v.toNat, by omega, by omega⟩
  have sz := h.size
  refine (hT.2 (2 * n + 1) (cF PL n κ) (firstM D Z l ps) rows (fit_length hr fun v m => (h.held v (hv v m)).2)).1 [numA] _ ?_ ?_ (by simp) ?_
  · rw [hc]; exact firstStairStmt rows D Z l ps h.sorted h.stairs hr fun p hp => (h.piv p hp).2.2.1
  · rw [hc]
    rintro v m j ⟨a, b⟩
    exact firstE_ok hg hA (fun p hp => (h.piv p hp).2.1) hd (h.held v (hv v m)).1 a b
  · intro a ha
    rw [List.mem_singleton] at ha
    subst ha
    refine ⟨hn ▸ nums_lt _, ?_⟩
    rw [← Array.length_toList, hn, nums_length]; omega

/-- Price of one node of `t2`. -/
def c2 (PL PT : Price) (n κ : ℕ) : ℕ := PT.unit (2 * n + 1) (cS PL PT n κ)

theorem second_tree (hT : TreeGood E einv PT) (hR : RowsStmt) (h : Scene n l r w V D Z ps base news)
    (hf : Sees O einv PL n l r w D Z ps base news f) (hd : Reads D d κ) (hW : Weigh w D Z l ps W) {bA nA : Array ℤ} (hb : bA.toList = base)
    (hn : nA.toList = news) :
    Makes E einv (secondM W Z r w ps) (nums ps.length) [bA, nA] (secondE O E d f) (c2 PL PT n κ) := by
  have hc : colsOf [bA, nA] = {v | v ∈ V ∧ w.Holds v} := by
    ext v
    simp only [colsOf, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, hb, hn, Set.mem_ofPred_eq, ← h.mem v]
    exact ⟨fun a => ⟨a, (h.held v a).1⟩, fun a => a.1⟩
  have sz := h.size
  refine (hT.2 (2 * n + 1) (cS PL PT n κ) (secondM W Z r w ps) (nums ps.length) (by rw [nums_length]; omega)).1 [bA, nA] _ ?_ ?_ (by simp) ?_
  · rw [hc, ← nums_spec]; exact secondStairStmt V W Z l r w ps h.sorted h.stairs h.piv h.rows
  · rw [hc]
    rintro v m j ⟨-, b⟩
    exact secondE_ok hT hR h hf hd hW m b.2
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨hb ▸ h.incB, by rw [← Array.length_toList, hb]; exact h.baseLen⟩
    · exact ⟨hn ▸ h.incN, by rw [← Array.length_toList, hn]; exact h.newsLen⟩

/-! ### The invariant of a layer -/

structure LayerInv (O : LegOps σ) (linv : σ → Win → Grid → List Point → ℕ → Prop) (einv : (ℤ → ℤ → Option ℤ) → List ℤ → τ → Prop) (PL : Price)
    (n : ℕ) (l r : ℤ) (s : Layer σ τ) (S : Sit) : Prop where
  sorted : Sorted S.X
  scene : Scene n l r S.w S.V S.D (S.w.pts S.X l r) S.ps s.base.toList s.news
  newA : s.newA.toList = s.news
  nums : s.nums = O3.nums S.ps.length
  numA : s.numA.toList = O3.nums S.ps.length
  age : s.news.length ≤ S.age
  legs : ∃ a ≤ S.age, linv s.front.legs S.w (S.w.pts S.X l r) S.ps a
  sees : Sees O einv PL n l r S.w S.D (S.w.pts S.X l r) S.ps s.base.toList s.news s.front
  second : ∃ W, Weigh S.w S.D (S.w.pts S.X l r) l S.ps W ∧ einv (secondM W (S.w.pts S.X l r) r S.w S.ps) (O3.nums S.ps.length) s.t2

end DynLIS.CubeOuter.O3
