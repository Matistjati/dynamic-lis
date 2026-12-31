import RangeLIS.PaperText.CTimeTab

/-! # Time, 2: a tree and its companion (§"Changing the copy", "The new row")

"Each of these trees gets a small companion, a second switch tree for the rows that were added since the build." `Duo` is both together, with the list of the
added rows. `askD`: "A search asks both and takes the better result, and the least or the greatest row if they are equally good." `askD_spec`: so the two
trees answer as one tree with all rows. `repairD`: "A tree and its companion are always repaired together, … with the same seams, each at its own rows." -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {ι : Type} [Inhabited ι] [DecidableEq ι]

/-- The table with only the rows `R`. -/
def Tab.on (A : Tab ι) (R : Finset ι) : Tab ι := { A with Rs := R }

theorem Tab.Ok.on {A : Tab ι} (h : A.Ok) {R : Finset ι} (hR : R ⊆ A.Rs) : (A.on R).Ok :=
  ⟨fun x hx y hy => h.inj x (hR hx) y (hR hy), fun x hx y hy => h.mono x (hR hx) y (hR hy), fun x hx y hy => h.cross x (hR hx) y (hR hy)⟩

theorem Rows.size_eq {A : Tab ι} {R : Array ι} {J : Array ℕ} (h : Rows A R J) : R.size = #A.Rs := by
  have : A.Rs = (range R.size).image fun i => R[i]! := by
    ext x; rw [h.set, mem_image]; simp only [mem_range]
  rw [this, card_image_of_injOn, card_range]
  intro i hi j hj e
  have hi := mem_range.1 hi; have hj := mem_range.1 hj
  dsimp only at e
  rcases lt_trichotomy i j with h1 | h1 | h1
  · have := h.sorted i j h1 hj; rw [e] at this; exact absurd this (lt_irrefl _)
  · exact h1
  · have := h.sorted j i h1 hi; rw [e] at this; exact absurd this (lt_irrefl _)

/-- `ev x j` computes the value of the row `x`. -/
def EvE (A : Tab ι) (ev : ι → ℕ → Steps ℤ) (τ : ℕ) : Prop := ∀ x ∈ A.Rs, ∀ j < A.N, A.jo x ≤ j → (ev x j).val = A.v x j ∧ (ev x j).cost ≤ τ

variable {A : Tab ι} {ev : ι → ℕ → Steps ℤ} {τ lam : ℕ} {R1 : Finset ι}

theorem EvE.ok (h : EvE A ev τ) {R : Array ι} {J : Array ℕ} {R0 : Finset ι} (h0 : R0 ⊆ A.Rs) (hr : Rows (A.on R0) R J) : EvOk (A.on R0) R (fun i j => ev R[i]! j) τ :=
  fun _ hi j hj hf => h _ (h0 (hr.mem hi)) j hj hf

/-! ## The better of two results -/

/-- `x` comes first: it is the lower one (`st = true`) or the higher one. -/
def before (κ : ι → ℕ) (st : Bool) (x y : ι) : Bool := if st then decide (κ x ≤ κ y) else decide (κ y ≤ κ x)

theorem before_iff {κ : ι → ℕ} {st : Bool} {x y : ι} : before κ st x y = true ↔ if st then κ x ≤ κ y else κ y ≤ κ x := by cases st <;> simp [before]

/-- "takes the better result, and the least or the greatest row if they are equally good". -/
def better (κ : ι → ℕ) (st : Bool) : Option (ℤ × ι) → Option (ℤ × ι) → Option (ℤ × ι)
  | none, y => y
  | some x, none => some x
  | some x, some y => if x.1 < y.1 then some y else if y.1 < x.1 then some x else
      if before κ st x.2 y.2 then some x else some y

theorem mem_best {R : Finset ι} {j : ℕ} {x : ι} : (A.on R).Best j x ↔ (x ∈ R ∧ A.jo x ≤ j) ∧ ∀ y, y ∈ R → A.jo y ≤ j → A.v y j ≤ A.v x j := by
  unfold Tab.Best BestIn; simp only [mem_filter, and_imp]; exact Iff.rfl

/-- **Two trees answer as one**: the better one of the results for the rows `R1` and for the rows `R2` is the result for all of them. -/
theorem better_spec {R2 R : Finset ι} (hR : ∀ x, x ∈ R ↔ x ∈ R1 ∨ x ∈ R2) {st : Bool} {j : ℕ} {a b : Option (ℤ × ι)} (ha : IsAns (A.on R1) st j a)
    (hb : IsAns (A.on R2) st j b) : IsAns (A.on R) st j (better A.κ st a b) := by
  have tr : ∀ {x y z : ι}, (if st then A.κ x ≤ A.κ y else A.κ y ≤ A.κ x) → (if st then A.κ y ≤ A.κ z else A.κ z ≤ A.κ y) → if st then A.κ x ≤ A.κ z else A.κ z ≤ A.κ x := by
    intro x y z h1 h2; cases st
    · simp only [Bool.false_eq_true, ite_false] at *; omega
    · simp only [ite_true] at *; omega
  have tot : ∀ x y : ι, ¬ (if st then A.κ x ≤ A.κ y else A.κ y ≤ A.κ x) → if st then A.κ y ≤ A.κ x else A.κ x ≤ A.κ y := by
    intro x y h; cases st
    · simp only [Bool.false_eq_true, ite_false] at *; omega
    · simp only [ite_true] at *; omega
  rcases a with _ | ⟨v, x⟩ <;> rcases b with _ | ⟨w, y⟩
  · intro z hz
    rcases (hR z).1 hz with h | h
    · exact ha z h
    · exact hb z h
  · obtain ⟨b1, b2, b3⟩ := hb
    have e : ∀ z, (A.on R).Best j z ↔ (A.on R2).Best j z := fun z => by
      rw [mem_best, mem_best]
      exact ⟨fun h => ⟨⟨((hR z).1 h.1.1).resolve_left fun h' => ha z h' h.1.2, h.1.2⟩, fun u hu => h.2 u ((hR u).2 (Or.inr hu))⟩,
        fun h => ⟨⟨(hR z).2 (Or.inr h.1.1), h.1.2⟩, fun u hu hj => h.2 u (((hR u).1 hu).resolve_left fun h' => ha u h' hj) hj⟩⟩
    exact ⟨(e y).2 b1, b2, fun z hz => b3 z ((e z).1 hz)⟩
  · obtain ⟨b1, b2, b3⟩ := ha
    have e : ∀ z, (A.on R).Best j z ↔ (A.on R1).Best j z := fun z => by
      rw [mem_best, mem_best]
      exact ⟨fun h => ⟨⟨((hR z).1 h.1.1).resolve_right fun h' => hb z h' h.1.2, h.1.2⟩, fun u hu => h.2 u ((hR u).2 (Or.inl hu))⟩,
        fun h => ⟨⟨(hR z).2 (Or.inl h.1.1), h.1.2⟩, fun u hu hj => h.2 u (((hR u).1 hu).resolve_right fun h' => hb u h' hj) hj⟩⟩
    exact ⟨(e x).2 b1, b2, fun z hz => b3 z ((e z).1 hz)⟩
  · obtain ⟨a1, a2, a3⟩ := ha; obtain ⟨b1, b2, b3⟩ := hb
    change v = A.v x j at a2; change w = A.v y j at b2
    change ∀ z, (A.on R1).Best j z → if st then A.κ x ≤ A.κ z else A.κ z ≤ A.κ x at a3
    change ∀ z, (A.on R2).Best j z → if st then A.κ y ≤ A.κ z else A.κ z ≤ A.κ y at b3
    have a1' := mem_best.1 a1; have b1' := mem_best.1 b1
    have up1 : A.v y j ≤ A.v x j → (A.on R).Best j x := fun h => mem_best.2 ⟨⟨(hR x).2 (Or.inl a1'.1.1), a1'.1.2⟩, fun u hu hj => by
      rcases (hR u).1 hu with h1 | h1
      · exact a1'.2 u h1 hj
      · exact (b1'.2 u h1 hj).trans h⟩
    have up2 : A.v x j ≤ A.v y j → (A.on R).Best j y := fun h => mem_best.2 ⟨⟨(hR y).2 (Or.inr b1'.1.1), b1'.1.2⟩, fun u hu hj => by
      rcases (hR u).1 hu with h1 | h1
      · exact (a1'.2 u h1 hj).trans h
      · exact b1'.2 u h1 hj⟩
    have down : ∀ z, (A.on R).Best j z → (A.on R1).Best j z ∨ (A.on R2).Best j z := fun z hz => by
      have hz' := mem_best.1 hz
      rcases (hR z).1 hz'.1.1 with h | h
      · exact Or.inl (mem_best.2 ⟨⟨h, hz'.1.2⟩, fun u hu hj => hz'.2 u ((hR u).2 (Or.inl hu)) hj⟩)
      · exact Or.inr (mem_best.2 ⟨⟨h, hz'.1.2⟩, fun u hu hj => hz'.2 u ((hR u).2 (Or.inr hu)) hj⟩)
    have val : ∀ z, (A.on R).Best j z → A.v x j ≤ A.v z j ∧ A.v y j ≤ A.v z j := fun z hz => by
      have hz' := mem_best.1 hz
      exact ⟨hz'.2 x ((hR x).2 (Or.inl a1'.1.1)) a1'.1.2, hz'.2 y ((hR y).2 (Or.inr b1'.1.1)) b1'.1.2⟩
    unfold better; dsimp only
    split_ifs with c1 c2 c3
    · refine ⟨up2 (by omega), b2, fun z hz => (down z hz).elim (fun h => ?_) (b3 z)⟩
      have h1 := (mem_best.1 h).1; have := a1'.2 z h1.1 h1.2; have := (val z hz).2; omega
    · refine ⟨up1 (by omega), a2, fun z hz => (down z hz).elim (a3 z) fun h => ?_⟩
      have h1 := (mem_best.1 h).1; have := b1'.2 z h1.1 h1.2; have := (val z hz).1; omega
    · exact ⟨up1 (by omega), a2, fun z hz => (down z hz).elim (a3 z) fun h => tr (before_iff.1 c3) (b3 z h)⟩
    · exact ⟨up2 (by omega), b2, fun z hz => (down z hz).elim (fun h => tr (tot _ _ (mt before_iff.2 c3)) (a3 z h)) (b3 z)⟩

/-! ## A tree with its companion -/

/-- The large tree, the companion, and the rows of the companion in increasing order. -/
structure Duo (ι : Type) where
  big : Tr ι
  small : Tr ι
  extra : List ι

/-- **The invariant** for a tree with its companion: `R1` are the rows at the build, and together the two trees have all rows of the table. -/
structure IsDuo (A : Tab ι) (R1 : Finset ι) (lam : ℕ) (D : Duo ι) : Prop where
  big : IsTr (A.on R1) lam D.big
  small : IsTr (A.on D.extra.toFinset) lam D.small
  sorted : D.extra.Pairwise fun x y => A.κ x < A.κ y
  union : ∀ x, x ∈ A.Rs ↔ x ∈ R1 ∨ x ∈ D.extra
  /-- the companion has only the rows "that were added since the build" -/
  disj : ∀ x ∈ D.extra, x ∉ R1

theorem IsDuo.sub1 {D : Duo ι} (h : IsDuo A R1 lam D) : R1 ⊆ A.Rs := fun x hx => (h.union x).2 (Or.inl hx)
theorem IsDuo.sub2 {D : Duo ι} (h : IsDuo A R1 lam D) : D.extra.toFinset ⊆ A.Rs := fun x hx => (h.union x).2 (Or.inr (List.mem_toFinset.1 hx))

/-- The search in both trees. -/
def askD (κ : ι → ℕ) (ev : ι → ℕ → Steps ℤ) (st : Bool) (D : Duo ι) (j : ℕ) : Steps (Option (ℤ × ι)) := do
  tick
  let a ← askT (fun i j => ev D.big.R[i]! j) st D.big j
  let b ← askT (fun i j => ev D.small.R[i]! j) st D.small j
  return better κ st (rowOf D.big.R a) (rowOf D.small.R b)

/-- "A search asks both and takes the better result": it is the result for all rows. -/
theorem askD_spec {D : Duo ι} (h : IsDuo A R1 lam D) (ok : A.Ok) (hev : EvE A ev τ) (hl : 1 ≤ lam) {j : ℕ} (hj : j < A.N) (st : Bool) :
    IsAns A st j (askD A.κ ev st D j).val ∧ (askD A.κ ev st D j).cost ≤ 9 * (lam + τ) := by
  obtain ⟨a1, -, a3⟩ := askT_spec h.big (ok.on h.sub1) (hev.ok h.sub1 h.big.rows) hl hj st
  obtain ⟨b1, -, b3⟩ := askT_spec h.small (ok.on h.sub2) (hev.ok h.sub2 h.small.rows) hl hj st
  refine ⟨?_, by simp only [askD, cost_bind, cost_tick, cost_pure]; omega⟩
  exact better_spec (A := A) (R := A.Rs) (fun x => (h.union x).trans (by rw [List.mem_toFinset])) a1 b1

/-- "A tree and its companion are always repaired together, … with the same seams, each at its own rows." -/
def repairD (κ : ι → ℕ) (N : ℕ) (ev : ι → ℕ → Steps ℤ) (D : Duo ι) (cuts : List ℕ) : Steps (Duo ι) := do
  let a ← repairT κ N (fun i j => ev D.big.R[i]! j) D.big cuts
  let b ← repairT κ N (fun i j => ev D.small.R[i]! j) D.small cuts
  return ⟨a, b, D.extra⟩

theorem repairD_spec {D : Duo ι} {v' : ι → ℕ → ℤ} (h : IsDuo A R1 lam D) (ok : A.Ok) (ok' : (A.upd v').Ok) (hev : EvE (A.upd v') ev τ) (hl : 1 ≤ lam)
    (h1 : #A.Rs ≤ 2 ^ lam) (h2 : A.N ≤ 2 ^ lam) {cuts : List ℕ}
    (hc : ∀ x ∈ A.Rs, ∀ y ∈ A.Rs, A.κ x < A.κ y → ∀ j < A.N, A.jo y ≤ j → v' y j - v' x j ≠ A.v y j - A.v x j → ∃ c ∈ cuts, A.κ x < c ∧ c ≤ A.κ y) :
    IsDuo (A.upd v') R1 lam (repairD A.κ A.N ev D cuts).val ∧ (repairD A.κ A.N ev D cuts).cost ≤ cuts.length * (100 * (lam ^ 2 * (lam + τ))) + 4 := by
  have s1 : D.big.R.size ≤ 2 ^ lam := by rw [h.big.rows.size_eq]; exact (card_le_card h.sub1).trans h1
  have s2 : D.small.R.size ≤ 2 ^ lam := by rw [h.small.rows.size_eq]; exact (card_le_card h.sub2).trans h1
  have r1 : Rows ((A.upd v').on R1) D.big.R D.big.J := ⟨h.big.rows.sorted, h.big.rows.set, h.big.rows.J⟩
  have r2 : Rows ((A.upd v').on D.extra.toFinset) D.small.R D.small.J := ⟨h.small.rows.sorted, h.small.rows.set, h.small.rows.J⟩
  obtain ⟨-, a2, a3⟩ := repairT_spec (v' := v') h.big (ok.on h.sub1) (ok'.on h.sub1) (hev.ok h.sub1 r1) hl s1 h2 (cuts := cuts)
    fun x hx y hy => hc x (h.sub1 hx) y (h.sub1 hy)
  obtain ⟨-, b2, b3⟩ := repairT_spec (v' := v') h.small (ok.on h.sub2) (ok'.on h.sub2) (hev.ok h.sub2 r2) hl s2 h2 (cuts := cuts)
    fun x hx y hy => hc x (h.sub2 hx) y (h.sub2 hy)
  refine ⟨⟨a2, b2, h.sorted, h.union, h.disj⟩, ?_⟩
  have e : cuts.length * (100 * (lam ^ 2 * (lam + τ))) = cuts.length * (50 * (lam ^ 2 * (lam + τ))) + cuts.length * (50 * (lam ^ 2 * (lam + τ))) := by ring
  change (repairT A.κ A.N _ D.big cuts).cost ≤ _ at a3
  change (repairT A.κ A.N _ D.small cuts).cost ≤ _ at b3
  simp only [repairD, cost_bind, cost_pure, add_zero]; omega

end RangeLIS.PaperText.Cube
