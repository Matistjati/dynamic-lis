module

public import RangeLIS.BelowHalf.SizeIndex
public import RangeLIS.CubeBlock.SizeStores

/-!
# The numbers of the kernels of a strip

`K6.Held B A S`: all numbers of the strip `S` are at most `B`, and the sums in its stores at most `A`. **For any cuts and points**:

* `build_held`: for a new strip, `A` is four times the number of its points.
* `toggle_held`: one point raises `A` by at most `4 B + 4`: a kernel moves at most one cell for each row of the grid, and a move is two additions of 1 or -1.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K6

open DynLIS.CubeOuter RangeLIS RangeLIS.Steps WaveLIS DirectLIS

variable {A B : ℤ}

/-- All numbers of a strip are at most `B`, and all sums at most `A`. -/
def Held (B A : ℤ) (S : Strip CellSum) : Prop := Nums.strip B A S ∧ Nums.Wide B S.n

theorem Held.mono {B' A' : ℤ} (hB : B ≤ B') (hA : A ≤ A') {S : Strip CellSum} (h : Held B A S) : Held B' A' S := ⟨Nums.strip_mono hB hA h.1, h.2.mono hB⟩

/-! ### Moves -/

theorem rows_length (f : ℤ → ℤ → Run ℤ) (c d : ℤ) : ∀ (k : ℕ) (a b : ℤ), (b - a).toNat ≤ k → (rowsIn f c d a b).val.length ≤ (b - a).toNat := by
  intro k
  induction k with
  | zero => intro a b h; rw [rowsIn]; simp [show ¬ a < b by omega]
  | succ k ih =>
    intro a b h
    rw [rowsIn]
    simp only [val_bind]
    split
    · simp only [val_bind, val_ite]
      split
      · simp
      split
      · simp only [val_pure, List.length_singleton]; omega
      · simp only [val_bind, val_appendL, List.length_append]
        have := ih a ((a + b) / 2) (by omega)
        have := ih ((a + b) / 2) b (by omega)
        omega
    · simp

theorem shift_cells {n : ℕ} : ∀ (l : Moves) (A : ℤ) (w : CellSum), 0 ≤ A → Nums.cellSum B A w → Nums.cellSum B (A + 2 * l.length) (shift domOps l w).val
  | [], A, w, _, h => by simpa [shift] using h
  | m :: l, A, w, hA, h => by
    have a := Nums.add_cells hA h m.1 m.2.1 (-1)
    have b := Nums.add_cells (by positivity) a m.1 m.2.2 1
    have c := shift_cells (n := n) l _ _ (by positivity) b
    have e : A + |(-1 : ℤ)| + |(1 : ℤ)| + 2 * (l.length : ℤ) = A + 2 * ((m :: l).length : ℤ) := by simp only [abs_neg, abs_one, List.length_cons]; push_cast; ring
    rw [e] at c
    exact c

/-- One kernel is changed in a box of rows. -/
theorem patch_cells (old new : ℤ → ℤ → Run ℤ) (r₀ r₁ s₀ s₁ : ℤ) {w : CellSum} (hA : 0 ≤ A) (h : Nums.cellSum B A w) :
    Nums.cellSum B (A + 2 * (r₁ + 2 - r₀).toNat) (patch domOps old new r₀ r₁ s₀ s₁ w).val.1 := by
  simp only [patch, val_bind, val_pure, val_filterL, val_traverseL]
  refine Nums.cellSum_mono le_rfl ?_ (shift_cells (n := 0) _ _ _ hA h)
  have a := rows_length old (s₀ - 1) (s₁ + 1) _ (r₀ - 1) (r₁ + 1) le_rfl
  have b := List.length_filter_le (fun m : ℤ × ℤ × ℤ => decide (m.2.1 ≠ m.2.2)) ((rowsIn old (s₀ - 1) (s₁ + 1) (r₀ - 1) (r₁ + 1)).val.map fun e => (do
    let x ← strand old (s₀ - 1) (s₁ + 1) e
    let y ← strand (inBox old new r₀ r₁ s₀ s₁) (s₀ - 1) (s₁ + 1) e
    return (e, x, y) : Run (ℤ × ℤ × ℤ)).val)
  rw [List.length_map] at b
  have c : (((r₁ + 1) - (r₀ - 1)).toNat : ℤ) = ((r₁ + 2 - r₀).toNat : ℤ) := by congr 2; ring
  have d := b.trans a
  have : (2 : ℤ) * ((((rowsIn old (s₀ - 1) (s₁ + 1) (r₀ - 1) (r₁ + 1)).val.map fun e => (do
    let x ← strand old (s₀ - 1) (s₁ + 1) e
    let y ← strand (inBox old new r₀ r₁ s₀ s₁) (s₀ - 1) (s₁ + 1) e
    return (e, x, y) : Run (ℤ × ℤ × ℤ)).val).filter fun m => decide (m.2.1 ≠ m.2.2)).length : ℤ) ≤ 2 * (((r₁ + 1) - (r₀ - 1)).toNat : ℤ) := by exact_mod_cast Nat.mul_le_mul_left 2 d
  rw [c] at this
  exact add_le_add_right this A

theorem newKer_cells {n : ℕ} {X Y : ℤ} (hX : |X| ≤ B) (hY : |Y| ≤ B) (z : Point) (leaf : Bool) (d : ℤ) (p q : Eye) {w : CellSum} (L R LT RB : Option CellSum) (hA : 0 ≤ A) (h : Nums.cellSum B A w) :
    Nums.cellSum B (A + (4 * B + 4)) (newKer domOps n X Y z leaf d p q w L R LT RB).val.1 := by
  have a := K3.first_near (fun s => do let x ← p s; return decide (x < z.1)) (-X) Y
  have b := K3.first_near (fun s => do let x ← p s; return decide (z.2 ≤ x + s)) (-X) Y
  have x := abs_le.1 hX
  have y := abs_le.1 hY
  simp only [newKer, val_bind, val_ite]
  split_ifs
  all_goals
    refine Nums.cellSum_mono le_rfl ?_ (patch_cells _ _ _ _ _ _ hA h)
    omega

/-! ### The tree -/

theorem newKers_nums {n : ℕ} {X Y : ℤ} (hX : |X| ≤ B) (hY : |Y| ≤ B) (p q : Eye) (z : Point) (leaf : Bool) (d : ℤ) : ∀ {k : Kers CellSum} (a b : Tree CellSum), 0 ≤ A → Nums.kers B A k →
    Nums.kers B (A + (4 * B + 4)) (newKers domOps n X Y p q z leaf d k a b).val.1
  | ⟨_, _, _, _⟩, _, _, hA, ⟨h1, h2, h3, h4⟩ =>
    ⟨newKer_cells hX hY _ _ _ _ _ _ _ _ _ hA h1, newKer_cells hX hY _ _ _ _ _ _ _ _ _ hA h2, newKer_cells hX hY _ _ _ _ _ _ _ _ _ hA h3, newKer_cells hX hY _ _ _ _ _ _ _ _ _ hA h4⟩

theorem open_nums {n : ℕ} (hn : Nums.Wide B n) : ∀ {t : Tree CellSum}, Nums.kerTree B A t → Nums.kers B A (open' domOps n t).val.1 ∧ Nums.kerTree B A (open' domOps n t).val.2.1 ∧ Nums.kerTree B A (open' domOps n t).val.2.2
  | .nil, _ => ⟨⟨Nums.empty_cells hn, Nums.empty_cells hn, Nums.empty_cells hn, Nums.empty_cells hn⟩, trivial, trivial⟩
  | .node .., h => h

theorem togT_nums {n : ℕ} {X Y : ℤ} (hn : Nums.Wide B n) (hX : |X| ≤ B) (hY : |Y| ≤ B) (p q : Eye) (z : Point) (hA : 0 ≤ A) :
    ∀ (k : ℕ) (l r : ℤ) (t : Tree CellSum), (r - l).toNat ≤ k → Nums.kerTree B A t → Nums.kerTree B (A + (4 * B + 4)) (togT domOps n X Y p q z l r t).val.1 := by
  have hB : 0 ≤ B := (abs_nonneg X).trans hX
  have up : ∀ {t : Tree CellSum}, Nums.kerTree B A t → Nums.kerTree B (A + (4 * B + 4)) t := fun h => Nums.kerTree_mono le_rfl (by omega) h
  intro k
  induction k with
  | zero =>
    intro l r t h ht
    obtain ⟨o1, _, _⟩ := open_nums hn ht
    rw [togT]
    simp only [val_bind, show ¬ l + 1 < r by omega, ↓reduceDIte, val_pure]
    exact ⟨newKers_nums hX hY p q z _ _ _ _ hA o1, trivial, trivial⟩
  | succ k ih =>
    intro l r t h ht
    obtain ⟨o1, o2, o3⟩ := open_nums hn ht
    rw [togT]
    simp only [val_bind]
    split
    · simp only [val_ite]
      split_ifs
      · exact ⟨newKers_nums hX hY p q z _ _ _ _ hA o1, ih _ _ _ (by omega) o2, up o3⟩
      · exact ⟨newKers_nums hX hY p q z _ _ _ _ hA o1, up o2, ih _ _ _ (by omega) o3⟩
    · exact ⟨newKers_nums hX hY p q z _ _ _ _ hA o1, trivial, trivial⟩

/-- **A point comes or goes**, any point. -/
theorem toggle_held {S : Strip CellSum} (hA : 0 ≤ A) (h : Held B A S) (z : Point) : Held B (A + (4 * B + 4)) ((stripOps domOps).toggle S z).val.1 := by
  obtain ⟨n, X, Y, p, q, t⟩ := S
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hn⟩ := h
  exact ⟨⟨h1, h2, h3, h4, h5, togT_nums hn h2 h3 p q z hA _ _ _ _ le_rfl h6⟩, hn⟩

/-! ### Build -/

theorem kerB_cells {n : ℕ} (hn : Nums.Wide B n) (b : ℕ) (X Y : ℤ) (p q : Eye) {Z : List Point} {m : ℕ} (hm : Z.length ≤ m) : Nums.cellSum B (4 * m) (kerB domOps n b X Y p q Z).val := by
  obtain ⟨k, h1, h2⟩ := kerB_adds n b X Y p q Z
  exact Nums.cellSum_mono le_rfl (by exact_mod_cast h1.trans (Nat.mul_le_mul_left 4 hm)) (Nums.cells_of hn h2)

theorem buildT_nums {n : ℕ} (hn : Nums.Wide B n) (b : ℕ) (X Y : ℤ) (p q : Eye) {m : ℕ} : ∀ (k : ℕ) (l r : ℤ) (Z : List Point), (r - l).toNat ≤ k → Z.length ≤ m → Nums.kerTree B (4 * m) (buildT domOps n b X Y p q l r Z).val := by
  intro k
  induction k with
  | zero =>
    intro l r Z h hZ
    rw [buildT]
    simp only [val_bind, val_ite, show ¬ l + 1 < r by omega, ↓reduceDIte, val_pure]
    split_ifs
    · trivial
    · exact ⟨⟨kerB_cells hn b X Y _ _ hZ, kerB_cells hn b X Y _ _ hZ, kerB_cells hn b X Y _ _ hZ, kerB_cells hn b X Y _ _ hZ⟩, trivial, trivial⟩
  | succ k ih =>
    intro l r Z h hZ
    rw [buildT]
    simp only [val_bind, val_ite]
    split_ifs
    · trivial
    · exact ⟨⟨kerB_cells hn b X Y _ _ hZ, kerB_cells hn b X Y _ _ hZ, kerB_cells hn b X Y _ _ hZ, kerB_cells hn b X Y _ _ hZ⟩,
        ih _ _ _ (by omega) ((List.length_filter_le _ _).trans hZ), ih _ _ _ (by omega) ((List.length_filter_le _ _).trans hZ)⟩
    · exact ⟨⟨kerB_cells hn b X Y _ _ hZ, kerB_cells hn b X Y _ _ hZ, kerB_cells hn b X Y _ _ hZ, kerB_cells hn b X Y _ _ hZ⟩, trivial, trivial⟩

/-- **A new strip**, for any points. -/
theorem build_held {n : ℕ} {X Y : ℤ} {p q : Eye} (h1 : (n : ℤ) ≤ B) (hn : Nums.Wide B n) (hX : |X| ≤ B) (hY : |Y| ≤ B) (hp : Nums.eye B p) (hq : Nums.eye B q) {Z : List Point} {m : ℕ} (hm : Z.length ≤ m) :
    Held B (4 * m) ((stripOps domOps).build n X Y p q Z).val.1 :=
  ⟨⟨h1, hX, hY, hp, hq, buildT_nums hn _ X Y p q _ _ _ _ le_rfl hm⟩, hn⟩

end DynLIS.CubeBlock.K6
