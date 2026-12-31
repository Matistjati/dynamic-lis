module

public import RangeLIS.CubeOuter.ShortDefs
public import RangeLIS.CubeOuter.ShortMarks
public import RangeLIS.CubeBlock.StoreUnit

/-!
# One short window: only the points of the window matter, and what the row trees give

* `pts_pts`, `score_pts`, `grew_pts`, `bands_pts`: the points `w.pts X` of the window are enough for scores between a threshold and a column of
  the window, for a changed point of the window, and for the bands.
* `Scene`: what all operations know about the values, the arrays, the profile and the reader of the transfer.
* `scene_tree`: `TreeGood` applied to the matrix of a scene: build, repair and questions, each with its cost in the unit `treeUnit = PT.unit (2 n
  + 1) (κ + c + 1)`, where `c` is the cost of one score.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps CubeBlock

namespace O4

variable {σ τ : Type} {l r i j : ℤ} {w : Win} {X Y lo hi : Grid} {z : Point} {V : Finset ℤ} {D : ℤ → ℤ}

/-! ### The points of the window -/

theorem mem_pts : z ∈ w.pts X l r ↔ z ∈ X ∧ (l < z.1 ∧ z.1 ≤ r) ∧ w.Holds z.2 := by simp [Win.pts, and_assoc]

theorem pts_pts : w.pts (w.pts X l r) l r = w.pts X l r := by
  unfold Win.pts
  rw [List.filter_filter]
  exact List.filter_congr fun z _ => by simp

theorem pts_sorted (h : Sorted X) : Sorted (w.pts X l r) := h.sublist List.filter_sublist

theorem score_pts (h : w.Covers i j) : score (w.pts X l r) (l, i) (r, j) = score X (l, i) (r, j) := by
  unfold score Win.pts
  rw [List.filter_filter]
  congr 3
  refine List.filter_congr fun z _ => ?_
  simp only [WaveLIS.interior, Bool.and_eq_left_iff_imp, decide_eq_true_eq]
  rintro ⟨a, b, c, d⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨by omega, by omega⟩, fun x hx => lt_of_le_of_lt (h.1 x hx) (by omega), fun x hx => le_trans (by omega) (h.2 x hx)⟩

theorem entry_pts (h : w.Covers i j) : entry D (w.pts X l r) l i (r, j) = entry D X l i (r, j) := by unfold entry; rw [score_pts h]

theorem grew_pts (h : Grew lo hi z l r) (hz : w.Holds z.2) : Grew (w.pts lo l r) (w.pts hi l r) z l r :=
  ⟨pts_sorted h.sorted, mem_pts.2 ⟨h.mem, ⟨h.left, h.right⟩, hz⟩, by rw [h.eq]; unfold Win.pts; rw [List.erase_filter], h.left, h.right⟩

theorem bands_pts {bs : List Band} (h : IsBands w (w.pts lo l r) (w.pts hi l r) l r bs) : IsBands w lo hi l r bs := by
  refine ⟨fun i j ij c => by rw [← h.1 i j ij c, score_pts c, score_pts c], h.2.1, fun b hb => ⟨(h.2.2 b hb).1, fun c hc => ?_⟩⟩
  refine ((h.2.2 b hb).2 c hc).imp_right fun ⟨h1, z, hz, h2⟩ => ⟨h1, z, (mem_pts.1 hz).1, h2⟩

/-- With the new point its value needs a row. -/
theorem rows_grew (h : Grew lo hi z l r) (hz : z.2 ∈ V) (hr : HasRows V lo l r) : HasRows V hi l r := fun p hp a b => by
  by_cases e : p = z
  · rw [e]; exact hz
  · exact hr p (by rw [h.eq]; exact (List.mem_erase_of_ne e).2 hp) a b

theorem rows_sub (h : Grew lo hi z l r) (hr : HasRows V hi l r) : HasRows V lo l r := fun p hp a b =>
  hr p (by rw [h.eq] at hp; exact List.mem_of_mem_erase hp) a b

/-! ### What all operations know -/

/-- `Z` are the points of the window, `g` the state of the transfer, `c` the cost of one score. -/
structure Scene (O : ShortOps σ) (c n : ℕ) (l r : ℤ) (w : Win) (V : Finset ℤ) (D : ℤ → ℤ) (Z : Grid) (g : σ) (base newA : Array ℤ) : Prop where
  prof : IsProfile D
  sorted : Sorted Z
  rows : HasRows V Z l r
  holds : ∀ v ∈ V, w.Holds v
  baseS : base.toList.Pairwise (· < ·)
  newS : newA.toList.Pairwise (· < ·)
  vals : ∀ v, v ∈ V ↔ v ∈ base.toList ∨ v ∈ newA.toList
  sizeB : base.size ≤ 2 * n + 1
  sizeN : newA.size ≤ 2 * n + 1
  read : ∀ i j, i ≤ j → w.Covers i j → (O.read g i j).val = score Z (l, i) (r, j) ∧ (O.read g i j).cost ≤ c

variable {O : ShortOps σ} {E : TreeOps τ} {einv : (ℤ → ℤ → Option ℤ) → List ℤ → τ → Prop} {PT : Price} {c n κ : ℕ} {Z : Grid} {g : σ}
  {base newA : Array ℤ} {d : ℤ → Run ℤ} {v : ℤ}

/-- An entry at a column of the window is read from the profile and the transfer. -/
theorem entryE_ok (h : Scene O c n l r w V D Z g base newA) (hd : Reads D d κ) (hv : v ∈ V) (hj : ∀ b ∈ w.b, j ≤ b) :
    (entryE O d g v j).val = shortM D Z l r w v j ∧ (entryE O d g v j).cost ≤ κ + c + 1 := by
  unfold shortM
  rw [clamp_eq hj]
  by_cases hvj : v ≤ j
  · obtain ⟨r1, r2⟩ := h.read (v - 1) j (by omega) ⟨fun a ha => by have := (h.holds v hv).1 a ha; omega, hj⟩
    obtain ⟨d1, d2⟩ := hd (v - 1)
    simp only [entryE, hvj, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, r1, d1, entry]
    exact ⟨trivial, by omega⟩
  · simp only [entryE, hvj, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
    exact ⟨trivial, by omega⟩

theorem scene_cols (h : Scene O c n l r w V D Z g base newA) : colsOf [base, newA] = {v | v ∈ V ∧ w.Holds v} := by
  ext v
  constructor
  · rintro ⟨a, ha, hv⟩
    have : v ∈ V := (h.vals v).2 (by
      rcases List.mem_cons.1 ha with rfl | ha
      · exact Or.inl hv
      · rw [List.mem_singleton] at ha; subst ha; exact Or.inr hv)
    exact ⟨this, h.holds v this⟩
  · rintro ⟨hv, -⟩
    rcases (h.vals v).1 hv with hv | hv
    · exact ⟨base, by simp, hv⟩
    · exact ⟨newA, by simp, hv⟩

/-- The unit of one operation of a tree. -/
def treeUnit (PT : Price) (n κ c : ℕ) : ℕ := PT.unit (2 * n + 1) (κ + c + 1)

theorem scene_tree (hT : TreeGood E einv PT) (h : Scene O c n l r w V D Z g base newA) (hd : Reads D d κ) {rows : List ℤ}
    (hr : ∀ v ∈ rows, v ∈ V) (hs : rows.Pairwise (· < ·)) (hn : rows.length ≤ 2 * n + 1) :
    let m := shortM D Z l r w
    let e := entryE O d g
    (einv m rows (E.build e [base, newA] rows).val ∧ (E.build e [base, newA] rows).cost ≤ treeUnit PT n κ c * (rows.length + 1)) ∧
    (∀ m₀ t marks, einv m₀ rows t → Marked m₀ m rows marks → marks.Pairwise (· ≤ ·) → einv m rows (E.repair e [base, newA] marks t).val ∧
      (E.repair e [base, newA] marks t).cost ≤ treeUnit PT n κ c * (marks.length + 1)) ∧
    ∀ t j tie, einv m rows t → w.Covers j j → Extreme m rows tie j (E.ask e tie t j).val ∧ (E.ask e tie t j).cost ≤ treeUnit PT n κ c := by
  intro m e
  obtain ⟨h1, h2⟩ := hT.2 (2 * n + 1) (κ + c + 1) m rows hn
  have hst : Staircase m rows (colsOf [base, newA]) := by
    rw [scene_cols h]
    exact shortStairStmt V rows D Z l r w h.sorted h.prof (fun v hv => ⟨hr v hv, h.holds v (hr v hv)⟩) hs h.rows
  obtain ⟨h3, h4⟩ := h1 [base, newA] e hst (fun v hv j hj => by
      rw [scene_cols h] at hj
      exact entryE_ok h hd (hr v hv) hj.2.2) (by simp) (fun a ha => by
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨h.baseS, h.sizeB⟩
      · rw [List.mem_singleton] at ha; subst ha; exact ⟨h.newS, h.sizeN⟩)
  refine ⟨h3, h4, fun t j tie ht hj => h2 e t j tie ht fun v hv j' hj' => ?_⟩
  obtain rfl : j' = j := hj'
  exact entryE_ok h hd (hr v hv) hj.2

/-- A sorted list of values between `-n` and `n` is short. -/
theorem length_fit {L : List ℤ} (hs : L.Pairwise (· < ·)) (hf : ∀ v ∈ L, Fit n v) : L.length ≤ 2 * n + 1 := by
  have nd : L.Nodup := hs.imp fun h => h.ne
  rw [← List.toFinset_card_of_nodup nd]
  refine (Finset.card_le_card (t := Finset.Icc (-(n : ℤ)) n) fun v hv => ?_).trans (by rw [Int.card_Icc]; omega)
  obtain ⟨a, b⟩ := hf v (List.mem_toFinset.1 hv)
  exact Finset.mem_Icc.2 ⟨a, b⟩

end O4

end DynLIS.CubeOuter
