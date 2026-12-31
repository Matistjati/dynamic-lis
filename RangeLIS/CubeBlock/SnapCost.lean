module

public import RangeLIS.CubeBlock.SnapSpots

/-!
# Static scores from an antichain of sources: steps

The bounds hold for all inputs. The main ones: `halve_cost` (each level of the recursion has each vertex once), `ask_cost`,
`gather_cost`; the rest are searches and passes. `build_cost_le` and `read_cost_le` add them up, with `l` a bound for all logarithms.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K4

open WaveLIS CubeOuter RangeLIS RangeLIS.Steps

theorem pass_cost (p : Point) : ∀ (es : List Entry) (j nl nr : ℕ) (arr : Array Cell), (pass p es j nl nr arr).cost = 2 * es.length + 1 ∧
    (pass p es j nl nr arr).val.1.length + (pass p es j nl nr arr).val.2.1.length = es.length
  | [], _, _, _, _ => by simp [pass]
  | e :: es, j, nl, nr, arr => by
    rw [pass]
    simp only [cost_bind, val_bind, cost_tick, val_ite, cost_ite, cost_writeA, cost_pure, val_pure, List.length_cons]
    split_ifs
    · obtain ⟨a, b⟩ := pass_cost p es (j + 1) (nl + 1) nr (writeA arr j ⟨valAt arr e.rW, (some nl, 0), hiAt arr e.rW⟩).val
      simp only [List.length_cons]; omega
    · obtain ⟨a, b⟩ := pass_cost p es (j + 1) nl (nr + 1) (writeA arr j ⟨valAt arr e.rD, loAt arr e.rD, (some nr, 0)⟩).val
      simp only [List.length_cons]; omega

/-- Each level of the recursion has each vertex once. -/
theorem halve_cost (src : Array Point) : ∀ (k a b : ℕ) (es : List Entry), b - a < 2 ^ k →
    (halve src a b es).cost ≤ 5 * (es.length * k) + 5 * (2 * (b - a) + 1) := by
  intro k
  induction k with
  | zero =>
    intro a b es h
    rw [pow_zero] at h
    rw [halve]; simp only [show ¬ a < b by omega, ↓reduceDIte, cost_bind, cost_tick, cost_pure]; omega
  | succ k ih =>
    intro a b es h
    rw [pow_succ] at h
    rw [halve]
    by_cases hab : a < b
    · simp only [hab, ↓reduceDIte, cost_bind, cost_tick, cost_lenL, val_lenL, val_replicateL, cost_replicateL, val_toArrayL, cost_toArrayL,
        List.length_replicate, cost_pure]
      obtain ⟨c1, c2⟩ := pass_cost (src.getD ((a + b) / 2) (0, 0)) es 0 0 0 (List.replicate es.length (⟨0, (none, 0), (none, 0)⟩ : Cell)).toArray
      set out := pass (src.getD ((a + b) / 2) (0, 0)) es 0 0 0 (List.replicate es.length (⟨0, (none, 0), (none, 0)⟩ : Cell)).toArray
      have i1 := ih a ((a + b) / 2) out.val.1 (by omega)
      have i2 := ih ((a + b) / 2 + 1) b out.val.2.1 (by omega)
      have e : out.val.1.length * k + out.val.2.1.length * k = es.length * k := by rw [← add_mul, c2]
      rw [Nat.mul_succ]; omega
    · simp only [hab, ↓reduceDIte, cost_bind, cost_tick, cost_pure]; omega

theorem ask_cost (src : Array Point) : ∀ (k a b : ℕ) (es : List Entry) (i t : ℕ), b - a < 2 ^ k →
    (ask (halve src a b es).val i t).cost ≤ k + 1 := by
  intro k
  induction k with
  | zero =>
    intro a b es i t h
    rw [pow_zero] at h
    rw [halve]; simp [show ¬ a < b by omega, ask]
  | succ k ih =>
    intro a b es i t h
    rw [pow_succ] at h
    rw [halve]
    by_cases hab : a < b
    · simp only [hab, ↓reduceDIte, val_bind, val_pure]
      rw [ask]
      simp only [cost_bind, cost_tick, cost_ite, cost_pure]
      split_ifs
      · omega
      · split
        · simp
        · have := ih a ((a + b) / 2) (pass (src.getD ((a + b) / 2) (0, 0)) es 0 0 0
            (toArrayL (replicateL (lenL es).val (⟨0, (none, 0), (none, 0)⟩ : Cell)).val).val).val.1 i ‹_› (by omega)
          simp only [cost_bind, cost_pure]; omega
      · split
        · simp
        · have := ih ((a + b) / 2 + 1) b (pass (src.getD ((a + b) / 2) (0, 0)) es 0 0 0
            (toArrayL (replicateL (lenL es).val (⟨0, (none, 0), (none, 0)⟩ : Cell)).val).val).val.2.1 i ‹_› (by omega)
          simp only [cost_bind, cost_pure]; omega
    · simp [hab, ask]

/-! ### The vertices -/

theorem climb_cost (k : ℕ) : ∀ lo hi x : ℤ, (hi - lo).toNat < 2 ^ k →
    (climb lo hi x).val.length ≤ k ∧ (climb lo hi x).cost ≤ k * (k + 2) + 1 := by
  induction k with
  | zero =>
    intro lo hi x h
    rw [pow_zero] at h
    rw [climb]; simp [show ¬ lo < hi by omega]
  | succ k ih =>
    intro lo hi x h
    rw [pow_succ] at h
    have e : (k + 1) * (k + 1 + 2) = k * (k + 2) + 2 * k + 3 := by ring
    rw [climb, e]
    split_ifs with h1 h2 h3
    · simp
    · obtain ⟨a, b⟩ := ih lo ((lo + hi) / 2) x (by omega)
      simp only [val_bind, val_appendL, List.length_append, List.length_singleton, cost_bind, cost_tick, cost_appendL]; omega
    · obtain ⟨a, b⟩ := ih ((lo + hi) / 2 + 1) hi x (by omega)
      simp only [val_bind, val_pure, List.length_cons, cost_bind, cost_tick, cost_pure]; omega
    · simp

theorem row_cost (x y : ℤ) (k : ℕ) : ∀ (ds : List ℤ) (w : ℤ), (row x y k w ds).cost = ds.length + 1 ∧ (row x y k w ds).val.length = ds.length
  | [], _ => by simp [row]
  | d :: ds, w => by
    obtain ⟨a, b⟩ := row_cost x y k ds d
    simp only [row, cost_bind, cost_tick, cost_pure, val_bind, val_pure, List.length_cons]; omega

theorem gather_cost {k : ℕ} {top : ℤ} (h : (top + 1).toNat < 2 ^ k) : ∀ ts : List (Point × ℕ),
    (gather top ts).cost ≤ ts.length * (k + 2) ^ 2 + 1 ∧ (gather top ts).val.length ≤ ts.length * k
  | [] => by simp [gather]
  | t :: ts => by
    obtain ⟨a, b⟩ := gather_cost h ts
    obtain ⟨c, d⟩ := climb_cost k (-1) top t.1.1 (by rwa [sub_neg_eq_add])
    obtain ⟨e, f⟩ := row_cost t.1.1 t.1.2 t.2 (climb (-1) top t.1.1).val (-2)
    have g : (k + 2) ^ 2 = k * (k + 2) + 2 * k + 4 := by ring
    simp only [gather, cost_bind, cost_tick, cost_appendL, val_bind, val_appendL, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem find_cost (A : Array Spot) (x y : ℤ) : (find A x y).cost ≤ lg A.size + 1 := by
  simp only [find, cost_bind, cost_pure, add_zero]
  refine (K3.first_cost_le (κ := 0) (N := A.size) (by omega) (fun i _ _ => by simp)).trans (by omega)

theorem links_cost (A : Array Spot) : ∀ (ss : List Spot) (j : ℕ) (q : Point),
    (links A j q ss).cost ≤ ss.length * (lg A.size + 2) + 1 ∧ (links A j q ss).val.length = ss.length
  | [], _, _ => by simp [links]
  | s :: ss, j, q => by
    obtain ⟨a, b⟩ := links_cost A ss (j + 1) (s.pos, s.key)
    have c : (link A j q s).cost ≤ lg A.size + 1 := by
      have c1 := find_cost A (s.pos - 1) (s.key - 1)
      have c2 := find_cost A s.west s.key
      unfold link; split_ifs <;> simp only [cost_bind, cost_pure] <;> omega
    simp only [links, cost_bind, cost_tick, cost_pure, val_bind, val_pure, List.length_cons, Nat.succ_mul]; omega

/-! ### The operations -/

theorem terminals_cost (src Z : List Point) : (terminals src Z).cost ≤ 2 * src.length + 3 * Z.length + 5 ∧
    (terminals src Z).val.length = src.length + 2 * Z.length := by
  simp only [terminals, cost_bind, cost_mapL, val_mapL, cost_appendL, val_appendL, val_bind, List.length_map, List.length_append]; omega

/-- `l` bounds the depth of the two trees, `l'` the logarithm of the number of vertices. -/
theorem build_cost_le {n l l' : ℕ} {src Z : List Point} (h1 : 2 * n + 2 < 2 ^ l) (h2 : src.length < 2 ^ l)
    (h3 : lg ((src.length + 2 * Z.length) * l) ≤ l') :
    (build n src Z).cost ≤ (2 * (l + 2) ^ 2 + 2 * l * (5 * l' + 5 * l + 4) + 40) * (Z.length + src.length + 1) := by
  obtain ⟨a1, a2⟩ := terminals_cost src Z
  obtain ⟨b1, b2⟩ := gather_cost (k := l) (top := 2 * n + 1) (by omega) (terminals src Z).val
  rw [a2] at b1 b2
  set sp := (gather (2 * n + 1) (terminals src Z).val).val with hsp
  have b3 : lg sp.length ≤ l' := (K3.lg_mono b2).trans h3
  have c1 := msort_cost spotLe sp.length l' sp
    ((by have := K3.lt_two_pow_lg sp.length; omega : sp.length ≤ 2 ^ lg sp.length).trans (Nat.pow_le_pow_right (by norm_num) b3))
  have c2 := msort_length spotLe sp.length sp
  obtain ⟨d1, d2⟩ := links_cost (msort spotLe sp.length sp).1.toArray (msort spotLe sp.length sp).1 0 (-2, -2)
  rw [List.size_toArray, c2] at d1
  rw [c2] at d2
  have d3 : sp.length * (lg sp.length + 2) ≤ sp.length * (l' + 2) := by gcongr
  have e1 := halve_cost (src.map fun p : Point => ((2 * p.1, 2 * p.2) : Point)).toArray l 0 src.length
    (links (msort spotLe sp.length sp).1.toArray 0 (-2, -2) (msort spotLe sp.length sp).1).val (by omega)
  rw [d2] at e1
  have key : (build n src Z).cost ≤ (2 * src.length + 3 * Z.length + 5) + ((src.length + 2 * Z.length) * (l + 2) ^ 2 + 1) + (sp.length + 1) +
      (4 * sp.length * l' + 1) + (sp.length + 1) + (sp.length * (l' + 2) + 1) + (src.length + 1) + (src.length + 1) +
      (5 * (sp.length * l) + 5 * (2 * src.length + 1)) := by
    simp only [build, cost_bind, val_lenL, cost_lenL, val_ofPair, cost_ofPair, val_toArrayL, cost_toArrayL, val_mapL, cost_mapL, cost_pure,
      List.size_toArray, List.length_map, ← hsp, c2]
    omega
  have s1 : sp.length * (5 * l' + 5 * l + 4) ≤ 2 * (Z.length + src.length + 1) * l * (5 * l' + 5 * l + 4) :=
    Nat.mul_le_mul_right _ (b2.trans (Nat.mul_le_mul_right _ (by omega)))
  have s2 : (src.length + 2 * Z.length) * (l + 2) ^ 2 ≤ 2 * (Z.length + src.length + 1) * (l + 2) ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have s3 : sp.length * (5 * l' + 5 * l + 4) = 4 * sp.length * l' + sp.length * (l' + 2) + 5 * (sp.length * l) + 2 * sp.length := by ring
  calc _ ≤ _ := key
    _ ≤ 2 * (Z.length + src.length + 1) * (l + 2) ^ 2 + 2 * (Z.length + src.length + 1) * l * (5 * l' + 5 * l + 4) +
        40 * (Z.length + src.length + 1) := by omega
    _ = _ := by ring

theorem read_cost_le {S : Snap} {l l' : ℕ} (h1 : (S.top + 1).toNat < 2 ^ l) (h2 : lg S.spots.size ≤ l')
    (h3 : ∀ i t, (ask S.tree i t).cost ≤ l + 1) (i : ℕ) (v : Point) : (read S i v).cost ≤ l * (l + 2) + 2 + l * (l + l' + 3) := by
  obtain ⟨a, b⟩ := climb_cost l (-1) S.top (2 * v.1) (by rwa [sub_neg_eq_add])
  have c : ∀ (p : Point) (x y : ℤ) (ds : List ℤ), (best S i p x y ds).cost ≤ ds.length * (l + l' + 3) + 1 := by
    intro p x y ds
    induction ds with
    | nil => simp [best]
    | cons d ds ih =>
      have c1 := find_cost S.spots d y
      have c2 : (probe S i p x y d).cost ≤ l + l' + 2 := by
        have c3 := h3 i ((find S.spots d y).val - 1)
        unfold probe; split_ifs <;> simp only [cost_bind, cost_pure, cost_ite] <;> try split_ifs
        all_goals omega
      simp only [best, cost_bind, cost_tick, cost_pure, List.length_cons, Nat.succ_mul]; omega
  have d := c (S.src.getD i (0, 0)) (2 * v.1) (2 * v.2) (climb (-1) S.top (2 * v.1)).val
  have e : (climb (-1) S.top (2 * v.1)).val.length * (l + l' + 3) ≤ l * (l + l' + 3) := Nat.mul_le_mul_right _ a
  simp only [read, cost_bind]; omega

end DynLIS.CubeBlock.K4
