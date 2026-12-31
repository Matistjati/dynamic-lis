module

public import RangeLIS.Corridor.TransferOpt
public import RangeLIS.Corridor.Contracts
public import RangeLIS.TTreeKernel

/-!
# `TransferStmt`, `JumpStmt`, `ArrayStmt`

* `T_eq_winD`: `T w` is the key-window LIS `winD` of the points `(index in w, height)`, so its Monge inequality is `winD_monge`.
* `transferStmt`: `T w` is a transfer. `isTransfer_T` is the same without the hypothesis that the heights are distinct.
* `arrayStmt`: the range LIS of an array is an entry of the transfer of its word, for all `l` and `r`.
-/

@[expose] public section

namespace RangeLIS.Corridor

/-! ### `T` is a transfer -/

theorem T_eq_winD (w : Word) (x z : ℕ) :
    T w x z = (winD (tptsAux 0 (w.map (Nat.cast : ℕ → ℤ))) (pk (x + 1)) (pk (z + 1)) : ℤ) := by
  rw [T_eq]
  unfold winD
  rw [List.filter_congr (fun p _ => inWin_pk (x + 1) (z + 1) p),
    tptsAux_filter_map (fun p => decide (((x + 1 : ℕ) : ℤ) ≤ p ∧ p < ((z + 1 : ℕ) : ℤ))), List.filter_map]
  congr 3
  refine List.filter_congr fun h _ => ?_
  simp only [Function.comp_apply, decide_eq_decide]
  omega

theorem T_monge (w : Word) {x x' z z' : ℕ} (h1 : x ≤ x') (h2 : x' ≤ z) (h3 : z ≤ z') :
    T w x z' + T w x' z ≤ T w x z + T w x' z' := by
  simp only [T_eq_winD]
  exact_mod_cast winD_monge _ (tptsAux_pairwise 0 _) _ _ _ _ (pk_mono (Nat.succ_le_succ h1))
    (pk_mono (Nat.succ_le_succ h2)) (pk_mono (Nat.succ_le_succ h3))

/-- A chain without one height is at most one shorter. -/
theorem length_le_filter_ne {c : List ℕ} (h : c.Pairwise (· < ·)) (a : ℕ) :
    c.length ≤ (c.filter fun b => decide (b ≠ a)).length + 1 := by
  have h1 : (c.filter fun b => !decide (b ≠ a)).length ≤ 1 := by
    have : (c.filter fun b => !decide (b ≠ a)) = c.filter (· == a) := List.filter_congr fun b _ => by
      by_cases hb : b = a <;> simp [hb]
    rw [this, ← List.countP_eq_length_filter]
    exact List.nodup_iff_count_le_one.1 (h.imp fun h => ne_of_lt h) a
  have h2 := List.length_eq_length_filter_add (l := c) fun b => decide (b ≠ a)
  omega

theorem T_right_step (w : Word) (x z : ℕ) : T w x (z + 1) ≤ T w x z + 1 := by
  refine T_le fun c hc => ?_
  have h1 : Chain w x z (c.filter fun b => decide (b ≠ z + 1)) := by
    refine ⟨List.filter_sublist.trans hc.1, hc.2.1.filter _, fun b hb => ?_⟩
    rw [List.mem_filter] at hb
    have := hc.2.2 b hb.1
    have hne : b ≠ z + 1 := by simpa using hb.2
    omega
  have h2 := le_T h1
  have h3 := length_le_filter_ne hc.2.1 (z + 1)
  omega

theorem T_left_step (w : Word) (x z : ℕ) : T w x z ≤ T w (x + 1) z + 1 := by
  refine T_le fun c hc => ?_
  have h1 : Chain w (x + 1) z (c.filter fun b => decide (b ≠ x + 1)) := by
    refine ⟨List.filter_sublist.trans hc.1, hc.2.1.filter _, fun b hb => ?_⟩
    rw [List.mem_filter] at hb
    have := hc.2.2 b hb.1
    have hne : b ≠ x + 1 := by simpa using hb.2
    omega
  have h2 := le_T h1
  have h3 := length_le_filter_ne hc.2.1 (x + 1)
  omega

/-- `T w` is a transfer; the heights need not be distinct. -/
theorem isTransfer_T (w : Word) : IsTransfer (T w) where
  diag _ _ h := T_empty w h
  right x z := ⟨T_mono_right w x (Nat.le_succ z), T_right_step w x z⟩
  left x z := ⟨T_anti_left w z (Nat.le_succ x), T_left_step w x z⟩
  monge _ _ _ _ h1 h2 h3 := T_monge w h1 h2 h3

/-- **`TransferStmt`.** -/
theorem transferStmt : TransferStmt := fun w _ => isTransfer_T w

/-! ### The jump of one more end -/

/-- In a transfer the end `j` adds 1 for the starts in `[s, j)` and 0 for the others. -/
theorem IsTransfer.jump {A : ℕ → ℕ → ℤ} (hA : IsTransfer A) {j : ℕ} (hj : 1 ≤ j) :
    ∃ s ≤ j, ∀ x, A x j - A x (j - 1) = if s ≤ x ∧ x < j then 1 else 0 := by
  classical
  have h01 : ∀ x, A x j - A x (j - 1) = 0 ∨ A x j - A x (j - 1) = 1 := fun x => by
    have := hA.right x (j - 1)
    rw [Nat.sub_add_cancel hj] at this
    omega
  have hmono : ∀ x x', x ≤ x' → x' < j → A x j - A x (j - 1) ≤ A x' j - A x' (j - 1) := fun x x' h h' => by
    have := hA.monge x x' (j - 1) j h (by omega) (by omega)
    omega
  have hzero : ∀ x, j ≤ x → A x j - A x (j - 1) = 0 := fun x h => by
    rw [hA.diag x j h, hA.diag x (j - 1) (by omega)]; rfl
  have hex : ∃ s, s = j ∨ A s j - A s (j - 1) = 1 := ⟨j, Or.inl rfl⟩
  have hle : Nat.find hex ≤ j := Nat.find_min' hex (Or.inl rfl)
  refine ⟨Nat.find hex, hle, fun x => ?_⟩
  split_ifs with h
  · rcases Nat.find_spec hex with h' | h'
    · omega
    · have := hmono _ x h.1 h.2
      have := h01 x
      omega
  · rcases Nat.lt_or_ge x j with hx | hx
    · have h1 : x < Nat.find hex := by
        by_contra hc; exact h ⟨not_lt.1 hc, hx⟩
      have h2 := Nat.find_min hex h1
      exact (h01 x).resolve_right fun h3 => h2 (Or.inr h3)
    · exact hzero x hx

/-! ### The range LIS of an array -/

theorem lis_shift_le (l : List ℤ) (d : ℤ) : lis l ≤ lis (l.map (· + d)) := by
  obtain ⟨s, hs, hinc, hlen⟩ := exists_lis l
  rw [← hlen, ← List.length_map (f := (· + d))]
  exact le_lis (hs.map _) (List.pairwise_map.2 (hinc.imp fun h => by simpa using h))

/-- Adding a constant does not change the LIS. -/
theorem lis_shift (l : List ℤ) (d : ℤ) : lis (l.map (· + d)) = lis l := by
  refine le_antisymm ?_ (lis_shift_le l d)
  have h := lis_shift_le (l.map (· + d)) (-d)
  have e : (l.map (· + d)).map (· + -d) = l := by simp [List.map_map, Function.comp_def]
  rwa [e] at h

theorem lt_length_of_get {a : Arr} {i : ℕ} {v : ℤ} (h : get a i = some v) : i < a.length := by
  by_contra hc
  rw [get, List.getElem?_eq_none (not_lt.1 hc)] at h
  simp at h

/-- The points of a range among those of the whole array; also for an empty array and ends outside of it. -/
theorem filter_pts_all (a : Arr) (l r : ℕ) : (pts a 0 (a.length - 1)).filter (inPos l (r + 1)) = pts a l r := by
  refine pos_eq_of_mem_iff ((pts_pairwise _ _ _).filter _) (pts_pairwise _ _ _) fun p => ?_
  rw [List.mem_filter, kt_mem_pts, kt_mem_pts]
  simp only [inPos, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨-, -, h3⟩, h4, h5⟩; exact ⟨h4, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have := lt_length_of_get h3
    exact ⟨⟨Nat.zero_le _, by omega, h3⟩, h1, by omega⟩

/-- **`ArrayStmt`.** -/
theorem arrayStmt : ArrayStmt := fun a l r => by
  rw [rangeLis_eq_pts, ← filter_pts_all, ← lis_keySort_filter (pts_pairwise _ _ _), T_eq, wordOf, List.filter_map,
    List.map_map, ← lis_shift _ 1, List.map_map]
  have e : (fun p : Pt => decide (l < p.1 + 1 ∧ p.1 + 1 ≤ r + 1)) = inPos l (r + 1) := by
    funext p
    simp only [inPos, decide_eq_decide]
    omega
  have e' : ((· + (1 : ℤ)) ∘ fun p : Pt => (p.1 : ℤ)) = (Nat.cast : ℕ → ℤ) ∘ fun p : Pt => p.1 + 1 := by
    funext p
    simp
  rw [e', ← e]
  rfl

/-- The heights of the word of an array lie on its grid. -/
theorem mem_wordOf {a : Arr} {h : ℕ} (hh : h ∈ wordOf a) : 1 ≤ h ∧ h ≤ a.length := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hh
  have hp' : p ∈ pts a 0 (a.length - 1) := (List.perm_insertionSort _ _).subset hp
  have := lt_length_of_get (kt_mem_pts.1 hp').2.2
  omega

/-- The heights of the word of an array are distinct. -/
theorem nodup_wordOf (a : Arr) : (wordOf a).Nodup := by
  have h1 : ((pts a 0 (a.length - 1)).map fun p => p.1 + 1).Nodup :=
    List.pairwise_map.2 ((pts_pairwise _ _ _).imp fun h => by omega)
  exact ((List.perm_insertionSort _ _).map _).nodup_iff.2 h1

end RangeLIS.Corridor
