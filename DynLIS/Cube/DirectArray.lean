module

public import DynLIS.Cube.DirectChunks

/-!
# Slots, vacancies and local age

The array operations are DynLIS.assign and DynLIS.applyOps. The coordinate
of a real point is the position of its slot, including any earlier vacant
positions. Values need no order conversion for these semantic scores.
-/

@[expose] public section

set_option autoImplicit false

namespace DirectLIS

open DynLIS WaveLIS

def pointList : ℤ → Arr → Grid
  | _, [] => []
  | x, none :: a => pointList (x+1) a
  | x, some y :: a => (x,y) :: pointList (x+1) a

abbrev points (a : Arr) := pointList 0 a

variable {a : Arr} {x lo hi : ℤ} {z : Point} {X Y Z : Grid}

theorem point_fst (m : z ∈ pointList x a) : x ≤ z.1 ∧ z.1 < x + a.length := by
  induction a generalizing x with
  | nil => simp [pointList] at m
  | cons y a ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    cases y with
    | none =>
      have := ih (x := x+1) m
      omega
    | some y =>
      rw [pointList, List.mem_cons] at m
      rcases m with rfl | m
      · simp
      · have := ih m
        omega

theorem point_sorted (a : Arr) (x : ℤ) : Sorted (pointList x a) := by
  induction a generalizing x with
  | nil => exact .nil
  | cons u a ih =>
    cases u with
    | none => exact ih (x+1)
    | some y =>
      exact List.pairwise_cons.mpr ⟨fun z hz => by
        have h := point_fst (x := x+1) (a := a) hz
        change x < z.1
        omega, ih _⟩

theorem point_values (a : Arr) (x : ℤ) : (pointList x a).map Prod.snd = vals a := by
  induction a generalizing x with
  | nil => rfl
  | cons u a ih =>
    cases u <;> simp [pointList, ih, vals]

/-- Only one physical position can change, including when a slot is
initially vacant. Out-of-range positions give no change. -/
theorem point_set (a : Arr) (i : ℕ) (u : Option ℤ) (x : ℤ)
    (other : z.1 ≠ x+i) :
    z ∈ pointList x (a.set i u) ↔ z ∈ pointList x a := by
  induction a generalizing x i with
  | nil => simp
  | cons y a ih =>
    cases i with
    | zero =>
      have d (k : ℤ) : z ≠ (x,k) := by
        intro e
        exact other (by simp [e])
      cases u <;> cases y <;> simp [pointList, d]
    | succ i =>
      have f := ih i (x+1) (by omega)
      cases y <;> simp [pointList, f]

theorem edits_triangle (X Y Z : Grid) (p q : Point) :
    edits X Z p q ≤ edits X Y p q + edits Y Z p q := by
  have sub : dots X p q \ dots Z p q ⊆
      (dots X p q \ dots Y p q) ∪ (dots Y p q \ dots Z p q) := by
    intro z hz
    obtain ⟨h, k⟩ := Finset.mem_sdiff.mp hz
    apply Finset.mem_union.mpr
    by_cases inY : z ∈ dots Y p q
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨inY,k⟩)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨h,inY⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

theorem edits_single (hX : Sorted X) (p q : Point)
    (off : ∀ z ∈ X, z.1 ≠ x → z ∈ Y) :
    edits X Y p q ≤ if p.1 < x ∧ x ≤ q.1 then 1 else 0 := by
  have position (z : Point) (m : z ∈ dots X p q \ dots Y p q) :
      z.1 = x ∧ z ∈ X ∧ p.1 < x ∧ x ≤ q.1 := by
    obtain ⟨inX, outY⟩ := Finset.mem_sdiff.mp m
    obtain ⟨hz, d, b⟩ := mem_dots.mp inX
    have e : z.1 = x := by
      by_contra f
      exact outY (mem_dots.mpr ⟨off z hz f, d,b⟩)
    exact ⟨e,hz,d.1.trans_eq e,e.ge.trans b.1⟩
  unfold edits
  split_ifs with h
  · apply Finset.card_le_one.mpr
    intro z mz v mv
    obtain ⟨a,za,_⟩ := position z mz
    obtain ⟨b,vb,_⟩ := position v mv
    rcases pairwise_total hX za vb with e | lt | lt
    · exact e
    · omega
    · omega
  · have empty := Finset.eq_empty_iff_forall_notMem.mpr
      (fun z hz => h (position z hz).2.2)
    simp [empty]

abbrev Op := ℕ × ℤ

end DirectLIS
