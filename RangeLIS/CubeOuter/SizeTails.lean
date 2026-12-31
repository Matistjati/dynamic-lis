module

public import RangeLIS.CubeOuter.SizeWords
public import RangeLIS.CubeOuter.ChainTails

/-!
# The numbers in the trees of tails, and the ends of the intervals that a block reports

On a bad tape a block may report a wrong interval. Then the trees of tails are wrong, but they stay search trees, and every entry stays a value of
`-b … b`: the ends of an interval come from `findS`, which searches in this range and nowhere else (`findS_near`). So a tree has at most `2 b + 1`
nodes, after any number of assignments (`Tails.size`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Words

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps
open O7 (findS moveS topOf)
open RangeLIS.SqrtAlg (replayS insertS eraseS)

/-! ### Intervals -/

/-- Whatever is tested, the search returns a number of `-b … b`, or nothing. -/
def Near (b : ℕ) (find : Finder) : Prop := ∀ d v, (find d).val = some v → |v| ≤ b

theorem findS_near (b : ℕ) : Near b (findS b) := fun d v h => by
  obtain ⟨r1, _⟩ := K3.first_range d (show -(b : ℤ) ≤ (b : ℤ) + 1 by omega)
  simp only [findS, val_bind, val_pure] at h
  split_ifs at h with q
  obtain rfl := Option.some.inj h
  exact abs_le.2 ⟨r1, q⟩

variable {b : ℕ} {find : Finder}

theorem search_jump (hf : Near b find) {β π τ : Type} {M R : ℕ} (K : Kit β π τ M R) (s : β) (d : ℤ → Steps ℤ) (I : Jump) {J : Jump}
    (h : (O5.search K s find d I).val = some J) : jump b J := by
  simp only [O5.search, val_bind] at h
  split at h
  · simp at h
  · rename_i a ha _
    obtain rfl := Option.some.inj h
    exact ⟨hf _ _ ha, trivial⟩
  · rename_i a c ha _
    simp only [val_bind] at h
    split at h
    · obtain rfl := Option.some.inj h
      exact ⟨hf _ _ ha, trivial⟩
    · rename_i e he
      simp only [val_ite, val_pure] at h
      split_ifs at h
      obtain rfl := Option.some.inj h
      exact ⟨hf _ _ ha, hf _ _ he⟩

theorem external_jump (hf : Near b find) {β π τ : Type} {M R : ℕ} (K : Kit β π τ M R) (s : β) (d d' : ℤ → Steps ℤ) (I : Jump) {J : Jump}
    (h : (O5.external K s find d d' I).val.2 = some J) : jump b J := by
  simp only [O5.external, val_bind, val_ite] at h
  split_ifs at h
  · exact search_jump hf _ _ _ _ h
  · exact search_jump hf _ _ _ _ h

theorem finish_jump {E : O6.Look} (hf : Near b E.find) (o : Option ℤ) {J : Jump} (h : (O6.finishS E o).val = some J) : jump b J := by
  cases o with
  | none => simp [O6.finishS] at h
  | some j =>
    simp only [O6.finishS, val_bind] at h
    split at h
    · simp at h
    · rename_i a ha
      obtain rfl := Option.some.inj h
      exact ⟨hf _ _ ha, opt_iff.2 fun v hv => hf _ _ hv⟩

theorem event_jump (hf : Near b find) {β π τ : Type} {M R : ℕ} (K : O6.Kit β π τ M R) (s : β) (d : ℤ → Steps ℤ) (z : Point) (add : Bool) {J : Jump}
    (h : (O6.eventS K s find d z add).val.2 = some J) : jump b J := by
  simp only [O6.eventS, val_bind, val_pure] at h
  exact finish_jump (E := O6.lookOf ..) hf _ h

/-! ### Trees -/

/-- A search tree with values of `-b … b`. -/
structure Tails (b : ℕ) (t : Ordnode ℤ) : Prop where
  valid : Ordnode.Valid t
  vals : ∀ v ∈ tset t, |v| ≤ b

theorem tails_nil (b : ℕ) : Tails b .nil := ⟨Ordnode.valid_nil, fun v h => by rw [tset_nil] at h; exact absurd h (Finset.notMem_empty v)⟩

variable {t : Ordnode ℤ}

theorem Tails.size (h : Tails b t) : Ordnode.size t ≤ 2 * b + 1 := by
  rw [size_eq_card h.valid]
  refine (Finset.card_le_card fun v hv => ?_ : _ ≤ (Finset.Icc (-(b : ℤ)) b).card).trans_eq (by rw [Int.card_Icc]; omega)
  exact Finset.mem_Icc.2 (abs_le.1 (h.vals v hv))

theorem tree_of {B : ℤ} : ∀ {t : Ordnode ℤ}, t.Sized → (∀ v ∈ tset t, |v| ≤ B) → (Ordnode.size t : ℤ) ≤ B → tree B t
  | .nil, _, _, _ => trivial
  | .node s l y r, hs, h, hB => by
    have e := hs.size_eq
    have : (Ordnode.size (Ordnode.node s l y r) : ℤ) = s := rfl
    refine ⟨hB, tree_of hs.2.1 (fun v hv => h v (tset_left_sub s l y r hv)) (by omega), h y (mem_tset_node_self s l y r),
      tree_of hs.2.2 (fun v hv => h v (tset_right_sub s l y r hv)) (by omega)⟩

/-- **The numbers of a tree of tails.** -/
theorem Tails.tree {B : ℤ} (h : Tails b t) (hB : 2 * (b : ℤ) + 1 ≤ B) : tree B t :=
  tree_of h.valid.sz (fun v hv => (h.vals v hv).trans (by omega)) (by have := h.size; omega)

theorem Tails.insert (h : Tails b t) {x : ℤ} (hx : |x| ≤ b) : Tails b (insertS x t).val := by
  rw [RangeLIS.SqrtAlg.insertS_eq, val_ofPair, insertC_fst]
  refine ⟨Ordnode.insert.valid x h.valid, fun v hv => ?_⟩
  rw [tset_insert h.valid] at hv
  rcases Finset.mem_insert.1 hv with rfl | hv
  · exact hx
  · exact h.vals v hv

theorem Tails.erase (h : Tails b t) (x : ℤ) : Tails b (eraseS x t).val := by
  rw [(RangeLIS.SqrtAlg.eraseS_spec x t).1, eraseC_fst]
  refine ⟨Ordnode.erase.valid x h.valid, fun v hv => ?_⟩
  rw [tset_erase h.valid] at hv
  exact h.vals v (Finset.mem_of_mem_erase hv)

/-- **One tail moves**, on any interval with ends in `-b … b`. -/
theorem move_tails (h : Tails b t) {I : Jump} (hI : jump b I) (add : Bool) : Tails b (moveS add I t).val := by
  obtain ⟨first, stop⟩ := I
  obtain ⟨h1, h2⟩ := hI
  unfold moveS SqrtAlg.changeS
  cases add <;> cases stop with
  | none => first
    | exact h.erase first
    | exact h.insert h1
  | some u => first
    | exact (h.erase first).insert h2
    | exact (h.erase u).insert h1

/-- The tails after more values. -/
theorem replay_tails : ∀ (vs : List ℤ) {t : Ordnode ℤ} (ev : List ℤ), Tails b t → (∀ v ∈ vs, |v| ≤ b) → Tails b (replayS vs t ev).val.1
  | [], _, _, h, _ => h
  | z :: vs, t, ev, h, hv => by
    have hz := hv z List.mem_cons_self
    have rest := fun v h' => hv v (List.mem_cons_of_mem _ h')
    simp only [replayS, val_bind]
    split
    · exact replay_tails vs _ (h.insert hz) rest
    · exact replay_tails vs _ ((h.erase _).insert hz) rest

end DynLIS.CubeOuter.Words
