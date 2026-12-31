import RangeLIS.PaperText.XGapSpec
import RangeLIS.PaperText.XGapMain

/-!
# The memory of the structure for lists

**`mem_list`**: if the array structure has at most `Z` words after any requests, the structure for lists has at most `Z + 240 n`, also while it serves an operation.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap
open RangeLIS.PivotAlg (lg)

variable {ok : ℤ → Prop} {n : ℕ}

theorem downs_append (qs' : List (Op Edit)) : ∀ (qs : List (Op Edit)) (G : GapSt), downs G (qs ++ qs') = downs G qs ++ downs (layG G qs) qs'
  | [], _ => rfl
  | .edit e :: qs, G => by rw [List.cons_append, downs, downs, layG, downs_append qs' qs, List.append_assoc]
  | .ask l r :: qs, G => by rw [List.cons_append, downs, downs, layG, downs_append qs' qs, List.append_assoc]

theorem layG_holds : ∀ (qs : List (Op Edit)) (G : GapSt) (xs : Arr), Holds n xs G → ∃ xs', Holds n xs' (layG G qs)
  | [], _, xs, h => ⟨xs, h⟩
  | .edit e :: qs, G, _, h => layG_holds qs _ _ (editG_cells h e).1
  | .ask _ _ :: qs, G, _, h => layG_holds qs G _ h

theorem mem_list {τ : Type} {mem : Mem τ Arr (ℕ × Option ℤ)} {ω : τ} {xs : Arr} {Z : ℝ} (hn : 1 ≤ n) (hx : xs.length ≤ n) (hv : Vals ok xs) {qs : List (Op Edit)} (hq : ∀ q ∈ qs, ListOk ok q)
    (h : ∀ rs : List (Op (ℕ × Option ℤ)), (∀ q ∈ rs, CellsOk ok (slotN n) q) → ∃ M : ℕ, (M : ℝ) ≤ Z ∧ mem ω (cellsOf (startG n xs).val) rs M) :
    ∃ M : ℕ, (M : ℝ) ≤ Z + 240 * n ∧ memG ok mem n ω xs qs M := by
  obtain ⟨g1, g2, -, -⟩ := startG_spec hn hx
  have Z0 : 0 ≤ Z := by
    obtain ⟨M, m1, -⟩ := h [] fun q hq => by cases hq
    exact (Nat.cast_nonneg M).trans m1
  obtain ⟨xs', g3⟩ := layG_holds qs _ xs g1
  have s1 := slotN_le' hn
  have s2 := lg_le n
  refine ⟨⌊Z⌋₊ + (221 * n + 16), ?_, fun e he ms hms => ?_⟩
  · have := Nat.floor_le Z0
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast; linarith
  · have okk := (downs_facts (qs ++ [.edit e]) g1 hv fun q hq' => (List.mem_append.1 hq').elim (hq q) fun c => (List.mem_singleton.1 c) ▸ he).1
    rw [downs_append, downs, downs, List.append_nil] at okk
    obtain ⟨M₀, m1, m2⟩ := h (downs (startG n xs).val qs ++ sends ms) fun q hq' => okk q ((List.mem_append.1 hq').elim (fun c => List.mem_append_left _ c) fun c => List.mem_append_right _ ((hms.sublist.map _).subset c))
    rw [← g2] at m2
    refine ⟨M₀, m2, ?_⟩
    have c1 := (editG_cells g3 e).2.2.2
    have c2 := g3.words_le hn
    have c3 := Nat.le_floor m1
    rw [List.length_map] at c1
    omega

end RangeLIS.PaperText.XGap
