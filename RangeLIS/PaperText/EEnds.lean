import RangeLIS.PaperText.EDefs

/-!
# `E*.lean`, part 5: `lem:ends` (a section of an earlier version of the text, "Ends"), and the restriction of a patch to a rectangle

`A` is any set of pairs in the rows `R₀ … R₁` and the columns `C₀ … C₁` with `eq:mask`; `endLo`, `endHi` are literally `eq:ends`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

variable {A : ℤ → ℤ → Prop} {R₀ R₁ C₀ C₁ s z z' : ℤ}

/-- `A` lies in the rows `R₀ … R₁` and the columns `C₀ … C₁` -/
def InBox (A : ℤ → ℤ → Prop) (R₀ R₁ C₀ C₁ : ℤ) : Prop := ∀ s z, A s z → (R₀ ≤ s ∧ s ≤ R₁) ∧ C₀ ≤ z ∧ z ≤ C₁

theorem InBox.swap (h : InBox A R₀ R₁ C₀ C₁) : InBox (swap A) C₀ C₁ R₀ R₁ := fun s z hA => (h z s hA).symm

/-- "Condition `eq:mask` does not change if rows and columns are exchanged." -/
theorem mask_swap (h : Frame.Mask A) : Frame.Mask (swap A) := fun s z s' z' h1 h2 hs hz x y x1 x2 y1 y2 => h z s z' s' h1 h2 hz hs y x y1 y2 x1 x2

theorem endLo_least (hA : InBox A R₀ R₁ C₀ C₁) (z : ℤ) : IsLeast ({s | ∃ z', A s z' ∧ z' ≤ z} ∪ {R₁ + 1}) (endLo A R₁ z) := by
  have b : BddBelow ({s | ∃ z', A s z' ∧ z' ≤ z} ∪ {R₁ + 1}) := ⟨min R₀ (R₁ + 1), by
    rintro s (⟨z', h, _⟩ | h)
    · exact (min_le_left _ _).trans (hA _ _ h).1.1
    · rw [Set.mem_singleton_iff.1 h]; exact min_le_right _ _⟩
  exact ⟨Int.csInf_mem ⟨R₁ + 1, Or.inr rfl⟩ b, fun s hs => csInf_le b hs⟩

theorem endHi_greatest (hA : InBox A R₀ R₁ C₀ C₁) (z : ℤ) : IsGreatest ({endLo A R₁ z - 1} ∪ {s | ∃ z', A s z' ∧ z ≤ z'}) (endHi A R₁ z) := by
  have b : BddAbove ({endLo A R₁ z - 1} ∪ {s | ∃ z', A s z' ∧ z ≤ z'}) := ⟨max (endLo A R₁ z - 1) R₁, by
    rintro s (h | ⟨z', h, _⟩)
    · rw [Set.mem_singleton_iff.1 h]; exact le_max_left _ _
    · exact (hA _ _ h).1.2.trans (le_max_right _ _)⟩
  exact ⟨Int.csSup_mem ⟨_, Or.inl rfl⟩ b, fun s hs => le_csSup b hs⟩

theorem endLo_le (hA : InBox A R₀ R₁ C₀ C₁) (h : A s z') (hz : z' ≤ z) : endLo A R₁ z ≤ s := (endLo_least hA z).2 (Or.inl ⟨z', h, hz⟩)

theorem le_endHi (hA : InBox A R₀ R₁ C₀ C₁) (h : A s z') (hz : z ≤ z') : s ≤ endHi A R₁ z := (endHi_greatest hA z).2 (Or.inr ⟨z', h, hz⟩)

theorem endLo_pred_le (hA : InBox A R₀ R₁ C₀ C₁) (z : ℤ) : endLo A R₁ z - 1 ≤ endHi A R₁ z := (endHi_greatest hA z).2 (Or.inl rfl)

/-- the rows of a column are the interval between its two ends; for all integers `z` -/
theorem slice (hA : InBox A R₀ R₁ C₀ C₁) (hm : Frame.Mask A) (s z : ℤ) : A s z ↔ endLo A R₁ z ≤ s ∧ s ≤ endHi A R₁ z := by
  refine ⟨fun h => ⟨endLo_le hA h le_rfl, le_endHi hA h le_rfl⟩, fun ⟨h1, h2⟩ => ?_⟩
  rcases (endHi_greatest hA z).1 with e | ⟨z2, hz2, l2⟩
  · have := Set.mem_singleton_iff.1 e
    omega
  · rcases (endLo_least hA z).1 with ⟨z1, hz1, l1⟩ | e
    · exact hm _ _ _ _ hz1 hz2 (h1.trans h2) (l1.trans l2) s z h1 h2 l1 l2
    · have := Set.mem_singleton_iff.1 e
      have := (hA _ _ hz2).1.2
      omega

theorem slice_empty (hA : InBox A R₀ R₁ C₀ C₁) (hm : Frame.Mask A) (z : ℤ) : (∀ s, ¬ A s z) ↔ endHi A R₁ z = endLo A R₁ z - 1 := by
  have h := endLo_pred_le hA z
  refine ⟨fun e => ?_, fun e s hs => ?_⟩
  · by_contra c
    exact e (endLo A R₁ z) ((slice hA hm _ z).2 ⟨le_rfl, by omega⟩)
  · have := (slice hA hm s z).1 hs
    omega

theorem endLo_anti (hA : InBox A R₀ R₁ C₀ C₁) (hz : z ≤ z') : endLo A R₁ z' ≤ endLo A R₁ z := by
  rcases (endLo_least hA z).1 with ⟨z1, h1, l1⟩ | e
  · exact endLo_le hA h1 (l1.trans hz)
  · rw [Set.mem_singleton_iff.1 e]
    exact (endLo_least hA z').2 (Or.inr rfl)

theorem endHi_anti (hA : InBox A R₀ R₁ C₀ C₁) (hz : z ≤ z') : endHi A R₁ z' ≤ endHi A R₁ z := by
  rcases (endHi_greatest hA z').1 with e | ⟨z1, h1, l1⟩
  · rw [Set.mem_singleton_iff.1 e]
    have := endLo_anti hA hz
    have := endLo_pred_le hA z
    omega
  · exact le_endHi hA h1 (hz.trans l1)

/-- **`lem:ends`**, all but the last sentence: "For every column `z`, `{s : (s,z) ∈ A} = [r₀(z), r₁(z)]`. This is empty if and only if `r₁(z) = r₀(z) - 1`. Both `r₀` and `r₁` do not increase
with `z`. For every row `s`, `{z : (s,z) ∈ A} = [c₀(s), c₁(s)]`, and `c₀`, `c₁` do not increase with `s`." Difference: none. (It holds for all integers `z` and `s`.) -/
theorem _root_.RangeLIS.PaperText.lem_ends (hA : InBox A R₀ R₁ C₀ C₁) (hm : Frame.Mask A) :
    (∀ z, {s | A s z} = Set.Icc (endLo A R₁ z) (endHi A R₁ z) ∧ ({s | A s z} = ∅ ↔ endHi A R₁ z = endLo A R₁ z - 1)) ∧
    (∀ z z', z ≤ z' → endLo A R₁ z' ≤ endLo A R₁ z ∧ endHi A R₁ z' ≤ endHi A R₁ z) ∧
    (∀ s, {z | A s z} = Set.Icc (endLo (swap A) C₁ s) (endHi (swap A) C₁ s) ∧ ({z | A s z} = ∅ ↔ endHi (swap A) C₁ s = endLo (swap A) C₁ s - 1)) ∧
    (∀ s s', s ≤ s' → endLo (swap A) C₁ s' ≤ endLo (swap A) C₁ s ∧ endHi (swap A) C₁ s' ≤ endHi (swap A) C₁ s) := by
  have em : ∀ {B : ℤ → ℤ → Prop} {t : ℤ}, {x | B x t} = (∅ : Set ℤ) ↔ ∀ x, ¬ B x t := fun {B t} => Set.eq_empty_iff_forall_notMem
  exact ⟨fun z => ⟨Set.ext fun s => slice hA hm s z, em.trans (slice_empty hA hm z)⟩, fun z z' h => ⟨endLo_anti hA h, endHi_anti hA h⟩,
    fun s => ⟨Set.ext fun z => slice hA.swap (mask_swap hm) z s, (em (B := swap A)).trans (slice_empty hA.swap (mask_swap hm) s)⟩,
    fun s s' h => ⟨endLo_anti hA.swap h, endHi_anti hA.swap h⟩⟩

/-! ### The last sentence: `q` products of intervals -/

/-- the number of the pieces of `f` on `[x,y]`: the starts of the maximal intervals on which it is constant -/
def pieces (f : ℤ → ℤ) (x y : ℤ) : ℕ := ((Finset.Icc x y).filter fun z => z = x ∨ f (z - 1) ≠ f z).card

example : pieces (fun z => if z < 3 then 5 else if z < 7 then 2 else 1) 0 10 = 3 := by decide

/-- a function that does not increase has at most as many pieces as values -/
theorem pieces_le {f : ℤ → ℤ} (hf : ∀ z z', z ≤ z' → f z' ≤ f z) {x y : ℤ} {V : Finset ℤ} (hV : ∀ z, f z ∈ V) : pieces f x y ≤ V.card := by
  refine Finset.card_le_card_of_injOn f (fun z _ => hV z) ?_
  have key : ∀ z z', z ∈ (Finset.Icc x y).filter (fun z => z = x ∨ f (z - 1) ≠ f z) → z' ∈ (Finset.Icc x y).filter (fun z => z = x ∨ f (z - 1) ≠ f z) → z < z' → f z ≠ f z' := by
    intro z z' hz hz' l e
    obtain ⟨h1, _⟩ := Finset.mem_filter.1 hz
    obtain ⟨_, h2⟩ := Finset.mem_filter.1 hz'
    have h1 := Finset.mem_Icc.1 h1
    rcases h2 with h2 | h2
    · omega
    · have a := hf z (z' - 1) (by omega)
      have b := hf (z' - 1) z' (by omega)
      exact h2 (by omega)
  intro z hz z' hz' e
  by_contra ne
  rcases lt_or_gt_of_ne ne with l | l
  · exact key z z' hz hz' l e
  · exact key z' z hz' hz l e.symm

/-- `A` is the union of the products `[B.1.1, B.1.2] × [B.2.1, B.2.2]`, `B ∈ L` -/
def IsUnion (A : ℤ → ℤ → Prop) (L : List ((ℤ × ℤ) × ℤ × ℤ)) : Prop := ∀ s z, A s z ↔ ∃ B ∈ L, (B.1.1 ≤ s ∧ s ≤ B.1.2) ∧ B.2.1 ≤ z ∧ z ≤ B.2.2

theorem IsUnion.swap {L : List ((ℤ × ℤ) × ℤ × ℤ)} (h : IsUnion A L) : IsUnion (swap A) (L.map fun B => (B.2, B.1)) := fun s z => by
  refine (h z s).trans ⟨fun ⟨B, hB, h1, h2⟩ => ⟨(B.2, B.1), List.mem_map.2 ⟨B, hB, rfl⟩, h2, h1⟩, ?_⟩
  rintro ⟨B', hB', h1, h2⟩
  obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hB'
  exact ⟨B, hB, h2, h1⟩

theorem pieces_lo (hA : InBox A R₀ R₁ C₀ C₁) {L : List ((ℤ × ℤ) × ℤ × ℤ)} (h : IsUnion A L) (x y : ℤ) : pieces (endLo A R₁) x y ≤ L.length + 1 := by
  classical
  refine (pieces_le (V := insert (R₁ + 1) (L.map fun B => B.1.1).toFinset) (fun z z' => endLo_anti hA) fun z => ?_).trans
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((List.toFinset_card_le _).trans (by rw [List.length_map]))))
  rcases (endLo_least hA z).1 with ⟨z1, h1, l1⟩ | e
  · obtain ⟨B, hB, b1, b2⟩ := (h _ _).1 h1
    have := endLo_le hA ((h B.1.1 z1).2 ⟨B, hB, ⟨le_rfl, b1.1.trans b1.2⟩, b2⟩) l1
    exact Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2 ⟨B, hB, le_antisymm b1.1 this⟩))
  · rw [Set.mem_singleton_iff.1 e]; exact Finset.mem_insert_self _ _

theorem pieces_hi (hA : InBox A R₀ R₁ C₀ C₁) {L : List ((ℤ × ℤ) × ℤ × ℤ)} (h : IsUnion A L) (x y : ℤ) : pieces (endHi A R₁) x y ≤ 2 * L.length + 1 := by
  classical
  refine (pieces_le (V := insert R₁ ((L.map fun B => B.1.1 - 1).toFinset ∪ (L.map fun B => B.1.2).toFinset)) (fun z z' => endHi_anti hA) fun z => ?_).trans
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_union_le _ _).trans ?_)))
  · rcases (endHi_greatest hA z).1 with e | ⟨z1, h1, l1⟩
    · rw [Set.mem_singleton_iff.1 e]
      rcases (endLo_least hA z).1 with ⟨z1, h1, l1⟩ | e
      · obtain ⟨B, hB, b1, b2⟩ := (h _ _).1 h1
        have := endLo_le hA ((h B.1.1 z1).2 ⟨B, hB, ⟨le_rfl, b1.1.trans b1.2⟩, b2⟩) l1
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map.2 ⟨B, hB, by omega⟩)))
      · rw [Set.mem_singleton_iff.1 e, add_sub_cancel_right]; exact Finset.mem_insert_self _ _
    · obtain ⟨B, hB, b1, b2⟩ := (h _ _).1 h1
      have := le_endHi hA ((h B.1.2 z1).2 ⟨B, hB, ⟨b1.1.trans b1.2, le_rfl⟩, b2⟩) l1
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨B, hB, le_antisymm this b1.2⟩)))
  · have a := List.toFinset_card_le (L.map fun B => B.1.1 - 1)
    have b := List.toFinset_card_le (L.map fun B => B.1.2)
    rw [List.length_map] at a b
    omega

/-- **`lem:ends`**, last sentence, mathematical part: "If `A` is given as a union of `q` products of intervals, then these four functions and the maximal intervals of rows with
`c₀(s) ≤ c₁(s)` can be computed in `Õ(q+1)` time, as functions with `O(q+1)` pieces." Proved: at most `q + 1` pieces for `r₀`, `c₀`, at most `2 q + 1` for `r₁`, `c₁`, and at most `q` maximal
intervals of rows with `c₀(s) ≤ c₁(s)` (counted by their first rows). Difference: explicit constants; products of the list may be empty. The time is `RangeLIS.BelowHalf.Store.maskGood`. -/
theorem _root_.RangeLIS.PaperText.lem_ends_pieces (hA : InBox A R₀ R₁ C₀ C₁) (hm : Frame.Mask A) {L : List ((ℤ × ℤ) × ℤ × ℤ)} (h : IsUnion A L) :
    pieces (endLo A R₁) C₀ C₁ ≤ L.length + 1 ∧ pieces (endHi A R₁) C₀ C₁ ≤ 2 * L.length + 1 ∧
    pieces (endLo (swap A) C₁) R₀ R₁ ≤ L.length + 1 ∧ pieces (endHi (swap A) C₁) R₀ R₁ ≤ 2 * L.length + 1 ∧
    ((Finset.Icc R₀ R₁).filter fun s => endLo (swap A) C₁ s ≤ endHi (swap A) C₁ s ∧ (s = R₀ ∨ ¬ endLo (swap A) C₁ (s - 1) ≤ endHi (swap A) C₁ (s - 1))).card ≤ L.length := by
  classical
  have len : (L.map fun B => (B.2, B.1)).length = L.length := List.length_map _
  refine ⟨pieces_lo hA h _ _, pieces_hi hA h _ _, len ▸ pieces_lo hA.swap h.swap _ _, len ▸ pieces_hi hA.swap h.swap _ _, ?_⟩
  refine (Finset.card_le_card (t := (L.map fun B => B.1.1).toFinset) fun s hs => ?_).trans ((List.toFinset_card_le _).trans (by rw [List.length_map]))
  obtain ⟨_, h1, h2⟩ := Finset.mem_filter.1 hs
  have a : A s (endLo (swap A) C₁ s) := (slice hA.swap (mask_swap hm) _ s).2 ⟨le_rfl, h1⟩
  obtain ⟨B, hB, b1, b2⟩ := (h _ _).1 a
  refine List.mem_toFinset.2 (List.mem_map.2 ⟨B, hB, le_antisymm b1.1 (not_lt.1 fun l => ?_)⟩)
  rcases h2 with e | e
  · have := (hA _ _ ((h B.1.1 _).2 ⟨B, hB, ⟨le_rfl, b1.1.trans b1.2⟩, b2⟩)).1.1
    omega
  · have := (slice hA.swap (mask_swap hm) _ (s - 1)).1 ((h (s - 1) _).2 ⟨B, hB, ⟨by omega, by omega⟩, b2⟩)
    exact e (this.1.trans this.2)

/-! ### "If we restrict `A` to an interval of rows and to the columns `[k₀,k₁]` …" -/

/-- The paragraph behind `lem:ends`: "As ends of the rows we then use `min(max(c₀,k₀),k₁+1)` and `max(min(c₁,k₁),k₀-1)` … they have all the properties in `lem:ends`." Here for the
functions `κ₀`, `κ₁` of one row; `k₀ ≤ k₁ + 1`. "The non-empty rows are now those … that were not empty before and have `c₀(s) ≤ k₁` and `k₀ ≤ c₁(s)`." -/
theorem clip_ends {κ₀ κ₁ k₀ k₁ : ℤ} (hk : k₀ ≤ k₁ + 1) (h : κ₀ - 1 ≤ κ₁) :
    (∀ z, (min (max κ₀ k₀) (k₁ + 1) ≤ z ∧ z ≤ max (min κ₁ k₁) (k₀ - 1)) ↔ (κ₀ ≤ z ∧ z ≤ κ₁) ∧ k₀ ≤ z ∧ z ≤ k₁) ∧
    ((∀ z, ¬ ((κ₀ ≤ z ∧ z ≤ κ₁) ∧ k₀ ≤ z ∧ z ≤ k₁)) ↔ max (min κ₁ k₁) (k₀ - 1) = min (max κ₀ k₀) (k₁ + 1) - 1) ∧
    ((∃ z, (κ₀ ≤ z ∧ z ≤ κ₁) ∧ k₀ ≤ z ∧ z ≤ k₁) ↔ κ₀ ≤ κ₁ ∧ κ₀ ≤ k₁ ∧ k₀ ≤ κ₁ ∧ k₀ ≤ k₁) := by
  refine ⟨fun z => by omega, ⟨fun e => ?_, fun e z => by omega⟩, ⟨fun ⟨z, h⟩ => by omega, fun e => ⟨max κ₀ k₀, by omega⟩⟩⟩
  have := e (max κ₀ k₀)
  omega

theorem clip_anti {κ₀ κ₀' κ₁ κ₁' k₀ k₁ : ℤ} (h : κ₀' ≤ κ₀) (h' : κ₁' ≤ κ₁) :
    min (max κ₀' k₀) (k₁ + 1) ≤ min (max κ₀ k₀) (k₁ + 1) ∧ max (min κ₁' k₁) (k₀ - 1) ≤ max (min κ₁ k₁) (k₀ - 1) := by omega

theorem mask_clip (hm : Frame.Mask A) (x₀ x₁ k₀ k₁ : ℤ) : Frame.Mask fun s z => A s z ∧ (x₀ ≤ s ∧ s ≤ x₁) ∧ k₀ ≤ z ∧ z ≤ k₁ :=
  fun s z s' z' h1 h2 hs hz x y x1 x2 y1 y2 => ⟨hm s z s' z' h1.1 h2.1 hs hz x y x1 x2 y1 y2, by omega, by omega⟩

end E
end RangeLIS.PaperText
