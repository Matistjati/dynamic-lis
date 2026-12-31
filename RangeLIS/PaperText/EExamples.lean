import RangeLIS.PaperText.EGeneral
import RangeLIS.PaperText.EShared
import RangeLIS.PaperText.EEight

/-!
# `E*.lean`, part 35: the hypotheses of the lemmas are possible, in the cases for which the text uses them
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

/-- the transfer: `a(s) = s` does not decrease, "every row is feasible at some column and every column has a feasible row" -/
theorem transfer_full {n : ℤ} : (fTransfer n).Mono ∧ (fTransfer n).Full :=
  ⟨fun _ _ _ _ h => h, fun s hs => ⟨s, hs, hs, le_rfl⟩, fun z hz => ⟨z, hz, hz, le_rfl⟩⟩

/-- **the first legs of a layer** (a section of an earlier version of the text, "For one input": "We omit … rows above the last pivot"): with the rows `0 … (p_r)₂` "every row has a feasible column and every column a feasible row". So
`lem_shared` and `lem_live_base` can be used for this frame, and `lem_live` for its parts `rowsFrom` -/
theorem first_full {n r : ℤ} {p : ℤ → Pt} (hp : Anti r p) (hr : 1 ≤ r) (h0 : ∀ i, 1 ≤ i → i ≤ r → 0 ≤ (p i).2) (hn : (p r).2 ≤ n) :
    let F := sub (fFirst n r p) 0 (p r).2 1 r
    Inside (fFirst n r p) 0 (p r).2 1 r ∧ F.Mono ∧ F.Full ∧ F.r₀ ≤ F.r₁ := by
  have ins : Inside (fFirst n r p) 0 (p r).2 1 r := ⟨⟨le_rfl, hn⟩, le_rfl, le_rfl⟩
  refine ⟨ins, (mono_first n r p).sub ins, ⟨fun s hs => ⟨r, ins.feas.2 ⟨(feas_first hp s r).2 ⟨⟨hs.1, hs.2.trans hn⟩, ⟨hr, le_rfl⟩, hs.2⟩, hs, hr, le_rfl⟩⟩, fun i hi => ?_⟩, h0 r hr le_rfl⟩
  have hi' : 1 ≤ i ∧ i ≤ r := hi
  have row : (sub (fFirst n r p) 0 (p r).2 1 r).Row 0 := ⟨le_rfl, h0 r hr le_rfl⟩
  exact ⟨0, ins.feas.2 ⟨(feas_first hp 0 i).2 ⟨⟨le_rfl, (h0 r hr le_rfl).trans hn⟩, hi', h0 i hi'.1 hi'.2⟩, row, hi⟩⟩

/-- **the second legs** ("… and columns before the first remaining row"): with the columns `(p_1)₂ … n` -/
theorem second_full {n r : ℤ} {p : ℤ → Pt} (hp : Anti r p) (hr : 1 ≤ r) (h0 : ∀ i, 1 ≤ i → i ≤ r → 0 ≤ (p i).2) (hn : ∀ i, 1 ≤ i → i ≤ r → (p i).2 ≤ n) :
    let F := sub (fSecond n r p) 1 r (p 1).2 n
    Inside (fSecond n r p) 1 r (p 1).2 n ∧ F.Mono ∧ F.Full ∧ F.r₀ ≤ F.r₁ := by
  have ins : Inside (fSecond n r p) 1 r (p 1).2 n := ⟨⟨le_rfl, le_rfl⟩, h0 1 le_rfl hr, le_rfl⟩
  refine ⟨ins, (mono_second hp).sub ins, ⟨fun i hi => ?_, fun z hz => ⟨1, ⟨le_rfl, hr⟩, hz, hz.1⟩⟩, hr⟩
  have hi' : 1 ≤ i ∧ i ≤ r := hi
  have up : (p 1).2 ≤ (p i).2 := by
    rcases hi'.1.eq_or_lt with e | l
    · rw [← e]
    · exact (hp.up 1 i le_rfl l hi'.2).le
  exact ⟨n, hi, ⟨up.trans (hn i hi'.1 hi'.2), le_rfl⟩, hn i hi'.1 hi'.2⟩

/-- a point that appears is a *change* (`Change`, `lem_live_change`, `lem_eight_a`), with any weights -/
theorem event_change {n a b : ℤ} (hab : a ≤ b) {P : Finset Pt} (hP : OnePer P) {cs : Pt} (h : cs ∈ P) (ω : ℤ → ℤ) :
    ∃ κ₀ κ₁, Change (fTransfer n) 1 ω (sTransfer (P.erase cs) a b) ω (sTransfer P a b) κ₀ κ₁ :=
  ⟨_, _, .up rfl (.scores (lem_event_mask_a hab hP h) rfl (rowEnds_c (lem_event_mask_a hab hP h)))⟩

/-- a point that disappears -/
theorem event_change' {n a b : ℤ} (hab : a ≤ b) {P : Finset Pt} (hP : OnePer P) {cs : Pt} (h : cs ∈ P) (ω : ℤ → ℤ) :
    ∃ κ₀ κ₁, Change (fTransfer n) (-1) ω (sTransfer P a b) ω (sTransfer (P.erase cs) a b) κ₀ κ₁ :=
  ⟨_, _, .down rfl (.scores (lem_event_mask_a hab hP h) rfl (rowEnds_c (lem_event_mask_a hab hP h)))⟩

/-- **The change of a restricted patch, with the clipped ends of a section of an earlier version of the text**, is a *change* for the smaller frame. So `lem_eight_a`, `lem_eight_b`, `lem_live_change` hold for it with these ends -/
theorem restricted_change {F : Frame} {up dn : ℤ → ℤ → ℤ} {κ₀ κ₁ : ℤ → ℤ} (hp : F.ByPatch up dn) (he : RowEnds F up dn κ₀ κ₁) {x₀ x₁ k₀ k₁ : ℤ} (h : Inside F x₀ x₁ k₀ k₁) (hk : k₀ ≤ k₁ + 1) (ω : ℤ → ℤ) :
    Change (sub F x₀ x₁ k₀ k₁) 1 ω dn ω up (fun s => min (max (κ₀ s) k₀) (k₁ + 1)) (fun s => max (min (κ₁ s) k₁) (k₀ - 1)) ∧
    Change (sub F x₀ x₁ k₀ k₁) (-1) ω up ω dn (fun s => min (max (κ₀ s) k₀) (k₁ + 1)) (fun s => max (min (κ₁ s) k₁) (k₀ - 1)) :=
  ⟨.up rfl (.scores (hp.sub h) rfl (he.clip h hk)), .down rfl (.scores (hp.sub h) rfl (he.clip h hk))⟩

/-- the inputs of the text (`eq:inputs`): `ω_i(s) = ch(v_i,(a,s))` for the vertices `v_1, …, v_K` of a staircase left of the slab, from south-east to north-west, with `l_i = (v_i)₂` -/
theorem inputs_of_vertices {P : Finset Pt} (hP : OnePer P) {n a K : ℤ} {v : ℤ → Pt} (h1 : ∀ i i', 1 ≤ i → i ≤ i' → i' ≤ K → (v i').1 ≤ (v i).1 ∧ (v i).2 ≤ (v i').2) (h2 : ∀ i, 1 ≤ i → i ≤ K → (v i).1 ≤ a) :
    Inputs (fTransfer n) K (fun i => (v i).2) fun i s => ch P (v i) (a, s) where
  mono i i' a1 a2 a3 := (h1 i i' a1 a2 a3).2
  cross i i' s s' a1 a2 a3 _ _ l ss := by
    have := (ch_monge hP (u := v i) (u' := v i') (v := (a, s)) (v' := (a, s')) (h1 i i' a1 a2.le a3).1 (h1 i i' a1 a2.le a3).2 le_rfl ss.le ⟨h2 i' (by omega) a3, l⟩
      ⟨h2 i a1 (by omega), ((h1 i i' a1 a2.le a3).2.trans l).trans ss.le⟩).2
    exact_mod_cast this

/-- a history with two events (`lem_general_a`): a point appears and another one disappears -/
example : ∃ P : ℕ → Finset Pt, P 0 = {(1, 2), (3, 1)} ∧ History 0 3 0 3 2 2 P := by
  refine ⟨fun t => if t = 0 then {(1, 2), (3, 1)} else if t = 1 then {(2, 3), (1, 2), (3, 1)} else {(2, 3), (3, 1)}, rfl, le_rfl, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;> decide
  · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;> (unfold OnePer; decide)
  · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · exact ⟨(2, 3), Or.inl (by decide)⟩
    · exact ⟨(1, 2), Or.inr (by decide)⟩

end E
end RangeLIS.PaperText
