import RangeLIS.PaperText.GFileMem
import RangeLIS.PaperText.EFileNum

/-!
# `lem:file` for the program of the text

* `runT_eq`: after any assignments the file of the text is `thin` of the library's file, with the same events, and at most 5 times the steps.
* **`file_run_T`**, `file_phases_T`, `file_cost_T`, `file_once_T`, `file_cells_T`: the contract of the library's file (`file_run` and the others) for `buildT`, `assignT`.
`lem:file` itself, in the numbers of the text, is `lem_file_T` in `GFile.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.TextFile
open RangeLIS.BelowHalf RangeLIS.Steps RangeLIS.Gap
open RangeLIS.PivotAlg (lg)

/-- `G` is a file of the text for the array `A`. -/
def FileInvT (A : List ℤ) (G : FileT) : Prop := ∃ F, G = thin F ∧ FileInv A F

/-- What the slots hold. -/
def FileT.slots (G : FileT) : BelowHalf.Slots := G.own.toList

/-! ### What is stored -/

/-- "We store … for every node its number of elements.  A leaf with `k` elements always has them in its first `k` slots …, and its other slots are empty."  The tree `t` of height `j` over the slots from `off` on; also: no node has more than its capacity `2^j (s - j)`. -/
def Stands (s : ℕ) (own : Array (Option ℕ)) : ℕ → ℕ → Cnt → Prop
  | 0, off, .leaf k => k ≤ s ∧ off + s ≤ own.size ∧ (∀ i < k, (own.getD (off + i) none).isSome) ∧ ∀ i, k ≤ i → i < s → own.getD (off + i) none = none
  | j + 1, off, .node m l r => m = l.num + r.num ∧ m ≤ 2 ^ (j + 1) * (s - (j + 1)) ∧ Stands s own j off l ∧ Stands s own j (off + s * 2 ^ j) r
  | _, _, _ => False

theorem stands {s : ℕ} {own : Array (Option ℕ)} : ∀ {j : ℕ} {t : Lay} {off : ℕ}, At s own off t → Good s j t → Stands s own j off (thinL t)
  | 0, .leaf m xs, off, h, hg => by
    have ins := h.inside hg
    obtain ⟨⟨X, Y, e, hX⟩, -⟩ := h
    have hm : m = xs.length := hg.1
    have hs : m ≤ s := hg.2
    have get : ∀ i < s, own.getD (off + i) none = (((leafCells s xs)[i]?).getD none).map Int.toNat := fun i hi => by
      have l : ((slots s (.leaf m xs)).map decode).length = s := by rw [List.length_map]; exact length_leafCells (by omega)
      rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, e, List.append_assoc, ← hX, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left (by omega), List.getElem?_map]
      change (Option.map decode (leafCells s xs)[i]?).getD none = _
      cases (leafCells s xs)[i]? <;> rfl
    refine ⟨hs, by simpa using ins, fun i hi => ?_, fun i h1 h2 => ?_⟩
    · rw [get i (by omega), leafCells, List.getElem?_append_left (by rw [List.length_map]; omega), List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
    · rw [get i h2, leafCells, List.getElem?_append_right (by rw [List.length_map]; omega), List.getElem?_replicate]
      split_ifs <;> rfl
  | j + 1, .node m l r, off, h, hg => by
    have hm : m = l.cnt + r.cnt := hg.1
    exact ⟨by rw [num_thinL, num_thinL]; exact hm, hg.2.1, stands h.left hg.2.2.1, stands (h.right hg.2.2.1) hg.2.2.2⟩
  | 0, .node .., _, _, h => h.elim
  | j + 1, .leaf .., _, _, h => h.elim

theorem FileInvT.stands {A : List ℤ} {G : FileT} (h : FileInvT A G) : G.s = slotS A.length ∧ G.h = slotH A.length ∧ G.w = 2 ^ G.h ∧ G.keys = A.toArray ∧ G.own.size = slotN A.length ∧ G.tree.num = A.length ∧
    Stands G.s G.own G.h 0 G.tree := by
  obtain ⟨F, rfl, hF⟩ := h
  have hs := hF.length_slots
  obtain ⟨ks, hK, hp⟩ := hF
  have e1 : (thin F).s = slotS A.length := hK.gap.s_eq
  have e2 : (thin F).h = slotH A.length := hK.gap.H_eq
  refine ⟨e1, e2, by rw [e2]; exact hK.gap.w_eq, hK.keys, by rw [← hs]; exact (Array.length_toList ..).symm, ?_, ?_⟩
  · rw [show (thin F).tree.num = F.gap.lay.cnt from num_thinL _, hK.gap.cnt, List.length_map, hp.length_eq, List.length_range]
  · rw [e1, e2]; exact TextFile.stands (at_root hK) hK.gap.good

/-! ### Runs -/

theorem runT_eq : ∀ (as : List (ℕ × ℤ)) {A : List ℤ} {F : File}, FileInv A F → (∀ a ∈ as, a.1 < A.length) →
    fileRunT (thin F) as = thin (fileRun F as) ∧ eventsT (thin F) as = filePhases F as ∧ fileCostT (thin F) as ≤ 5 * fileCost F as
  | [], _, _, _, _ => ⟨rfl, rfl, by simp [fileCostT]⟩
  | a :: as, A, F, h, has => by
    have hp := has a List.mem_cons_self
    have hl : (A.set a.1 a.2).length = A.length := List.length_set ..
    obtain ⟨a1, a2⟩ := assignT_eq h hp a.2
    obtain ⟨b1, b2, b3⟩ := runT_eq as (assignS_spec h hp a.2).1 fun b hb => by rw [hl]; exact has b (List.mem_cons_of_mem _ hb)
    have e : ∀ G : FileT, fileRunT G (a :: as) = fileRunT (assignT G a.1 a.2).val.1 as := fun _ => rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [e, a1, b1]; rfl
    · rw [eventsT, filePhases, a1, b2]
    · rw [fileCostT, fileCost, a1]; dsimp only; omega

variable (A : List ℤ) (as : List (ℕ × ℤ)) (has : ∀ a ∈ as, a.1 < A.length)
include has

/-- **The file is right after any assignments, and all events together are legal**: the contract `file_run` for the program of the text. -/
theorem file_run_T : let F := (buildT A).val
    FileInvT (arrayRun A as) (fileRunT F as) ∧ Legal A.length F.slots (eventsT F as) ∧ after F.slots (eventsT F as) = (fileRunT F as).slots := by
  obtain ⟨r1, r2, -⟩ := runT_eq as (buildS_spec A).1 has
  obtain ⟨h1, h2, h3⟩ := file_run A as has
  simp only [(buildT_eq A).1, r1, r2]
  exact ⟨⟨_, rfl, h1⟩, h2, h3⟩

theorem file_phases_T : (eventsT (buildT A).val as).length ≤ as.length * (20 * lg A.length ^ 2) := by
  rw [(buildT_eq A).1, (runT_eq as (buildS_spec A).1 has).2.1]; exact file_phases A as has

theorem file_cost_T : fileCostT (buildT A).val as ≤ as.length * (1200 * lg A.length ^ 2) := by
  rw [(buildT_eq A).1]
  have h1 := (runT_eq as (buildS_spec A).1 has).2.2
  have h2 := file_cost A as has
  have e : as.length * (1200 * lg A.length ^ 2) = 5 * (as.length * (240 * lg A.length ^ 2)) := by ring
  omega

omit has
theorem buildT_spec : FileInvT A (buildT A).val ∧ (buildT A).cost ≤ 100 * (A.length + 1) * lg A.length := by
  obtain ⟨h1, -, h3⟩ := buildS_spec A
  obtain ⟨e1, e2⟩ := buildT_eq A
  refine ⟨⟨_, e1, h1⟩, ?_⟩
  have e : 100 * (A.length + 1) * lg A.length = 2 * (50 * (A.length + 1) * lg A.length) := by ring
  omega

variable {A}

/-- **One assignment**, whatever came before: at most `1640 n lg² n` steps. -/
theorem file_once_T {G : FileT} (h : FileInvT A G) {p : ℕ} (hp : p < A.length) (v : ℤ) : (assignT G p v).cost ≤ 1640 * A.length * lg A.length ^ 2 := by
  obtain ⟨F, rfl, hF⟩ := h
  have h1 := (assignT_eq hF hp v).2
  have h2 := file_once hF hp v
  have e : 1640 * A.length * lg A.length ^ 2 = 5 * (328 * A.length * lg A.length ^ 2) := by ring
  omega

theorem cells_thinL : ∀ t : Lay, (thinL t).cells ≤ t.cells
  | .leaf m xs => by simp only [thinL, Cnt.cells, Lay.cells]; omega
  | .node m l r => by have := cells_thinL l; have := cells_thinL r; simp only [thinL, Cnt.cells, Lay.cells]; omega

theorem cells_thin (F : File) : (thin F).cells ≤ F.cells := by
  have := cells_thinL F.gap.lay
  unfold FileT.cells File.cells
  change (thinL F.gap.lay).cells + F.own.size + F.keys.size ≤ _
  omega

/-- "The file has `O(n)` words." -/
theorem file_cells_T {G : FileT} (h : FileInvT A G) : G.cells ≤ 29 * (A.length + 1) := by
  obtain ⟨F, rfl, hF⟩ := h
  exact (cells_thin F).trans (file_cells hF)

end RangeLIS.PaperText.Below.TextFile
