module

public import RangeLIS.BelowHalf.SizeHighSnap

/-!
# The size of the numbers in the static oracle: its tree

`K4.build_size` (`SizeSnap.lean`) bounds the scores and gains in the tree. Here also the numbers of the nodes, the links and the depth, for any links of the installation: **`build_tree`**, all of them are at
most the number of vertices or of sources (`Halves.In`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K4

open WaveLIS CubeOuter RangeLIS RangeLIS.Steps

/-- The target of a link is at most `N`. -/
def Ref.To (N : ℕ) (r : Ref) : Prop := ∀ t, r.1 = some t → t ≤ N

/-- Numbers of the nodes and targets of the links. -/
def Halves.Links (N : ℕ) : Halves → Prop
  | .nil => True
  | .node m arr lo hi => m ≤ N ∧ (∀ c ∈ arr, Ref.To N c.lo ∧ Ref.To N c.hi) ∧ lo.Links N ∧ hi.Links N

def Halves.depth : Halves → ℕ
  | .nil => 0
  | .node _ _ lo hi => max lo.depth hi.depth + 1

/-- **All numbers in the tree**, and its depth: a score is a sum along a path (`ask`). -/
def Halves.In (N : ℤ) (H : Halves) : Prop := (∀ x ∈ H.nums, |x| ≤ N) ∧ (∃ n : ℕ, (n : ℤ) ≤ N ∧ H.Links n) ∧ (H.depth : ℤ) ≤ N

section
variable {N : ℕ} {arr : Array Cell} {r : Ref}

/-- All cells, also outside of the array. -/
def Cells (N : ℕ) (arr : Array Cell) : Prop := ∀ t, Ref.To N (arr.getD t default).lo ∧ Ref.To N (arr.getD t default).hi

theorem lo_to (h : Cells N arr) : Ref.To N (loAt arr r) := by
  intro u hu
  unfold loAt at hu
  cases e : r.1 with
  | none => simp only [e] at hu; cases hu
  | some t => simp only [e] at hu; exact (h t).1 u hu

theorem hi_to (h : Cells N arr) : Ref.To N (hiAt arr r) := by
  intro u hu
  unfold hiAt at hu
  cases e : r.1 with
  | none => simp only [e] at hu; cases hu
  | some t => simp only [e] at hu; exact (h t).2 u hu

theorem Cells.set (h : Cells N arr) (j : ℕ) {c : Cell} (h1 : Ref.To N c.lo) (h2 : Ref.To N c.hi) : Cells N (arr.setIfInBounds j c) := by
  intro t
  rw [getD_set]
  split_ifs
  · exact ⟨h1, h2⟩
  · exact h t

theorem own_to {a : ℕ} (h : a ≤ N) : Ref.To N (some a, 0) := fun _ e => by obtain rfl := Option.some.inj e; exact h

theorem pass_links (p : Point) : ∀ (es : List Entry) (j a b : ℕ) (arr : Array Cell), Cells N arr → a + es.length ≤ N → b + es.length ≤ N →
    let o := (pass p es j a b arr).val; Cells N o.2.2 ∧ o.1.length ≤ es.length ∧ o.2.1.length ≤ es.length
  | [], _, _, _, _, h, _, _ => ⟨h, le_rfl, le_rfl⟩
  | e :: es, j, a, b, arr, h, ha, hb => by
    rw [List.length_cons] at ha hb
    simp only [pass, val_bind, val_ite]
    split_ifs
    · obtain ⟨h1, h2, h3⟩ := pass_links p es (j + 1) (a + 1) b _ (h.set j (c := ⟨valAt arr e.rW, (some a, 0), hiAt arr e.rW⟩) (own_to (by omega)) (hi_to h)) (by omega) (by omega)
      exact ⟨h1, by simp only [val_pure, List.length_cons]; exact Nat.succ_le_succ h2, by simp only [val_pure, List.length_cons]; exact h3.trans (Nat.le_succ _)⟩
    · obtain ⟨h1, h2, h3⟩ := pass_links p es (j + 1) a (b + 1) _ (h.set j (c := ⟨valAt arr e.rD, loAt arr e.rD, (some b, 0)⟩) (lo_to h) (own_to (by omega))) (by omega) (by omega)
      exact ⟨h1, by simp only [val_pure, List.length_cons]; exact h2.trans (Nat.le_succ _), by simp only [val_pure, List.length_cons]; exact Nat.succ_le_succ h3⟩

end

theorem halve_links {N : ℕ} (src : Array Point) : ∀ (d a b : ℕ), b - a ≤ d → b ≤ N → ∀ es : List Entry, es.length ≤ N → (halve src a b es).val.Links N := by
  intro d
  induction d with
  | zero => intro a b h _ es _; rw [halve]; simp [show ¬ a < b by omega, Halves.Links]
  | succ d ih =>
    intro a b h hb es he
    rw [halve]
    by_cases hab : a < b
    · simp only [val_bind, hab, ↓reduceDIte, val_pure, val_lenL, val_replicateL, val_toArrayL]
      obtain ⟨h1, h2, h3⟩ := pass_links (N := N) (src.getD ((a + b) / 2) (0, 0)) es 0 0 0 (List.replicate es.length (⟨0, (none, 0), (none, 0)⟩ : Cell)).toArray (fun t => by
        have e : (List.replicate es.length (⟨0, (none, 0), (none, 0)⟩ : Cell)).toArray.getD t default = ⟨0, (none, 0), (none, 0)⟩ := by
          simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_replicate]; split_ifs <;> rfl
        rw [e]; exact ⟨fun u hu => (by cases hu), fun u hu => (by cases hu)⟩) (by omega) (by omega)
      refine ⟨by omega, fun c hc => ?_, ih _ _ (by omega) (by omega) _ (h2.trans he), ih _ _ (by omega) hb _ (h3.trans he)⟩
      obtain ⟨t, ht, e⟩ := Array.getElem_of_mem hc
      have := h1 t
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht, e] at this
      exact this
    · simp [hab, Halves.Links]

theorem links_length (A : Array Spot) : ∀ (ss : List Spot) (j : ℕ) (q : Point), (links A j q ss).val.length = ss.length
  | [], _, _ => rfl
  | s :: ss, j, q => by simp only [links, val_bind, val_pure, List.length_cons, links_length A ss]

/-- One level for each halving of the sources. -/
theorem halve_depth (src : Array Point) : ∀ (d a b : ℕ), b - a ≤ d → ∀ es : List Entry, (halve src a b es).val.depth ≤ d := by
  intro d
  induction d with
  | zero => intro a b h es; rw [halve]; simp [show ¬ a < b by omega, Halves.depth]
  | succ d ih =>
    intro a b h es
    rw [halve]
    by_cases hab : a < b
    · simp only [val_bind, hab, ↓reduceDIte, val_pure, Halves.depth]
      exact Nat.succ_le_succ (max_le (ih _ _ (by omega) _) (ih _ _ (by omega) _))
    · simp [hab, Halves.depth]

/-- **The tree of the oracle**, for any sources and points, if there are at most `N` sources and vertices. -/
theorem build_tree {n : ℕ} {src Z : List Point} {N : ℤ} (h1 : (src.length : ℤ) ≤ N) (h2 : ((build n src Z).val.spots.size : ℤ) ≤ N) : (build n src Z).val.tree.In N := by
  have b := (build_size n src Z).2
  refine ⟨fun x hx => ?_, ⟨max src.length (build n src Z).val.spots.size, by rw [Nat.cast_max]; exact max_le h1 h2, ?_⟩, le_trans ?_ h1⟩
  · obtain ⟨a, c⟩ := b x hx; rw [abs_of_nonneg a]; exact c.trans h2
  · simp only [build, val_bind, val_pure, val_toArrayL, val_mapL, List.size_toArray, List.length_map]
    exact halve_links _ _ _ _ le_rfl (le_max_left _ _) _ (by rw [links_length]; exact le_max_right _ _)
  · simp only [build, val_bind, val_pure, val_toArrayL, val_mapL, List.size_toArray, List.length_map]
    exact_mod_cast halve_depth _ _ _ _ (Nat.sub_zero _).le _

end DynLIS.CubeBlock.K4
