import RangeLIS.PaperText.DScoresCast

/-!
# (F1) and (F2) for the program, 2: is the point there?

An event gives only the point `c`; the programs of the library also ask whether it appears or disappears.  So a search tree over the positions
(`mapOps` of the library) says which positions have a point in the window.  A change takes `Õ(1)` steps, the build `Õ(m_W+1)`.
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps DynLIS DynLIS.CubeOuter DynLIS.CubeBlock

open Classical in
/-- `1` at the positions of the points of `A`. -/
noncomputable def isPos (A : Finset (ℕ × ℕ)) (i : ℤ) : ℤ := if ∃ a ∈ A, (a.1 : ℤ) = i then 1 else 0

/-- The tree says which positions have a point. -/
def IsTag (n : ℕ) (m : SegMap) (A : Finset (ℕ × ℕ)) : Prop := mapInv n m (isPos A)

/-- Is `c` missing?  And the tree after the event. -/
def tagS (m : SegMap) (c : ℕ × ℕ) : Steps (Bool × SegMap) := do
  let v ← mapOps.get m c.1
  let m' ← mapOps.set m c.1 c.1 (1 - v)
  return (decide (v = 0), m')

/-- The tree of a list of points. -/
def fillS : List (ℕ × ℕ) → SegMap → Steps SegMap
  | [], m => do tick; return m
  | a :: l, m => do
    tick
    let m' ← mapOps.set m a.1 a.1 1
    fillS l m'

variable {M Y n : ℕ} {A P P' : Finset (ℕ × ℕ)} {c : ℕ × ℕ} {m : SegMap}

/-- Two functions that are equal in the range have the same trees. -/
theorem mapInv_congr {F G : ℤ → ℤ} (h : mapInv n m F) (e : ∀ i, Fit n i → F i = G i) : mapInv n m G :=
  ⟨h.1, h.2.1, h.2.2.1, fun i hi => (h.2.2.2 i hi).trans (e i hi)⟩

theorem isPos_insert (i : ℤ) : isPos (insert c A) i = if (c.1 : ℤ) = i then 1 else isPos A i := by
  classical
  unfold isPos
  by_cases h : (c.1 : ℤ) = i
  · rw [ite_eq_left h, ite_eq_left ⟨c, mem_insert_self _ _, h⟩]
  · rw [ite_eq_right h]
    congr 1
    rw [eq_iff_iff]
    constructor
    · rintro ⟨a, ha, e⟩
      rcases mem_insert.1 ha with rfl | ha
      · exact absurd e h
      · exact ⟨a, ha, e⟩
    · rintro ⟨a, ha, e⟩; exact ⟨a, mem_insert_of_mem ha, e⟩

theorem isPos_new (hc : c ∉ A) (h : IsPts M Y (insert c A)) : isPos A c.1 = 0 := by
  classical
  refine ite_eq_right ?_
  rintro ⟨a, ha, e⟩
  have := h.inj_pos a (mem_insert_of_mem ha) c (mem_insert_self _ _) (by exact_mod_cast e)
  exact hc (this ▸ ha)

/-- There is a price `u = c·(lg n)^e` for one change of the tree. -/
theorem tag_spec : ∃ Q : Price, ∀ n : ℕ,
    (∀ {M Y : ℕ} {A A' : Finset (ℕ × ℕ)} {c : ℕ × ℕ} {m : SegMap}, M ≤ n → IsTag n m A → IsPts M Y A → IsPts M Y A' → Toggle c A A' →
      ((tagS m c).val.1 = true ↔ c ∉ A) ∧ IsTag n (tagS m c).val.2 A' ∧ (tagS m c).cost ≤ Q.unit n 0) ∧
    ∀ {M Y : ℕ} {A : Finset (ℕ × ℕ)} {l : List (ℕ × ℕ)}, M ≤ n → IsPts M Y A → l.toFinset = A → let out := (do let m ← mapOps.const n 0; fillS l m)
      IsTag n out.val A ∧ out.cost ≤ Q.unit n 0 * (l.length + 1) := by
  classical
  obtain ⟨⟨a, e⟩, h⟩ := mapGood
  refine ⟨⟨2 * a + 1, e⟩, fun n => ?_⟩
  obtain ⟨h0, h1⟩ := h n
  have L1 : 1 ≤ lg n ^ e := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have pr : (⟨2 * a + 1, e⟩ : Price).unit n 0 = 2 * (⟨a, e⟩ : Price).unit n 0 + lg n ^ e := by unfold Price.unit; ring
  rw [pr]
  generalize (⟨a, e⟩ : Price).unit n 0 = u at *
  generalize lg n ^ e = v at *
  refine ⟨fun {M Y A A' c m} hM ht hA hA' hT => ?_, fun {M Y A l} hM hA hl => ?_⟩
  · have fc : Fit n (c.1 : ℤ) := by
      have : c ∈ A ∨ c ∈ A' := by
        rcases hT with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact Or.inr (mem_insert_self _ _)
        · exact Or.inl (mem_insert_self _ _)
      rcases this with h' | h'
      · have := hA.pos c h'; unfold Fit; omega
      · have := hA'.pos c h'; unfold Fit; omega
    obtain ⟨s1, g1⟩ := h1 m _ ht
    obtain ⟨g2, g3⟩ := g1 _ fc
    obtain ⟨s2, s3⟩ := s1 c.1 c.1 (1 - (mapOps.get m c.1).val) fc fc
    simp only [tagS, val_bind, val_pure, cost_bind, cost_pure, decide_eq_true_eq]
    rw [g2] at s2 s3 ⊢
    refine ⟨?_, mapInv_congr s2 fun i hi => ?_, by omega⟩
    · rcases hT with ⟨hc, rfl⟩ | ⟨hc, rfl⟩
      · exact iff_of_true (isPos_new hc hA') hc
      · refine iff_of_false ?_ fun h' => h' (mem_insert_self _ _)
        rw [isPos_insert, ite_eq_left rfl]; norm_num
    · rcases hT with ⟨hc, rfl⟩ | ⟨hc, rfl⟩
      · rw [isPos_insert, isPos_new hc hA']
        congr 1; rw [eq_iff_iff]; omega
      · by_cases e : (c.1 : ℤ) = i
        · subst e
          rw [ite_eq_left ⟨le_rfl, le_rfl⟩, isPos_insert, ite_eq_left rfl, isPos_new hc hA]; norm_num
        · rw [ite_eq_right (by omega), isPos_insert, ite_eq_right e]
  · have key : ∀ (l : List (ℕ × ℕ)) (B : Finset (ℕ × ℕ)) (m : SegMap), (∀ a ∈ l, Fit n (a.1 : ℤ)) → mapInv n m (isPos B) →
        mapInv n (fillS l m).val (isPos (l.toFinset ∪ B)) ∧ (fillS l m).cost ≤ (u + 1) * l.length + 1 := by
      intro l
      induction l with
      | nil => intro B m _ hm; simpa [fillS] using hm
      | cons b l ih =>
        intro B m hf hm
        have fb := hf b List.mem_cons_self
        obtain ⟨s2, s3⟩ := (h1 m _ hm).1 b.1 b.1 1 fb fb
        have s4 := mapInv_congr (G := isPos (insert b B)) s2 fun i _ => by
          rw [isPos_insert]; congr 1; rw [eq_iff_iff]; omega
        obtain ⟨i1, i2⟩ := ih (insert b B) _ (fun a ha => hf a (List.mem_cons_of_mem _ ha)) s4
        simp only [fillS, val_bind, cost_bind, cost_tick, List.toFinset_cons, List.length_cons]
        refine ⟨by rw [insert_union, ← union_insert]; exact i1, ?_⟩
        have : (u + 1) * (l.length + 1) = (u + 1) * l.length + (u + 1) := by ring
        omega
    obtain ⟨c1, c2⟩ := h0 0
    have c3 : mapInv n (mapOps.const n 0).val (isPos ∅) := mapInv_congr c1 fun i _ => by simp [isPos]
    obtain ⟨i1, i2⟩ := key l ∅ _ (fun a ha => by
      have := hA.pos a (hl ▸ List.mem_toFinset.2 ha); unfold Fit; omega) c3
    rw [union_empty, hl] at i1
    simp only [val_bind, cost_bind]
    refine ⟨i1, ?_⟩
    have e1 : (2 * u + v) * (l.length + 1) = u * l.length + u * l.length + v * l.length + 2 * u + v := by ring
    have e2 : 1 * l.length ≤ v * l.length := Nat.mul_le_mul_right _ L1
    have e3 : (u + 1) * l.length = u * l.length + 1 * l.length := by ring
    omega

end RangeLIS.PaperText.Cube
