module

public import RangeLIS.CubeOuter.ShortProbe
public import RangeLIS.CubeOuter.ShortList

/-!
# One short window: the invariant, a change of the profile, a new value

`Held … s w V D Z age` speaks about the points `Z` of the window only. It says: the transfer is right for `Z`; the row values are the values at
the build and those since, each list sorted and without repetitions; both trees are right for the matrix `shortM D Z`. The number of new values is
at most `age`, and at most `2 n + 1`, because they are distinct and between `-n` and `n`. The invariant of the part is `shortInv`: `Held` for `Z =
w.pts X`, so a change of `X` outside the window is no change.

* `Held.scene`: what every operation needs to know (`Scene`).
* `Held.skip`: a change of the profile with no end in the window keeps the invariant, with nothing done.
* `Held.shift`, `Held.admit`: values and steps.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps CubeBlock

namespace O4

variable {σ τ : Type}

/-- The invariant, for the points `Z` of the window. -/
structure Held (sinv : σ → Win → Grid → ℕ → Prop) (einv : (ℤ → ℤ → Option ℤ) → List ℤ → τ → Prop) (n : ℕ) (l r : ℤ) (s : ShortPart σ τ) (w : Win)
    (V : Finset ℤ) (D : ℤ → ℤ) (Z : Grid) (age : ℕ) : Prop where
  prof : IsProfile D
  sorted : Sorted Z
  rows : HasRows V Z l r
  holds : ∀ v ∈ V, w.Holds v
  trans : ∃ a ≤ age, sinv s.s w Z a
  baseL : s.vals = s.base.toList
  newL : s.news = s.newA.toList
  baseS : s.vals.Pairwise (· < ·)
  newS : s.news.Pairwise (· < ·)
  vals : ∀ v, v ∈ V ↔ v ∈ s.vals ∨ v ∈ s.news
  sizeB : s.vals.length ≤ n
  sizeN : s.news.length ≤ age
  fit : ∀ v ∈ s.news, Fit n v
  tree : einv (shortM D Z l r w) s.vals s.t
  treeN : einv (shortM D Z l r w) s.news s.n

variable {sinv : σ → Win → Grid → ℕ → Prop} {einv : (ℤ → ℤ → Option ℤ) → List ℤ → τ → Prop} {n T κ : ℕ} {l r : ℤ} {s : ShortPart σ τ} {w : Win}
  {V : Finset ℤ} {D D' : ℤ → ℤ} {Z : Grid} {age : ℕ} {O : ShortOps σ} {E : TreeOps τ} {PT PS : Price} {d : ℤ → Run ℤ}

/-- What the invariant gives to every operation. -/
theorem Held.scene (h : Held sinv einv n l r s w V D Z age) (hS : ShortGoodS O sinv PS T n l r) (hT : 1 ≤ T) :
    Scene O (PS.unit n 0) n l r w V D Z s.s s.base s.newA := by
  obtain ⟨a, -, ha⟩ := h.trans
  have hn := length_fit h.newS h.fit
  have e1 : s.vals.length = s.base.size := by rw [h.baseL]; simp
  have e2 : s.news.length = s.newA.size := by rw [h.newL]; simp
  exact ⟨h.prof, h.sorted, h.rows, h.holds, h.baseL ▸ h.baseS, h.newL ▸ h.newS, fun v => by rw [h.vals, h.baseL, h.newL],
    by have := h.sizeB; omega, by omega, (hS hT).1 _ _ _ _ ha⟩

/-! ### A change of the profile -/

/-- The two directions of a change need the same marks. -/
theorem moves_marked {a rows : List ℤ} {hi : ℤ → ℤ} {I : Jump} (hm : Moves D D' hi I)
    (h : ∀ A B : ℤ → ℤ, Raised A B (some I) → Marked (shortM A Z l r w) (shortM B Z l r w) rows a) :
    Marked (shortM D Z l r w) (shortM D' Z l r w) rows a := by
  rcases hm.2.2 with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact h _ _ h1
  · exact marked_symm (h _ _ h1)

theorem Held.skip (h : Held sinv einv n l r s w V D Z age) (hT : TreeGood E einv PT) (hs : SkipStmt) {hi : ℤ → ℤ} {I : Jump} (hm : Moves D D' hi I)
    (h1 : ¬ w.Holds I.first) (h2 : ∀ b ∈ I.stop, ¬ w.Holds b) : Held sinv einv n l r s w V D' Z age :=
  { h with
    prof := hm.2.1
    tree := hT.1 _ _ _ _ h.tree (moves_marked hm fun _ _ hr => skipShort hs hr h1 h2 fun v hv => h.holds v ((h.vals v).2 (Or.inl hv)))
    treeN := hT.1 _ _ _ _ h.treeN (moves_marked hm fun _ _ hr => skipShort hs hr h1 h2 fun v hv => h.holds v ((h.vals v).2 (Or.inr hv))) }

theorem Held.shift (h : Held sinv einv n l r s w V D Z age) (hT : TreeGood E einv PT) (hS : ShortGoodS O sinv PS T n l r) (h1T : 1 ≤ T)
    {hi : ℤ → ℤ} {I : Jump} (hm : Moves D D' hi I) (dhi : ℤ → Run ℤ) (hd : Reads D' d κ) :
    Held sinv einv n l r (shift O E dhi d I s).val w V D' Z age ∧ (shift O E dhi d I s).cost ≤ 6 * treeUnit PT n κ (PS.unit n 0) := by
  have sc : Scene O (PS.unit n 0) n l r w V D' Z s.s s.base s.newA := { h.scene hS h1T with prof := hm.2.1 }
  have mk : ∀ rows, Marked (shortM D Z l r w) (shortM D' Z l r w) rows (shiftMarks I) := fun rows =>
    marked_mono (moves_marked hm fun A B hr => shiftShort A B I Z l r w rows hr) (mem_shiftMarks I)
  have t1 := (scene_tree hT sc hd (fun v hv => (h.vals v).2 (Or.inl hv)) h.baseS (by have := h.sizeB; omega)).2.1 _ s.t _ h.tree (mk _)
    (shiftMarks_sorted I)
  have t2 := (scene_tree hT sc hd (fun v hv => (h.vals v).2 (Or.inr hv)) h.newS (length_fit h.newS h.fit)).2.1 _ s.n _ h.treeN (mk _)
    (shiftMarks_sorted I)
  refine ⟨{ h with prof := hm.2.1, tree := t1.1, treeN := t2.1 }, ?_⟩
  have hl := shiftMarks_length I
  have := Nat.mul_le_mul_left (treeUnit PT n κ (PS.unit n 0)) (show (shiftMarks I).length + 1 ≤ 3 by omega)
  have c1 := t1.2
  have c2 := t2.2
  simp only [O4.shift, cost_bind, cost_pure]
  omega

/-! ### A new row value -/

theorem Held.admit (h : Held sinv einv n l r s w V D Z age) (hT : TreeGood E einv PT) (hS : ShortGoodS O sinv PS T n l r) (h1T : 1 ≤ T)
    (hd : Reads D d κ) {y : ℤ} (hage : age < T) (hy : w.Holds y) (fy : Fit n y) :
    Held sinv einv n l r (admit O E d y s).val w (insert y V) D Z (age + 1) ∧
      (admit O E d y s).cost ≤ (2 + treeUnit PT n κ (PS.unit n 0)) * (T + 1) := by
  obtain ⟨i1, i2, i3⟩ := insertS_val y s.news h.newS
  have ic := insertS_cost y s.news
  have hn := h.sizeN
  have ifit : ∀ v ∈ (insertS y s.news).val, Fit n v := fun v hv => by
    rcases (i2 v).1 hv with rfl | hv
    · exact fy
    · exact h.fit v hv
  have il := length_fit i1 ifit
  have ivals : ∀ v, v ∈ insert y V ↔ v ∈ s.vals ∨ v ∈ (insertS y s.news).val := fun v => by
    rw [Finset.mem_insert, h.vals, i2]; tauto
  have iholds : ∀ v ∈ insert y V, w.Holds v := fun v hv => by
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact hy
    · exact h.holds v hv
  have sc0 := h.scene hS h1T
  have sc : Scene O (PS.unit n 0) n l r w (insert y V) D Z s.s s.base (insertS y s.news).val.toArray :=
    ⟨h.prof, h.sorted, fun z hz a b => Finset.mem_insert_of_mem (h.rows z hz a b), iholds, sc0.baseS, by simpa using i1,
      fun v => by rw [ivals, h.baseL], sc0.sizeB, by simpa using il, sc0.read⟩
  have t := (scene_tree hT sc hd (fun v hv => (ivals v).2 (Or.inr hv)) i1 il).1
  obtain ⟨a, ha, htr⟩ := h.trans
  constructor
  · exact { prof := h.prof, sorted := h.sorted, rows := sc.rows, holds := iholds, trans := ⟨a, by omega, htr⟩,
            baseL := h.baseL, newL := by simp [O4.admit], baseS := h.baseS, newS := i1, vals := ivals, sizeB := h.sizeB,
            sizeN := by simp only [O4.admit, val_bind, val_pure]; omega, fit := ifit,
            tree := h.tree, treeN := t.1 }
  · have c := t.2
    have := Nat.mul_le_mul_left (treeUnit PT n κ (PS.unit n 0)) (show (insertS y s.news).val.length + 1 ≤ T + 1 by omega)
    simp only [O4.admit, cost_bind, cost_pure, val_toArrayL, cost_toArrayL, Nat.add_mul]
    omega

end O4

/-- The invariant of a short window. -/
def shortInv {σ τ : Type} (sinv : σ → Win → Grid → ℕ → Prop) (einv : (ℤ → ℤ → Option ℤ) → List ℤ → τ → Prop) (n : ℕ) (l r : ℤ)
    (s : ShortPart σ τ) (q : Sit) : Prop := q.w.k = 0 ∧ q.ps = [] ∧ O4.Held sinv einv n l r s q.w q.V q.D (q.w.pts q.X l r) q.age

end DynLIS.CubeOuter
