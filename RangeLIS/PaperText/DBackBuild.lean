import RangeLIS.PaperText.DBackDefs

/-! # "Every single assignment: copies in the background", 4: the build for a job, from the tree of the cells

`planL` is `planP` (`CPlanPts.lean`) after its first line, which reads the points from the array. `listW` reads them from the tree. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps DynLIS.CubeOuter.Slow RangeLIS.SqrtAlg RangeLIS.Corridor

variable {c : Par} {Q u τ b1 lam β : ℕ} {b2 : ℕ → ℕ → ℕ}

/-- The points in the tree `row`, whose first leaf is the position `lo`, in front of `acc`: `(position in the block, key)`, by increasing position. `o` is the last position before the block. -/
def listW (n U o : ℕ) : Row → ℕ → List (ℕ × ℕ) → Steps (List (ℕ × ℕ))
  | .cell none, _, acc => do tick; return acc
  | .cell (some v), lo, acc => do tick; return (lo - o, key n U lo v) :: acc
  | .pair h l r, lo, acc => do
    tick
    let a ← listW n U o r (lo + h) acc
    listW n U o l lo a

/-- **The plan of a copy from the list of its points**: `planP` without its first line. -/
def planL {Sc : Scores c.S c.M c.Y τ b1 b2} {Dc : Dict c.Y τ} (B : ScoreBuild Sc u) (χ : Fin Q → ℕ) (L : List (ℕ × ℕ)) : Steps (List (List (PWin Q Sc.σ1 Sc.σ2)) × Dc.δ) := do
  let w ← mapL Prod.snd L
  let I ← kerBuild w
  let m ← lenL L
  let K ← Charges.msortS (fun a b => decide (a.2 ≤ b.2)) m L
  let ks ← insK Dc w Dc.nil
  let pd ← powS (800 * c.S) (800 * c.S) 1
  let G ← scalesL B χ (readT I) K (c.M + 1) c.S pd
  return (G, ks)

/-- **`Build` for a job**: the points from the tree of the cells, the plan, all trees. -/
def buildRow {Sc : Scores c.S c.M c.Y τ b1 b2} {Dc : Dict c.Y τ} (B : ScoreBuild Sc u) (χ : Fin Q → ℕ) (row : Row) (k : ℕ) (t : Dc.δ) : Steps (Cp Q Sc × Dc.δ) := do
  let L ← listW c.n c.U ((k-1) * c.M) row ((k-1) * c.M + 1) []
  let p ← planL (Dc := Dc) B χ L
  let G ← mkCopy Sc (Dc.rank t) p.1
  return (G, p.2)

theorem planP_eq {Sc : Scores c.S c.M c.Y τ b1 b2} {Dc : Dict c.Y τ} (B : ScoreBuild Sc u) (χ : Fin Q → ℕ) (a : Array (Option ℤ)) (k : ℕ) :
    planP (Dc := Dc) B χ a k = (do let L ← ptsL c.n c.U a ((k-1) * c.M) c.M 1; planL (Dc := Dc) B χ L) := rfl

/-! ## The list from the tree is the list from the array -/

theorem listW_spec (n U o : ℕ) {f : ℕ → Option ℤ} : ∀ (d : ℕ) (t : Row) (lo : ℕ) (acc : List (ℕ × ℕ)), Row.Is d t lo f →
    (listW n U o t lo acc).val = ((List.range' lo (2 ^ d)).filterMap fun i => (f i).map fun v => (i - o, key n U i v)) ++ acc ∧ (listW n U o t lo acc).cost + 1 = 2 ^ (d + 1)
  | 0, .cell x, lo, acc, h => by
    have h : x = f lo := h
    subst h
    cases e : f lo <;> simp [listW, e]
  | d + 1, .pair _ l r, lo, acc, ⟨e, h⟩ => by
    subst e
    obtain ⟨h1, h2⟩ := listW_spec n U o d r (lo + 2 ^ d) acc h.2
    obtain ⟨h3, h4⟩ := listW_spec n U o d l lo (listW n U o r (lo + 2 ^ d) acc).val h.1
    have p : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    simp only [listW, val_bind, cost_bind, cost_tick]
    refine ⟨?_, by rw [pow_succ 2 (d + 1)]; omega⟩
    rw [h3, h1, ← List.append_assoc, p, ← List.filterMap_append]
    congr 2
    simp
  | 0, .pair _ _ _, _, _, h => h.elim
  | _ + 1, .cell _, _, _, h => h.elim

theorem ptsL_val (n U : ℕ) (a : Array (Option ℤ)) (o : ℕ) : ∀ m i, (ptsL n U a o m i).val =
    (List.range' i m).filterMap fun i => (if o + i ≤ n then a[o+i]! else none).map fun v => (i, key n U (o+i) v) := by
  intro m; induction m with
  | zero => intro i; simp [ptsL]
  | succ m ih =>
    intro i
    rw [ptsL, List.range'_succ]
    simp only [val_bind, ih, List.filterMap_cons]
    rcases (if o + i ≤ n then a[o+i]! else none) with _ | v <;> simp

/-- Leaves behind the block are empty, so the tree gives the same list of points as the array. -/
theorem listW_eq {A : Arr} {a : Array (Option ℤ)} (ha : Cells c A a) (hS : 1 ≤ c.S) {k : ℕ} (hk : 1 ≤ k) {row : Row} (h : RowOk c A k row) :
    (listW c.n c.U ((k-1) * c.M) row ((k-1) * c.M + 1) []).val = (ptsL c.n c.U a ((k-1) * c.M) c.M 1).val ∧
    (listW c.n c.U ((k-1) * c.M) row ((k-1) * c.M + 1) []).cost ≤ 4 * c.M := by
  have M1 : 1 ≤ c.M := Nat.pow_pos hS
  have pw : c.M < 2 ^ rowH c := Nat.lt_pow_succ_log_self (by norm_num) _
  have pw' : 2 ^ rowH c ≤ 2 * c.M := by unfold rowH; rw [pow_succ]; have := Nat.pow_log_le_self 2 (show c.M ≠ 0 by omega); omega
  have ek : k * c.M = (k-1) * c.M + c.M := by obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩; rw [Nat.add_sub_cancel]; ring
  obtain ⟨h1, h2⟩ := listW_spec c.n c.U ((k-1) * c.M) _ _ _ [] h
  refine ⟨?_, by rw [pow_succ] at h2; omega⟩
  rw [h1, List.append_nil, ptsL_val]
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le pw.le
  rw [hx, List.range'_append_1.symm, List.filterMap_append]
  have z : ((List.range' ((k-1) * c.M + 1 + c.M) x).filterMap fun i => (rowCell c A k i).map fun v => (i - (k-1) * c.M, key c.n c.U i v)) = [] := by
    refine List.filterMap_eq_nil_iff.2 fun i hi => ?_
    have := (List.mem_range'_1.1 hi).1
    unfold rowCell; rw [ite_eq_right (by omega)]; rfl
  rw [z, List.append_nil]
  generalize (k-1) * c.M = o at *
  have e : List.range' (o + 1) c.M = (List.range' 1 c.M).map (o + ·) := by rw [List.map_add_range']
  rw [e, List.filterMap_map]
  refine List.filterMap_congr fun i hi => ?_
  have h3 := List.mem_range'_1.1 hi
  have e2 : rowCell c A k (o + i) = if o + i ≤ c.n then a[o+i]! else none := by
    unfold rowCell
    by_cases h4 : o + i ≤ c.n
    · rw [ite_eq_left ⟨by omega, h4⟩, ite_eq_left h4]; exact (ha.2 _ (by omega) h4).symm
    · rw [ite_eq_right (fun h => h4 h.2), ite_eq_right h4]
  simp only [Function.comp_apply, e2, Nat.add_sub_cancel_left]

/-- There is an array for every `A`. (For proofs only.) -/
theorem cells_exist (c : Par) (A : Arr) : ∃ a, Cells c A a :=
  ⟨Array.ofFn fun i : Fin (c.n + 1) => A i, by simp, fun h _ h2 => by simp [show h < c.n + 1 by omega]⟩

/-- The price of a build for a job: as `buildPrice`, and `4M` steps for reading the tree of the cells. -/
def rowPriceW (Q M lam τ β : ℕ) : ℕ := buildPrice Q M lam τ β + 4 * M

/-- **The program for the contract `RowBuilder`.** It makes the same copy as `Planner.builder` makes from the array. -/
def rowBuilder {Sc : Scores c.S c.M c.Y τ b1 b2} (B : ScoreBuild Sc u) (Dc : Dict c.Y τ) (Q : ℕ) (hS : 1 ≤ c.S) (hl : 1 ≤ lam) (hlam : c.Y + 1 ≤ 2 ^ lam) :
    RowBuilder c Q Sc Dc lam (rowPriceW Q c.M lam τ (planPrice Q u c.M c.Y τ)) where
  build χ row k t := buildRow B χ row k t
  ok := fun {χ A row k t} hA hr k1 k2 ht => by
    obtain ⟨a, ha⟩ := cells_exist c A
    obtain ⟨u1, u2, u3⟩ := ((planner B Dc Q hS).builder hS hl hlam).ok (χ := χ) hA ha k1 k2 ht
    obtain ⟨l1, l2⟩ := listW_eq ha hS k1 hr
    have e : ((planner B Dc Q hS).builder hS hl hlam).build χ a k t = (do
      let p ← (do let L ← ptsL c.n c.U a ((k-1) * c.M) c.M 1; planL (Dc := Dc) B χ L)
      let G ← mkCopy Sc (Dc.rank t) p.1
      return (G, p.2)) := rfl
    rw [e] at u1 u2 u3
    unfold buildRow rowPriceW
    simp only [val_bind, cost_bind, val_pure, cost_pure, add_zero] at u1 u2 u3 ⊢
    rw [l1]
    exact ⟨u1, u2, by omega⟩

end RangeLIS.PaperText.Cube
