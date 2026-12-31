import RangeLIS.PaperText.DStatic

set_option linter.style.longLine false

/-!
# Appendix C of paper 1, 1: the coordinates, the sparse grid `V`, and the elements `W(u)` and `Σ(u)`

The sentences of the new text about the program `snapOps` (`CubeBlock/SnapDefs.lean`), which the program of the whole array uses.
Its list `gather` is the set `V` of the text (`mem_grid`), sorted by position and then by key (`grid_sorted`); what an entry stores is `W(u)` (`west_right`) and `Σ(u)` (`south_right`).
-/

namespace RangeLIS.PaperText.Cube.Static

open RangeLIS.PaperText Legs DynLIS WaveLIS DirectLIS DynLIS.CubeOuter DynLIS.CubeBlock DynLIS.CubeBlock.K4 RangeLIS.Steps

/-! ### Coordinates -/

/-- "We replace every coordinate `j` of a point by `4j`". -/
def fourP (c : Pair) : Pair := (4 * c.1, 4 * c.2)
/-- "and every coordinate `j` of a vertex by `4j+2`." -/
def fourV (u : Pair) : Pair := (4 * u.1 + 2, 4 * u.2 + 2)
/-- "the vertices `c-(1,1)`". -/
def under (c : Pair) : Pair := (4 * c.1 - 1, 4 * c.2 - 1)

/-- The program doubles twice: once before the call (`dblP`, `dblV`), once inside (`dbl`). -/
theorem four_eq (c : Pair) : K4.dbl (dblP c) = fourP c ∧ K4.dbl (dblV c) = fourV c := by
  constructor
  · unfold K4.dbl dblP fourP; exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  · unfold K4.dbl dblV fourV; exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)

/-- "This does not change any of the relations `u < c`, `c ≤ v` and `u ≤ v` that define the scores … and `p_i ≤ c` implies `p_i ≤ c-(1,1)` for all points `c`." -/
theorem four_relations (u v c : Pair) : (fourV u ≺ fourP c ↔ u ≺ c) ∧ (fourP c ≤ fourV v ↔ c ≤ v) ∧ (fourV u ≤ fourV v ↔ u ≤ v) ∧ (fourV u ≤ fourP c → fourV u ≤ under c) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> rintro ⟨h1, h2⟩ <;> simp only [fourV, fourP, under] at h1 h2 ⊢ <;> constructor <;> (try dsimp only) <;> omega

variable {M Y r : ℕ} {p : Fin r → Pair} {P : Finset Pair}

/-- "The *terminals* are the pivots, the points `c`, and the vertices `c-(1,1)`." The number behind a terminal says of which kind it is. -/
theorem terminals_text (t : Point × ℕ) : t ∈ (terminals (List.ofFn fun i => dblV (p i)) (gridOf (P.image dblP))).val ↔
    (∃ i, t = (fourV (p i), 2)) ∨ (∃ c ∈ P, t = (fourP c, 1)) ∨ ∃ c ∈ P, t = (under c, 0) := by
  have e3 : ∀ c : Pair, ((2 * (dblP c).1 - 1, 2 * (dblP c).2 - 1) : Pair) = under c := fun c => by
    unfold dblP under; exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  rw [mem_terminals]
  refine or_congr ⟨?_, ?_⟩ (or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩)
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hq
    exact ⟨i, by rw [(four_eq _).2]⟩
  · rintro ⟨i, rfl⟩; exact ⟨_, (List.mem_ofFn' _ _).2 ⟨i, rfl⟩, by rw [(four_eq _).2]⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (mem_gridOf.1 hq)
    exact ⟨c, hc, by rw [(four_eq _).1]⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨_, mem_gridOf.2 (Finset.mem_image_of_mem _ hc), by rw [(four_eq _).1]⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (mem_gridOf.1 hq)
    exact ⟨c, hc, by rw [e3]⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨_, mem_gridOf.2 (Finset.mem_image_of_mem _ hc), by rw [e3]⟩

/-- "Now the pivots, the points `c` and the vertices `c-(1,1)` all have different positions and different keys." -/
theorem terminals_apart (hp : Pivots M Y p) (hP : PointSet M Y P) {t t' : Point × ℕ}
    (ht : t ∈ (terminals (List.ofFn fun i => dblV (p i)) (gridOf (P.image dblP))).val) (ht' : t' ∈ (terminals (List.ofFn fun i => dblV (p i)) (gridOf (P.image dblP))).val)
    (h : t.1.1 = t'.1.1 ∨ t.1.2 = t'.1.2) : t = t' := by
  rw [terminals_text] at ht ht'
  have piv : ∀ i j, (p i).1 = (p j).1 ∨ (p i).2 = (p j).2 → i = j := fun i j h => by
    rcases lt_trichotomy i j with h' | h' | h'
    · have := hp.anti i j h'; omega
    · exact h'
    · have := hp.anti j i h'; omega
  have pt : ∀ c ∈ P, ∀ c' ∈ P, c.1 = c'.1 ∨ c.2 = c'.2 → c = c' := fun c hc c' hc' h => h.elim (hP.injPos c hc c' hc') (hP.injKey c hc c' hc')
  rcases ht with ⟨i, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ <;> rcases ht' with ⟨j, rfl⟩ | ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ <;> simp only [fourV, fourP, under] at h
  · rw [piv i j (by omega)]
  · omega
  · omega
  · omega
  · rw [pt c hc c' hc' (by omega)]
  · omega
  · omega
  · omega
  · rw [pt c hc c' hc' (by omega)]

/-! ### The sparse grid

From here on `src` and `Z` are the pivots and the points as the program gets them, in any plane as in its contract (`Plane`). -/

/-- "We take a balanced binary search tree over all possible positions. Let `anc(j)` be the set of the nodes on the path from the root to `j`, with `j` itself." -/
def anc (n : ℕ) (j : ℤ) : List ℤ := (climb (-1) (2 * n + 1) j).val

/-- "Let `V` be the set of all `(j',k)` such that there is a terminal `(j,k)` with `j' ∈ anc(j)`." -/
def Grid (n : ℕ) (src Z : List Point) : Set Point := {v | ∃ t ∈ (terminals src Z).val, v.1 ∈ anc n t.1.1 ∧ v.2 = t.1.2}

/-- "let `W(u)` be the next element of `V` to the west of `u` with the same key" -/
def IsWest (V : Set Point) (u w : Point) : Prop := w ∈ V ∧ w.2 = u.2 ∧ w.1 < u.1 ∧ ∀ w' ∈ V, w'.2 = u.2 → w'.1 < u.1 → w'.1 ≤ w.1

/-- "and `Σ(u)` the next one to the south with the same position". -/
def IsSouth (V : Set Point) (u w : Point) : Prop := w ∈ V ∧ w.1 = u.1 ∧ w.2 < u.2 ∧ ∀ w' ∈ V, w'.1 = u.1 → w'.2 < u.2 → w'.2 ≤ w.2

/-- The array of the program: all elements of `V`, sorted. -/
def arrayOf (n : ℕ) (src Z : List Point) : List Spot :=
  (msort spotLe (gather (2 * n + 1) (terminals src Z).val).val.length (gather (2 * n + 1) (terminals src Z).val).val).1

variable {n : ℕ} {src : List Point} {Z : DirectLIS.Grid}

/-- The hypotheses of the contract `SnapGood`: the coordinates are between `0` and `n`. -/
def Box (n : ℕ) (src Z : List Point) : Prop := ∀ z ∈ Z ++ src, 0 ≤ z.1 ∧ z.1 ≤ n ∧ 0 ≤ z.2 ∧ z.2 ≤ n

/-- "We store `V` in an array, sorted by position and then by key." -/
theorem grid_sorted (H : Plane src Z) (hb : Box n src Z) : InOrder (arrayOf n src Z) := (sorted_spots (gather_nodup (terms_of H hb))).1

theorem mem_array (H : Plane src Z) (hb : Box n src Z) (s : Spot) : s ∈ arrayOf n src Z ↔ s ∈ (gather (2 * n + 1) (terminals src Z).val).val :=
  (sorted_spots (gather_nodup (terms_of H hb))).2 s

theorem net (H : Plane src Z) (hb : Box n src Z) : Net src Z (arrayOf n src Z) := net_of H hb (grid_sorted H hb) (mem_array H hb)

/-- The array has the elements of `V` and nothing else. -/
theorem mem_grid (H : Plane src Z) (hb : Box n src Z) (v : Point) : v ∈ Grid n src Z ↔ ∃ s ∈ arrayOf n src Z, s.at = v := by
  have T := terms_of H hb
  constructor
  · rintro ⟨t, t1, t2, t3⟩
    obtain ⟨s, s1, s2⟩ := gather_at t1 T t2
    exact ⟨s, (mem_array H hb s).2 s1, s2.trans (Prod.ext rfl t3.symm)⟩
  · rintro ⟨s, s1, rfl⟩
    obtain ⟨t, t1, t2⟩ := mem_gather.1 ((mem_array H hb s).1 s1)
    obtain ⟨a, b, -⟩ := T.row t1 t2
    exact ⟨t, t1, a, b⟩

/-- "So `V` has `O((m+r) log(n+U))` elements." -/
theorem grid_card (src Z : List Point) : (arrayOf n src Z).length ≤ (src.length + 2 * Z.length) * (lg n + 1) := by
  have h : ((2 * (n : ℤ) + 1) + 1).toNat < 2 ^ (lg n + 1) := by
    have := K3.lt_two_pow_lg n
    rw [pow_succ]; omega
  have := (gather_cost h (terminals src Z).val).2
  rw [(terminals_cost src Z).2] at this
  unfold arrayOf; rw [msort_length]; exact this

/-- "The elements of `V` with the key of `u` all come from one terminal `(j,k)`. So the position of `W(u)` is the largest element of `anc(j)` below `u₁`. We note it when we make `V`."
`-2` stands for "does not exist". -/
theorem west_right (H : Plane src Z) (hb : Box n src Z) {s : Spot} (hs : s ∈ arrayOf n src Z) :
    (s.west ≠ -2 → IsWest (Grid n src Z) s.at (s.west, s.key)) ∧ (s.west = -2 → ∀ w, ¬ IsWest (Grid n src Z) s.at w) := by
  have T := terms_of H hb
  obtain ⟨t, t1, t2⟩ := mem_gather.1 ((mem_array H hb s).1 hs)
  obtain ⟨-, b, -, d, -, f, g⟩ := T.row t1 t2
  have all : ∀ w ∈ Grid n src Z, w.2 = s.key → w.1 < s.pos → w.1 ≤ s.west := by
    rintro w ⟨t', a1, a2, a3⟩ e1 e2
    have : t' = t := T.eq a1 t1 (by rw [← a3, e1, b])
    subst this
    exact g _ a2 e2
  constructor
  · intro h
    exact ⟨⟨t, t1, d.resolve_left h, b⟩, rfl, f, all⟩
  · rintro h w ⟨w1, w2, w3, -⟩
    have h1 := all w w1 w2 w3
    obtain ⟨t', a1, a2, -⟩ := w1
    obtain ⟨r1, r2⟩ := T.range t' a1
    have := (climb_range r1 r2 a2).1
    omega

/-- "If `Σ(u)` exists, it is the element directly before `u`." The program compares the positions of `u` and of the element `q` before it. -/
theorem south_right (H : Plane src Z) (hb : Box n src Z) {pre ss : List Spot} {s : Spot} {q : Point} (hL : arrayOf n src Z = pre ++ s :: ss) (hq : Prev pre q) :
    (q.1 = s.pos → IsSouth (Grid n src Z) s.at q) ∧ (q.1 ≠ s.pos → ∀ w, ¬ IsSouth (Grid n src Z) s.at w) := by
  have N := net H hb
  constructor
  · intro h
    obtain ⟨s', s1, s2, s3⟩ := south_get N hL hq h
    refine ⟨(mem_grid H hb q).2 ⟨s', hL ▸ List.mem_append_left _ (List.mem_of_getElem? s1), s2.trans (Prod.ext h.symm rfl)⟩, h, s3, fun w hw e1 e2 => ?_⟩
    obtain ⟨u, u1, rfl⟩ := (mem_grid H hb w).1 hw
    exact (south_max N hL hq u1 e1 e2).2
  · rintro h w ⟨w1, w2, w3, -⟩
    obtain ⟨u, u1, rfl⟩ := (mem_grid H hb w).1 w1
    exact h (south_max N hL hq u1 w2 w3).1

/-- "In this order `W(u)` and `Σ(u)` come before `u`, and so does `u-(1,1)` if `u` is a point." -/
theorem before (u w : Point) (h : (w.1 < u.1 ∧ w.2 = u.2) ∨ (w.1 = u.1 ∧ w.2 < u.2) ∨ w = (u.1 - 1, u.2 - 1)) : Lt2 w u := by
  rcases h with h | h | rfl
  · exact .inl h.1
  · exact .inr h
  · exact .inl (by dsimp only; omega)

/-- "and later find the places of `W(u)` and of `u-(1,1)` in the array by binary search": the place of any element of `V`, in `lg|V| + 1` steps. -/
theorem place (H : Plane src Z) (hb : Box n src Z) {v : Point} (hv : v ∈ Grid n src Z) :
    (∃ s, (arrayOf n src Z)[(find (arrayOf n src Z).toArray v.1 v.2).val - 1]? = some s ∧ s.at = v) ∧
    (find (arrayOf n src Z).toArray v.1 v.2).cost ≤ lg (arrayOf n src Z).length + 1 := by
  obtain ⟨s, s1, s2⟩ := (mem_grid H hb v).1 hv
  exact ⟨⟨s, find_at (grid_sorted H hb) s1 s2, s2⟩, by simpa using find_cost (arrayOf n src Z).toArray v.1 v.2⟩

end RangeLIS.PaperText.Cube.Static
