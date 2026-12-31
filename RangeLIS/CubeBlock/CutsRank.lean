module

public import RangeLIS.CubeBlock.CutsBasic

/-!
# Cuts by rank: `HeightStmt`, `RankCutStmt`

**Proved here, with no hypotheses:** `heightStmt`, `rankCutStmt`.

* *Height.* The rank grows strictly along a chain (`rank_lt`), so a chain of points whose ranks lie in `(a, a + T]` has at most `T` points.
* *RankCut.* `above` is, on each diagonal, the least of finitely many bounds (`roof`: one per point and one for the box), but not below the
  box. Each bound stays or falls by one from a diagonal to the next, so `above` is a cut. At a turn from west to up some bound is attained by a
  point, and the values before and after the turn force this point into the corner. A point of `Z` is past the cut if and only if it is `≥` a
  point of rank `a + 1`; such a point exists below every point of larger rank (`rank_down`), and below no other, as the coordinates are distinct.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS CubeOuter
open DirectLIS (Grid)

namespace K2

variable {X Y : ℤ} {Z G W : Grid} {C : List Point} {p q z : Point}

/-! ### Chains and ranks -/

theorem chain_le (hG : Sorted G) (hc : IsChain C) (sub : ∀ z ∈ C, z ∈ G) : C.length ≤ lis (G.map Prod.snd) := by
  have s := (sublist_of_subset_sorted hG (hc.imp fun a => a.1) sub).map Prod.snd
  simpa using le_lis s (hc.map Prod.snd fun _ _ a => a.2)

theorem chain_ex (hG : Sorted G) : ∃ C, IsChain C ∧ (∀ z ∈ C, z ∈ G) ∧ C.length = lis (G.map Prod.snd) := by
  obtain ⟨s, hs, hinc, hlen⟩ := exists_lis (G.map Prod.snd)
  obtain ⟨t, ht, rfl⟩ := List.sublist_map_iff.1 hs
  exact ⟨t, (hG.sublist ht).and (hinc.of_map Prod.snd fun _ _ h => h), fun z hz => ht.subset hz, by simpa using hlen⟩

/-- The points that `rank` counts. -/
theorem mem_under : p ∈ Z.filter (fun p => decide (p.1 < z.1 ∧ p.2 < z.2)) ↔ p ∈ Z ∧ Dom p z := by
  simp [Dom]

/-- A chain that ends just before `z` bounds its rank. -/
theorem rank_ge (hZ : Sorted Z) (hc : IsChain C) (sub : ∀ p ∈ C, p ∈ Z ∧ Dom p z) : C.length + 1 ≤ rank Z z :=
  Nat.succ_le_succ (chain_le (hZ.filter _) hc fun p hp => mem_under.mpr (sub p hp))

theorem rank_ex (hZ : Sorted Z) (z : Point) : ∃ C, IsChain C ∧ (∀ p ∈ C, p ∈ Z ∧ Dom p z) ∧ C.length + 1 = rank Z z := by
  obtain ⟨C, hc, sub, len⟩ := chain_ex (hZ.filter fun p => decide (p.1 < z.1 ∧ p.2 < z.2))
  exact ⟨C, hc, fun p hp => mem_under.mp (sub p hp), congrArg (· + 1) len⟩

/-- The rank grows along a chain. -/
theorem rank_lt (hZ : Sorted Z) (hp : p ∈ Z) (d : Dom p q) : rank Z p < rank Z q := by
  obtain ⟨C, hc, sub, len⟩ := rank_ex hZ p
  have := rank_ge (z := q) (C := C ++ [p]) hZ
    (List.pairwise_append.mpr ⟨hc, List.pairwise_singleton _ _, fun a ha b hb => by
      rw [List.mem_singleton] at hb; exact hb ▸ (sub a ha).2⟩)
    (fun a ha => by
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨m, e⟩ := sub a ha
        exact ⟨m, e.1.trans d.1, e.2.trans d.2⟩
      · rw [List.mem_singleton] at ha
        exact ha ▸ ⟨hp, d⟩)
  rw [List.length_append, List.length_singleton] at this
  omega

/-- Below a point of rank above `a` there is one of rank `a + 1`. -/
theorem rank_down (hZ : Sorted Z) (a : ℕ) : ∀ (n : ℕ) (z : Point), rank Z z = n → z ∈ Z → a < n →
    ∃ w ∈ Z, rank Z w = a + 1 ∧ w ≤ z := by
  intro n
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro z hz mem lt
    by_cases h : n = a
    · exact ⟨z, mem, h ▸ hz, le_rfl⟩
    obtain ⟨C, hc, sub, len⟩ := rank_ex hZ z
    obtain rfl | ⟨D, y, rfl⟩ := List.eq_nil_or_concat' C
    · rw [List.length_nil] at len; omega
    obtain ⟨hD, _, hy⟩ := List.pairwise_append.mp hc
    obtain ⟨my, dy⟩ := sub y (by simp)
    have low := rank_ge (z := y) hZ hD fun p hp => ⟨(sub p (by simp [hp])).1, hy p hp y (by simp)⟩
    have high := rank_lt hZ my dy
    rw [List.length_append, List.length_singleton] at len
    obtain ⟨w, mw, rw', wy⟩ := ih y (by omega) my (by omega)
    exact ⟨w, mw, rw', wy.trans ⟨dy.1.le, dy.2.le⟩⟩

/-! ### The highest cut -/

/-- The bounds in `above`: one per point, and the box. -/
def roof (X Y : ℤ) (W : Grid) (s : ℤ) : ℤ := W.foldr (fun z a => min a (max (z.1 - 1) (z.2 - 1 - s))) (min X (Y - s))

theorem above_eq (X Y : ℤ) (W : Grid) (s : ℤ) : above X Y W s = max (max 0 (-s)) (roof X Y W s) := rfl

theorem roof_box (X Y : ℤ) (W : Grid) (s : ℤ) : roof X Y W s ≤ min X (Y - s) := by
  induction W with
  | nil => exact le_rfl
  | cons a W ih => exact (min_le_left _ _).trans ih

theorem roof_le (X Y s : ℤ) (h : z ∈ W) : roof X Y W s ≤ max (z.1 - 1) (z.2 - 1 - s) := by
  induction W with
  | nil => simp at h
  | cons a W ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (ih h)

theorem roof_attained (X Y : ℤ) (W : Grid) (s : ℤ) :
    roof X Y W s = min X (Y - s) ∨ ∃ z ∈ W, roof X Y W s = max (z.1 - 1) (z.2 - 1 - s) := by
  induction W with
  | nil => exact Or.inl rfl
  | cons a W ih =>
    change min (roof X Y W s) (max (a.1 - 1) (a.2 - 1 - s)) = _ ∨ ∃ z ∈ _, min (roof X Y W s) (max (a.1 - 1) (a.2 - 1 - s)) = _
    rcases le_total (roof X Y W s) (max (a.1 - 1) (a.2 - 1 - s)) with h | h
    · rw [min_eq_left h]
      exact ih.imp id fun ⟨z, m, e⟩ => ⟨z, List.mem_cons_of_mem _ m, e⟩
    · rw [min_eq_right h]
      exact Or.inr ⟨a, List.mem_cons_self .., rfl⟩

theorem roof_step (X Y : ℤ) (W : Grid) (s : ℤ) : roof X Y W (s + 1) ≤ roof X Y W s ∧ roof X Y W s ≤ roof X Y W (s + 1) + 1 := by
  constructor
  · rcases roof_attained X Y W s with e | ⟨z, m, e⟩
    · have := roof_box X Y W (s + 1); omega
    · have := roof_le X Y (s + 1) m; omega
  · rcases roof_attained X Y W (s + 1) with e | ⟨z, m, e⟩
    · have := roof_box X Y W s; omega
    · have := roof_le X Y s m; omega

theorem above_cut (hX : 0 ≤ X) (hY : 0 ≤ Y) (W : Grid) : IsCut X Y (above X Y W) := by
  refine ⟨?_, ?_, fun s _ _ => ?_⟩
  · have := roof_box X Y W (-X); rw [above_eq]; omega
  · have := roof_box X Y W Y; rw [above_eq]; omega
  · have := roof_step X Y W s; rw [above_eq, above_eq]; omega

theorem above_tight (box : ∀ z ∈ W, 1 ≤ z.1 ∧ 1 ≤ z.2) : Tight X Y (above X Y W) W := by
  intro s hs hs' west up
  have b := roof_box X Y W (s - 1)
  have b' := roof_box X Y W (s + 1)
  have e := above_eq X Y W (s - 1)
  have e' := above_eq X Y W (s + 1)
  have e₀ := above_eq X Y W s
  have st := roof_step X Y W (s - 1)
  rw [sub_add_cancel] at st
  rcases roof_attained X Y W s with a | ⟨z, m, a⟩
  · omega
  · have := roof_le X Y (s - 1) m
    have := roof_le X Y (s + 1) m
    have := box z m
    have h : (above X Y W s + 1, above X Y W s + s + 1) = z := Prod.ext (by change _ = z.1; omega) (by change _ = z.2; omega)
    exact h ▸ m

/-- Past the cut are the points of the box that are `≥` some point of `W`. -/
theorem past_above (hz : 1 ≤ z.1 ∧ z.1 ≤ X ∧ 1 ≤ z.2 ∧ z.2 ≤ Y) : Past (above X Y W) z ↔ ∃ w ∈ W, w ≤ z := by
  unfold Past
  rw [above_eq]
  constructor
  · intro h
    rcases roof_attained X Y W (z.2 - z.1) with a | ⟨w, m, a⟩
    · omega
    · exact ⟨w, m, by rw [Prod.le_def]; omega⟩
  · rintro ⟨w, m, le⟩
    have := roof_le X Y (z.2 - z.1) m
    rw [Prod.le_def] at le
    omega

/-- `above` is the highest cut with all points of `W` past it. With `rankCutStmt` this orders the cuts of growing ranks, and `V` before them. -/
theorem under_above {V : ℤ → ℤ} (hV : IsCut X Y V) (hW : ∀ w ∈ W, 1 ≤ w.1 ∧ w.1 ≤ X ∧ 1 ≤ w.2 ∧ w.2 ≤ Y) (past : ∀ w ∈ W, Past V w) :
    Under X Y V (above X Y W) := by
  intro s hs
  have a := cut_mono hV le_rfl hs.1 hs.2
  have b := cut_mono hV hs.1 hs.2 le_rfl
  rw [hV.first] at a
  rw [hV.last] at b
  rw [above_eq]
  rcases roof_attained X Y W s with e | ⟨w, m, e⟩
  · omega
  · have h := past w m
    have := hW w m
    unfold Past at h
    unfold IsV at hs
    rcases le_total s (w.2 - w.1) with l | l
    · have := cut_mono hV hs.1 l (by omega); omega
    · have := cut_mono hV (by omega) l hs.2; omega

/-- `CornerStmt` may use the points of the whole strip at the build. -/
theorem tight_mono {V : ℤ → ℤ} (h : Tight X Y V W) (sub : ∀ w ∈ W, w ∈ G) : Tight X Y V G :=
  fun s a b c d => sub _ (h s a b c d)

/-- In a grid with distinct coordinates, `≤` is equality or strict in both. -/
theorem dom_of_le (h : InGrid X Y Z) (hp : p ∈ Z) (hq : q ∈ Z) (le : p ≤ q) : p = q ∨ Dom p q := by
  by_cases e : p = q
  · exact Or.inl e
  refine Or.inr ⟨lt_of_le_of_ne le.1 fun a => ?_, lt_of_le_of_ne le.2 fun a => e (List.inj_on_of_nodup_map h.keys hp hq a)⟩
  rcases pairwise_total h.sorted hp hq with r | r | r
  · exact e r
  · exact r.ne a
  · exact r.ne' a

end K2

open K2

/-! ### The statements -/

theorem heightStmt : HeightStmt := by
  intro X Y Z a T hZ
  obtain ⟨C, hc, sub, len⟩ := chain_ex (hZ.sorted.filter fun z => decide (a < rank Z z ∧ rank Z z ≤ a + T))
  rw [← len]
  have mem : ∀ z ∈ C, z ∈ Z ∧ a < rank Z z ∧ rank Z z ≤ a + T := fun z hz => by simpa using sub z hz
  have nd : (C.map (rank Z)).Nodup := by
    refine List.Pairwise.imp (R := (· < ·)) (fun h => h.ne) (List.pairwise_map.mpr ?_)
    exact hc.imp_of_mem fun ha _ d => rank_lt hZ.sorted (mem _ ha).1 d
  have card : (C.map (rank Z)).toFinset.card = C.length := by rw [List.toFinset_card_of_nodup nd, List.length_map]
  have inc : (C.map (rank Z)).toFinset ⊆ Finset.Ioc a (a + T) := by
    intro n hn
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
    exact Finset.mem_Ioc.mpr (mem z hz).2
  have := Finset.card_le_card inc
  rw [Nat.card_Ioc] at this
  omega

theorem rankCutStmt : RankCutStmt := by
  intro X Y Z a hX hY hZ
  have mem : ∀ w, w ∈ Z.filter (fun z => rank Z z = a + 1) ↔ w ∈ Z ∧ rank Z w = a + 1 := by simp
  refine ⟨above_cut hX hY _, above_tight fun z hz => ?_, fun z hz => (past_above (hZ.box z hz)).trans ⟨?_, fun lt => ?_⟩⟩
  · have := hZ.box z ((mem z).mp hz).1
    exact ⟨this.1, this.2.2.1⟩
  · rintro ⟨w, hw, le⟩
    obtain ⟨mw, rw'⟩ := (mem w).mp hw
    rcases dom_of_le hZ mw hz le with rfl | d
    · omega
    · have := rank_lt hZ.sorted mw d; omega
  · obtain ⟨w, mw, rw', le⟩ := rank_down hZ.sorted a _ z rfl hz lt
    exact ⟨w, (mem w).mpr ⟨mw, rw'⟩, le⟩

end DynLIS.CubeBlock
