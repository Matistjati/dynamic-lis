module

public import RangeLIS.BelowHalf.GridTurn

/-!
# Range LIS with both operations below `√n`, part 1: what one phase does to the grid

* `gridOf_sorted`, `heights_nodup`, `mem_gridOf`: the points of a file have different columns; if the file is proper, also different
  heights, and there are at most `n` of them.
* `Proper.act`, `Legal.proper`: a phase that can be done keeps the file proper, so every state inside a legal list is proper.
* `gridOf_low`: **a phase is one point.** The grid without it is the grid with it after `List.erase`. This is the form that the lemmas of
  `DynLIS/Cube/WaveGrid.lean` are about.
* Vertices are arbitrary; a vertex may lie on a point that has disappeared.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf

open WaveLIS (Point score interior Sorted NW)

/-! ### The points of a file -/

theorem mem_pointsFrom {z : Point} : ∀ {f : Slots} {k : ℕ},
    z ∈ pointsFrom k f ↔ ∃ t p : ℕ, f[t]? = some (some p) ∧ z = (2 * ((k + t : ℕ) : ℤ) + 2, 2 * (p : ℤ) + 2)
  | [], k => by simp [pointsFrom]
  | c :: f, k => by
    have ih := mem_pointsFrom (z := z) (f := f) (k := k + 1)
    have shift : (∃ t p : ℕ, f[t]? = some (some p) ∧ z = (2 * ((k + 1 + t : ℕ) : ℤ) + 2, 2 * (p : ℤ) + 2)) ↔
        ∃ t p : ℕ, (c :: f)[t + 1]? = some (some p) ∧ z = (2 * ((k + (t + 1) : ℕ) : ℤ) + 2, 2 * (p : ℤ) + 2) := by
      simp only [List.getElem?_cons_succ, show ∀ t, k + 1 + t = k + (t + 1) from fun t => by omega]
    rw [shift] at ih
    cases c with
    | none =>
      rw [pointsFrom, ih]
      constructor
      · rintro ⟨t, p, h⟩; exact ⟨t + 1, p, h⟩
      · rintro ⟨t, p, h1, h2⟩
        cases t with
        | zero => simp at h1
        | succ t => exact ⟨t, p, h1, h2⟩
    | some q =>
      rw [pointsFrom, List.mem_cons, ih]
      constructor
      · rintro (h | ⟨t, p, h⟩)
        · exact ⟨0, q, rfl, by simpa using h⟩
        · exact ⟨t + 1, p, h⟩
      · rintro ⟨t, p, h1, h2⟩
        cases t with
        | zero =>
          left
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
          subst h1
          simpa using h2
        | succ t => exact Or.inr ⟨t, p, h1, h2⟩

theorem mem_gridOf {f : Slots} {z : Point} : z ∈ gridOf f ↔ ∃ k p : ℕ, f[k]? = some (some p) ∧ z = (2 * (k : ℤ) + 2, 2 * (p : ℤ) + 2) := by
  rw [gridOf, mem_pointsFrom]
  simp only [Nat.zero_add]

theorem gridOf_sorted (f : Slots) : Sorted (gridOf f) := by
  suffices h : ∀ (f : Slots) (k : ℕ), Sorted (pointsFrom k f) from h f 0
  intro f
  induction f with
  | nil => intro k; exact List.Pairwise.nil
  | cons c f ih =>
    intro k
    cases c with
    | none => exact ih _
    | some p =>
      refine List.pairwise_cons.2 ⟨fun z hz => ?_, ih _⟩
      obtain ⟨t, q, -, rfl⟩ := mem_pointsFrom.1 hz
      change 2 * (k : ℤ) + 2 < 2 * ((k + 1 + t : ℕ) : ℤ) + 2
      omega

theorem heights_eq (f : Slots) : (gridOf f).map Prod.snd = (owners f).map fun p : ℕ => 2 * (p : ℤ) + 2 := by
  suffices h : ∀ (f : Slots) (k : ℕ), (pointsFrom k f).map Prod.snd = (owners f).map fun p : ℕ => 2 * (p : ℤ) + 2 from h f 0
  intro f
  induction f with
  | nil => intro k; rfl
  | cons c f ih =>
    intro k
    cases c with
    | none => exact ih _
    | some p => exact congrArg _ (ih _)

theorem length_gridOf (f : Slots) : (gridOf f).length = (owners f).length := by
  rw [← List.length_map (f := Prod.snd), heights_eq, List.length_map]

theorem heights_nodup {n : ℕ} {f : Slots} (h : Proper n f) : ((gridOf f).map Prod.snd).Nodup := by
  rw [heights_eq]
  exact h.1.map fun p q e => by simpa using e

theorem mem_owners {f : Slots} {p : ℕ} : p ∈ owners f ↔ ∃ k : ℕ, f[k]? = some (some p) := by
  rw [owners, List.mem_filterMap, ← List.mem_iff_getElem?]
  exact ⟨fun ⟨c, h, e⟩ => (show c = some p from e) ▸ h, fun h => ⟨_, h, rfl⟩⟩

/-- All points are inside the grid, with even coordinates. -/
theorem gridOf_bounds {n : ℕ} {f : Slots} (h : Proper n f) :
    ∀ z ∈ gridOf f, (2 ≤ z.1 ∧ z.1 ≤ wide f ∧ 2 ≤ z.2 ∧ z.2 ≤ 2 * n) ∧ Even z.1 ∧ Even z.2 := by
  intro z hz
  obtain ⟨k, p, hk, rfl⟩ := mem_gridOf.1 hz
  have h1 := h.2 p (mem_owners.2 ⟨k, hk⟩)
  have h2 : k < f.length := (List.getElem?_eq_some_iff.1 hk).1
  refine ⟨?_, ⟨(k : ℤ) + 1, by ring⟩, ⟨(p : ℤ) + 1, by ring⟩⟩
  simp only [wide]
  omega

theorem Proper.length_le {n : ℕ} {f : Slots} (h : Proper n f) : (owners f).length ≤ n := by
  have := (h.1.subperm (l₂ := List.range n) fun p hp => List.mem_range.2 (h.2 p hp)).length_le
  rwa [List.length_range] at this

theorem Holds.proper {A : List ℤ} {f : Slots} (h : Holds A f) : Proper A.length f := by
  exact ⟨h.1.nodup_iff.2 List.nodup_range, fun p hp => List.mem_range.1 (h.1.subset hp)⟩

/-! ### Phases -/

theorem owners_append (f g : Slots) : owners (f ++ g) = owners f ++ owners g := List.filterMap_append

theorem owners_cons (c : Option ℕ) (f : Slots) : owners (c :: f) = c.toList ++ owners f := by cases c <;> rfl

/-- The slot of a phase, and the slots before and after it. -/
theorem Phase.Ok.split {n : ℕ} {f : Slots} {z : Phase} (h : z.Ok n f) :
    ∃ X c Y, f = X ++ c :: Y ∧ X.length = z.slot := by
  have hk : z.slot < f.length := by
    unfold Phase.Ok at h
    split_ifs at h
    · exact (List.getElem?_eq_some_iff.1 h.1).1
    · exact (List.getElem?_eq_some_iff.1 h).1
  exact ⟨f.take z.slot, f[z.slot], f.drop (z.slot + 1), by rw [← List.drop_eq_getElem_cons hk, List.take_append_drop],
    List.length_take_of_le hk.le⟩

theorem Proper.act {n : ℕ} {f : Slots} {z : Phase} (h : Proper n f) (hz : z.Ok n f) : Proper n (Phase.act f z) := by
  obtain ⟨X, c, Y, rfl, hX⟩ := hz.split
  have e : Phase.act (X ++ c :: Y) z = X ++ (if z.fill then some z.idx else none) :: Y := by
    rw [Phase.act, ← hX, List.set_append_right _ _ le_rfl]; simp
  rw [e]
  have h0 : ∀ q ∈ owners X ++ owners Y, q ∈ owners (X ++ c :: Y) := fun q hq => by
    rw [owners_append, owners_cons]; simp only [List.mem_append] at hq ⊢; tauto
  have nd : (owners X ++ owners Y).Nodup := h.1.sublist (by
    rw [owners_append, owners_cons]; exact List.Sublist.append_left (List.sublist_append_right _ _) _)
  by_cases hf : z.fill = true
  · rw [if_pos hf, Proper, owners_append, owners_cons]
    rw [Phase.Ok, if_pos hf] at hz
    obtain ⟨-, h2, h3⟩ := hz
    have h4 : z.idx ∉ owners X ++ owners Y := fun hq => h3 (h0 _ hq)
    have p : (owners X ++ ((some z.idx).toList ++ owners Y)).Perm (z.idx :: (owners X ++ owners Y)) := List.perm_middle
    refine ⟨p.nodup_iff.2 (List.nodup_cons.2 ⟨h4, nd⟩), fun q hq => ?_⟩
    rcases List.mem_cons.1 (p.subset hq) with rfl | hq
    · exact h2
    · exact h.2 q (h0 q hq)
  · rw [if_neg hf, Proper, owners_append, owners_cons]
    exact ⟨nd, fun q hq => h.2 q (h0 q hq)⟩

theorem Legal.append {n : ℕ} {f : Slots} {zs zs' : List Phase} (h : Legal n f zs) (h' : Legal n (after f zs) zs') : Legal n f (zs ++ zs') := by
  induction zs generalizing f with
  | nil => exact h'
  | cons z zs ih => exact ⟨h.1, ih h.2 h'⟩

/-- **All states between the phases are proper.** -/
theorem Legal.proper {n : ℕ} {f : Slots} {zs : List Phase} (h : Legal n f zs) (hf : Proper n f) (i : ℕ) : Proper n (after f (zs.take i)) := by
  induction zs generalizing f i with
  | nil => simpa [after] using hf
  | cons z zs ih =>
    cases i with
    | zero => exact hf
    | succ i => exact ih h.2 (hf.act h.1) i

theorem pointsFrom_append (f g : Slots) : ∀ k : ℕ, pointsFrom k (f ++ g) = pointsFrom k f ++ pointsFrom (k + f.length) g := by
  induction f with
  | nil => intro k; rfl
  | cons c f ih =>
    intro k
    have e : k + 1 + f.length = k + (c :: f).length := by rw [List.length_cons]; omega
    cases c with
    | none => rw [List.cons_append, pointsFrom, pointsFrom, ih, e]
    | some p => rw [List.cons_append, pointsFrom, pointsFrom, ih, e]; rfl

/-- **A phase is one point.** -/
theorem gridOf_low {n : ℕ} {f : Slots} {z : Phase} (hz : z.Ok n f) :
    z.head ∈ gridOf (Phase.high f z) ∧ gridOf (Phase.low f z) = (gridOf (Phase.high f z)).erase z.head := by
  obtain ⟨X, c, Y, rfl, hX⟩ := hz.split
  have e : Phase.act (X ++ c :: Y) z = X ++ (if z.fill then some z.idx else none) :: Y := by
    rw [Phase.act, ← hX, List.set_append_right _ _ le_rfl]; simp
  have hc : (X ++ c :: Y)[z.slot]? = some c := by rw [← hX, List.getElem?_append_right le_rfl]; simp
  have key : z.head ∈ gridOf (X ++ some z.idx :: Y) ∧ gridOf (X ++ none :: Y) = (gridOf (X ++ some z.idx :: Y)).erase z.head := by
    have g : ∀ d : Option ℕ, gridOf (X ++ d :: Y) = gridOf X ++ pointsFrom X.length (d :: Y) := fun d => by
      have := pointsFrom_append X (d :: Y) 0
      rwa [Nat.zero_add] at this
    have h1 : pointsFrom X.length (some z.idx :: Y) = z.head :: pointsFrom (X.length + 1) Y := by rw [pointsFrom, Phase.head, hX]
    have h2 : z.head ∉ gridOf X := fun hm => by
      obtain ⟨k, p, hk, e⟩ := mem_gridOf.1 hm
      have h3 : k < X.length := (List.getElem?_eq_some_iff.1 hk).1
      have h4 := congrArg Prod.fst e
      simp only [Phase.head] at h4
      omega
    rw [g, g, h1, pointsFrom, List.erase_append_right _ h2, List.erase_cons_head]
    exact ⟨by simp, rfl⟩
  unfold Phase.low Phase.high
  rw [e]
  unfold Phase.Ok at hz
  rw [hc] at hz
  by_cases hf : z.fill = true
  · simp only [hf, if_true] at hz ⊢
    rw [Option.some.inj hz.1]; exact key
  · simp only [hf, if_false, Bool.false_eq_true] at hz ⊢
    rw [Option.some.inj hz]; exact key

/-- The score between `u` and `v` is not the same in the two states of the phase. -/
def Phase.Hits (f : Slots) (z : Phase) (u v : Point) : Prop :=
  score (gridOf (Phase.low f z)) u v < score (gridOf (Phase.high f z)) u v

instance (f : Slots) (z : Phase) (u v : Point) : Decidable (z.Hits f u v) := inferInstanceAs (Decidable (_ < _))

end RangeLIS.BelowHalf
