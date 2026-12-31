module

public import RangeLIS.CubeOuter.ColumnBase

/-!
# One short window: the matrix of the row trees, and the marks

Pure mathematics, no hypotheses. The matrix `shortM` has the row values `v` (threshold `v - 1`) as rows and the values `j` as columns; its entry
is the best chain that enters at the threshold and ends at a value `≤ j`.

* `shortStairStmt : ShortStairStmt`: it is a staircase as a row tree needs it. The inequality is the uncrossing of `S5.cross`; a column between
  two keys looks like the key before it, because no point of the strip has a value in between.
* After a change of the profile, or of the points, two rows with no mark between them have moved by the same amount in every column. The clauses
  on `firstM` are `Layer*.lean`.
* `skipShort`: a change of the profile with no end inside the window needs no mark at all.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS

namespace O4

variable {D D' : ℤ → ℤ} {X X' : Grid} {V : Finset ℤ} {l r j j' v v' x : ℤ} {w : Win} {rows a b : List ℤ} {m m' : ℤ → ℤ → Option ℤ}

/-! ### Reading the matrix -/

theorem clamp_mono (h : j ≤ j') : w.clamp j ≤ w.clamp j' := by
  unfold Win.clamp
  cases w.b with
  | none => simpa using h
  | some b => simpa using by omega

theorem clamp_le_self : w.clamp j ≤ j := by
  unfold Win.clamp
  cases w.b with
  | none => simp
  | some b => simp

theorem clamp_le (h : ∀ b ∈ w.b, v ≤ b) : v ≤ w.clamp j ↔ v ≤ j := by
  unfold Win.clamp
  cases e : w.b with
  | none => rfl
  | some b => have := h b (by simp [e]); simp; omega

theorem clamp_end : ∀ b ∈ w.b, w.clamp j ≤ b := by
  intro b hb
  unfold Win.clamp
  rw [show w.b = some b from hb]
  simp

theorem clamp_eq (h : ∀ b ∈ w.b, j ≤ b) : w.clamp j = j := le_antisymm clamp_le_self ((clamp_le h).2 le_rfl)

theorem shortM_none : shortM D X l r w v j = none ↔ ¬ v ≤ w.clamp j := by unfold shortM; split_ifs with h <;> simp [h]

theorem shortM_some : shortM D X l r w v j = some x ↔ v ≤ w.clamp j ∧ entry D X l (v - 1) (r, w.clamp j) = x := by
  unfold shortM; split_ifs with h <;> simp [h]

/-- A row of the window and a column see a pair that the window covers. -/
theorem covers_row (hv : w.Holds v) : w.Covers (v - 1) (w.clamp j) := ⟨fun a ha => by have := hv.1 a ha; omega, clamp_end⟩

end O4

open O4

theorem shortStairStmt : ShortStairStmt := by
  intro V rows D X l r w hX _ hrow hsort hV
  refine ⟨hsort, ?_, ?_, ?_, ?_⟩
  · intro v hv j hj
    have := hj v (hrow v hv)
    have := clamp_le_self (w := w) (j := j)
    rw [shortM_none]; omega
  · intro v hv j j' jj hc
    have hh := (hrow v hv).2
    have hn := hc v (hrow v hv)
    have e : v ≤ w.clamp j ↔ v ≤ w.clamp j' := by rw [clamp_le hh.2, clamp_le hh.2]; omega
    unfold shortM
    by_cases h : v ≤ w.clamp j
    · rw [ite_eq_left h, ite_eq_left (e.1 h)]
      unfold entry
      congr 2
      apply S5.score_congr
      intro z hz
      simp only [Dom, Prod.le_def]
      constructor
      · rintro ⟨h3, h4, h5⟩
        exact ⟨h3, h4, h5.trans (clamp_mono jj)⟩
      · rintro ⟨h3, h4, h5⟩
        refine ⟨h3, h4, ?_⟩
        by_contra h6
        have hb : ∀ b ∈ w.b, z.2 ≤ b := fun b hb => h5.trans (clamp_end b hb)
        refine hc z.2 ⟨hV z hz h3.1 h4, fun a ha => ?_, hb⟩ ⟨by rw [clamp_le hb] at h6; omega, (clamp_le hb).1 h5⟩
        have := hh.1 a ha; have := h3.2; omega
    · rw [ite_eq_right h, ite_eq_right (mt e.2 h)]
  · intro v _ v' _ j j' vv jj h
    have h1 := not_not.1 (mt shortM_none.2 h)
    have h2 := clamp_mono (w := w) jj
    simp only [ne_eq, shortM_none, not_not]
    omega
  · intro v _ v' _ j j' vv jj x y z u h1 h2 h3 h4
    obtain ⟨-, rfl⟩ := shortM_some.1 h1
    obtain ⟨h5, rfl⟩ := shortM_some.1 h2
    obtain ⟨-, rfl⟩ := shortM_some.1 h3
    obtain ⟨-, rfl⟩ := shortM_some.1 h4
    exact S5.cross hX (by omega) ⟨le_rfl, clamp_mono jj⟩ (by simp only; omega)

namespace O4

variable {D D' : ℤ → ℤ} {X X' : Grid} {V : Finset ℤ} {l r j j' v v' x : ℤ} {w : Win} {rows a b : List ℤ} {m m' : ℤ → ℤ → Option ℤ}

/-! ### Marks -/

/-- Only the set of the marks matters. -/
theorem marked_mono (h : Marked m m' rows a) (hab : ∀ x ∈ a, x ∈ b) : Marked m m' rows b :=
  ⟨h.1, fun v hv v' hv' vv hb => h.2 v hv v' hv' vv fun x hx => hb x (hab x hx)⟩

theorem marked_symm (h : Marked m m' rows a) : Marked m' m rows a :=
  ⟨fun v hv j => (h.1 v hv j).symm, fun v hv v' hv' vv hb j x y x' y' h1 h2 h3 h4 => (h.2 v hv v' hv' vv hb j x' y' x y h3 h4 h1 h2).symm⟩

/-- What has to be shown for the marks of `shortM`. -/
theorem marked_short (h : ∀ v ∈ rows, ∀ v' ∈ rows, v ≤ v' → (∀ b ∈ a, ¬ (v < b ∧ b ≤ v')) → ∀ j, v' ≤ w.clamp j →
      entry D' X' l (v - 1) (r, w.clamp j) - entry D X l (v - 1) (r, w.clamp j) =
        entry D' X' l (v' - 1) (r, w.clamp j) - entry D X l (v' - 1) (r, w.clamp j)) :
    Marked (shortM D X l r w) (shortM D' X' l r w) rows a := by
  refine ⟨fun v _ j => by rw [shortM_none, shortM_none], fun v hv v' hv' vv hb j x y x' y' h1 h2 h3 h4 => ?_⟩
  obtain ⟨-, rfl⟩ := shortM_some.1 h1
  obtain ⟨h5, rfl⟩ := shortM_some.1 h2
  obtain ⟨-, rfl⟩ := shortM_some.1 h3
  obtain ⟨-, rfl⟩ := shortM_some.1 h4
  have := h v hv v' hv' vv hb j h5
  omega

def ShiftShort : Prop := ∀ (D D' : ℤ → ℤ) (I : Jump) (X : Grid) (l r : ℤ) (w : Win) (rows : List ℤ), Raised D D' (some I) →
  Marked (shortM D X l r w) (shortM D' X l r w) rows ((I.first + 1) :: (I.stop.toList.map (· + 1)))

theorem shiftShort : ShiftShort := by
  intro D D' I X l r w rows h
  refine marked_short fun v _ v' _ vv hb j _ => ?_
  rw [S5.entry_bump h, S5.entry_bump h, S5.bump_some, S5.bump_some]
  have e : I.At (v - 1) ↔ I.At (v' - 1) := by
    have a := hb (I.first + 1) (by simp)
    unfold Jump.At
    cases hs : I.stop with
    | none => simp; omega
    | some b =>
      have b' := hb (b + 1) (by simp [hs])
      simp; omega
  simp only [e]; ring

/-- No end of the interval in the window: nothing to repair. -/
theorem skipShort (hs : SkipStmt) {I : Jump} (h : Raised D D' (some I)) (h1 : ¬ w.Holds I.first) (h2 : ∀ b ∈ I.stop, ¬ w.Holds b)
    (hr : ∀ v ∈ rows, w.Holds v) : Marked (shortM D X l r w) (shortM D' X l r w) rows [] := by
  refine marked_short fun v hv v' hv' vv _ j _ => ?_
  have := hs w I (v - 1) (v' - 1) h1 h2 (by omega)
    ⟨fun a ha => by have := (hr v hv).1 a ha; omega, fun b hb => by have := (hr v' hv').2 b hb; omega⟩
  rw [S5.entry_bump h, S5.entry_bump h, this]; ring

def GrowthShort : Prop := ∀ (D : ℤ → ℤ) (lo hi : Grid) (z : Point) (l r : ℤ) (w : Win) (bs : List Band) (rows : List ℤ), Grew lo hi z l r →
  (∀ v ∈ rows, w.Holds v) → IsBands w lo hi l r bs → Marked (shortM D lo l r w) (shortM D hi l r w) rows (bs.flatMap Band.marks)

theorem growthShort : GrowthShort := by
  intro D lo hi z l r w bs rows hg hr hb
  refine marked_short fun v hv v' hv' vv hm j hj => ?_
  have e := hb.1 (v - 1) (w.clamp j) (by omega) (covers_row (hr v hv))
  have e' := hb.1 (v' - 1) (w.clamp j) (by omega) (covers_row (hr v' hv'))
  have a := score_erase_le hg.sorted z (l, v - 1) (r, w.clamp j)
  have a' := score_erase_le hg.sorted z (l, v' - 1) (r, w.clamp j)
  have b := score_erase_unit hg.sorted z (l, v - 1) (r, w.clamp j)
  have b' := score_erase_unit hg.sorted z (l, v' - 1) (r, w.clamp j)
  rw [← hg.eq] at a a' b b'
  have same : (∃ b ∈ bs, b.Col (w.clamp j) ∧ b.Row (v - 1)) ↔ ∃ b ∈ bs, b.Col (w.clamp j) ∧ b.Row (v' - 1) := by
    refine exists_congr fun b => and_congr_right fun hbs => and_congr_right fun _ => ?_
    have c := hm (b.r1 + 2) (List.mem_flatMap.2 ⟨b, hbs, by simp [Band.marks]⟩)
    unfold Band.Row
    cases hr0 : b.r0 with
    | none => simp; omega
    | some c0 =>
      have c' := hm (c0 + 1) (List.mem_flatMap.2 ⟨b, hbs, by simp [Band.marks, hr0]⟩)
      simp; omega
  rw [← same] at e'
  unfold entry
  by_cases hs : ∃ b ∈ bs, b.Col (w.clamp j) ∧ b.Row (v - 1)
  · have := e.2 hs; have := e'.2 hs; omega
  · have := not_not.1 (mt e.1 hs); have := not_not.1 (mt e'.1 hs); omega

end O4

end DynLIS.CubeOuter
