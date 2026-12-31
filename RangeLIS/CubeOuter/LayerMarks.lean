module

public import RangeLIS.CubeOuter.LayerStair

/-!
# One layer of pivots: the marks

`weightMarksStmt`, `shiftFirst`, `growthFirst`: after the change of a list of weights, of the profile, or of the points, two rows with no mark
between them have moved by the same amount. No hypotheses from other parts.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS O3

/-! ### Marks -/

/-- Only the set of the marks matters. -/
theorem O3.marked_perm {m m' : ℤ → ℤ → Option ℤ} {rows a b : List ℤ} (h : Marked m m' rows a) (hab : ∀ x ∈ a, x ∈ b) : Marked m m' rows b :=
  ⟨h.1, fun v hv v' hv' vv hb => h.2 v hv v' hv' vv fun x hx => hb x (hab x hx)⟩

theorem O3.marked_symm {m m' : ℤ → ℤ → Option ℤ} {rows a : List ℤ} (h : Marked m m' rows a) : Marked m' m rows a :=
  ⟨fun v hv j => (h.1 v hv j).symm, fun v hv v' hv' vv hb j x y x' y' h1 h2 h3 h4 => (h.2 v hv v' hv' vv hb j x' y' x y h3 h4 h1 h2).symm⟩

theorem weightMarksStmt : WeightMarksStmt := by
  intro W W' X r w ps t0 t1 h
  rw [nums_spec]
  constructor
  · intro v _ j
    unfold secondM
    split_ifs with h0
    · cases ps[v.toNat]? with
      | none => simp
      | some p => simp only [Option.bind_some]; split_ifs <;> simp
    · rfl
  · intro v hv v' hv' vv hb j x y x' y' h1 h2 h3 h4
    obtain ⟨t, ht, rfl⟩ := mem_nums.1 hv
    obtain ⟨t', ht', rfl⟩ := mem_nums.1 hv'
    have e := List.getElem?_eq_getElem ht
    have e' := List.getElem?_eq_getElem ht'
    rw [secondM_at e] at h1 h3
    rw [secondM_at e'] at h2 h4
    split_ifs at h1 h2 h3 h4
    cases h1; cases h2; cases h3; cases h4
    have a := hb t0 (by simp)
    have b := hb t1 (by simp)
    rw [h t, h t']
    split_ifs <;> omega

namespace O3

variable {D : ℤ → ℤ} {X : Grid} {V : Finset ℤ} {l r j j' v v' : ℤ} {ps : List Point} {w : Win} {p q : Point} {W : ℕ → ℤ}

def ShiftFirst : Prop := ∀ (D D' : ℤ → ℤ) (I : Jump) (X : Grid) (l : ℤ) (ps : List Point) (rows : List ℤ), Raised D D' (some I) →
  Marked (firstM D X l ps) (firstM D' X l ps) rows ((I.first + 1) :: (I.stop.toList.map (· + 1)))

def GrowthFirst : Prop := ∀ (D : ℤ → ℤ) (lo hi : Grid) (z : Point) (l r : ℤ) (ps : List Point) (w : Win) (gs : List (Option Band)) (rows : List ℤ),
  Grew lo hi z l r → (∀ v ∈ rows, w.Holds v) → (∀ p ∈ ps, w.Holds p.2) → gs.length = ps.length →
    (∀ (t : ℕ) (p : Point) (o : Option Band), ps[t]? = some p → gs[t]? = some o → ∀ i ≤ p.2, w.Covers i p.2 →
      (score hi (l, i) p ≠ score lo (l, i) p ↔ ∃ b ∈ o, b.Row i)) →
    Marked (firstM D lo l ps) (firstM D hi l ps) rows (gs.flatMap fun o => o.toList.flatMap Band.marks)

theorem firstM_none {D D' : ℤ → ℤ} {X X' : Grid} : firstM D X l ps v j = none ↔ firstM D' X' l ps v j = none := by
  unfold firstM
  split_ifs with h0
  · cases ps[min j.toNat (ps.length - 1)]? with
    | none => simp
    | some p => simp only [Option.bind_some]; split_ifs <;> simp
  · rfl

theorem firstM_some {x : ℤ} (h : firstM D X l ps v j = some x) :
    ∃ p, ps[min j.toNat (ps.length - 1)]? = some p ∧ 0 ≤ j ∧ v ≤ p.2 ∧ x = entry D X l (v - 1) p := by
  obtain ⟨h0, p, hp, hv⟩ := firstM_ne (by rw [h]; simp : firstM D X l ps v j ≠ none)
  rw [firstM_eq h0 hp, ite_eq_left hv] at h
  cases h
  exact ⟨p, hp, h0, hv, rfl⟩

theorem shiftFirst : ShiftFirst := by
  intro D D' I X l ps rows h
  refine ⟨fun v _ j => firstM_none, ?_⟩
  intro v hv v' hv' vv hb j x y x' y' h1 h2 h3 h4
  obtain ⟨p, hp, h0, -, rfl⟩ := firstM_some h1
  obtain ⟨p2, hp2, -, -, rfl⟩ := firstM_some h2
  obtain ⟨p3, hp3, -, -, rfl⟩ := firstM_some h3
  obtain ⟨p4, hp4, -, -, rfl⟩ := firstM_some h4
  rw [hp] at hp2 hp3 hp4; cases hp2; cases hp3; cases hp4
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

theorem growthFirst : GrowthFirst := by
  intro D lo hi z l r ps w gs rows hg hr hp hlen h
  refine ⟨fun v _ j => firstM_none, ?_⟩
  intro v hv v' hv' vv hb j x y x' y' h1 h2 h3 h4
  obtain ⟨p, hp1, h0, hv1, rfl⟩ := firstM_some h1
  obtain ⟨p2, hp2, -, hv2, rfl⟩ := firstM_some h2
  obtain ⟨p3, hp3, -, -, rfl⟩ := firstM_some h3
  obtain ⟨p4, hp4, -, -, rfl⟩ := firstM_some h4
  rw [hp1] at hp2 hp3 hp4; cases hp2; cases hp3; cases hp4
  have hk := (List.getElem?_eq_some_iff.1 hp1).1
  obtain ⟨o, ho⟩ : ∃ o, gs[min j.toNat (ps.length - 1)]? = some o := ⟨_, List.getElem?_eq_getElem (hlen ▸ hk)⟩
  have hpp := hp p (List.mem_of_getElem? hp1)
  have cov : ∀ u ∈ rows, w.Covers (u - 1) p.2 := fun u hu => ⟨fun a ha => by have := (hr u hu).1 a ha; omega, hpp.2⟩
  have e := h _ p o hp1 ho (v - 1) (by omega) (cov v hv)
  have e' := h _ p o hp1 ho (v' - 1) (by omega) (cov v' hv')
  have a := score_erase_le hg.sorted z (l, v - 1) p
  have a' := score_erase_le hg.sorted z (l, v' - 1) p
  have b := score_erase_unit hg.sorted z (l, v - 1) p
  have b' := score_erase_unit hg.sorted z (l, v' - 1) p
  rw [← hg.eq] at a a' b b'
  have same : (∃ b ∈ o, b.Row (v - 1)) ↔ ∃ b ∈ o, b.Row (v' - 1) := by
    cases o with
    | none => simp
    | some b =>
      have mem : ∀ m ∈ b.marks, m ∈ gs.flatMap fun o => o.toList.flatMap Band.marks := fun m hm =>
        List.mem_flatMap.2 ⟨some b, List.mem_of_getElem? ho, by simpa using hm⟩
      have c := hb (b.r1 + 2) (mem _ (by simp [Band.marks]))
      unfold Band.Row
      cases hr0 : b.r0 with
      | none => simp [hr0]; omega
      | some c0 =>
        have c' := hb (c0 + 1) (mem _ (by simp [Band.marks, hr0]))
        simp [hr0]; omega
  rw [← same] at e'
  unfold entry
  by_cases hs : ∃ b ∈ o, b.Row (v - 1)
  · have := e.2 hs; have := e'.2 hs; omega
  · have := not_not.1 (mt e.1 hs); have := not_not.1 (mt e'.1 hs); omega

end O3

end DynLIS.CubeOuter
