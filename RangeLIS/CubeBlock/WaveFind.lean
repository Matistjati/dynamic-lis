module

public import RangeLIS.CubeBlock.WaveDefs
public import RangeLIS.CubeBlock.WaveCross
public import RangeLIS.TreeAlgStoreBuild

/-!
# The two searches are right

**Proved here:** `locateS_val`. `T` is a strip with fixed scores at its rows, in two versions (`WaveLIS.Transfer`, `DynLIS/Cube/Wave.lean`), and
`T.Drop t` says that the best value of column `t` differs. If the look-up is right (`Leads`) and the probes are right (`Peak`), then
`T.Drop t` holds exactly for the columns of the interval that `locateS` returns.

*How.* A column that has changed rows `a … b` differs exactly if `a ≤ first` and `last ≤ b`, for the first and the last best row
(`Transfer.drop_ends`). Both best rows grow with the column (`Transfer.extremes`), and `a`, `b` fall, so each question is answered
no, …, no, yes, …, yes. Columns without changed rows are answered like the next column with some; all columns between two that differ
also differ (`Transfer.output_interval`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS DirectLIS CubeOuter

namespace K7

open RangeLIS Steps

/-! ### Binary search over integers -/

theorem search_val (P : ℕ → Steps Bool) (n : ℕ) : (TreeAlg.searchS P 0 n).val = (bsearch (fun i => (P i).val) 0 n).1 :=
  (TreeAlg.searchS_spec P 0 n ((Finset.range n).sup fun i => (P i).cost) n
    (fun i _ h => Finset.le_sup (f := fun i => (P i).cost) (Finset.mem_range.mpr h)) (by omega)).1

theorem firstS_spec (test : ℤ → Steps Bool) (lo : ℤ) (len : ℕ)
    (mono : ∀ t u, lo ≤ t → t ≤ u → u < lo + len → (test t).val = true → (test u).val = true) :
    lo ≤ (firstS test lo len).val ∧ (firstS test lo len).val ≤ lo + len ∧
      ∀ t, lo ≤ t → t < lo + len → ((firstS test lo len).val ≤ t ↔ (test t).val = true) := by
  have e : (firstS test lo len).val = lo + ((bsearch (fun i => (test (lo + i)).val) 0 len).1 : ℕ) := by
    simp only [firstS, val_bind, val_pure, search_val]
  obtain ⟨_, le, hit, miss⟩ := bsearch_spec (fun i => (test (lo + i)).val) (Nat.zero_le len)
    (fun x y _ xy yl h => mono _ _ (by omega) (by omega) (by omega) h)
  rw [e]
  refine ⟨by omega, by omega, fun t l r => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = lo + k := ⟨(t - lo).toNat, by omega⟩
  constructor
  · intro h
    exact mono _ _ (by omega) h r (hit (by omega))
  · intro h
    by_contra c
    exact Bool.noConfusion (h.symm.trans (miss k (Nat.zero_le _) (by omega)))

/-! ### Probes -/

variable {T : Transfer} {c a b lo hi : ℤ}

/-- The best value of column `c` in the rows `a … b`. -/
def Peak (T : Transfer) (c a b : ℤ) : Option ℤ → Prop
  | none => ∀ w ∈ T.live c, ¬ (a ≤ w ∧ w ≤ b)
  | some x => (∃ w ∈ T.live c, (a ≤ w ∧ w ≤ b) ∧ T.high w c = x) ∧ ∀ w ∈ T.live c, a ≤ w ∧ w ≤ b → T.high w c ≤ x

theorem less_iff {all out : Option ℤ} (hr : T.Reach c) (rows : ∀ w ∈ T.live c, lo ≤ w ∧ w ≤ hi) (h : Peak T c lo hi all) (h' : Peak T c a b out) :
    less out all = true ↔ ∀ w ∈ T.winners c, ¬ (a ≤ w ∧ w ≤ b) := by
  cases all with
  | none =>
    obtain ⟨w, hw⟩ := hr
    exact absurd (rows w hw) (h w hw)
  | some x =>
    obtain ⟨⟨w, hw, _, e⟩, mx⟩ := h
    obtain ⟨m, hm⟩ := T.wins hr
    have top : x = T.top c := by
      have a1 := T.le_top hw
      have a2 := mx m (T.win hm).1 (rows m (T.win hm).1)
      have a3 := (T.win hm).2
      omega
    cases out with
    | none => exact iff_of_true rfl fun v hv => h' v (T.win hv).1
    | some y =>
      obtain ⟨⟨v, hv, hab, ev⟩, my⟩ := h'
      simp only [less, decide_eq_true_eq]
      constructor
      · intro lt u hu hab'
        have a1 := my u (T.win hu).1 hab'
        have a2 := (T.win hu).2
        omega
      · intro no
        have a1 := T.le_top hv
        by_contra ge
        exact no v (Finset.mem_filter.mpr ⟨hv, by omega⟩) hab

theorem less_before {all out : Option ℤ} (hr : T.Reach c) (rows : ∀ w ∈ T.live c, lo ≤ w ∧ w ≤ hi) (h : Peak T c lo hi all)
    (h' : Peak T c lo (a - 1) out) : less out all = true ↔ a ≤ T.first c := by
  rw [less_iff hr rows h h']
  constructor
  · intro no
    by_contra lt
    have w := T.first_wins hr
    exact no _ w ⟨(rows _ (T.win w).1).1, by omega⟩
  · intro le w hw bad
    have := (T.win_bounds hw).1
    omega

theorem less_after {all out : Option ℤ} (hr : T.Reach c) (rows : ∀ w ∈ T.live c, lo ≤ w ∧ w ≤ hi) (h : Peak T c lo hi all)
    (h' : Peak T c (b + 1) hi out) : less out all = true ↔ T.last c ≤ b := by
  rw [less_iff hr rows h h']
  constructor
  · intro no
    by_contra lt
    have w := T.last_wins hr
    exact no _ w ⟨by omega, (rows _ (T.win w).1).2⟩
  · intro le w hw bad
    have := (T.win_bounds hw).2
    omega

/-! ### The searches -/

/-- What a look-up promises: `(g t).1` is the next column with changed rows, or beyond `Y`; the other two are its first and its last changed row. -/
structure Leads (T : Transfer) (X Y : ℤ) (g : ℤ → Guide) : Prop where
  le : ∀ t, IsV X Y t → t ≤ (g t).1
  mono : ∀ t u, IsV X Y t → IsV X Y u → t ≤ u → (g u).1 ≤ Y → (g t).1 ≤ (g u).1 ∧ (g u).2.1 ≤ (g t).2.1 ∧ (g u).2.2 ≤ (g t).2.2
  band : ∀ t, IsV X Y t → (g t).1 ≤ Y → T.Band (g t).2.1 (g t).2.2 (g t).1
  skip : ∀ t, IsV X Y t → t < (g t).1 → T.Reach t → ¬ T.Drop t

/-- The strip as the searches see it. -/
structure Scene (T : Transfer) (X Y : ℤ) (Q : ℤ → ℤ) (p : Point) (pr : ℤ → ℤ → ℤ → Steps (Option ℤ)) (q : ℤ → Steps ℤ) : Prop where
  cut : IsCut X Y Q
  reg : T.Regular
  rows : ∀ c, ∀ w ∈ T.live c, -X ≤ w ∧ w ≤ Y
  reach : ∀ c, IsV X Y c → (T.Reach c ↔ p ≤ vertex Q c)
  peak : ∀ c a b, IsV X Y c → Peak T c a b (pr c a b).val
  eye : ∀ t, (q t).val = Q t

variable {X Y : ℤ} {Q : ℤ → ℤ} {p : Point} {pr : ℤ → ℤ → ℤ → Steps (Option ℤ)} {q : ℤ → Steps ℤ} {look : ℤ → Steps Guide} {t u : ℤ}

/-- The answer of a test. -/
def Yes (T : Transfer) (Y : ℤ) (Q : ℤ → ℤ) (p : Point) (side : Bool) (g : Guide) : Prop :=
  Y < g.1 ∨ Q g.1 < p.1 ∨ (p ≤ vertex Q g.1 ∧ if side then g.2.1 ≤ T.first g.1 else g.2.2 < T.last g.1)

theorem testS_val (h : Scene T X Y Q p pr q) (hg : Leads T X Y fun t => (look t).val) (side : Bool) (ht : IsV X Y t) :
    (testS X Y pr p q look side t).val = true ↔ Yes T Y Q p side (look t).val := by
  have ge := hg.le t ht
  unfold testS Yes
  simp only [val_bind, val_ite, h.eye]
  generalize (look t).val = g at ge ⊢
  by_cases c1 : Y < g.1
  · simp [c1]
  by_cases c2 : Q g.1 < p.1
  · simp [c2]
  by_cases c3 : Q g.1 + g.1 < p.2
  · simp only [c1, c2, c3, ite_true, ite_false, val_pure, false_or, Bool.false_eq_true, false_iff, not_and]
    intro le
    exact absurd le.2 (by simp only [vertex]; omega)
  have hv : IsV X Y g.1 := ⟨ht.1.trans ge, by omega⟩
  have le : p ≤ vertex Q g.1 := ⟨by simp only [vertex]; omega, by simp only [vertex]; omega⟩
  have hr := (h.reach _ hv).mpr le
  cases side
  · have := less_after hr (h.rows _) (h.peak _ (-X) Y hv) (h.peak _ (g.2.2 + 1) Y hv)
    simp only [c1, c2, c3, le, ite_false, val_pure, false_or, true_and, Bool.false_eq_true, Bool.not_eq_true']
    rw [← Bool.not_eq_true, this, not_le]
  · have := less_before hr (h.rows _) (h.peak _ (-X) Y hv) (h.peak _ (-X) (g.2.1 - 1) hv)
    simp only [c1, c2, c3, le, ite_true, ite_false, val_pure, false_or, true_and]
    exact this

/-- No, …, no, yes, …, yes. -/
theorem yes_mono (h : Scene T X Y Q p pr q) {g : ℤ → Guide} (hg : Leads T X Y g) (side : Bool) (ht : IsV X Y t) (hu : IsV X Y u) (tu : t ≤ u)
    (y : Yes T Y Q p side (g t)) : Yes T Y Q p side (g u) := by
  by_cases far : Y < (g u).1
  · exact Or.inl far
  obtain ⟨m1, m2, m3⟩ := hg.mono t u ht hu tu (not_lt.mp far)
  have a1 := hg.le t ht
  have a2 := hg.le u hu
  have vt : IsV X Y (g t).1 := ⟨ht.1.trans a1, by omega⟩
  have vu : IsV X Y (g u).1 := ⟨hu.1.trans a2, by omega⟩
  have cm := cut_mono h.cut vt.1 m1 vu.2
  rcases y with y | y | ⟨y1, y2⟩
  · omega
  · exact Or.inr (Or.inl (by omega))
  · by_cases c : Q (g u).1 < p.1
    · exact Or.inr (Or.inl c)
    have le : p ≤ vertex Q (g u).1 := ⟨by simp only [vertex]; omega, by have := y1.2; simp only [vertex] at this ⊢; omega⟩
    refine Or.inr (Or.inr ⟨le, ?_⟩)
    have ex := T.extremes h.reg.cross m1 ((h.reach _ vt).mpr y1) ((h.reach _ vu).mpr le)
    cases side
    · simp only [Bool.false_eq_true, ite_false] at y2 ⊢
      omega
    · simp only [ite_true] at y2 ⊢
      omega

/-- A column with changed rows differs exactly if the first test says yes and the second says no. -/
theorem drop_yes (h : Scene T X Y Q p pr q) {g : ℤ → Guide} (hg : Leads T X Y g) (ht : IsV X Y t) (hY : (g t).1 ≤ Y) (hr : T.Reach (g t).1) :
    T.Drop (g t).1 ↔ Yes T Y Q p true (g t) ∧ ¬ Yes T Y Q p false (g t) := by
  have vt : IsV X Y (g t).1 := ⟨ht.1.trans (hg.le t ht), hY⟩
  have le := (h.reach _ vt).mp hr
  have l1 := le.1
  simp only [vertex] at l1
  rw [T.drop_ends h.reg.unit hr (hg.band t ht hY)]
  simp only [Yes, not_lt.mpr hY, not_lt.mpr l1, le, false_or, true_and, ite_true, Bool.false_eq_true, ite_false, not_lt]

theorem locateS_val (h : Scene T X Y Q p pr q) (hg : Leads T X Y fun t => (look t).val) (ht : IsV X Y t) (hr : T.Reach t) :
    T.Drop t ↔ ∃ I ∈ (locateS X Y pr p q look).val, I.1 ≤ t ∧ t ≤ I.2 := by
  have len : -X + ((X + Y + 1).toNat : ℤ) = Y + 1 := by have := ht.1; have := ht.2; omega
  have key : ∀ side : Bool, (-X ≤ (firstS (testS X Y pr p q look side) (-X) (X + Y + 1).toNat).val ∧
      (firstS (testS X Y pr p q look side) (-X) (X + Y + 1).toNat).val ≤ Y + 1) ∧ ∀ t, IsV X Y t →
      ((firstS (testS X Y pr p q look side) (-X) (X + Y + 1).toNat).val ≤ t ↔ Yes T Y Q p side (look t).val) := by
    intro side
    obtain ⟨a1, a3, a2⟩ := firstS_spec (testS X Y pr p q look side) (-X) (X + Y + 1).toNat (by
      intro t u l1 l2 l3 y
      have vt : IsV X Y t := ⟨l1, by omega⟩
      have vu : IsV X Y u := ⟨by omega, by omega⟩
      rw [testS_val h hg side vu]
      exact yes_mono h hg side vt vu l2 ((testS_val h hg side vt).mp y))
    exact ⟨⟨a1, a3.trans len.le⟩, fun t vt => (a2 t vt.1 (by have := vt.2; omega)).trans (testS_val h hg side vt)⟩
  obtain ⟨⟨x0, _⟩, hx⟩ := key true
  obtain ⟨⟨_, y1⟩, hy⟩ := key false
  unfold locateS
  simp only [val_bind, val_ite, val_pure]
  generalize (firstS (testS X Y pr p q look true) (-X) (X + Y + 1).toNat).val = x at *
  generalize (firstS (testS X Y pr p q look false) (-X) (X + Y + 1).toNat).val = y at *
  constructor
  · intro d
    have same : (look t).val.1 = t := le_antisymm (not_lt.mp fun lt => hg.skip t ht lt hr d) (hg.le t ht)
    have dy := drop_yes h hg ht (same.le.trans ht.2) (by simp only [same]; exact hr)
    simp only [same] at dy
    obtain ⟨d1, d2⟩ := dy.mp d
    have xt := (hx t ht).mpr d1
    have ty : t < y := not_le.mp fun c => d2 ((hy t ht).mp c)
    have vx : IsV X Y x := ⟨x0, xt.trans ht.2⟩
    have m := (hg.mono x t vx ht xt (same.le.trans ht.2)).1
    simp only [same] at m
    rw [ite_eq_left (by omega)]
    exact ⟨_, rfl, m, by simp only; omega⟩
  · rintro ⟨I, hI, l1, l2⟩
    split_ifs at hI with xy
    · obtain rfl := Option.mem_some.mp hI
      simp only at l1 l2
      -- the ends of the interval differ
      have ends : ∀ s, IsV X Y s → x ≤ s → s < y → (look s).val.1 ≤ Y ∧ T.Reach (look s).val.1 ∧ T.Drop (look s).val.1 := by
        intro s vs xs sy
        have y1 := (hx s vs).mp xs
        have y2 : ¬ Yes T Y Q p false (look s).val := fun c => absurd ((hy s vs).mpr c) (by omega)
        have near : (look s).val.1 ≤ Y := not_lt.mp fun c => y2 (Or.inl c)
        have r : T.Reach (look s).val.1 := by
          refine (h.reach _ ⟨vs.1.trans (hg.le s vs), near⟩).mpr ?_
          rcases y1 with c | c | c
          · exact absurd (Or.inl c) y2
          · exact absurd (Or.inr (Or.inl c)) y2
          · exact c.1
        exact ⟨near, r, (drop_yes h hg vs near r).mpr ⟨y1, y2⟩⟩
      have vx : IsV X Y x := ⟨x0, by omega⟩
      have vy : IsV X Y (y - 1) := ⟨by omega, by omega⟩
      obtain ⟨_, r1, e1⟩ := ends x vx le_rfl xy
      obtain ⟨_, r2, e2⟩ := ends (y - 1) vy (by omega) (by omega)
      exact T.output_interval h.reg r1 hr r2 l1 (l2.trans (hg.le (y - 1) vy)) e1 e2
    · simp at hI

end K7

end DynLIS.CubeBlock
