module

public import DynLIS.Cube.WaveGrid

/-!
# Signed interval propagation on finite, partially feasible matrices

Rows and columns are labelled by integers in their respective orders. An
empty column is never queried. A change is always described from the higher
version to the lower version. This covers both signs of a live edit.
-/

@[expose] public section

set_option autoImplicit false

namespace WaveLIS

/-- All values and both extreme argmax choices use actual finite maxima.
The default 0 is used only for empty domains. -/
def value (s : Finset ℤ) (f : ℤ → ℤ) : ℤ :=
  if h : s.Nonempty then s.sup' h f else 0

def left (s : Finset ℤ) : ℤ := if h : s.Nonempty then s.min' h else 0

def right (s : Finset ℤ) : ℤ := if h : s.Nonempty then s.max' h else 0

variable {s : Finset ℤ} {i k j l : ℤ}

theorem mem_left (h : s.Nonempty) : left s ∈ s := by
  rw [left, dite_eq_left h]
  exact s.min'_mem h

theorem mem_right (h : s.Nonempty) : right s ∈ s := by
  rw [right, dite_eq_left h]
  exact s.max'_mem h

theorem left_le (h : i ∈ s) : left s ≤ i := by
  rw [left, dite_eq_left (show s.Nonempty from ⟨i,h⟩)]
  exact s.min'_le i h

theorem le_right (h : i ∈ s) : i ≤ right s := by
  rw [right, dite_eq_left (show s.Nonempty from ⟨i,h⟩)]
  exact s.le_max' i h

theorem le_value (f : ℤ → ℤ) (h : i ∈ s) : f i ≤ value s f := by
  rw [value, dite_eq_left (show s.Nonempty from ⟨i,h⟩)]
  exact Finset.le_sup' f h

theorem attained (f : ℤ → ℤ) (h : s.Nonempty) : ∃ a ∈ s, f a = value s f := by
  rw [value, dite_eq_left h]
  obtain ⟨a, ha, e⟩ := Finset.exists_mem_eq_sup' h f
  exact ⟨a, ha, e.symm⟩

abbrev Matrix := ℤ → ℤ → ℤ

structure Transfer where
  rows : Finset ℤ
  live : ℤ → Finset ℤ
  sub : ∀ j, live j ⊆ rows
  high : Matrix
  low : Matrix

namespace Transfer

variable (T : Transfer)

/-- Feasibility and anti-Monge are needed only on crossed feasible pairs. -/
def Cross : Prop :=
  ∀ ⦃i k j l : ℤ⦄, i ≤ k → j ≤ l → i ∈ T.live l → k ∈ T.live j →
    i ∈ T.live j ∧ k ∈ T.live l ∧
    T.high i l + T.high k j ≤ T.high i j + T.high k l

def UnitChange : Prop :=
  ∀ i j, T.low i j ≤ T.high i j ∧ T.high i j ≤ T.low i j + 1

/-- For aligned changed entries, every entry in the rectangle between
them changes. This condition is stronger than row and column convexity. -/
def Box : Prop :=
  ∀ ⦃a b c d : ℤ⦄, T.low a b < T.high a b → T.low c d < T.high c d →
    ∀ ⦃i j : ℤ⦄, a ≤ i → i ≤ c → b ≤ j → j ≤ d → T.low i j < T.high i j

structure Regular : Prop where
  cross : T.Cross
  unit : T.UnitChange
  box : T.Box

def Reach (j : ℤ) : Prop := (T.live j).Nonempty

def top (j : ℤ) : ℤ := value (T.live j) (fun i => T.high i j)

def bottom (j : ℤ) : ℤ := value (T.live j) (fun i => T.low i j)

def winners (j : ℤ) : Finset ℤ := (T.live j).filter (fun i => T.high i j = T.top j)

def first (j : ℤ) : ℤ := left (T.winners j)

def last (j : ℤ) : ℤ := right (T.winners j)

def Drop (j : ℤ) : Prop := T.bottom j < T.top j

theorem le_top (h : i ∈ T.live j) : T.high i j ≤ T.top j :=
  le_value (fun a => T.high a j) h

theorem le_bottom (h : i ∈ T.live j) : T.low i j ≤ T.bottom j :=
  le_value (fun a => T.low a j) h

theorem win (h : i ∈ T.winners j) : i ∈ T.live j ∧ T.high i j = T.top j :=
  Finset.mem_filter.mp h

theorem wins (h : T.Reach j) : (T.winners j).Nonempty := by
  obtain ⟨i, hi, e⟩ := attained (fun a => T.high a j) h
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, e⟩⟩

theorem first_wins (h : T.Reach j) : T.first j ∈ T.winners j := mem_left (T.wins h)

theorem last_wins (h : T.Reach j) : T.last j ∈ T.winners j := mem_right (T.wins h)

theorem win_bounds (h : i ∈ T.winners j) : T.first j ≤ i ∧ i ≤ T.last j :=
  ⟨left_le h, le_right h⟩

theorem uncross (m : T.Cross) (ik : i ≤ k) (jl : j ≤ l)
    (il : i ∈ T.winners l) (kj : k ∈ T.winners j) :
    i ∈ T.winners j ∧ k ∈ T.winners l := by
  obtain ⟨fi, ei⟩ := T.win il
  obtain ⟨fk, ek⟩ := T.win kj
  obtain ⟨ij, kl, e⟩ := m ik jl fi fk
  have bi := T.le_top ij
  have bk := T.le_top kl
  exact ⟨Finset.mem_filter.mpr ⟨ij, by omega⟩, Finset.mem_filter.mpr ⟨kl, by omega⟩⟩

/-- The two extreme winning row indices are nondecreasing. Ties are allowed. -/
theorem extremes (m : T.Cross) (jl : j ≤ l) (hj : T.Reach j) (hl : T.Reach l) :
    T.first j ≤ T.first l ∧ T.last j ≤ T.last l := by
  constructor
  · by_contra! h
    have h' := (T.uncross m h.le jl (T.first_wins hl) (T.first_wins hj)).1
    exact h.not_ge (T.win_bounds h').1
  · by_contra! h
    have h' := (T.uncross m h.le jl (T.last_wins hl) (T.last_wins hj)).2
    exact h.not_ge (T.win_bounds h').2

theorem unit_out (h : T.UnitChange) (hj : T.Reach j) :
    T.bottom j ≤ T.top j ∧ T.top j ≤ T.bottom j + 1 := by
  obtain ⟨a, ha, ea⟩ := attained (fun i => T.low i j) hj
  change T.low a j = T.bottom j at ea
  obtain ⟨b, hb, eb⟩ := attained (fun i => T.high i j) hj
  change T.high b j = T.top j at eb
  have h₁ := (h a j).1
  have h₂ := (h b j).2
  have h₃ := T.le_top ha
  have h₄ := T.le_bottom hb
  omega

/-- Test the higher version, including every tied maximizer. -/
theorem drop_iff_all (h : T.UnitChange) (hj : T.Reach j) :
    T.Drop j ↔ ∀ i ∈ T.winners j, T.low i j < T.high i j := by
  unfold Drop
  constructor
  · intro d i hi
    obtain ⟨hm, he⟩ := T.win hi
    exact (T.le_bottom hm).trans_lt (d.trans_eq he.symm)
  · intro all
    obtain ⟨i, hi, e⟩ := attained (fun a => T.low a j) hj
    change T.low i j = T.bottom j at e
    have b := T.le_top hi
    have a := (h i j).1
    by_contra! hn
    have := all i (Finset.mem_filter.mpr ⟨hi, by omega⟩)
    omega

/-- On every reachable intermediate column, an output drop at both ends
forces another output drop. This includes intermediate columns that have
not been explicitly enumerated by a search. -/
theorem output_interval (h : T.Regular) (hj : T.Reach j) (hk : T.Reach k)
    (hl : T.Reach l) (jk : j ≤ k) (kl : k ≤ l) (dj : T.Drop j) (dl : T.Drop l) :
    T.Drop k := by
  have a := (T.drop_iff_all h.unit hj).mp dj _ (T.first_wins hj)
  have b := (T.drop_iff_all h.unit hl).mp dl _ (T.last_wins hl)
  apply (T.drop_iff_all h.unit hk).mpr
  intro i hi
  exact h.box a b ((T.extremes h.cross jk hj hk).1.trans (T.win_bounds hi).1)
    ((T.win_bounds hi).2.trans (T.extremes h.cross kl hk hl).2) jk kl

/-- The mask on feasible rows is a closed interval with these endpoints,
possibly empty. The endpoints need not themselves be feasible. -/
def Band (a b : ℤ) (j : ℤ) : Prop :=
  ∀ i ∈ T.live j, T.low i j < T.high i j ↔ a ≤ i ∧ i ≤ b

/-- Two high-state probes characterize the output change. -/
theorem drop_ends (h : T.UnitChange) (hj : T.Reach j)
    {a b : ℤ} (e : T.Band a b j) :
    T.Drop j ↔ a ≤ T.first j ∧ T.last j ≤ b := by
  rw [T.drop_iff_all h hj]
  constructor
  · intro all
    have fst := T.first_wins hj
    have lst := T.last_wins hj
    exact ⟨((e _ (T.win fst).1).mp (all _ fst)).1, ((e _ (T.win lst).1).mp (all _ lst)).2⟩
  · rintro ⟨fa, lb⟩ i hi
    exact (e i (T.win hi).1).mpr ⟨fa.trans (T.win_bounds hi).1, (T.win_bounds hi).2.trans lb⟩

/-- For arbitrary input scores. Subtracting one from a stated
interval of a row score subtracts one from every entry of those rows. -/
def lowerRows (a b : ℤ) : Transfer :=
  { T with low := fun i j => T.high i j - (if a ≤ i ∧ i ≤ b then 1 else 0) }

theorem lower_band (a b j : ℤ) : (T.lowerRows a b).Band a b j := by
  intro i _
  simp only [lowerRows]
  split <;> omega

theorem lower_regular (m : T.Cross) (a b : ℤ) : (T.lowerRows a b).Regular := by
  refine ⟨m, ?_, ?_⟩
  · intro i j
    simp only [lowerRows]
    split <;> omega
  · intro i₀ j₀ i₁ j₁ h₀ h₁ i j hli hir _ _
    simp only [lowerRows] at h₀ h₁ ⊢
    split_ifs at h₀ h₁ ⊢ <;> omega

end Transfer

/-- Staircase order can have equal consecutive x or y coordinates. -/
def Stair (u : ℤ → Point) : Prop := ∀ ⦃i k : ℤ⦄, i ≤ k → NW (u i) (u k)

/-- Actual strict-LIS scores with arbitrary finite incoming integers.
The rows at a column are selected by coordinatewise feasibility. -/
def edit (X : List Point) (z : Point) (R : Finset ℤ)
    (u v : ℤ → Point) (f : ℤ → ℤ) : Transfer where
  rows := R
  live := fun j => R.filter (fun i => u i ≤ v j)
  sub := fun _ => Finset.filter_subset _ _
  high := fun i j => f i + score X (u i) (v j)
  low := fun i j => f i + score (X.erase z) (u i) (v j)

/-- The assumptions of all propagation lemmas are theorems for this grid.
A deletion goes high to low. An insertion reads the same result in reverse. -/
theorem edit_regular {X : List Point} (hX : Sorted X) (z : Point) (R : Finset ℤ)
    {u v : ℤ → Point} (hu : Stair u) (hv : Stair v) (f : ℤ → ℤ) :
    (edit X z R u v f).Regular := by
  constructor
  · intro i k j l ik jl il kj
    obtain ⟨ri, fi⟩ := Finset.mem_filter.mp il
    obtain ⟨rk, fk⟩ := Finset.mem_filter.mp kj
    obtain ⟨ij, kl, e⟩ := grid_monge hX (hu ik) (hv jl) fi fk
    refine ⟨Finset.mem_filter.mpr ⟨ri, ij⟩, Finset.mem_filter.mpr ⟨rk, kl⟩, ?_⟩
    simp only [edit]
    omega
  · intro i j
    have a := score_erase_le hX z (u i) (v j)
    have b := score_erase_unit hX z (u i) (v j)
    simp only [edit]
    omega
  · intro a b c d ha hb i j ai ic bj jd
    simp only [edit, add_lt_add_iff_left] at ha hb ⊢
    exact point_box hX ha hb (hu ai) (hu ic) (hv bj) (hv jd)

end WaveLIS
