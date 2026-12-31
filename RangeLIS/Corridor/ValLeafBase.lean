module

public import RangeLIS.Corridor.AlgSpec
public import RangeLIS.Corridor.Transfer
public import RangeLIS.Corridor.FrozenKer

/-!
# Leaves of the corridor tree (1): lists of runs, and present minus snapshot at a leaf

One of the two words of a leaf is empty, or nothing has changed. So present minus snapshot is monotone in the start and in the end
(`Leafy`, `leafIs_leafy`).
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V2

open Steps

/-! ### Runs that cover an interval -/

theorem Covers.le {rs : List Run} {lo hi : ℕ} (h : Covers rs lo hi) : lo ≤ hi := by
  induction rs generalizing lo with
  | nil => exact h.elim
  | cons r l ih =>
    cases l with
    | nil => exact h.2.2
    | cons s l => have := ih h.2.2; have := h.2.1; omega

/-- The runs lie in the interval, are not empty, and have the values that `runAt` says. -/
theorem Covers.mem {rs : List Run} {lo hi : ℕ} (h : Covers rs lo hi) :
    ∀ r ∈ rs, lo ≤ r.lo ∧ r.lo ≤ r.hi ∧ r.hi ≤ hi ∧ ∀ z, r.lo ≤ z → z ≤ r.hi → runAt rs z = r.val := by
  induction rs generalizing lo with
  | nil => exact h.elim
  | cons r l ih =>
    cases l with
    | nil =>
      obtain ⟨h1, h2, h3⟩ := h
      intro r' hr'
      rw [List.mem_singleton] at hr'
      subst hr'
      exact ⟨h1.ge, by omega, h2.le, fun z _ hz => by simp [runAt, hz]⟩
    | cons s l =>
      obtain ⟨h1, h2, h3⟩ := h
      have h4 := Covers.le h3
      intro r' hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact ⟨h1.ge, by omega, by omega, fun z _ hz => by simp [runAt, hz]⟩
      · obtain ⟨g1, g2, g3, g4⟩ := ih h3 r' hr'
        refine ⟨by omega, g2, g3, fun z hz hz' => ?_⟩
        have h5 : ¬ z ≤ r.hi := by omega
        rw [← g4 z hz hz']
        simp [runAt, h5]

/-- Every place of the interval is in a run. -/
theorem Covers.cover {rs : List Run} {lo hi : ℕ} (h : Covers rs lo hi) :
    ∀ z, lo ≤ z → z ≤ hi → ∃ r ∈ rs, r.lo ≤ z ∧ z ≤ r.hi := by
  induction rs generalizing lo with
  | nil => exact h.elim
  | cons r l ih =>
    cases l with
    | nil =>
      obtain ⟨h1, h2, h3⟩ := h
      exact fun z hz hz' => ⟨r, by simp, by omega, by omega⟩
    | cons s l =>
      obtain ⟨h1, h2, h3⟩ := h
      intro z hz hz'
      by_cases h4 : z ≤ r.hi
      · exact ⟨r, by simp, by omega, h4⟩
      · obtain ⟨t, ht, ht'⟩ := ih h3 z (by omega) hz'
        exact ⟨t, List.mem_cons_of_mem _ ht, ht'⟩

/-! ### Leaves -/

/-- A difference of two transfers that is `0` on the diagonal and monotone in the start and in the end: it grows with the interval, or
it falls with it. -/
def Leafy (D : ℕ → ℕ → ℤ) : Prop :=
  (∀ x, D x x = 0) ∧
    ((∀ x x' z z', x ≤ x' → z' ≤ z → D x' z' ≤ D x z) ∨ ∀ x x' z z', x ≤ x' → z' ≤ z → D x z ≤ D x' z')

theorem dirW_nil (n : ℕ) (rev : Bool) : dirW n rev [] = [] := by cases rev <;> rfl

variable {n : ℕ} {b : Leaf} {v : View}

/-- A leaf has one child, itself. -/
theorem leafIs_k (h : LeafIs n b v) : v.k = 1 := by
  obtain ⟨_, ⟨w, w', hk, _⟩, _⟩ := h
  simp [View.k, hk]

theorem leafIs_A (h : LeafIs n b v) (rev : Bool) : v.A n rev 0 = v.C n rev ∧ v.A₀ n rev 0 = v.C₀ n rev := by
  obtain ⟨_, ⟨w, w', hk, _⟩, _⟩ := h
  cases rev <;> simp [View.A, View.A₀, View.C, View.C₀, View.dirKids, View.old, View.new, dirW, hk]

/-- Present minus snapshot. -/
theorem leafDiff_val (h : LeafIs n b v) (rev : Bool) (x z : ℕ) :
    (leafDiff b rev x z).val = v.C n rev x z - v.C₀ n rev x z := by
  simp only [leafDiff, val_bind, val_pure]
  rw [h.2.2 rev, h.1.ker rev, kerAt_val, kerAt_val]
  rfl

theorem leafIs_leafy (h : LeafIs n b v) (rev : Bool) : Leafy fun x z => v.C n rev x z - v.C₀ n rev x z := by
  obtain ⟨_, ⟨w, w', hk, h1⟩, _⟩ := h
  have e : v.old = w := by simp [View.old, hk]
  have e' : v.new = w' := by simp [View.new, hk]
  refine ⟨fun x => by simp [View.C, View.C₀, T_empty], ?_⟩
  simp only [View.C, View.C₀, e, e']
  rcases h1 with rfl | rfl | ⟨_, rfl⟩
  · left
    intro x x' z z' hx hz
    simpa [dirW_nil, T_nil] using T_mono (List.Sublist.refl (dirW n rev w')) hx hz
  · right
    intro x x' z z' hx hz
    simpa [dirW_nil, T_nil] using T_mono (List.Sublist.refl (dirW n rev w)) hx hz
  · left
    intro x x' z z' _ _
    simp

end RangeLIS.Corridor.Alg.V2
