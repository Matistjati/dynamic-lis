module

public import RangeLIS.CubeOuter.CutPass

/-!
# The keys of each window

`parts_val`: `parts` gives the windows of the cuts (`wpairs`) in order, each with the keys it holds. `parts_mass`: all windows together hold at most
twice the keys, since a key is in at most two windows; so `parts` costs at most four steps for each key and three for each cut (`parts_cost`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O2

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps RangeLIS.SqrtAlg

variable {ks : List Point} {es : List ℤ} {a : Option ℤ} {c d : ℤ}

/-- The values do not fall. -/
abbrev Rising (ks : List Point) : Prop := ks.Pairwise fun p q => p.2 ≤ q.2

theorem rising_of_keyed (h : Keyed ks) : Rising ks := h.imp fun h => by unfold KeyLt at h; omega

theorem span_val (h : Rising ks) (c : ℤ) :
    (span c ks).val = (ks.filter fun p => decide (p.2 ≤ c), ks.filter fun p => decide (c < p.2)) := by
  induction ks with
  | nil => rfl
  | cons p ks ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    simp only [span, val_bind, val_ite, val_pure]
    split_ifs with le
    · rw [ih h2]; simp [le]
    · rw [filter_none fun z m => ?_, List.filter_eq_self.mpr fun z m => ?_]
      all_goals
        have : p.2 ≤ z.2 := by
          rcases List.mem_cons.mp m with rfl | m
          · exact le_rfl
          · exact h1 z m
        simp; omega

theorem span_cost (c : ℤ) (ks : List Point) : (span c ks).cost = (span c ks).val.1.length + 1 := by
  induction ks with
  | nil => simp [span]
  | cons p ks ih =>
    simp only [span, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure]
    split_ifs
    · simp only [List.length_cons]; omega
    · simp

theorem wpairs_length : ∀ (es : List ℤ) (a : Option ℤ), (wpairs a es).length ≤ es.length + 1
  | [], a => by simp [wpairs]
  | [_], a => by simp [wpairs]
  | c :: d :: es, a => by have := wpairs_length (d :: es) (some c); simp only [wpairs, List.length_cons] at *; omega

/-- The windows after the cut `c` start at `c` or later. -/
theorem wpairs_low : ∀ (es : List ℤ) (c : ℤ), (c :: es).Pairwise (· < ·) → ∀ u ∈ wpairs (some c) es, ∃ x, u.1 = some x ∧ c ≤ x
  | [], c, _ => by simp [wpairs]
  | [_], c, _ => by simp [wpairs]
  | e :: d :: es, c, h => by
    intro u m
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨c, rfl, le_rfl⟩
    · obtain ⟨x, hx, le⟩ := wpairs_low (d :: es) e h2 u m
      exact ⟨x, hx, (h1 e (by simp)).le.trans le⟩

/-- No window occurs twice. -/
theorem wpairs_nodup : ∀ (es : List ℤ) (a : Option ℤ), (∀ x ∈ a, ∀ c ∈ es, x < c) → es.Pairwise (· < ·) → (wpairs a es).Nodup
  | [], a, _, _ => by simp [wpairs]
  | [_], a, _, _ => by simp [wpairs]
  | c :: d :: es, a, h, s => by
    rw [wpairs, List.nodup_cons]
    refine ⟨fun m => ?_, wpairs_nodup (d :: es) (some c) (fun x hx => ?_) (List.pairwise_cons.mp s).2⟩
    · obtain ⟨x, hx, le⟩ := wpairs_low (d :: es) c s _ m
      have := h x hx c (by simp)
      omega
    · obtain rfl := Option.some.inj hx
      exact (List.pairwise_cons.mp s).1

/-- The keys of a window. -/
def keysOf (ks : List Point) (u : Option ℤ × Option ℤ) : List Point := ks.filter fun p => decide ((mkWin 0 u).Holds p.2)

theorem parts_val : ∀ (es : List ℤ) (a : Option ℤ) (ks : List Point), Rising ks → (∀ x ∈ a, ∀ p ∈ ks, x < p.2) → es.Pairwise (· < ·) →
    (parts a es ks).val = (wpairs a es).map fun u => (u, keysOf ks u) := by
  have all (a : Option ℤ) (ks : List Point) (h : ∀ x ∈ a, ∀ p ∈ ks, x < p.2) : keysOf ks (a, none) = ks :=
    List.filter_eq_self.mpr fun p m => decide_eq_true ⟨fun x hx => h x hx p m, by simp [mkWin]⟩
  intro es
  induction es with
  | nil => intro a ks _ h _; simp [parts, wpairs, all a ks h]
  | cons c es ih =>
    intro a ks hr h s
    obtain ⟨s1, s2⟩ := List.pairwise_cons.mp s
    cases es with
    | nil => simp [parts, wpairs, all a ks h]
    | cons d es =>
      simp only [parts, wpairs, val_bind, val_pure, List.map_cons]
      rw [span_val hr, span_val hr, ih (some c) _ (hr.filter _) (fun x hx p m => ?_) s2]
      · congr 1
        · congr 1
          refine List.filter_congr fun p m => decide_eq_decide.mpr ⟨fun le => ⟨fun x hx => h x hx p m, fun b hb => ?_⟩, fun g => g.2 d rfl⟩
          obtain rfl := Option.some.inj hb
          exact le
        · refine List.map_congr_left fun u m => ?_
          congr 1
          unfold keysOf
          rw [List.filter_filter]
          refine List.filter_congr fun p _ => ?_
          rw [← Bool.decide_and]
          refine decide_eq_decide.mpr ⟨fun g => g.1, fun g => ⟨g, ?_⟩⟩
          obtain ⟨x, hx, le⟩ := wpairs_low (d :: es) c s u m
          have := g.1 x hx
          omega
      · obtain rfl := Option.some.inj hx
        simpa using (List.mem_filter.mp m).2

/-- The number of keys in all windows, with repetition. -/
def mass (us : List ((Option ℤ × Option ℤ) × List Point)) : ℕ := (us.map fun u => u.2.length).sum

theorem split_length (ks : List Point) (c : ℤ) :
    (ks.filter fun p => decide (p.2 ≤ c)).length + (ks.filter fun p => decide (c < p.2)).length = ks.length := by
  rw [List.length_eq_length_filter_add (l := ks) fun p => decide (p.2 ≤ c)]
  congr 2
  exact List.filter_congr fun p _ => by simp [← decide_not]

theorem parts_mass_aux : ∀ (es : List ℤ) (a : Option ℤ) (ks : List Point) (c : ℤ), Rising ks → (c :: es).Pairwise (· < ·) →
    mass (parts a (c :: es) ks).val ≤ (ks.filter fun p => decide (p.2 ≤ c)).length + 2 * (ks.filter fun p => decide (c < p.2)).length := by
  intro es
  induction es with
  | nil => intro a ks c _ _; have := split_length ks c; simp [parts, mass]; omega
  | cons d es ih =>
    intro a ks c hr s
    have cd : c < d := (List.pairwise_cons.mp s).1 d (by simp)
    have h1 := ih (some c) (ks.filter fun p => decide (c < p.2)) d (hr.filter _) (List.pairwise_cons.mp s).2
    have h2 := split_length (ks.filter fun p => decide (c < p.2)) d
    have h3 := split_length (ks.filter fun p => decide (p.2 ≤ d)) c
    have e1 : (ks.filter fun p => decide (p.2 ≤ d)).filter (fun p => decide (p.2 ≤ c)) = ks.filter fun p => decide (p.2 ≤ c) := by
      rw [List.filter_filter]; exact List.filter_congr fun p _ => by rw [← Bool.decide_and]; exact decide_eq_decide.mpr (by omega)
    have e2 : (ks.filter fun p => decide (p.2 ≤ d)).filter (fun p => decide (c < p.2)) =
        (ks.filter fun p => decide (c < p.2)).filter fun p => decide (p.2 ≤ d) := by
      rw [List.filter_filter, List.filter_filter]; exact List.filter_congr fun p _ => Bool.and_comm _ _
    rw [e1, e2] at h3
    simp only [parts, val_bind, val_pure, mass, List.map_cons, List.sum_cons] at h1 ⊢
    rw [span_val hr, span_val hr]
    dsimp only
    omega

theorem parts_mass (hr : Rising ks) (s : es.Pairwise (· < ·)) (a : Option ℤ) : mass (parts a es ks).val ≤ 2 * ks.length := by
  cases es with
  | nil => simp [parts, mass]; omega
  | cons c es => have := parts_mass_aux es a ks c hr s; have := split_length ks c; omega

theorem parts_cost : ∀ (es : List ℤ) (a : Option ℤ) (ks : List Point), Rising ks → es.Pairwise (· < ·) →
    (parts a es ks).cost ≤ 2 * mass (parts a es ks).val + 3 * es.length + 1 := by
  intro es
  induction es with
  | nil => intro a ks _ _; simp [parts]
  | cons c es ih =>
    intro a ks hr s
    cases es with
    | nil => simp [parts]
    | cons d es =>
      have h := ih (some c) (ks.filter fun p => decide (c < p.2)) (hr.filter _) (List.pairwise_cons.mp s).2
      have cd : c < d := (List.pairwise_cons.mp s).1 d (by simp)
      have sub : (ks.filter fun p => decide (p.2 ≤ c)).length ≤ (ks.filter fun p => decide (p.2 ≤ d)).length :=
        (List.monotone_filter_right ks fun p h => by simp only [decide_eq_true_eq] at *; omega).length_le
      simp only [parts, val_bind, val_pure, cost_bind, cost_tick, cost_pure, mass, List.map_cons, List.sum_cons, span_cost, List.length_cons] at h ⊢
      rw [span_val hr, span_val hr]
      dsimp only
      omega

end DynLIS.CubeOuter.O2
