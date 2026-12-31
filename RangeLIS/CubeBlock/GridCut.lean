module

public import RangeLIS.CubeBlock.Contracts

/-!
# cuts, and points between two cuts (`stripStmt`)

A cut goes up or west in unit steps, so along the diagonals its position falls and its key rises, each by at most the number of steps
(`IsCut.anti`, `IsCut.mono`). Two consequences are used everywhere:

* a rectangle whose lower corner is on `P` and whose upper corner is on `Q` has all its points between `P` and `Q` (`stripStmt`);
* a chain from a point under a cut to a point on its far side leaves a vertex of the cut free to split it (`split_at_cut`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS DirectLIS CubeOuter

namespace K1

variable {X Y : ℤ} {C P Q : ℤ → ℤ}

theorem IsCut.both (h : IsCut X Y C) {s t : ℤ} (hs : -X ≤ s) (st : s ≤ t) (ht : t ≤ Y) : C t ≤ C s ∧ C s + s ≤ C t + t := by
  induction t, st using Int.leInduction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ t st ih =>
    have := ih (by omega)
    rcases h.step t (by omega) (by omega) with e | e <;> omega

/-- Positions fall along a cut. -/
theorem IsCut.anti (h : IsCut X Y C) {s t : ℤ} (hs : -X ≤ s) (st : s ≤ t) (ht : t ≤ Y) : C t ≤ C s := (IsCut.both h hs st ht).1

/-- Keys rise along a cut. -/
theorem IsCut.mono (h : IsCut X Y C) {s t : ℤ} (hs : -X ≤ s) (st : s ≤ t) (ht : t ≤ Y) : C s + s ≤ C t + t := (IsCut.both h hs st ht).2

theorem IsCut.box (h : IsCut X Y C) {s : ℤ} (hs : IsV X Y s) : 0 ≤ C s ∧ C s ≤ X ∧ 0 ≤ C s + s ∧ C s + s ≤ Y := by
  have a := IsCut.both h le_rfl hs.1 hs.2
  have b := IsCut.both h hs.1 hs.2 le_rfl
  rw [h.first] at a
  rw [h.last] at b
  omega

theorem IsCut.nw (h : IsCut X Y C) {s t : ℤ} (hs : IsV X Y s) (ht : IsV X Y t) (st : s ≤ t) : NW (vertex C s) (vertex C t) :=
  IsCut.both h hs.1 st ht.2

/-- A cut takes every position between two of its positions. -/
theorem IsCut.at_pos (h : IsCut X Y C) {s t a : ℤ} (hs : -X ≤ s) (st : s ≤ t) (ht : t ≤ Y) (h₁ : C t ≤ a) (h₂ : a ≤ C s) :
    ∃ w, s ≤ w ∧ w ≤ t ∧ C w = a := by
  induction t, st using Int.leInduction with
  | base => exact ⟨s, le_rfl, le_rfl, le_antisymm h₁ h₂⟩
  | succ t st ih =>
    rcases eq_or_lt_of_le h₁ with e | e
    · exact ⟨t + 1, by omega, le_rfl, e⟩
    · obtain ⟨w, a, b, c⟩ := ih (by omega) (by rcases h.step t (by omega) (by omega) with e | e <;> omega)
      exact ⟨w, a, by omega, c⟩

/-- A cut takes every key between two of its keys. -/
theorem IsCut.at_key (h : IsCut X Y C) {s t b : ℤ} (hs : -X ≤ s) (st : s ≤ t) (ht : t ≤ Y) (h₁ : C s + s ≤ b) (h₂ : b ≤ C t + t) :
    ∃ w, s ≤ w ∧ w ≤ t ∧ C w + w = b := by
  induction t, st using Int.leInduction with
  | base => exact ⟨s, le_rfl, le_rfl, le_antisymm h₁ h₂⟩
  | succ t st ih =>
    rcases eq_or_lt_of_le h₂ with e | e
    · exact ⟨t + 1, by omega, le_rfl, e.symm⟩
    · obtain ⟨w, a, b, c⟩ := ih (by omega) (by rcases h.step t (by omega) (by omega) with e | e <;> omega)
      exact ⟨w, a, by omega, c⟩

/-- A step from a point under the cut to one on its far side can stop on the cut. -/
theorem IsCut.cross (h : IsCut X Y C) {l r : Point} (hl : IsV X Y (l.2 - l.1)) (hr : IsV X Y (r.2 - r.1)) (lr : l ≤ r)
    (h₁ : l.1 ≤ C (l.2 - l.1)) (h₂ : C (r.2 - r.1) ≤ r.1) : ∃ w, IsV X Y w ∧ l ≤ vertex C w ∧ vertex C w ≤ r := by
  obtain ⟨l1, l2⟩ := l
  obtain ⟨r1, r2⟩ := r
  obtain ⟨lr1, lr2⟩ := lr
  simp only [IsV, vertex, Prod.mk_le_mk] at *
  rcases le_total (l2 - l1) (r2 - r1) with d | d
  · by_cases k : C (l2 - l1) ≤ r1
    · have := IsCut.both h hl.1 d hr.2
      exact ⟨l2 - l1, hl, by omega, by omega⟩
    · obtain ⟨w, a, b, c⟩ := IsCut.at_pos h hl.1 d hr.2 h₂ (by omega)
      have u := IsCut.both h hl.1 a (by omega)
      have v := IsCut.both h (by omega) b hr.2
      exact ⟨w, by omega, by omega, by omega⟩
  · by_cases k : C (l2 - l1) + (l2 - l1) ≤ r2
    · have := IsCut.both h hr.1 d hl.2
      exact ⟨l2 - l1, hl, by omega, by omega⟩
    · obtain ⟨w, a, b, c⟩ := IsCut.at_key h hr.1 d hl.2 (show _ ≤ r2 by omega) (by omega)
      have u := IsCut.both h hr.1 a (by omega)
      have v := IsCut.both h (by omega) b hl.2
      exact ⟨w, by omega, by omega, by omega⟩

/-- A chain from under a cut to its far side splits at a vertex of the cut. -/
theorem IsCut.split_at_cut (h : IsCut X Y C) {Z : Grid} (hZ : ∀ z ∈ Z, IsV X Y (z.2 - z.1)) {v : Point} (hv : IsV X Y (v.2 - v.1))
    (v₁ : C (v.2 - v.1) ≤ v.1) (D : List Point) : ∀ u : Point, IsV X Y (u.2 - u.1) → u.1 ≤ C (u.2 - u.1) → u ≤ v → Fits Z u v D →
      ∃ w, IsV X Y w ∧ u ≤ vertex C w ∧ vertex C w ≤ v ∧ Split D (vertex C w) := by
  induction D with
  | nil =>
    intro u hu u₁ uv _
    obtain ⟨w, a, b, c⟩ := IsCut.cross h hu hv uv u₁ v₁
    exact ⟨w, a, b, c, by simp [Split]⟩
  | cons a D ih =>
    intro u hu u₁ uv hD
    obtain ⟨ao, rest⟩ := List.pairwise_cons.mp hD.1
    obtain ⟨am, ua, av⟩ := hD.2 a (List.mem_cons_self ..)
    by_cases past : a.1 ≤ C (a.2 - a.1)
    · obtain ⟨w, i, j, k, l⟩ := ih a (hZ a am) past av ⟨rest, fun z hz => ⟨(hD.2 z (List.mem_cons_of_mem _ hz)).1, ao z hz,
        (hD.2 z (List.mem_cons_of_mem _ hz)).2.2⟩⟩
      refine ⟨w, i, le_trans ⟨ua.1.le, ua.2.le⟩ j, k, ?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inl j
      · exact l r hr
    · have ha := hZ a am
      have e : (a.2 - 1) - (a.1 - 1) = a.2 - a.1 := by ring
      obtain ⟨w, i, j, k⟩ := IsCut.cross h (l := u) (r := (a.1 - 1, a.2 - 1)) hu (by simpa only [e] using ha)
        ⟨by have := ua.1; change u.1 ≤ a.1 - 1; omega, by have := ua.2; change u.2 ≤ a.2 - 1; omega⟩ u₁
        (by simp only [e]; omega)
      have k₁ : (vertex C w).1 ≤ a.1 - 1 := k.1
      have k₂ : (vertex C w).2 ≤ a.2 - 1 := k.2
      have da : Dom (vertex C w) a := ⟨by omega, by omega⟩
      refine ⟨w, i, j, ⟨da.1.le.trans av.1, da.2.le.trans av.2⟩, ?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inr da
      · exact Or.inr ⟨da.1.trans (ao r hr).1, da.2.trans (ao r hr).2⟩

/-! ### Points between cuts -/

theorem mem_between {Z : Grid} {z : Point} : z ∈ between P Q Z ↔ z ∈ Z ∧ Past P z ∧ ¬ Past Q z := by
  simp [between]

theorem InGrid.diag {Z : Grid} (h : InGrid X Y Z) {z : Point} (hz : z ∈ Z) : -X < z.2 - z.1 ∧ z.2 - z.1 < Y := by
  have := h.box z hz
  omega

theorem InGrid.filter {Z : Grid} (h : InGrid X Y Z) (p : Point → Bool) : InGrid X Y (Z.filter p) :=
  ⟨h.sorted.filter _, h.keys.sublist (List.filter_sublist.map _), fun z hz => h.box z (List.mem_of_mem_filter hz)⟩

theorem InGrid.between {Z : Grid} (h : InGrid X Y Z) (P Q : ℤ → ℤ) : InGrid X Y (between P Q Z) := InGrid.filter h _

/-- A point strictly above a vertex of the cut in both coordinates is past the cut. -/
theorem IsCut.past_of_dom (h : IsCut X Y C) {s : ℤ} (hs : IsV X Y s) {z : Point} (hz : IsV X Y (z.2 - z.1)) (d : Dom (vertex C s) z) :
    Past C z := by
  obtain ⟨d₁, d₂⟩ := d
  simp only [vertex] at d₁ d₂
  unfold Past
  rcases le_total s (z.2 - z.1) with k | k
  · have := IsCut.both h hs.1 k hz.2
    omega
  · have := IsCut.both h hz.1 k hs.2
    omega

/-- A point at or below a vertex of the cut is not past it. -/
theorem IsCut.not_past_of_le (h : IsCut X Y C) {t : ℤ} (ht : IsV X Y t) {z : Point} (hz : IsV X Y (z.2 - z.1)) (d : z ≤ vertex C t) :
    ¬ Past C z := by
  obtain ⟨d₁, d₂⟩ := d
  simp only [vertex] at d₁ d₂
  unfold Past
  rcases le_total t (z.2 - z.1) with k | k
  · have := IsCut.both h ht.1 k hz.2
    omega
  · have := IsCut.both h hz.1 k ht.2
    omega

/-- The points of a rectangle from `P` to `Q` are between the cuts; comparability is not needed. -/
theorem strip_score {Z : Grid} (hZ : InGrid X Y Z) (hP : IsCut X Y P) (hQ : IsCut X Y Q) {s t : ℤ} (hs : IsV X Y s) (ht : IsV X Y t) :
    score Z (vertex P s) (vertex Q t) = score (between P Q Z) (vertex P s) (vertex Q t) := by
  have key : ∀ z ∈ Z, (interior (vertex P s) (vertex Q t) z && decide (Past P z ∧ ¬ Past Q z)) = interior (vertex P s) (vertex Q t) z := by
    intro z hz
    have d := InGrid.diag hZ hz
    have d' : IsV X Y (z.2 - z.1) := ⟨d.1.le, d.2.le⟩
    by_cases i : interior (vertex P s) (vertex Q t) z = true
    · have j := of_decide_eq_true i
      have a := IsCut.past_of_dom hP hs d' ⟨j.1, j.2.1⟩
      have b := IsCut.not_past_of_le hQ ht d' ⟨j.2.2.1, j.2.2.2⟩
      simp [i, a, b]
    · simp [i]
  have e : (between P Q Z).filter (interior (vertex P s) (vertex Q t)) = Z.filter (interior (vertex P s) (vertex Q t)) := by
    unfold between
    rw [List.filter_filter]
    refine List.filter_congr fun z hz => ?_
    exact key z hz
  unfold score
  rw [e]

end K1

theorem stripStmt : StripStmt := fun _ _ _ _ _ _ _ hZ hP hQ hs ht _ => K1.strip_score hZ hP hQ hs ht

end DynLIS.CubeBlock
