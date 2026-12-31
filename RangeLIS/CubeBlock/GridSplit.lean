module

public import RangeLIS.CubeBlock.GridRaw

/-!
# Two strips one after the other (`splitStmt`)

`split_wmat`: for `P ≤ C ≤ Q` the weighted continued scores from `P` to `Q` are the (max,+) product of those from `P` to `C` and from `C` to
`Q`, over **all** vertices of `C`. No sum is larger by the triangle inequality `wext_join`. One is equal: for comparable ends a vertex of `C`
that splits a longest chain (`IsCut.split_at_cut`), for other ends the vertex of `C` at the position or the key where the row starts.
With all labels this is `splitStmt`; with the labels in a set `L` it gives `productStmt` (`GridProduct`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS DirectLIS CubeOuter

namespace K1

variable {X Y : ℤ} {P C Q : ℤ → ℤ} {L : Set (Bool × ℤ)} {φ ψ : ℤ → ℤ} {Z : Grid} {u m v : Point}

/-- The end of the rectangle moves from `m` to `v`. -/
private theorem end_move (hZ : Sorted Z) (w : Wt L φ ψ) (hL : Inside L Z) (um : u ≤ m) :
    score Z u m ≤ score Z u v + max 0 (φ m.1 - φ v.1) + max 0 (ψ m.2 - ψ v.2) - max 0 (φ u.1 - φ v.1) - max 0 (ψ u.2 - ψ v.2) := by
  obtain ⟨u1, u2⟩ := u
  obtain ⟨m1, m2⟩ := m
  obtain ⟨v1, v2⟩ := v
  obtain ⟨h₁, h₂⟩ := um
  simp only at h₁ h₂
  have n := score_nonneg Z (u1, u2) (v1, v2)
  have l := lipX hZ w hL (u1, u2) (m1, m2) (a := max u1 (min v1 m1)) (b := m1) (by omega)
  have l' := lipY hZ w hL (u1, u2) (max u1 (min v1 m1), m2) (a := max u2 (min v2 m2)) (b := m2) (by omega)
  have z : score Z (m1, u2) (m1, m2) = 0 := score_zero (fun d => lt_irrefl _ d.1)
  have z' : score Z (u1, m2) (max u1 (min v1 m1), m2) = 0 := score_zero (fun d => lt_irrefl _ d.2)
  have k : score Z (u1, u2) (max u1 (min v1 m1), max u2 (min v2 m2)) ≤ score Z (u1, u2) (v1, v2) := score_mono hZ (fun r _ i j => by
    have i₁ := i.1; have i₂ := i.2; have j₁ := j.1; have j₂ := j.2
    simp only at i₁ i₂ j₁ j₂
    exact ⟨i, by change r.1 ≤ v1; omega, by change r.2 ≤ v2; omega⟩)
  have a₁ := w.monoX h₁
  have a₂ := w.monoY h₂
  have x : φ m1 - φ (max u1 (min v1 m1)) ≤ max 0 (φ m1 - φ v1) - max 0 (φ u1 - φ v1) := by
    rcases le_total v1 m1 with c | c <;> rcases le_total u1 v1 with d | d <;> have c' := w.monoX c <;> have d' := w.monoX d
    · rw [min_eq_left c, max_eq_right d]; omega
    · rw [min_eq_left c, max_eq_left d]; omega
    · rw [min_eq_right c, max_eq_right h₁]; omega
    · rw [min_eq_right c, max_eq_right h₁]; omega
  have y : ψ m2 - ψ (max u2 (min v2 m2)) ≤ max 0 (ψ m2 - ψ v2) - max 0 (ψ u2 - ψ v2) := by
    rcases le_total v2 m2 with c | c <;> rcases le_total u2 v2 with d | d <;> have c' := w.monoY c <;> have d' := w.monoY d
    · rw [min_eq_left c, max_eq_right d]; omega
    · rw [min_eq_left c, max_eq_left d]; omega
    · rw [min_eq_right c, max_eq_right h₂]; omega
    · rw [min_eq_right c, max_eq_right h₂]; omega
  simp only at l l' ⊢
  omega

/-- The start of the rectangle moves from `m` to `u`. -/
private theorem start_move (hZ : Sorted Z) (w : Wt L φ ψ) (hL : Inside L Z) (mv : m ≤ v) :
    score Z m v ≤ score Z u v + max 0 (φ u.1 - φ m.1) + max 0 (ψ u.2 - ψ m.2) - max 0 (φ u.1 - φ v.1) - max 0 (ψ u.2 - ψ v.2) := by
  obtain ⟨u1, u2⟩ := u
  obtain ⟨m1, m2⟩ := m
  obtain ⟨v1, v2⟩ := v
  obtain ⟨h₁, h₂⟩ := mv
  simp only at h₁ h₂
  have l := lipX hZ w hL (m1, m2) (v1, v2) (a := m1) (b := min v1 (max u1 m1)) (by omega)
  have l' := lipY hZ w hL (min v1 (max u1 m1), m2) (v1, v2) (a := m2) (b := min v2 (max u2 m2)) (by omega)
  have z : score Z (m1, m2) (m1, v2) = 0 := score_zero (fun d => lt_irrefl _ d.1)
  have z' : score Z (min v1 (max u1 m1), m2) (v1, m2) = 0 := score_zero (fun d => lt_irrefl _ d.2)
  have k : score Z (min v1 (max u1 m1), min v2 (max u2 m2)) (v1, v2) ≤ score Z (u1, u2) (v1, v2) := score_mono hZ (fun r _ i j => by
    have i₁ := i.1; have i₂ := i.2; have j₁ := j.1; have j₂ := j.2
    simp only at i₁ i₂ j₁ j₂
    exact ⟨⟨by change u1 < r.1; omega, by change u2 < r.2; omega⟩, j⟩)
  have a₁ := w.monoX h₁
  have a₂ := w.monoY h₂
  have x : φ (min v1 (max u1 m1)) - φ m1 ≤ max 0 (φ u1 - φ m1) - max 0 (φ u1 - φ v1) := by
    rcases le_total u1 m1 with c | c <;> rcases le_total u1 v1 with d | d <;> have c' := w.monoX c <;> have d' := w.monoX d
    · rw [max_eq_right c, min_eq_right h₁]; omega
    · rw [max_eq_right c, min_eq_right h₁]; omega
    · rw [max_eq_left c, min_eq_right d]; omega
    · rw [max_eq_left c, min_eq_left d]; omega
  have y : ψ (min v2 (max u2 m2)) - ψ m2 ≤ max 0 (ψ u2 - ψ m2) - max 0 (ψ u2 - ψ v2) := by
    rcases le_total u2 m2 with c | c <;> rcases le_total u2 v2 with d | d <;> have c' := w.monoY c <;> have d' := w.monoY d
    · rw [max_eq_right c, min_eq_right h₂]; omega
    · rw [max_eq_right c, min_eq_right h₂]; omega
    · rw [max_eq_left c, min_eq_right d]; omega
    · rw [max_eq_left c, min_eq_left d]; omega
  simp only at l l' ⊢
  omega

/-- The triangle inequality of continued scores, for all triples of vertices. -/
theorem wext_join (hZ : Sorted Z) (w : Wt L φ ψ) (hL : Inside L Z) (u m v : Point) :
    wext φ ψ Z u m + wext φ ψ Z m v ≤ wext φ ψ Z u v := by
  unfold wext
  by_cases h : u ≤ m <;> by_cases k : m ≤ v
  · have := score_join hZ h k
    have a₁ := w.monoX h.1
    have a₂ := w.monoY h.2
    have b₁ := w.monoX k.1
    have b₂ := w.monoY k.2
    omega
  · have := end_move hZ w hL h (v := v)
    rw [score_zero (p := m) (fun d => k ⟨d.1.le, d.2.le⟩)]
    have a₁ := w.monoX h.1
    have a₂ := w.monoY h.2
    omega
  · have := start_move hZ w hL k (u := u)
    rw [score_zero (q := m) (fun d => h ⟨d.1.le, d.2.le⟩)]
    have b₁ := w.monoX k.1
    have b₂ := w.monoY k.2
    omega
  · rw [score_zero (p := m) (fun d => k ⟨d.1.le, d.2.le⟩), score_zero (q := m) (fun d => h ⟨d.1.le, d.2.le⟩)]
    have := score_nonneg Z u v
    omega

/-- Two strips one after the other: a (max,+) product over all vertices of the middle cut. -/
theorem split_wmat (hZ : InGrid X Y Z) (w : Wt L φ ψ) (hL : Inside L Z) (hP : IsCut X Y P) (hC : IsCut X Y C)
    (PC : Under X Y P C) (CQ : Under X Y C Q) {s t : ℤ} (hs : IsV X Y s) (ht : IsV X Y t) :
    (∀ k, wmat φ ψ P C Z s k + wmat φ ψ C Q Z k t ≤ wmat φ ψ P Q Z s t) ∧
      ∃ k, IsV X Y k ∧ wmat φ ψ P C Z s k + wmat φ ψ C Q Z k t = wmat φ ψ P Q Z s t := by
  have join : ∀ k, wmat φ ψ P C Z s k + wmat φ ψ C Q Z k t ≤ wmat φ ψ P Q Z s t := fun k => wext_join hZ.sorted w hL _ _ _
  refine ⟨join, ?_⟩
  have s₁ := PC s hs
  have t₁ := CQ t ht
  by_cases h : vertex P s ≤ vertex Q t
  · obtain ⟨D, hD, e⟩ := realize hZ.sorted (vertex P s) (vertex Q t)
    have ds : (vertex P s).2 - (vertex P s).1 = s := by simp [vertex]
    have dt : (vertex Q t).2 - (vertex Q t).1 = t := by simp [vertex]
    obtain ⟨k, hk, a, b, sp⟩ := IsCut.split_at_cut hC (Z := Z) (fun z hz => ⟨(InGrid.diag hZ hz).1.le, (InGrid.diag hZ hz).2.le⟩)
      (v := vertex Q t) (by rwa [dt]) (by rw [dt]; exact t₁) D (vertex P s) (by rwa [ds]) (by rw [ds]; exact s₁) h hD
    refine ⟨k, hk, le_antisymm (join k) ?_⟩
    have := score_split hZ.sorted hD sp
    have a₁ := w.monoX a.1
    have a₂ := w.monoY a.2
    have b₁ := w.monoX b.1
    have b₂ := w.monoY b.2
    unfold wmat wext
    omega
  · have z : score Z (vertex P s) (vertex Q t) = 0 := score_zero (fun d => h ⟨d.1.le, d.2.le⟩)
    simp only [vertex, Prod.mk_le_mk, not_and_or, not_le] at h
    rcases le_total s t with st | ts
    · have b := IsCut.both hC hs.1 st ht.2
      have q := IsCut.both hP hs.1 st ht.2
      have p := (PC t ht).trans t₁
      obtain ⟨k, sk, kt, e⟩ := IsCut.at_pos hC hs.1 st ht.2 (a := P s) (by omega) s₁
      have hk : IsV X Y k := ⟨hs.1.trans sk, kt.trans ht.2⟩
      refine ⟨k, hk, le_antisymm (join k) ?_⟩
      have a := IsCut.both hC hs.1 sk hk.2
      have c := IsCut.both hC hk.1 kt ht.2
      have n₁ := score_nonneg Z (vertex P s) (vertex C k)
      have n₂ := score_nonneg Z (vertex C k) (vertex Q t)
      have y₁ := w.monoY (show P s + s ≤ C k + k by omega)
      have y₂ := w.monoY (show C k + k ≤ Q t + t by omega)
      unfold wmat wext
      rw [z]
      simp only [vertex, e] at *
      omega
    · have b := IsCut.both hC ht.1 ts hs.2
      have q := IsCut.both hP ht.1 ts hs.2
      have p := (PC t ht).trans t₁
      obtain ⟨k, tk, ks, e⟩ := IsCut.at_key hC ht.1 ts hs.2 (b := P s + s) (by omega) (by omega)
      have hk : IsV X Y k := ⟨ht.1.trans tk, ks.trans hs.2⟩
      refine ⟨k, hk, le_antisymm (join k) ?_⟩
      have a := IsCut.both hC hk.1 ks hs.2
      have c := IsCut.both hC ht.1 tk hk.2
      have n₁ := score_nonneg Z (vertex P s) (vertex C k)
      have n₂ := score_nonneg Z (vertex C k) (vertex Q t)
      have x₁ := w.monoX (show P s ≤ C k by omega)
      have x₂ := w.monoX (show C k ≤ Q t by omega)
      unfold wmat wext
      rw [z]
      simp only [vertex, e] at *
      omega

/-- The points of the whole strip can be used for a part of it. -/
theorem mat_eq_of_between (hZ : InGrid X Y Z) {P' Q' : ℤ → ℤ} (hP : IsCut X Y P) (hQ : IsCut X Y Q) (PP : Under X Y P' P) (QQ : Under X Y Q Q')
    {s t : ℤ} (hs : IsV X Y s) (ht : IsV X Y t) : wmat φ ψ P Q (between P Q Z) s t = wmat φ ψ P Q (between P' Q' Z) s t := by
  have e : between P Q (between P' Q' Z) = between P Q Z := by
    unfold between
    rw [List.filter_filter]
    refine List.filter_congr fun z hz => ?_
    have d := InGrid.diag hZ hz
    have a := PP _ ⟨d.1.le, d.2.le⟩
    have b := QQ _ ⟨d.1.le, d.2.le⟩
    by_cases k : Past P z ∧ ¬ Past Q z
    · have k' : Past P' z ∧ ¬ Past Q' z := by unfold Past at k ⊢; omega
      simp [k, k']
    · simp [k]
  unfold wmat wext
  rw [strip_score (InGrid.between hZ P' Q') hP hQ hs ht, e]

end K1

open K1

theorem splitStmt : SplitStmt := by
  intro X Y P C Q Z s t hZ hP hC hQ PC CQ hs ht
  have g := InGrid.between hZ P Q
  have r : Under X Y P P := fun _ _ => le_rfl
  have r' : Under X Y Q Q := fun _ _ => le_rfl
  obtain ⟨h, k, hk, e⟩ := split_wmat g wt_id (inside_univ _) hP hC PC CQ hs ht
  have a : ∀ w, IsV X Y w → mat P C Z s w = wmat id id P C (between P Q Z) s w := fun w hw => by
    rw [mat_eq]; exact mat_eq_of_between hZ hP hC r CQ hs hw
  have b : ∀ w, IsV X Y w → mat C Q Z w t = wmat id id C Q (between P Q Z) w t := fun w hw => by
    rw [mat_eq]; exact mat_eq_of_between hZ hC hQ PC r' hw ht
  refine ⟨fun w hw => ?_, k, hk, ?_⟩
  · rw [a w hw, b w hw, mat_eq]; exact h w
  · rw [a k hk, b k hk, mat_eq]; exact e

end DynLIS.CubeBlock
