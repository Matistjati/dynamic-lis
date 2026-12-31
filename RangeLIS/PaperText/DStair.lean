import RangeLIS.PaperText.DBridge

/-!
# Staircases: the facts that the text states in Section "Points and staircases", and the split lemma

`Γ(s)` is the only vertex of `Γ` on its diagonal, the positions fall and the keys rise along `Γ`, "under" on the
diagonal is the same as "`u ≤ Γ(t)` for any `t`", and the vertices past `Γ` are strictly above `Γ` on their diagonal.
`split` is Lemma "Split" of the text (`lem:cut-split`), from the library's `IsCut.split_at_cut`.
-/

namespace RangeLIS.PaperText.Legs

open DynLIS WaveLIS DynLIS.CubeBlock

variable {M Y : ℕ} (Γ : Staircase M Y)

theorem Staircase.diag {s : ℕ} (hs : s ≤ M + Y) : (Γ s).2 - (Γ s).1 = (s : ℤ) - M := by
  induction s with
  | zero => rw [Γ.start]; simp
  | succ s ih =>
    have := ih (by omega)
    rcases Γ.step s (by omega) with h | h <;> rw [h] <;> push_cast <;> omega

/-- Along a staircase positions do not increase and keys do not decrease. -/
theorem Staircase.nw {s t : ℕ} (hst : s ≤ t) (ht : t ≤ M + Y) : NorthWest (Γ s) (Γ t) := by
  induction t, hst using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ t hst ih =>
    have := ih (by omega)
    have h1 := this.1
    have h2 := this.2
    rcases Γ.step t (by omega) with h | h <;> rw [h] <;> exact ⟨by simp only; omega, by simp only; omega⟩

theorem Staircase.vert {s : ℕ} (hs : s ≤ M + Y) : IsVertex M Y (Γ s) := by
  have h1 := Γ.nw (Nat.zero_le s) hs
  have h2 := Γ.nw hs le_rfl
  rw [Γ.start] at h1
  rw [Γ.stop] at h2
  exact ⟨h2.1, h1.1, h1.2, h2.2⟩

variable {Γ}

/-- The text: "A vertex `u` on this diagonal is *under* `Γ` if `u ≤ Γ(s)` … If `u ≤ Γ(t)` for any `t`, then `u` is
under `Γ`." -/
theorem under_iff_diag {u : Pair} {s : ℕ} (hs : s ≤ M + Y) (hu : u.2 - u.1 = (s : ℤ) - M) :
    Under Γ u ↔ u ≤ Γ s := by
  constructor
  · rintro ⟨t, ht, h⟩
    have d1 := Γ.diag hs
    have d2 := Γ.diag ht
    obtain ⟨h1, h2⟩ := h
    rcases le_total s t with hst | hst
    · have := Γ.nw hst ht
      have a := this.1; have b := this.2
      exact ⟨by omega, by omega⟩
    · have := Γ.nw hst hs
      have a := this.1; have b := this.2
      exact ⟨by omega, by omega⟩
  · intro h; exact ⟨s, hs, h⟩

/-- "otherwise it is *past* `Γ`; then `u > Γ(s)`". -/
theorem slt_of_past {u : Pair} {s : ℕ} (hs : s ≤ M + Y) (hu : u.2 - u.1 = (s : ℤ) - M) (h : ¬ Under Γ u) :
    Γ s ≺ u := by
  rw [under_iff_diag hs hu] at h
  have d1 := Γ.diag hs
  rcases not_and_or.mp (show ¬ (u.1 ≤ (Γ s).1 ∧ u.2 ≤ (Γ s).2) from h) with h' | h'
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩

/-- The number of the diagonal of a vertex. -/
def dg (M : ℕ) (u : Pair) : ℕ := (u.2 - u.1 + M).toNat

theorem dg_le {u : Pair} (h : IsVertex M Y u) : dg M u ≤ M + Y := by
  obtain ⟨h1, h2, h3, h4⟩ := h; unfold dg; omega

theorem dg_eq {u : Pair} (h : IsVertex M Y u) : u.2 - u.1 = ((dg M u : ℕ) : ℤ) - M := by
  obtain ⟨h1, h2, h3, h4⟩ := h; unfold dg; omega

/-- A vertex strictly above a vertex of `Γ` is past `Γ`. -/
theorem past_of_slt {s : ℕ} (hs : s ≤ M + Y) {u : Pair} (h : Γ s ≺ u) : ¬ Under Γ u := by
  rintro ⟨t, ht, h1, h2⟩
  obtain ⟨h3, h4⟩ := h
  rcases le_total s t with hst | hst
  · have := (Γ.nw hst ht).1; omega
  · have := (Γ.nw hst hs).2; omega

theorem under_mono {u v : Pair} (h : u ≤ v) (hv : Under Γ v) : Under Γ u := by
  obtain ⟨t, ht, h'⟩ := hv; exact ⟨t, ht, h.trans h'⟩

theorem under_of_stLe {Γ' : Staircase M Y} (h : StLe Γ Γ') {u : Pair} (hu : Under Γ u) : Under Γ' u := by
  obtain ⟨t, ht, h'⟩ := hu; exact ⟨t, ht, h'.trans (h t ht)⟩

/-- `Γ ≤ Γ'` if everything under `Γ` is under `Γ'`. -/
theorem stLe_of_under {Γ' : Staircase M Y} (h : ∀ s ≤ M + Y, Under Γ' (Γ s)) : StLe Γ Γ' := fun s hs =>
  (under_iff_diag hs (Γ.diag hs)).mp (h s hs)

theorem PointSet.isVertex {P : Finset Pair} (h : PointSet M Y P) {c : Pair} (hc : c ∈ P) : IsVertex M Y c := by
  have h1 := h.pos c hc; have h2 := h.key c hc
  exact ⟨by omega, h1.2, by omega, h2.2⟩

theorem PointSet.mono {P Q : Finset Pair} (h : PointSet M Y P) (hQ : Q ⊆ P) : PointSet M Y Q :=
  ⟨fun c hc => h.pos c (hQ hc), fun c hc => h.key c (hQ hc),
    fun c hc c' hc' e => h.injPos c (hQ hc) c' (hQ hc') e, fun c hc c' hc' e => h.injKey c (hQ hc) c' (hQ hc') e⟩

/-! ### The staircase as a cut of the library -/

/-- The library's cut: the position on the diagonal `s = key - position`. -/
def cutOf (Γ : Staircase M Y) (s : ℤ) : ℤ := (Γ (s + M).toNat).1

theorem cutOf_at {s : ℕ} : cutOf Γ ((s : ℤ) - M) = (Γ s).1 := by
  unfold cutOf; congr 2; simp

theorem isCut : IsCut (M : ℤ) (Y : ℤ) (cutOf Γ) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold cutOf; simp [Γ.start]
  · unfold cutOf
    have : ((Y : ℤ) + M).toNat = M + Y := by omega
    rw [this, Γ.stop]
  · intro s h1 h2
    unfold cutOf
    have : (s + 1 + M).toNat = (s + M).toNat + 1 := by omega
    rw [this]
    rcases Γ.step (s + M).toNat (by omega) with h | h
    · right; rw [h]
    · left; rw [h]

theorem vertex_cutOf {s : ℕ} (hs : s ≤ M + Y) : vertex (cutOf Γ) ((s : ℤ) - M) = Γ s := by
  unfold vertex
  rw [cutOf_at]
  have := Γ.diag hs
  exact Prod.ext rfl (by simp only; omega)

/-- **lem:cut-split**: for `u` under `Γ` and `v` past `Γ` or on it, some vertex of `Γ` divides a longest chain. -/
theorem split {P : Finset Pair} (hP : PointSet M Y P) (Γ : Staircase M Y) {u v : Pair} (hu : IsVertex M Y u)
    (hv : IsVertex M Y v) (huv : u ≤ v) (h1 : Under Γ u) (h2 : ¬ Under Γ v ∨ OnSt Γ v) :
    ∃ s ≤ M + Y, u ≤ Γ s ∧ Γ s ≤ v ∧ ch P u (Γ s) + ch P (Γ s) v = ch P u v := by
  have inj : InjPos P := hP.injPos
  have hZ := gridOf_sorted inj
  obtain ⟨D, hD, e⟩ := realize hZ u v
  have du := dg_eq hu
  have dv := dg_eq hv
  have lu := dg_le hu
  have lv := dg_le hv
  have ju : u.1 ≤ cutOf Γ (u.2 - u.1) := by
    rw [du, cutOf_at]; exact ((under_iff_diag lu du).mp h1).1
  have jv : cutOf Γ (v.2 - v.1) ≤ v.1 := by
    rw [dv, cutOf_at]
    rcases h2 with h2 | ⟨s, hs, h2⟩
    · exact (slt_of_past lv dv h2).1.le
    · have := Γ.diag hs
      rw [h2] at this
      have e' : s = dg M v := by omega
      rw [← e', h2]
  obtain ⟨w, hw, a, b, c⟩ := K1.IsCut.split_at_cut (isCut (Γ := Γ)) (Z := gridOf P) (fun z hz => by
      have := hP.isVertex (mem_gridOf.mp hz)
      obtain ⟨a1, a2, a3, a4⟩ := this
      constructor <;> omega) (v := v) (by constructor <;> omega) jv D u (by constructor <;> omega) ju huv hD
  obtain ⟨hw1, hw2⟩ := hw
  have hs : (w + M).toNat ≤ M + Y := by omega
  have ew : vertex (cutOf Γ) w = Γ (w + M).toNat := by
    have := vertex_cutOf (Γ := Γ) hs
    rwa [show (((w + M).toNat : ℕ) : ℤ) - M = w by omega] at this
  rw [ew] at a b c
  refine ⟨_, hs, a, b, le_antisymm (ch_join inj _ _ _) ?_⟩
  have := score_split hZ hD c
  rw [ch_eq_ext inj, ch_eq_ext inj, ch_eq_ext inj]
  unfold ext
  rw [ite_eq_left huv, ite_eq_left a, ite_eq_left b, e]
  exact this

end RangeLIS.PaperText.Legs
