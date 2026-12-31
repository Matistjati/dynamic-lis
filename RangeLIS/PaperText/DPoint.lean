import RangeLIS.PaperText.DStair

/-!
# One more point, and the steps of a staircase through a position and a key

* `walk_west`, `walk_north`: every position in `[1,M]` has one step to the west through it, every key one step north.
* `ch_insert`, `gain_dom`, `gain_box`: Lemma "One point" of the text (`lem:one-point`); the box form comes from the
  library's `WaveLIS.point_box` and gives the intervals of rows and of columns and their monotonicity.
-/

namespace RangeLIS.PaperText.Legs

open DynLIS WaveLIS DynLIS.CubeBlock

variable {M Y : ℕ}

/-! ### Steps -/

/-- The step of `Γ` through the position `j`. -/
theorem walk_west (Γ : Staircase M Y) {j : ℤ} (h1 : 1 ≤ j) (h2 : j ≤ M) :
    ∃ ξ, WestAt Γ ξ j ∧ ∀ s ≤ M + Y, (Γ s).1 < j ↔ ξ ≤ s := by
  have hex : ∃ s, s ≤ M + Y ∧ (Γ s).1 < j := ⟨M + Y, le_rfl, by rw [Γ.stop]; simp only; omega⟩
  classical
  have hs := Nat.find_spec hex
  have hm : ∀ m < Nat.find hex, ¬ (m ≤ M + Y ∧ (Γ m).1 < j) := fun m hm => Nat.find_min hex hm
  generalize Nat.find hex = ξ at hs hm
  have h0 : ξ ≠ 0 := by
    rintro rfl; have := hs.2; rw [Γ.start] at this; simp only at this; omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hk := hm k (by omega)
  have hk' : j ≤ (Γ k).1 := by by_contra h; exact hk ⟨by omega, by omega⟩
  have hst := Γ.step k (by omega)
  have e : (Γ (k + 1)).1 = (Γ k).1 - 1 := by
    rcases hst with h | h
    · rw [h]
    · have := hs.2; simp only [Nat.succ_eq_add_one] at this; rw [h] at this; simp only at this; omega
  have hs2 : (Γ (k + 1)).1 < j := hs.2
  refine ⟨k + 1, ⟨by omega, hs.1, ?_, ?_⟩, fun s hsN => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [Nat.add_sub_cancel]; omega
  · omega
  · by_contra hc; exact hm s (by omega) ⟨hsN, h⟩
  · have := (Γ.nw h hsN).1; omega

/-- The step of `Γ` through the key `k`. -/
theorem walk_north (Γ : Staircase M Y) {k : ℤ} (h1 : 1 ≤ k) (h2 : k ≤ Y) :
    ∃ ξ, NorthAt Γ ξ k ∧ ∀ s ≤ M + Y, k ≤ (Γ s).2 ↔ ξ ≤ s := by
  have hex : ∃ s, s ≤ M + Y ∧ k ≤ (Γ s).2 := ⟨M + Y, le_rfl, by rw [Γ.stop]; simp only; omega⟩
  classical
  have hs := Nat.find_spec hex
  have hm : ∀ m < Nat.find hex, ¬ (m ≤ M + Y ∧ k ≤ (Γ m).2) := fun m hm => Nat.find_min hex hm
  generalize Nat.find hex = ξ at hs hm
  have h0 : ξ ≠ 0 := by
    rintro rfl; have := hs.2; rw [Γ.start] at this; simp only at this; omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hk := hm i (by omega)
  have hk' : (Γ i).2 < k := by by_contra h; exact hk ⟨by omega, by omega⟩
  have hst := Γ.step i (by omega)
  have hs2 : k ≤ (Γ (i + 1)).2 := hs.2
  have e : (Γ (i + 1)).2 = (Γ i).2 + 1 := by
    rcases hst with h | h
    · rw [h] at hs2; simp only at hs2; omega
    · rw [h]
  refine ⟨i + 1, ⟨by omega, hs.1, ?_, ?_⟩, fun s hsN => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [Nat.add_sub_cancel]; omega
  · omega
  · by_contra hc; exact hm s (by omega) ⟨hsN, h⟩
  · have := (Γ.nw h hsN).2; omega

theorem WestAt.unique {Γ : Staircase M Y} {ξ ξ' : ℕ} {j : ℤ} (h : WestAt Γ ξ j) (h' : WestAt Γ ξ' j) : ξ = ξ' := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  obtain ⟨b1, b2, b3, b4⟩ := h'
  rcases lt_trichotomy ξ ξ' with hl | hl | hl
  · have := (Γ.nw (show ξ ≤ ξ' - 1 by omega) (by omega)).1; omega
  · exact hl
  · have := (Γ.nw (show ξ' ≤ ξ - 1 by omega) (by omega)).1; omega

theorem NorthAt.unique {Γ : Staircase M Y} {ξ ξ' : ℕ} {k : ℤ} (h : NorthAt Γ ξ k) (h' : NorthAt Γ ξ' k) :
    ξ = ξ' := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  obtain ⟨b1, b2, b3, b4⟩ := h'
  rcases lt_trichotomy ξ ξ' with hl | hl | hl
  · have := (Γ.nw (show ξ ≤ ξ' - 1 by omega) (by omega)).2; omega
  · exact hl
  · have := (Γ.nw (show ξ' ≤ ξ - 1 by omega) (by omega)).2; omega

/-- "`[s₀,s₁] = {s : Γ(s) < c}`.  Step `s₀` of `Γ` goes west through `j*`, and step `s₁+1` goes north through `k*`." -/
theorem rows_box (Γ : Staircase M Y) {c : Pair} (h1 : 1 ≤ c.1 ∧ c.1 ≤ M) (h2 : 1 ≤ c.2 ∧ c.2 ≤ Y)
    (h : ¬ Under Γ c) : ∃ s₀ s₁, WestAt Γ s₀ c.1 ∧ NorthAt Γ (s₁ + 1) c.2 ∧ s₀ ≤ s₁ ∧
      ∀ s ≤ M + Y, Γ s ≺ c ↔ s₀ ≤ s ∧ s ≤ s₁ := by
  obtain ⟨a, ha, ha'⟩ := walk_west Γ h1.1 h1.2
  obtain ⟨b, hb, hb'⟩ := walk_north Γ h2.1 h2.2
  have hb1 := hb.1
  have hv : IsVertex M Y c := ⟨by omega, h1.2, by omega, h2.2⟩
  have hd := slt_of_past (dg_le hv) (dg_eq hv) h
  have e1 := (ha' _ (dg_le hv)).mp hd.1
  have e2 : ¬ b ≤ dg M c := fun h' => by have := (hb' _ (dg_le hv)).mpr h'; have := hd.2; omega
  refine ⟨a, b - 1, ha, by rwa [Nat.sub_add_cancel hb1], by omega, fun s hs => ⟨fun h' => ?_, fun h' => ?_⟩⟩
  · have := (ha' s hs).mp h'.1
    have : ¬ b ≤ s := fun h'' => by have := (hb' s hs).mpr h''; have := h'.2; omega
    omega
  · refine ⟨(ha' s hs).mpr h'.1, ?_⟩
    by_contra h''
    have := (hb' s hs).mp (by omega); omega

/-- "`[t₀,t₁] = {t : c ≤ Γ'(t)}`.  Step `t₀` of `Γ'` goes north through `k*`, and step `t₁+1` goes west through
`j*`." -/
theorem cols_box (Γ' : Staircase M Y) {c : Pair} (h1 : 1 ≤ c.1 ∧ c.1 ≤ M) (h2 : 1 ≤ c.2 ∧ c.2 ≤ Y)
    (h : Under Γ' c) : ∃ t₀ t₁, NorthAt Γ' t₀ c.2 ∧ WestAt Γ' (t₁ + 1) c.1 ∧ t₀ ≤ t₁ ∧
      ∀ t ≤ M + Y, c ≤ Γ' t ↔ t₀ ≤ t ∧ t ≤ t₁ := by
  obtain ⟨a, ha, ha'⟩ := walk_west Γ' h1.1 h1.2
  obtain ⟨b, hb, hb'⟩ := walk_north Γ' h2.1 h2.2
  have ha1 := ha.1
  obtain ⟨t, ht, hct⟩ := h
  have e1 : ¬ a ≤ t := fun h' => by have := (ha' _ ht).mpr h'; have := hct.1; omega
  have e2 := (hb' _ ht).mp hct.2
  refine ⟨b, a - 1, hb, by rwa [Nat.sub_add_cancel ha1], by omega, fun s hs => ⟨fun h' => ?_, fun h' => ?_⟩⟩
  · have := (hb' s hs).mp h'.2
    have : ¬ a ≤ s := fun h'' => by have := (ha' s hs).mpr h''; have := h'.1; omega
    omega
  · refine ⟨?_, (hb' s hs).mpr h'.1⟩
    by_contra h''
    have := (ha' s hs).mp (by omega); omega

/-! ### One more point -/

variable {A : Finset Pair} {c u v : Pair}

theorem len_insert_le (A : Finset Pair) (c : Pair) : len (insert c A) ≤ len A + 1 := by
  rw [len_le_iff]
  intro C hC hc
  have h1 : C.erase c ⊆ A := by
    intro x hx
    rw [Finset.mem_erase] at hx
    exact (Finset.mem_insert.mp (hC hx.2)).resolve_left hx.1
  have h2 := card_le_len h1 fun x hx y hy => hc x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
  have := Finset.pred_card_le_card_erase (s := C) (a := c)
  omega

/-- "Then `K↑ - K↓ ∈ {0,1}`, and it is `0` unless `Γ(s) < c ≤ Γ'(t)`." -/
theorem ch_insert (A : Finset Pair) (c u v : Pair) :
    ch (insert c A) u v = ch A u v ∨ (ch (insert c A) u v = ch A u v + 1 ∧ u ≺ c ∧ c ≤ v) := by
  by_cases h : u ≺ c ∧ c ≤ v
  · have huv : u ≤ v := ⟨h.1.1.le.trans h.2.1, h.1.2.le.trans h.2.2⟩
    unfold ch
    rw [ite_eq_left huv, ite_eq_left huv, Finset.filter_insert, ite_eq_left h]
    have h1 := len_insert_le (A.filter fun c => u ≺ c ∧ c ≤ v) c
    have h2 := len_mono (Finset.subset_insert c (A.filter fun c => u ≺ c ∧ c ≤ v))
    rcases Nat.lt_or_ge (len (A.filter fun c => u ≺ c ∧ c ≤ v))
      (len (insert c (A.filter fun c => u ≺ c ∧ c ≤ v))) with h3 | h3
    · right; exact ⟨by omega, h⟩
    · left; omega
  · left
    apply ch_congr
    intro x hx hx'
    rw [Finset.mem_insert]
    constructor
    · rintro (rfl | hx'')
      · exact absurd ⟨hx, hx'⟩ h
      · exact hx''
    · exact Or.inr

/-- The score from `u` to `v` changes when `c` appears. -/
def Gain (A : Finset Pair) (c u v : Pair) : Prop := ch (insert c A) u v ≠ ch A u v

theorem Gain.eq (h : Gain A c u v) : ch (insert c A) u v = ch A u v + 1 :=
  ((ch_insert A c u v).resolve_left h).1

theorem Gain.dom (h : Gain A c u v) : u ≺ c ∧ c ≤ v := ((ch_insert A c u v).resolve_left h).2

theorem not_gain (h : ¬ Gain A c u v) : ch (insert c A) u v = ch A u v := not_not.mp h

theorem score_subset {X X' : List Pair} (hX : Sorted X) (hX' : Sorted X') (h : ∀ z ∈ X, z ∈ X') (p q : Pair) :
    score X p q ≤ score X' p q := by
  obtain ⟨D, hD, e⟩ := realize hX p q
  rw [e]
  exact fits_le hX' ⟨hD.1, fun z hz => ⟨h z (hD.2 z hz).1, (hD.2 z hz).2⟩⟩

theorem gain_iff_changed (hc : c ∉ A) (h : InjPos (insert c A)) :
    Gain A c u v ↔ Changed (gridOf (insert c A)) c u v ∧ u ≤ v := by
  have hA : InjPos A := h.mono (Finset.subset_insert _ _)
  have s1 := gridOf_sorted h
  have s2 := gridOf_sorted hA
  have e : score ((gridOf (insert c A)).erase c) u v = score (gridOf A) u v := by
    have s3 := sorted_erase s1 c
    have nd := gridOf_nodup (insert c A)
    apply le_antisymm
    · refine score_subset s3 s2 (fun z hz => ?_) u v
      rw [nd.mem_erase_iff, mem_gridOf, Finset.mem_insert] at hz
      exact mem_gridOf.mpr (hz.2.resolve_left hz.1)
    · refine score_subset s2 s3 (fun z hz => ?_) u v
      rw [mem_gridOf] at hz
      rw [nd.mem_erase_iff, mem_gridOf, Finset.mem_insert]
      exact ⟨fun e => hc (e ▸ hz), Or.inr hz⟩
  constructor
  · intro hg
    have hd := hg.dom
    have huv : u ≤ v := ⟨hd.1.1.le.trans hd.2.1, hd.1.2.le.trans hd.2.2⟩
    have := hg.eq
    rw [ch_eq_ext h, ch_eq_ext hA] at this
    unfold ext at this
    rw [ite_eq_left huv, ite_eq_left huv] at this
    refine ⟨?_, huv⟩
    unfold Changed; rw [e]; omega
  · rintro ⟨hch, huv⟩
    unfold Changed at hch; rw [e] at hch
    unfold Gain
    rw [ch_eq_ext h, ch_eq_ext hA]
    unfold ext
    rw [ite_eq_left huv, ite_eq_left huv]
    omega

/-- If `(a,b)` and `(e,d)` gain, then so does everything between them: `p` between the starts and `q` between the
ends, all ordered from south-east to north-west. -/
theorem gain_box (hc : c ∉ A) (h : InjPos (insert c A)) {a b e d p q : Pair} (h1 : Gain A c a b) (h2 : Gain A c e d)
    (hap : NorthWest a p) (hpe : NorthWest p e) (hbq : NorthWest b q) (hqd : NorthWest q d) : Gain A c p q := by
  rw [gain_iff_changed hc h]
  have g1 := h1.dom
  have g2 := h2.dom
  rw [gain_iff_changed hc h] at h1 h2
  refine ⟨point_box (gridOf_sorted h) h1.1 h2.1 hap hpe hbq hqd, ?_⟩
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := g1
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := g2
  exact ⟨by have := hap.1; have := hqd.1; omega, by have := hpe.2; have := hbq.2; omega⟩

end RangeLIS.PaperText.Legs
