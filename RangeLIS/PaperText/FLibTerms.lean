import RangeLIS.PaperText.FLibGrid

/-!
# Translation to the library, second part: the high rectangles of the program `partS` are those of the text
-/

namespace RangeLIS.PaperText.Below
open Finset

variable {P₀ : Finset Pt} {a b α β : ℤ} {Pm V : ℕ}

/-- The classes of the text are the bins of the library. -/
theorem cls_binNo (V v : ℕ) : cls V v = BelowHalf.binNo 256 V v := by
  unfold cls BelowHalf.binNo
  split_ifs with h
  · rw [Nat.div_eq_of_lt h]; simp
  · rw [Nat.mul_comm V]

/-- A run has all places with its number. -/
theorem runs_max {key : ℤ → ℕ} {B : ℕ} {hi st : ℤ} {bs : List BelowHalf.Bin} (h : BelowHalf.Runs key B hi st bs) :
    ∀ x ∈ bs, ∀ j, st ≤ j → j ≤ hi → (key j = key x.lo ↔ x.lo ≤ j ∧ j ≤ x.hi) := by
  induction h with
  | last h k =>
    intro x hx j h1 h2
    rw [List.mem_singleton.1 hx]
    exact ⟨fun _ => ⟨h1, h2⟩, fun _ => k j h1 h2⟩
  | @cons st e bs h k lt r ih =>
    intro x hx j h1 h2
    have later : ∀ j, e + 1 ≤ j → j ≤ hi → key st < key j := fun j j1 j2 => by
      obtain ⟨y, hy, y1, y2⟩ := r.cover j j1 j2
      obtain ⟨-, m2, -, m4⟩ := r.mem y hy
      rw [m2 j y1 y2]; omega
    rcases List.mem_cons.1 hx with rfl | hx
    · refine ⟨fun q => ⟨h1, ?_⟩, fun q => k j h1 q.2⟩
      by_contra n
      have := later j (by dsimp only at n; omega) h2
      dsimp only at q; omega
    · rcases lt_or_ge e j with c | c
      · exact ih x hx j (by omega) h2
      · have m := (r.mem x hx).1
        have := later x.lo m.1 (m.2.1.trans m.2.2)
        have := k j h1 c
        exact ⟨fun q => by omega, fun q => by omega⟩

/-- The points of a part of a node. -/
theorem filter_pl (hP : SlotInj P₀) {u v u' v' : Pt} {s : Pt → Bool}
    (h : ∀ c ∈ P₀, (u ≺ c ∧ c ≤ v) ∧ s c = true ↔ u' ≺ c ∧ c ≤ v') : (pl (btw P₀ u v)).filter s = pl (btw P₀ u' v') := by
  refine sorted_ext ((pl_sorted (btw_inj hP _ _)).filter _) (pl_sorted (btw_inj hP _ _)) fun c => ?_
  rw [List.mem_filter, mem_pl, mem_pl, mem_btw, mem_btw, and_assoc]
  exact and_congr_right fun hc => h c hc

theorem band_pl (hP : SlotInj P₀) {α' β' : ℤ} (h1 : α ≤ α') (h2 : β' ≤ β) :
    BelowHalf.band (pl (btw P₀ (a, α) (b, β))) α' β' = pl (btw P₀ (a, α') (b, β')) := by
  refine filter_pl hP fun c _ => ?_
  rw [decide_eq_true_eq]
  exact ⟨fun h => ⟨⟨h.1.1.1, h.2.1⟩, h.1.2.1, h.2.2⟩, fun h => ⟨⟨⟨h.1.1, h1.trans_lt h.1.2⟩, h.2.1, h.2.2.trans h2⟩, h.1.2, h.2.2⟩⟩

/-- What is said of a high rectangle of the program: it has the pairs, the first start and the last end of one of the text. -/
def SameTerm (P₀ : Finset Pt) (a b : ℤ) (V : ℕ) (t : BelowHalf.Term) (η : Term) : Prop :=
  (∀ x z, t.Has x z ↔ η.Mem P₀ a b V x z) ∧ t.l = η.x₁ P₀ a b V ∧ t.w = η.z₂ P₀ a b V

/-- **The high rectangles of the program at a node are high rectangles of the text.** -/
theorem cross_high (hP : SlotInj P₀) (hV : 1 ≤ V) (h : α < β) :
    ∀ t ∈ (BelowHalf.crossS 256 V α (mid α β) β (pl (btw P₀ (a, α) (b, mid α β))) (pl (btw P₀ (a, mid α β) (b, β)))).val,
      t.kind = .high → (α ≤ t.l ∧ t.w ≤ β) ∧ ∃ η ∈ highs P₀ a b V α β, SameTerm P₀ a b V t η := by
  have mb := mid_bounds h
  set μ := mid α β with hμ
  set Z := pl (btw P₀ (a, α) (b, β)) with hZ
  have inside : ∀ z ∈ Z, a < z.1 ∧ z.1 ≤ b := fun z hz => by
    have := (mem_btw.1 (mem_pl.1 hz)).2
    exact ⟨this.1.1, this.2.1⟩
  obtain ⟨rA, rJ⟩ := BelowHalf.sides (B := 256) (S := V) (by norm_num) hV (pl_sorted (btw_inj hP _ _) : WaveLIS.Sorted Z) inside mb.1 mb.2
  rw [show BelowHalf.band Z α μ = _ from band_pl hP le_rfl mb.2] at rA
  rw [show BelowHalf.band Z μ β = _ from band_pl hP mb.1.le le_rfl] at rJ
  rw [BelowHalf.crossS_val]
  set A := (BelowHalf.binsS 256 V (1 - μ) (-α) ((pl (btw P₀ (a, α) (b, μ))).map (BelowHalf.turnP 0 0))).val
  set J := (BelowHalf.binsS 256 V μ β (pl (btw P₀ (a, μ) (b, β)))).val
  have kd : ∀ i, α ≤ i → BelowHalf.keyDown 256 V Z a b μ i = cls V (tr P₀ a b i μ) := fun i hi => by
    rw [BelowHalf.keyDown, hZ, strip_tr (btw_inj hP _ _), tr_box hi mb.2, Int.toNat_natCast, cls_binNo]
  have ku : ∀ j, j ≤ β → BelowHalf.keyUp 256 V Z a b μ j = cls V (tr P₀ a b μ j) := fun j hj => by
    rw [BelowHalf.keyUp, hZ, strip_tr (btw_inj hP _ _), tr_box mb.1.le hj, Int.toNat_natCast, cls_binNo]
  intro t ht hk
  rcases BelowHalf.mem_gridS.1 ht with ⟨s', hs', e, he, hl, rfl⟩ | ht
  swap
  · rw [List.mem_singleton.1 ht] at hk; exact absurd hk (by simp)
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hs'
  obtain ⟨⟨m1, m2, m3⟩, -, m4, -⟩ := rA.mem s hs
  obtain ⟨⟨n1, n2, n3⟩, -, n4, -⟩ := rJ.mem e he
  have mx := fun x h1 h2 => runs_max rA s hs (-x) h1 h2
  have mz := fun z h1 h2 => runs_max rJ e he z h1 h2
  simp only [neg_neg] at mx mz m4
  have kx : ∀ x, α ≤ x → x < μ → (cls V (tr P₀ a b x μ) = cls V (tr P₀ a b (-s.lo) μ) ↔ -s.hi ≤ x ∧ x ≤ -s.lo) := by
    intro x x1 x2
    rw [← kd x x1, ← kd (-s.lo) (by omega), mx x (by omega) (by omega)]
    omega
  have kz : ∀ z, μ ≤ z → z ≤ β → (cls V (tr P₀ a b μ z) = cls V (tr P₀ a b μ e.lo) ↔ e.lo ≤ z ∧ z ≤ e.hi) := by
    intro z z1 z2
    rw [← ku z z2, ← ku e.lo (by omega), mz z z1 z2]
  set η : Term := .high α β (cls V (tr P₀ a b (-s.lo) μ)) (cls V (tr P₀ a b μ e.lo)) with hη
  have rows : ∀ x, x ∈ η.rows P₀ a b V ↔ -s.hi ≤ x ∧ x ≤ -s.lo := by
    intro x
    rw [hη]
    simp only [Term.rows, mem_filter, mem_Ico, ← hμ]
    constructor
    · rintro ⟨⟨x1, x2⟩, x3⟩; exact (kx x x1 x2).1 x3
    · intro hx; exact ⟨⟨by omega, by omega⟩, (kx x (by omega) (by omega)).2 hx⟩
  have ends : ∀ z, z ∈ η.ends P₀ a b V ↔ e.lo ≤ z ∧ z ≤ e.hi := by
    intro z
    rw [hη]
    simp only [Term.ends, mem_filter, mem_Icc, ← hμ]
    constructor
    · rintro ⟨⟨z1, z2⟩, z3⟩; exact (kz z z1 z2).1 z3
    · intro hz; exact ⟨⟨by omega, by omega⟩, (kz z (by omega) (by omega)).2 hz⟩
  refine ⟨⟨by change α ≤ -s.hi; omega, by change e.hi ≤ β; omega⟩, η, mem_highs.2 ⟨-s.lo, e.lo, by omega, by omega, n1, by omega, ?_, rfl⟩, fun x z => ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    refine hl ⟨?_, ?_⟩
    · change s.low = true
      rw [m4, decide_eq_true_eq, kd _ (by omega), cls_lt_iff hV]; exact h1
    · rw [n4, decide_eq_true_eq, ku _ (by omega), cls_lt_iff hV]; exact h2
  · unfold Term.Mem
    rw [rows, ends]
    simp only [BelowHalf.Term.Has, BelowHalf.rect]
    omega
  · have k1 : -s.hi ∈ η.rows P₀ a b V := (rows _).2 ⟨le_rfl, by omega⟩
    exact le_antisymm ((rows _).1 (lo_mem ⟨_, k1⟩)).1 (lo_le k1)
  · have k1 : e.hi ∈ η.ends P₀ a b V := (ends _).2 ⟨by omega, le_rfl⟩
    exact le_antisymm (le_hi k1) ((ends _).1 (hi_mem ⟨_, k1⟩)).2

/-- **The high rectangles of the program are high rectangles of the text**, with the same span. -/
theorem entries_high (hP : SlotInj P₀) (hV : 1 ≤ V) : ∀ (k : ℕ) (α β : ℤ) (id : ℕ), α ≤ β → (β - α).toNat ≤ k →
    ∀ e ∈ (BelowHalf.partS 256 V Pm (k + 1) α β id (pl (btw P₀ (a, α) (b, β)))).val.1.entries, e.term.kind = .high →
      e.pts = pl (span P₀ a b e.term.l e.term.w) ∧ ∃ η ∈ termsAux P₀ a b Pm V k α β, η.isHigh ∧ SameTerm P₀ a b V e.term η := by
  intro k
  induction k with
  | zero =>
    intro α β id h1 h2 e he hk
    obtain rfl : α = β := by omega
    have e0 : (pl (btw P₀ (a, α) (b, α))).length ≤ Pm := by
      rw [pl_length, card_eq_zero.2]
      · exact Nat.zero_le _
      · refine eq_empty_of_forall_notMem fun c hc => ?_
        have := (mem_btw.1 hc).2
        exact absurd this.2.2 (not_le.2 this.1.2)
    simp only [BelowHalf.partS, Steps.val_bind, Steps.val_lenL, e0, ite_true, Steps.val_pure, BelowHalf.Part.entries, List.mem_singleton] at he
    rw [he] at hk
    exact absurd hk (by simp)
  | succ k ih =>
    intro α β id h1 h2 e he hk
    unfold BelowHalf.partS at he
    by_cases hc : (btw P₀ (a, α) (b, β)).card ≤ Pm
    · rw [← pl_length] at hc
      simp only [Steps.val_bind, Steps.val_lenL, hc, ite_true, Steps.val_pure, BelowHalf.Part.entries, List.mem_singleton] at he
      rw [he] at hk
      exact absurd hk (by simp)
    have lt := split_lt hc
    have mb := mid_bounds lt
    have hc' := hc
    rw [← pl_length] at hc'
    have f1 : (pl (btw P₀ (a, α) (b, β))).filter (fun z => decide (z.2 ≤ mid α β)) = pl (btw P₀ (a, α) (b, mid α β)) :=
      filter_pl hP fun c _ => by
        rw [decide_eq_true_eq]
        exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, h.2.2.trans mb.2⟩, h.2.2⟩⟩
    have f2 : (pl (btw P₀ (a, α) (b, β))).filter (fun z => decide (mid α β < z.2)) = pl (btw P₀ (a, mid α β) (b, β)) :=
      filter_pl hP fun c _ => by
        rw [decide_eq_true_eq]
        exact ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨⟨h.1.1, mb.1.trans h.1.2⟩, h.2⟩, h.1.2⟩⟩
    have f3 : (pl (btw P₀ (a, α) (b, mid α β))).filter (fun z => decide (z.2 ≤ mid α β - 1)) = pl (btw P₀ (a, α) (b, mid α β - 1)) :=
      filter_pl hP fun c _ => by
        rw [decide_eq_true_eq]
        exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, h.2.2.trans (by change mid α β - 1 ≤ mid α β; omega)⟩, h.2.2⟩⟩
    simp only [Steps.val_bind, Steps.val_lenL, hc', ite_false, Steps.val_pure, Steps.val_filterL, BelowHalf.Part.entries] at he
    rw [show (α + β + 1) / 2 = mid α β from rfl, f1, f2, f3] at he
    unfold termsAux
    rw [ite_eq_right hc]
    rcases List.mem_append.1 he with he | he
    · obtain ⟨e1, -, e3, -⟩ := BelowHalf.entriesS_spec (pl (btw P₀ (a, α) (b, β)))
        (BelowHalf.crossS 256 V α (mid α β) β (pl (btw P₀ (a, α) (b, mid α β))) (pl (btw P₀ (a, mid α β) (b, β)))).val id
      obtain ⟨hb, η, h3, h4⟩ := cross_high hP hV lt e.term (by rw [← e1]; exact List.mem_map_of_mem he) hk
      obtain ⟨x, z, -, -, -, -, -, e4⟩ := mem_highs.1 h3
      exact ⟨by rw [e3 e he]; exact band_pl hP hb.1 hb.2, η, mem_union_left _ (mem_insert_of_mem h3), by rw [e4]; rfl, h4⟩
    · rcases List.mem_append.1 he with he | he
      · obtain ⟨h3, η, h4, h5⟩ := ih α (mid α β - 1) _ (by omega) (by omega) e he hk
        exact ⟨h3, η, mem_union_right _ (mem_union_left _ h4), h5⟩
      · obtain ⟨h3, η, h4, h5⟩ := ih (mid α β) β _ (by omega) (by omega) e he hk
        exact ⟨h3, η, mem_union_right _ (mem_union_right _ h4), h5⟩

end RangeLIS.PaperText.Below
