import RangeLIS.PaperText.EStep

/-!
# `E*.lean`, part 10: `eq:drops` and "If there are two, then no row is in both" (a section of an earlier version of the text, "The new slack")

`Dn`: the rows whose minimum `h` is lower by one in the higher state; `Up`: those where it is greater by one. Both are at most two disjoint intervals of rows.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

variable {F : Frame} {ωd ωu : ℤ → ℤ} {σd σu : ℤ → ℤ → ℤ} {κ₀ κ₁ : ℤ → ℤ} {s s' z y y₁ y₂ : ℤ}

/-- the rows with `I(s) ∩ A_s \ J ≠ ∅`, contact in the lower state -/
def Dn (F : Frame) (ωd : ℤ → ℤ) (σd : ℤ → ℤ → ℤ) (ωu : ℤ → ℤ) (σu : ℤ → ℤ → ℤ) (κ₀ κ₁ : ℤ → ℤ) : Set ℤ :=
  {s | F.Row s ∧ ∃ z ∈ I F ωd σd s, (κ₀ s ≤ z ∧ z ≤ κ₁ s) ∧ z ∉ J F ωd σd ωu σu}

/-- the rows with `I(s) ∩ J \ A_s ≠ ∅`, contact in the higher state -/
def Up (F : Frame) (ωd : ℤ → ℤ) (σd : ℤ → ℤ → ℤ) (ωu : ℤ → ℤ) (σu : ℤ → ℤ → ℤ) (κ₀ κ₁ : ℤ → ℤ) : Set ℤ :=
  {s | F.Row s ∧ ∃ z ∈ I F ωu σu s, z ∈ J F ωd σd ωu σu ∧ ¬ (κ₀ s ≤ z ∧ z ≤ κ₁ s)}

/-- **`eq:drops`**, with "By `eq:fchange`, `h'(s) - h(s) ∈ {-1,0,1}`". The table has four entries. For an increase the old state is the lower one: `h' = h - 1` iff `I(s) ∩ A_s \ J ≠ ∅`, and `h' = h + 1` iff
`I'(s) ∩ J \ A_s ≠ ∅`. For a decrease the old state is the higher one: `h' = h - 1`, that is `h↑ = h↓ + 1`, iff `I(s) ∩ J \ A_s ≠ ∅`, and `h' = h + 1`, that is `h↑ = h↓ - 1`, iff
`I'(s) ∩ A_s \ J ≠ ∅`. So the four entries are these two equivalences. Difference: none. -/
theorem eq_drops (h : RaiseC F ωd σd ωu σu κ₀ κ₁) (hfull : F.Full) (hs : F.Row s) :
    (E.h F ωd σd s - 1 ≤ E.h F ωu σu s ∧ E.h F ωu σu s ≤ E.h F ωd σd s + 1) ∧
    (E.h F ωu σu s = E.h F ωd σd s - 1 ↔ s ∈ Dn F ωd σd ωu σu κ₀ κ₁) ∧ (E.h F ωu σu s = E.h F ωd σd s + 1 ↔ s ∈ Up F ωd σd ωu σu κ₀ κ₁) := by
  classical
  obtain ⟨zd, fd, ed⟩ := (h_least (ω := ωd) (σ := σd) hfull hs).1
  obtain ⟨zu, fu, eu⟩ := (h_least (ω := ωu) (σ := σu) hfull hs).1
  have cd := eq_fchange h hfull fd
  have cu := eq_fchange h hfull fu
  have ld := h_le (ω := ωu) (σ := σu) hfull fd
  have lu := h_le (ω := ωd) (σ := σd) hfull fu
  refine ⟨⟨by split_ifs at cu <;> omega, by split_ifs at cd <;> omega⟩, ⟨fun q => ?_, ?_⟩, ⟨fun q => ?_, ?_⟩⟩
  · refine ⟨hs, zu, ⟨fu, ?_⟩, ?_⟩
    · split_ifs at cu <;> omega
    · split_ifs at cu with a b b <;> first | exact ⟨b, a⟩ | omega
  · rintro ⟨_, z, m, a, n⟩
    have c := eq_fchange h hfull m.1
    rw [ite_eq_right n, ite_eq_left a] at c
    have l := h_le (ω := ωu) (σ := σu) hfull m.1
    have := m.2
    split_ifs at cu <;> omega
  · refine ⟨hs, zd, ⟨fd, ?_⟩, ?_⟩
    · split_ifs at cd <;> omega
    · split_ifs at cd with a b b <;> first | exact ⟨a, b⟩ | omega
  · rintro ⟨_, z, m, a, n⟩
    have c := eq_fchange h hfull m.1
    rw [ite_eq_left a, ite_eq_right n] at c
    have l := h_le (ω := ωd) (σ := σd) hfull m.1
    have := m.2
    split_ifs at cd <;> omega

/-! ### The two exclusions -/

/-- "Some row `t` is best at a column `y ∈ J` and gains there", and conversely; lower state. -/
theorem mem_J_iff_low (hp : F.ByPatch σu σd) (hz : ∃ s, F.Feas s z) : z ∈ J F ωd σd ωd σu ↔ ∃ t, F.Best ωd σd t z ∧ F.patch σu σd t z := by
  refine (((lem_change (Raise.scores (ωd := ωd) hp rfl (colEnds_exact hp))).1 z hz).2.1).trans (exists_congr fun t => and_congr_right fun _ => ?_)
  exact (slice (patch_box F σu σd) hp.mask t z).symm

/-- **"First kind.** Let `y₁, y₂ ∈ I(s) ∩ A_s`, with `J` between them." This is impossible if `y₁, y₂ ∉ J` and `y ∈ J` with `y₁ < y < y₂`. Contacts in the lower state. -/
theorem no_first (h : RaiseC F ωd σd ωu σu κ₀ κ₁) (hfull : F.Full) (m1 : y₁ ∈ I F ωd σd s) (m2 : y₂ ∈ I F ωd σd s) (a1 : κ₀ s ≤ y₁ ∧ y₁ ≤ κ₁ s) (a2 : κ₀ s ≤ y₂ ∧ y₂ ≤ κ₁ s)
    (n1 : y₁ ∉ J F ωd σd ωu σu) (n2 : y₂ ∉ J F ωd σd ωu σu) (hy : y ∈ J F ωd σd ωu σu) (l1 : y₁ < y) (l2 : y < y₂) : False := by
  cases h with
  | weights _ _ _ _ _ e0 e1 =>
    rw [e0] at a1
    have : F.c₁ + 2 ≤ y₁ := a1.1
    have := m1.1.2.1.2
    omega
  | scores hp e he =>
    subst e
    have p1 := (he.iff m1.1.1 y₁).2 a1
    have p2 := (he.iff m1.1.1 y₂).2 a2
    obtain ⟨t, ht, pt⟩ := (mem_J_iff_low hp hy.1).1 hy
    have ct := (eq_contact hfull ht.1.1 y).2.1 ht
    have fin : ∀ y', y' ∈ I F ωu σd t → F.patch σu σd t y' → y' ∈ J F ωu σd ωu σu := fun y' m p =>
      (mem_J_iff_low hp ⟨t, m.1⟩).2 ⟨t, (eq_contact hfull ht.1.1 y').2.2 ⟨ct.1, m⟩, p⟩
    rcases lt_trichotomy t s with c | rfl | c
    · obtain ⟨b1, b2⟩ := eq_both hfull hp c l1 ct.2 m1 pt p1
      exact n1 (fin y₁ b1.1 b2.1)
    · exact n1 (fin y₁ m1 p1)
    · obtain ⟨b1, b2⟩ := eq_both hfull hp c l2 m2 ct.2 p2 pt
      exact n2 (fin y₂ b1.2 b2.2)

/-- **"Second kind.** Let `y₁, y₂ ∈ J` with `y₁ < c₀(s)` and `y₂ > c₁(s)`." This is impossible. (No contact of `s` is needed.) -/
theorem no_second (h : RaiseC F ωd σd ωu σu κ₀ κ₁) (hfull : F.Full) (hs : F.Row s) (m1 : y₁ ∈ J F ωd σd ωu σu) (m2 : y₂ ∈ J F ωd σd ωu σu) (l1 : y₁ < κ₀ s) (l2 : κ₁ s < y₂) : False := by
  cases h with
  | weights _ _ _ _ _ e0 e1 =>
    rw [e1] at l2
    have : F.c₁ + 1 < y₂ := l2
    have := (J_col m2).2
    omega
  | scores hp e he =>
    subst e
    obtain ⟨r, hr, pr⟩ := (mem_J_iff_low hp m1.1).1 m1
    obtain ⟨t, ht, pt⟩ := (mem_J_iff_low hp m2.1).1 m2
    have ar := (he.iff hr.1.1 y₁).1 pr
    have at' := (he.iff ht.1.1 y₂).1 pt
    have rs : s < r := by
      by_contra c
      have := (he.anti _ _ hr.1.1 hs (not_lt.1 c)).1
      omega
    have ts : t < s := by
      by_contra c
      have := (he.anti _ _ hs ht.1.1 (not_lt.1 c)).2
      omega
    have yy : y₁ < y₂ := by have := he.pred hs; omega
    have b := eq_both hfull hp (ts.trans rs) yy ((eq_contact hfull ht.1.1 y₂).2.1 ht).2 ((eq_contact hfull hr.1.1 y₁).2.1 hr).2 pt pr
    have := ((he.iff ht.1.1 y₁).1 b.2.1).1
    have := (he.anti _ _ ht.1.1 hs ts.le).1
    omega

/-! ### At most two intervals each -/

private theorem icc_of_convex {S : Set ℤ} (hS : S.OrdConnected) {a b : ℤ} (hb : ∀ x ∈ S, a ≤ x ∧ x ≤ b) (ne : S.Nonempty) : ∃ x y, x ≤ y ∧ S = Set.Icc x y := by
  have b1 : BddBelow S := ⟨a, fun x hx => (hb x hx).1⟩
  have b2 : BddAbove S := ⟨b, fun x hx => (hb x hx).2⟩
  have m1 := Int.csInf_mem ne b1
  have m2 := Int.csSup_mem ne b2
  exact ⟨sInf S, sSup S, csInf_le_csSup ne b1 b2, Set.ext fun x => ⟨fun hx => ⟨csInf_le b1 hx, le_csSup b2 hx⟩, fun hx => hS.out m1 m2 hx⟩⟩

theorem convex_icc {S : Set ℤ} (hS : S.OrdConnected) {a b : ℤ} (hb : ∀ x ∈ S, a ≤ x ∧ x ≤ b) : ∃ x y, S = Set.Icc x y := by
  rcases S.eq_empty_or_nonempty with rfl | ne
  · exact ⟨1, 0, (Set.Icc_eq_empty (by omega)).symm⟩
  · obtain ⟨x, y, _, h⟩ := icc_of_convex hS hb ne
    exact ⟨x, y, h⟩

/-- `J = [j₀,j₁]`, or it is empty -/
theorem J_cases (h : RaiseC F ωd σd ωu σu κ₀ κ₁) : J F ωd σd ωu σu = ∅ ∨ ∃ j₀ j₁, j₀ ≤ j₁ ∧ J F ωd σd ωu σu = Set.Icc j₀ j₁ := by
  rcases (J F ωd σd ωu σu).eq_empty_or_nonempty with e | ne
  · exact Or.inl e
  · exact Or.inr (icc_of_convex (J_convex h) (fun x hx => J_col hx) ne)

/-- the rows of `lem:meeting` (a) for a change of either kind -/
theorem meet_convex (h : RaiseC F ωd σd ωu σu κ₀ κ₁) (hF : F.Mono) (hfull : F.Full) (w₀ w₁ : ℤ) :
    {s | F.Row s ∧ ∃ z ∈ I F ωd σd s, (κ₀ s ≤ z ∧ z ≤ κ₁ s) ∧ w₀ ≤ z ∧ z ≤ w₁}.OrdConnected := by
  rcases lt_or_ge w₁ w₀ with c | c
  · convert Set.ordConnected_empty
    exact Set.eq_empty_iff_forall_notMem.2 fun s ⟨_, z, _, _, hz⟩ => by omega
  cases h with
  | weights _ _ _ _ _ e0 e1 =>
    convert Set.ordConnected_empty
    refine Set.eq_empty_iff_forall_notMem.2 fun s ⟨_, z, m, a, _⟩ => ?_
    rw [e0] at a
    have : F.c₁ + 2 ≤ z := a.1
    have := m.1.2.1.2
    omega
  | scores hp e he =>
    convert lem_meeting_a (ω := ωd) hF hfull hp he c using 1
    ext s
    exact and_congr_right fun _ => ⟨fun ⟨z, m, a, b⟩ => ⟨z, ⟨m, a⟩, b⟩, fun ⟨z, ⟨m, a⟩, b⟩ => ⟨z, m, a, b⟩⟩

/-- "In each of the four cases the rows form at most two intervals. … If there are two, then no row is in both." The rows with `h↑ = h↓ - 1`. -/
theorem dn_split (h : RaiseC F ωd σd ωu σu κ₀ κ₁) (hF : F.Mono) (hfull : F.Full) : ∃ D₁ D₂ : Set ℤ, D₁.OrdConnected ∧ D₂.OrdConnected ∧ Disjoint D₁ D₂ ∧
    Dn F ωd σd ωu σu κ₀ κ₁ = D₁ ∪ D₂ := by
  rcases J_cases h with e | ⟨j₀, j₁, l, e⟩
  · refine ⟨_, ∅, meet_convex h hF hfull F.c₀ F.c₁, Set.ordConnected_empty, disjoint_bot_right, ?_⟩
    rw [Set.union_empty]
    ext s
    exact and_congr_right fun _ => exists_congr fun z => and_congr_right fun m => and_congr_right fun _ => by rw [e]; exact ⟨fun _ => m.1.2.1, fun _ => Set.notMem_empty z⟩
  · refine ⟨_, _, meet_convex h hF hfull F.c₀ (j₀ - 1), meet_convex h hF hfull (j₁ + 1) F.c₁, ?_, ?_⟩
    · refine Set.disjoint_left.2 ?_
      rintro s ⟨_, z₁, m1, a1, b1⟩ ⟨_, z₂, m2, a2, b2⟩
      refine no_first (y := j₀) h hfull m1 m2 a1 a2 ?_ ?_ ?_ (by omega) (by omega) <;> rw [e, Set.mem_Icc] <;> omega
    · ext s
      simp only [Dn, Set.mem_union, Set.mem_ofPred_eq, e, Set.mem_Icc]
      constructor
      · rintro ⟨r, z, m, a, n⟩
        have c := m.1.2.1
        rcases lt_or_ge z j₀ with q | q
        · exact Or.inl ⟨r, z, m, a, c.1, by omega⟩
        · exact Or.inr ⟨r, z, m, a, by omega, c.2⟩
      · rintro (⟨r, z, m, a, b⟩ | ⟨r, z, m, a, b⟩) <;> exact ⟨r, z, m, a, by omega⟩

/-- The rows with `h↑ = h↓ + 1`. -/
theorem up_split (h : RaiseC F ωd σd ωu σu κ₀ κ₁) (hF : F.Mono) (hfull : F.Full) : ∃ D₁ D₂ : Set ℤ, D₁.OrdConnected ∧ D₂.OrdConnected ∧ Disjoint D₁ D₂ ∧
    Up F ωd σd ωu σu κ₀ κ₁ = D₁ ∪ D₂ := by
  rcases J_cases h with e | ⟨j₀, j₁, l, e⟩
  · refine ⟨∅, ∅, Set.ordConnected_empty, Set.ordConnected_empty, disjoint_bot_right, ?_⟩
    rw [Set.union_empty]
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro s ⟨_, z, _, a, _⟩
    rw [e] at a; exact a
  · refine ⟨_, _, below_convex (ω := ωu) hF hfull h.crossUp (fun _ _ r r' q => (h.anti r r' q).1) l, above_convex (ω := ωu) hF hfull h.crossUp (fun _ _ r r' q => (h.anti r r' q).2) l, ?_, ?_⟩
    · refine Set.disjoint_left.2 ?_
      rintro s ⟨r, z₁, m1, a1⟩ ⟨_, z₂, m2, a2⟩
      exact no_second h hfull r (e ▸ m1.2) (e ▸ m2.2) a1 a2
    · ext s
      simp only [Up, Set.mem_union, Set.mem_ofPred_eq, e, Set.mem_inter_iff]
      constructor
      · rintro ⟨r, z, m, a, n⟩
        rcases lt_or_ge z (κ₀ s) with q | q
        · exact Or.inl ⟨r, z, ⟨m, a⟩, q⟩
        · exact Or.inr ⟨r, z, ⟨m, a⟩, by omega⟩
      · rintro (⟨r, z, ⟨m, a⟩, b⟩ | ⟨r, z, ⟨m, a⟩, b⟩) <;> exact ⟨r, z, m, a, by omega⟩

end E
end RangeLIS.PaperText
