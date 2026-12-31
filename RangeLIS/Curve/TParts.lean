import RangeLIS.Curve.TDefs

/-!
# T4: the regions of one dyadic tree, and what an event does to them

**Paper:** `lem:regions`.

`Parts d e L`: every pair `d ≤ x ≤ j ≤ e` has one owner in `L`; a height is seen by at most `⌈log₂ (e - d + 1)⌉` regions; an event leads from `Parts` to `Parts`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

/-! ### Lists with one hit -/

theorem eq_of_countP_one {α : Type} {p : α → Bool} : ∀ {L : List α}, L.countP p = 1 → ∀ {a b : α}, a ∈ L → b ∈ L → p a = true → p b = true → a = b := by
  intro L h a b ha hb pa pb
  rw [List.countP_eq_length_filter] at h
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.1 h
  have h1 : a ∈ L.filter p := List.mem_filter.2 ⟨ha, pa⟩
  have h2 : b ∈ L.filter p := List.mem_filter.2 ⟨hb, pb⟩
  rw [hc, List.mem_singleton] at h1 h2
  rw [h1, h2]

theorem exists_of_countP_one {α : Type} {p : α → Bool} {L : List α} (h : L.countP p = 1) : ∃ a ∈ L, p a = true :=
  List.countP_pos_iff.1 (by omega)

/-! ### Boxes -/

theorem half_bounds {l h : ℤ} (hlh : l < h) : l ≤ half l h ∧ half l h < h := by unfold half; omega

theorem Box.Proper.low {b : Box} (h : b.Proper) : b.Owns b.r₁ b.c₁ := ⟨⟨⟨le_refl _, h.1.1⟩, le_refl _, h.1.2⟩, h.2.1⟩

theorem Box.Proper.high {b : Box} (h : b.Proper) : b.Owns b.r₂ b.c₂ := ⟨⟨⟨h.1.1, le_refl _⟩, h.1.2, le_refl _⟩, h.2.2⟩

theorem Box.Within.has {b D : Box} (h : b.Within D) {x j : ℤ} (hb : b.Has x j) : D.Has x j := by
  unfold Box.Within at h; unfold Box.Has at *; omega

theorem Box.Within.trans {a b D : Box} (h : a.Within b) (h' : b.Within D) : a.Within D := by unfold Box.Within at *; omega

theorem Box.Within.refl (b : Box) : b.Within b := by unfold Box.Within; omega

theorem Box.Meets.of_has {b D : Box} {x j : ℤ} (h : b.Has x j) (h' : D.Has x j) : b.Meets D := by unfold Box.Meets; unfold Box.Has at *; omega

theorem Box.Has.sees {b : Box} {x j y : ℤ} (h : b.Has x j) (h1 : x < y) (h2 : y ≤ j) : b.Sees y := by unfold Box.Sees; unfold Box.Has at h; omega

theorem Box.Within.sees {b D : Box} (h : b.Within D) {y : ℤ} (hy : b.Sees y) : D.Sees y := by unfold Box.Sees at *; unfold Box.Within at h; omega

theorem Box.Meets.proper_owns {b D : Box} (hb : b.Proper) (h : b.Within D) : D.Owns b.r₁ b.c₁ := ⟨h.has hb.low.1, hb.2.1⟩

/-! ### The regions of a tree -/

theorem Parts.le {l h : ℤ} {L : List Box} (P : Parts l h L) : l ≤ h := by
  cases P with
  | leaf h => exact h
  | node h _ _ => exact h.le

/-- Every region is a box with two feasible corners inside `[l, h] × [l, h]`. -/
theorem Parts.mem {l h : ℤ} {L : List Box} (P : Parts l h L) {b : Box} (hb : b ∈ L) : b.Proper ∧ b.Within (tri l h) := by
  induction P with
  | leaf h =>
    rw [List.mem_singleton] at hb; subst hb
    exact ⟨⟨⟨h, h⟩, le_refl _, le_refl _⟩, Box.Within.refl _⟩
  | @node l h A B hlh hA hB iA iB =>
    have hm := half_bounds hlh
    rcases List.mem_cons.1 hb with rfl | hb
    · unfold Box.Proper Box.Within cross tri; dsimp only; omega
    · rcases List.mem_append.1 hb with hb | hb
      · have := iA hb
        refine ⟨this.1, this.2.trans ?_⟩
        unfold Box.Within tri; dsimp only; omega
      · have := iB hb
        refine ⟨this.1, this.2.trans ?_⟩
        unfold Box.Within tri; dsimp only; omega

theorem Parts.countP_out {l h : ℤ} {L : List Box} (P : Parts l h L) {x j : ℤ} (hx : ¬ (l ≤ x ∧ j ≤ h)) : L.countP (fun b => decide (b.Owns x j)) = 0 := by
  rw [List.countP_eq_zero]
  intro b hb
  have := (P.mem hb).2
  simp only [decide_eq_true_eq]
  intro ho
  have := this.has ho.1
  unfold Box.Has tri at this
  dsimp only at this
  omega

/-- "Every feasible pair is in exactly one." -/
theorem Parts.one {l h : ℤ} {L : List Box} (P : Parts l h L) {x j : ℤ} (hx : l ≤ x) (hxj : x ≤ j) (hj : j ≤ h) : L.countP (fun b => decide (b.Owns x j)) = 1 := by
  induction P with
  | @leaf l h hlh =>
    have : (tri l h).Owns x j := by unfold Box.Owns Box.Has tri; dsimp only; omega
    simp [this]
  | @node l h A B hlh hA hB iA iB =>
    have hm := half_bounds hlh
    rw [List.countP_cons, List.countP_append]
    by_cases h1 : j ≤ half l h
    · have hn : ¬ (cross l h).Owns x j := by unfold Box.Owns Box.Has cross; dsimp only; omega
      rw [iA hx h1, hB.countP_out (by omega)]
      simp [hn]
    · by_cases h2 : half l h + 1 ≤ x
      · have hn : ¬ (cross l h).Owns x j := by unfold Box.Owns Box.Has cross; dsimp only; omega
        rw [iB h2 hj, hA.countP_out (by omega)]
        simp [hn]
      · have hn : (cross l h).Owns x j := by unfold Box.Owns Box.Has cross; dsimp only; omega
        rw [hA.countP_out (by omega), hB.countP_out (by omega)]
        simp [hn]

theorem Parts.countP_far {l h : ℤ} {L : List Box} (P : Parts l h L) {y : ℤ} (hy : ¬ (l < y ∧ y ≤ h)) : L.countP (fun b => decide (b.Sees y)) = 0 := by
  rw [List.countP_eq_zero]
  intro b hb
  simp only [decide_eq_true_eq]
  exact fun hs => hy ((P.mem hb).2.sees hs)

/-- "At each event only the path containing that point in its span sees the event": one region on each level. -/
theorem Parts.path {l h : ℤ} {L : List Box} (P : Parts l h L) (y : ℤ) : L.countP (fun b => decide (b.Sees y)) ≤ Nat.clog 2 (h - l + 1).toNat := by
  induction P with
  | @leaf l h hlh =>
    by_cases hs : (tri l h).Sees y
    · have h2 : 2 ≤ (h - l + 1).toNat := by unfold Box.Sees tri at hs; dsimp only at hs; omega
      have := Nat.clog_pos (b := 2) (by norm_num) h2
      simp [hs]; omega
    · simp [hs]
  | @node l h A B hlh hA hB iA iB =>
    have hm := half_bounds hlh
    have e := Nat.clog_of_two_le (b := 2) (n := (h - l + 1).toNat) (by norm_num) (by omega)
    rw [List.countP_cons, List.countP_append, e]
    have mA : Nat.clog 2 (half l h - l + 1).toNat ≤ Nat.clog 2 (((h - l + 1).toNat + 2 - 1) / 2) := Nat.clog_mono_right _ (by unfold half; omega)
    have mB : Nat.clog 2 (h - (half l h + 1) + 1).toNat ≤ Nat.clog 2 (((h - l + 1).toNat + 2 - 1) / 2) := Nat.clog_mono_right _ (by unfold half; omega)
    have h1 : (if (decide ((cross l h).Sees y)) = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
    by_cases hy : y ≤ half l h
    · rw [hB.countP_far (by omega)]
      omega
    · rw [hA.countP_far (by omega)]
      omega

/-! ### An event -/

/-- What an event leaves: a generation that was there, or a new one inside one that saw the event. -/
theorem Renew.within {r : Box} {R : List Box} (h : Renew r R) {b : Box} (hb : b ∈ R) : b.Within r := by
  cases h with
  | same => rw [List.mem_singleton] at hb; subst hb; exact Box.Within.refl _
  | split P => exact (P.mem hb).2

theorem Event.mem {y : ℤ} {s : ℕ} {A B : List Gen} (h : Event y s A B) {g : Gen} (hg : g ∈ B) :
    g ∈ A ∨ (g.birth = s ∧ ∃ g₀ ∈ A, g₀.dom.Sees y ∧ g.dom.Within g₀.dom) := by
  induction h with
  | nil => simp at hg
  | stay a _ ih =>
    rcases List.mem_cons.1 hg with rfl | hg
    · exact Or.inl List.mem_cons_self
    · rcases ih hg with h | ⟨h, g₀, h1, h2⟩
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr ⟨h, g₀, List.mem_cons_of_mem _ h1, h2⟩
  | stop a hs hr hb _ ih =>
    rcases List.mem_append.1 hg with hg | hg
    · exact Or.inr ⟨hb g hg, a, List.mem_cons_self, hs, hr.within (List.mem_map_of_mem hg)⟩
    · rcases ih hg with h | ⟨h, g₀, h1, h2⟩
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr ⟨h, g₀, List.mem_cons_of_mem _ h1, h2⟩

/-- A generation that does not see the event stays. -/
theorem Event.keep {y : ℤ} {s : ℕ} {A B : List Gen} (h : Event y s A B) {g : Gen} (hg : g ∈ A) : g ∈ B ∨ g.dom.Sees y := by
  induction h with
  | nil => simp at hg
  | stay a _ ih =>
    rcases List.mem_cons.1 hg with rfl | hg
    · exact Or.inl List.mem_cons_self
    · exact (ih hg).imp_left (List.mem_cons_of_mem _)
  | stop a hs hr hb _ ih =>
    rcases List.mem_cons.1 hg with rfl | hg
    · exact Or.inr hs
    · exact (ih hg).imp_left (List.mem_append_right _)

theorem Event.append {y : ℤ} {s : ℕ} {A B : List Gen} (h : Event y s A B) : ∀ A₁ A₂, A = A₁ ++ A₂ → ∃ B₁ B₂, B = B₁ ++ B₂ ∧ Event y s A₁ B₁ ∧ Event y s A₂ B₂ := by
  induction h with
  | nil =>
    intro A₁ A₂ e
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e.symm
    exact ⟨[], [], rfl, .nil, .nil⟩
  | @stay g A B h ih =>
    intro A₁ A₂ e
    cases A₁ with
    | nil => exact ⟨[], g :: B, rfl, .nil, by rw [List.nil_append] at e; rw [← e]; exact .stay g h⟩
    | cons a A₁ =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨B₁, B₂, rfl, h1, h2⟩ := ih A₁ A₂ e
      exact ⟨g :: B₁, B₂, rfl, .stay g h1, h2⟩
  | @stop g R A B hs hr hb h ih =>
    intro A₁ A₂ e
    cases A₁ with
    | nil => exact ⟨[], R ++ B, rfl, .nil, by rw [List.nil_append] at e; rw [← e]; exact .stop g hs hr hb h⟩
    | cons a A₁ =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨B₁, B₂, rfl, h1, h2⟩ := ih A₁ A₂ e
      exact ⟨R ++ B₁, B₂, by rw [List.append_assoc], .stop g hs hr hb h1, h2⟩

/-- "A crossing renews just itself." -/
theorem Renew.cross {l h : ℤ} (hlh : l < h) {R : List Box} (hr : Renew (cross l h) R) : R = [cross l h] := by
  have hm := half_bounds hlh
  generalize e : RangeLIS.Curve.cross l h = r at hr
  cases hr with
  | same => rfl
  | split P =>
    unfold RangeLIS.Curve.cross tri at e
    simp only [Box.mk.injEq] at e
    omega

theorem Renew.tri {l h : ℤ} (hlh : l ≤ h) {R : List Box} (hr : Renew (tri l h) R) : Parts l h R := by
  generalize e : RangeLIS.Curve.tri l h = r at hr
  cases hr with
  | same => subst e; exact .leaf hlh
  | split P =>
    unfold RangeLIS.Curve.tri at e
    simp only [Box.mk.injEq] at e
    obtain ⟨rfl, rfl, _⟩ := e
    exact P

/-- **After an event the active regions are again those of a dyadic tree.** -/
theorem Event.parts {y : ℤ} {s : ℕ} {l h : ℤ} {D : List Box} (P : Parts l h D) : ∀ {A B : List Gen}, A.map Gen.dom = D → Event y s A B → Parts l h (B.map Gen.dom) := by
  induction P with
  | @leaf l h hlh =>
    intro A B e ev
    obtain ⟨g, rfl, hg⟩ := List.map_eq_singleton_iff.1 e
    cases ev with
    | stay _ ev' => cases ev'; rw [List.map_singleton, hg]; exact .leaf hlh
    | stop _ hs hr hb ev' =>
      cases ev'
      rw [List.append_nil]
      rw [hg] at hr
      exact hr.tri hlh
  | @node l h P Q hlh hP hQ iP iQ =>
    intro A B e ev
    obtain ⟨g, A', rfl, hg, e'⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨A₁, A₂, rfl, e₁, e₂⟩ := List.map_eq_append_iff.1 e'
    cases ev with
    | stay _ ev' =>
      obtain ⟨B₁, B₂, rfl, h1, h2⟩ := ev'.append A₁ A₂ rfl
      rw [List.map_cons, List.map_append, hg]
      exact .node hlh (iP e₁ h1) (iQ e₂ h2)
    | stop _ hs hr hb ev' =>
      obtain ⟨B₁, B₂, rfl, h1, h2⟩ := ev'.append A₁ A₂ rfl
      rw [hg] at hr
      simp only [List.map_append, hr.cross hlh, List.singleton_append]
      exact .node hlh (iP e₁ h1) (iQ e₂ h2)

end RangeLIS.Curve
