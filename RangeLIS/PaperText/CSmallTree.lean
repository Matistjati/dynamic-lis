import RangeLIS.PaperText.CSmallWords

/-!
# The numbers in the trees of a copy stay small: one tree, a tree with its companion, a layer

**No condition on the values.**  A switch is the result of a binary search over the columns `… , N`, so it is at most `N`, whatever the evaluation `ev` answers (`search_le`, `build_sw`, `repair_sw`).  So all lemmas here hold for any reader of
the profile, any structures for the scores and any list of seams.  This is why `cube_stored_small` needs no good random bits.  `b` is one number with `N ≤ b`; the rows come from the lists that the programs get.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Sizes

open RangeLIS.PaperText Steps

variable {b N : ℕ}

/-! ### Searches -/

/-- A binary search ends in its range. -/
theorem search_le (P : ℕ → Steps Bool) : ∀ (n lo hi : ℕ), hi - lo ≤ n → (TreeAlg.searchS P lo hi).val ≤ hi := by
  intro n; induction n with
  | zero => intro lo hi h; rw [TreeAlg.searchS]; simp only [val_bind, dite_eq_right (show ¬ lo < hi by omega), val_pure]; exact le_rfl
  | succ n ih =>
    intro lo hi h
    rw [TreeAlg.searchS]
    simp only [val_bind]
    by_cases h1 : lo < hi
    · simp only [dite_eq_left h1, val_bind, val_ite]
      split_ifs
      · exact (ih _ _ (by omega)).trans (by omega)
      · exact ih _ _ (by omega)
    · simp only [dite_eq_right h1, val_pure]; exact le_rfl

theorem search_le' (P : ℕ → Steps Bool) (lo hi : ℕ) : (TreeAlg.searchS P lo hi).val ≤ hi := search_le P _ lo hi le_rfl

/-! ### Larger bounds -/

theorem sw_mono {b' : ℕ} (h : b ≤ b') : ∀ {t : Switch.SwT}, sw b t → sw b' t
  | .leaf, _ => trivial
  | .node _ _ _ _, ⟨h1, h2, h3, h4⟩ => ⟨h1.trans h, h2.trans h, sw_mono h h3, sw_mono h h4⟩

theorem pair_mono {b' : ℕ} (h : b ≤ b') {p : ℕ × ℕ} (hp : pair b p) : pair b' p := ⟨hp.1.trans h, hp.2.trans h⟩

theorem tr_mono {ι : Type} {f f' : ι → Prop} {b' : ℕ} (h : b ≤ b') (hf : ∀ x, f x → f' x) : ∀ {T : Tr ι}, tr b f T → tr b' f' T
  | ⟨_, _, _⟩, ⟨h1, h2, h3⟩ => ⟨fun x hx => hf x (h1 x hx), fun j hj => (h2 j hj).trans h, sw_mono h h3⟩

theorem duo_mono {b' : ℕ} (h : b ≤ b') : ∀ {D : Duo ℕ}, duo b D → duo b' D
  | ⟨_, _, _⟩, ⟨h1, h2, h3⟩ => ⟨tr_mono h (fun _ hx => hx.trans h) h1, tr_mono h (fun _ hx => hx.trans h) h2, fun x hx => (h3 x hx).trans h⟩

theorem lay_mono {b' : ℕ} (h : b ≤ b') : ∀ {L : Lay}, lay b L → lay b' L
  | ⟨_, _⟩, ⟨h1, h2, h3⟩ => ⟨duo_mono h h1, tr_mono h (fun _ hp => pair_mono h hp) h2, h3.trans h⟩

/-! ### Switches -/

theorem link_sw (hN : N ≤ b) (J : ℕ → ℕ) (ev : ℕ → ℕ → Steps ℤ) {l r : Switch.SwT} (hl : sw b l) (hr : sw b r) (x y : ℕ) : sw b (Switch.link J N ev l r x y).val :=
  ⟨(search_le' _ _ _).trans hN, (search_le' _ _ _).trans hN, hl, hr⟩

theorem build_sw (hN : N ≤ b) (J : ℕ → ℕ) (ev : ℕ → ℕ → Steps ℤ) : ∀ (n x y : ℕ), y - x ≤ n → sw b (Switch.build J N ev x y).val := by
  intro n; induction n with
  | zero => intro x y h; rw [Switch.build]; simp only [val_bind, ite_eq_right (show ¬ x < y by omega), val_pure]; trivial
  | succ n ih =>
    intro x y h
    rw [Switch.build]
    simp only [val_bind, val_ite]
    split_ifs with h1
    · exact link_sw hN J ev (ih _ _ (by omega)) (ih _ _ (by omega)) x y
    · trivial

theorem repair_sw (hN : N ≤ b) (J : ℕ → ℕ) (ev : ℕ → ℕ → Steps ℤ) : ∀ (t : Switch.SwT) (x y : ℕ) (S : List ℕ), sw b t → sw b (Switch.repair J N ev t x y S).val
  | .leaf, _, _, _, _ => trivial
  | .node s s' l r, x, y, S, h => by
    simp only [Switch.repair, val_bind, val_ite]
    split_ifs
    · exact h
    · exact link_sw hN J ev (repair_sw hN J ev l _ _ _ h.2.2.1) (repair_sw hN J ev r _ _ _ h.2.2.2) x y

/-! ### One tree -/

section
variable {ι : Type} [Inhabited ι] {f : ι → Prop}

omit [Inhabited ι] in
theorem buildT_tr (hN : N ≤ b) (ev : ℕ → ℕ → Steps ℤ) {R : Array ι} {J : Array ℕ} (hR : ∀ x ∈ R, f x) (hJ : ∀ j ∈ J, j ≤ b) : tr b f (buildT N ev R J).val :=
  ⟨hR, hJ, build_sw hN _ ev _ _ _ le_rfl⟩

theorem repairT_tr (hN : N ≤ b) (κ : ι → ℕ) (ev : ℕ → ℕ → Steps ℤ) (cuts : List ℕ) {T : Tr ι} (h : tr b f T) : tr b f (repairT κ N ev T cuts).val := by
  obtain ⟨R, J, t⟩ := T
  exact ⟨h.1, h.2.1, repair_sw hN _ ev _ _ _ _ h.2.2⟩

theorem mkTr_tr (hN : N ≤ b) {jos : ι → Steps ℕ} (ev : ι → ℕ → Steps ℤ) {l : List ι} (hl : ∀ x ∈ l, f x) (hj : ∀ x ∈ l, (jos x).val ≤ b) : tr b f (mkTr N jos ev l).val := by
  unfold mkTr
  simp only [val_bind, val_toArrayL, val_traverseL]
  refine buildT_tr hN _ (fun x hx => hl x (by simpa using hx)) fun j hx => ?_
  obtain ⟨x, h1, rfl⟩ := List.mem_map.1 (by simpa using hx)
  exact hj x h1
end

/-! ### A tree with its companion -/

theorem repairD_duo (hN : N ≤ b) (κ : ℕ → ℕ) (ev : ℕ → ℕ → Steps ℤ) (cuts : List ℕ) {D : Duo ℕ} (h : duo b D) : duo b (repairD κ N ev D cuts).val := by
  obtain ⟨T, T', e⟩ := D
  exact ⟨repairT_tr hN κ _ cuts h.1, repairT_tr hN κ _ cuts h.2.1, h.2.2⟩

variable {jos : ℕ → Steps ℕ} (hj : ∀ x ≤ b, (jos x).val ≤ b)
include hj

theorem mkDuo_duo (hN : N ≤ b) (ev : ℕ → ℕ → Steps ℤ) {xs : List ℕ} (h : ∀ x ∈ xs, x ≤ b) : duo b (mkDuo N jos ev xs).val :=
  ⟨mkTr_tr hN ev h fun x hx => hj x (h x hx), mkTr_tr hN ev (by simp) (by simp), by simp [mkDuo]⟩

theorem changeD_duo (hN : N ≤ b) (κ : ℕ → ℕ) (ev : ℕ → ℕ → Steps ℤ) (cuts : List ℕ) {D : Duo ℕ} (h : duo b D) : duo b (changeD κ N jos ev D cuts).val := by
  obtain ⟨T, T', e⟩ := D
  exact ⟨repairT_tr hN κ _ cuts h.1, mkTr_tr hN ev h.2.2 fun x hx => hj x (h.2.2 x hx), h.2.2⟩

omit hj in
theorem insL_le (κ : ℕ → ℕ) {x : ℕ} (hx : x ≤ b) : ∀ l : List ℕ, (∀ y ∈ l, y ≤ b) → ∀ y ∈ (insL κ x l).val, y ≤ b := by
  intro l; induction l with
  | nil => intro _ y hy; simp only [insL, val_bind, val_pure, List.mem_singleton] at hy; omega
  | cons z l ih =>
    intro h y hy
    have h1 := h z List.mem_cons_self
    have h2 := fun w hw => h w (List.mem_cons_of_mem z hw)
    simp only [insL, val_bind, val_ite, val_pure] at hy
    split_ifs at hy
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact h y hy
    · exact h y hy
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact h1
      · exact ih h2 y hy

/-- The new row of a local event. -/
theorem addRow_duo (hN : N ≤ b) (κ : ℕ → ℕ) (ev : ℕ → ℕ → Steps ℤ) {D : Duo ℕ} (h : duo b D) {x : ℕ} (hx : x ≤ b) : duo b (addRow κ N jos ev D x).val := by
  unfold addRow
  simp only [val_bind, val_ite]
  split_ifs
  · exact h
  · have l := insL_le κ hx D.extra h.2.2
    exact ⟨h.1, mkTr_tr hN ev l fun y hy => hj y (l y hy), l⟩
  · exact h
  · have l := insL_le κ hx D.extra h.2.2
    exact ⟨h.1, mkTr_tr hN ev l fun y hy => hj y (l y hy), l⟩

omit hj

/-! ### The trees of a short window and of a layer; `β` is the last column of the window -/

variable {β : ℕ} (hβ : β + 1 ≤ b)
include hβ

theorem mkShort_duo (rf : ℕ → Steps ℤ) (rt : ℕ → ℕ → Steps ℤ) {xs : List ℕ} (h : ∀ x ∈ xs, x ≤ b) : duo b (mkShort rf rt β xs).val := mkDuo_duo (fun _ hx => hx) hβ _ h

theorem locShort_duo (rf : ℕ → Steps ℤ) (rt : ℕ → ℕ → Steps ℤ) (l : List ℕ) {D : Duo ℕ} (h : duo b D) : duo b (locShort rf rt β l D).val := changeD_duo (fun _ hx => hx) hβ id _ l h

theorem extShort_duo (rf : ℕ → Steps ℤ) (rt : ℕ → ℕ → Steps ℤ) (x1 x2 : ℕ) {D : Duo ℕ} (h : duo b D) : duo b (extShort rf rt β x1 x2 D).val := repairD_duo hβ id _ _ h

theorem rowShort_duo (rf : ℕ → Steps ℤ) (rt : ℕ → ℕ → Steps ℤ) {k : ℕ} (hk : k ≤ b) {D : Duo ℕ} (h : duo b D) : duo b (rowShort rf rt β k D).val :=
  addRow_duo (fun _ hx => hx) hβ id _ h (by omega)

omit hβ in
theorem firstPiv_le {R : Array (ℕ × ℕ)} (h : R.size ≤ b) (x : ℕ) : (firstPiv R x).val ≤ b := (search_le' _ _ _).trans h

theorem mkLay_lay (rf : ℕ → Steps ℤ) (ra rb : ℕ → ℕ → Steps ℤ) {xs : List ℕ} (h : ∀ x ∈ xs, x ≤ b) {R : List (ℕ × ℕ)} (hR : ∀ p ∈ R, pair b p) (hr : R.length ≤ b) : lay b (mkLay rf ra rb β xs R).val := by
  unfold mkLay
  simp only [val_bind, val_toArrayL, val_mapL, val_pure]
  have s : R.toArray.size ≤ b := by simpa using hr
  refine ⟨mkDuo_duo (fun x _ => firstPiv_le s x) s _ h, buildT_tr hβ _ (fun p hp => hR p (by simpa using hp)) fun j hj => ?_, s⟩
  obtain ⟨p, h1, rfl⟩ := List.mem_map.1 (List.mem_toArray.1 hj)
  exact (hR p h1).2

theorem locLay_lay (rf : ℕ → Steps ℤ) (ra rb : ℕ → ℕ → Steps ℤ) (I : List (ℕ × ℕ)) {L : Lay} (h : lay b L) : lay b (locLay rf ra rb β I L).val := by
  obtain ⟨F, ⟨R, J, t⟩⟩ := L
  exact ⟨changeD_duo (fun x _ => firstPiv_le h.2.2 x) h.2.2 id _ _ h.1, buildT_tr hβ _ h.2.1.1 h.2.1.2.1, h.2.2⟩

theorem extLay_lay (rfo rfn : ℕ → Steps ℤ) (ra rb : ℕ → ℕ → Steps ℤ) (x1 x2 : ℕ) (up : Bool) {L : Lay} (h : lay b L) : lay b (extLay rfo rfn ra rb β x1 x2 up L).val := by
  obtain ⟨F, ⟨R, J, t⟩⟩ := L
  unfold extLay
  cases up <;> exact ⟨repairD_duo h.2.2 id _ _ h.1, repairT_tr hβ _ _ _ h.2.1, h.2.2⟩

omit hβ in
theorem rowLay_lay (rf : ℕ → Steps ℤ) (ra : ℕ → ℕ → Steps ℤ) {k : ℕ} (hk : k ≤ b) {L : Lay} (h : lay b L) : lay b (rowLay rf ra k L).val := by
  obtain ⟨F, ⟨R, J, t⟩⟩ := L
  exact ⟨addRow_duo (fun x _ => firstPiv_le h.2.2 x) h.2.2 id _ h.1 (by omega), h.2.1, h.2.2⟩

end RangeLIS.PaperText.Cube.Sizes
