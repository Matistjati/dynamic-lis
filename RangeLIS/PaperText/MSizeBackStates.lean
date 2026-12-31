import RangeLIS.PaperText.MSizeBackRun

/-!
# Copies in the background, for the program of the text: all whole states of a run

As `CSmallBackStates.lean`, for `partsT`. `statesW` lists all whole states of a run: after preprocessing, and after every single event of the first `t` assignments. `statesW_kept`: `KeptW b (2t)` for all of them, **for every outcome** of the random bits.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Whole.Sizes

open RangeLIS.PaperText RangeLIS.PaperText.Cube.Sizes Steps DynLIS.CubeOuter DynLIS.CubeOuter.Slow RangeLIS.Corridor Background

variable {Q b E : ℕ} {c : Par} {hS : 1 ≤ c.S} {A : Arr} {a : Array (Option ℤ)}

/-! ### Preprocessing -/

theorem orderL_kept (hA : Small c.n c.U A) (ha : Cells c A a) (hb : 2 * (c.M + c.Y) + 3 ≤ b) (hQ : Q ≤ b) (h2S : 2 ≤ c.S) (χ : Fin Q → ℕ) (tl : Array (cubeDict partsT c).δ) :
    ∀ (m k : ℕ) (rw : Array Row) (jb : Array (JobW Q (cubeScores partsT c hS) (cubeDict partsT c))), k + m = c.n' → jb.size = c.n' + 1 → (∀ j, 1 ≤ j → j ≤ k → jobG b 0 jb[j]!) →
    let r := orderL (cubeRowBuilder partsT c hS Q) χ a tl m k rw jb
    r.val.1[0]! = rw[0]! ∧ r.val.2[0]! = jb[0]! ∧ ∀ j, 1 ≤ j → j ≤ c.n' → jobG b 0 r.val.2[j]! := by
  intro m; induction m with
  | zero => intro k rw jb hk _ h; exact ⟨rfl, rfl, fun j j1 j2 => h j j1 (by omega)⟩
  | succ m ih =>
    intro k rw jb hk hs h
    simp only [orderL, val_bind, val_writeA, val_replicateL, val_toArrayL]
    have hq : ∀ x ∈ (List.replicate (c.M + 2) (default : Item (cubeDict partsT c))).toArray, itemK b x := fun x hx => by
      rw [(List.mem_replicate.1 (List.mem_toArray.1 hx)).2]; exact itemK_default
    have o := order_kept (hS := hS) (E := 0) hA hb hQ χ (Nat.succ_pos k) (row_init (k := k) ha hS).1 tl[k]! hq (by simp)
    have oc : (orderW (cubeRowBuilder partsT c hS Q) χ (rowS a (min ((k+1) * c.M) c.n + 1) (rowH c) (2 ^ rowH c) (k * c.M + 1)).val (k+1) tl[k]! (List.replicate (c.M + 2) (default : Item (cubeDict partsT c))).toArray).cnt < qq c.S := by
      change 0 < _; unfold qq; omega
    generalize orderW (cubeRowBuilder partsT c hS Q) χ (rowS a (min ((k+1) * c.M) c.n + 1) (rowH c) (2 ^ rowH c) (k * c.M + 1)).val (k+1) tl[k]! (List.replicate (c.M + 2) (default : Item (cubeDict partsT c))).toArray = J at o oc ⊢
    obtain ⟨r1, r2, r3⟩ := ih (k+1) (rw.setIfInBounds (k+1) (rowS a (min ((k+1) * c.M) c.n + 1) (rowH c) (2 ^ rowH c) (k * c.M + 1)).val) (jb.setIfInBounds (k+1) J) (by omega) (by rw [Array.size_setIfInBounds, hs]) fun j j1 j2 => by
      rcases Sizes.get_set jb (k+1) J j with ⟨-, -, e⟩ | ⟨n1, e⟩ <;> rw [e]
      · exact ⟨o, oc⟩
      · exact h j j1 (by
          rcases Nat.lt_or_ge j (k+1) with h | h
          · omega
          · exact absurd ⟨by omega, by omega⟩ n1)
    refine ⟨r1.trans ?_, r2.trans ?_, r3⟩
    · rcases Sizes.get_set rw (k+1) (rowS a (min ((k+1) * c.M) c.n + 1) (rowH c) (2 ^ rowH c) (k * c.M + 1)).val 0 with ⟨e, -⟩ | ⟨-, e⟩
      · omega
      · exact e
    · rcases Sizes.get_set jb (k+1) J 0 with ⟨e, -⟩ | ⟨-, e⟩
      · omega
      · exact e

/-- **After preprocessing.** -/
theorem initW_kept (hA : Small c.n c.U A) (ha : Cells c A a) (h0 : ∀ v, a[0]! = some v → |v| ≤ c.U) (h2S : 2 ≤ c.S) (hb : 2 * (c.M + c.Y) + 3 ≤ b) (hQ : Q ≤ b) (χ : Fin Q → ℕ) :
    KeptW b 0 A (initW (cubeBuilder partsT c hS Q) (cubeRowBuilder partsT c hS Q) χ a).val := by
  have R := (initW_spec (χ := χ) (cubeBuilder partsT c hS Q) (cubeRowBuilder partsT c hS Q) (cube_budget_ok partsT c Q hS) hS hA ha).1
  have k0 := initT_kept (hS := hS) hA ha h0 h2S hb hQ χ
  have ag : ∀ j : ℕ, ((initT (cubeBuilder partsT c hS Q) χ a).val.cp[j]! : Slot Q (cubeScores partsT c hS) (cubeDict partsT c)).age = 0 := fun j => by
    unfold initT; simp only [val_bind, val_replicateL, val_toArrayL, val_pure]
    exact initL_age χ j c.n' 0 (all_get (f := fun s : Slot Q (cubeScores partsT c hS) (cubeDict partsT c) => s.age = 0) (fun s h => by rw [(List.mem_replicate.1 (List.mem_toArray.1 h)).2]; rfl) rfl j)
  have r1 := R.rws; have r2 := R.jbs; have r3 := R.rw
  unfold initW at r1 r2 r3 ⊢
  simp only [val_bind, val_replicateL, val_toArrayL, val_pure] at r1 r2 r3 ⊢
  generalize initT (cubeBuilder partsT c hS Q) χ a = T at *
  obtain ⟨o1, o2, o3⟩ := orderL_kept (hS := hS) hA ha hb hQ h2S χ T.val.tl c.n' 0 (List.replicate (c.n' + 1) (Row.cell none)).toArray (List.replicate (c.n' + 1) (default : JobW Q (cubeScores partsT c hS) (cubeDict partsT c))).toArray (by omega) (by simp)
    (fun j j1 j2 => by omega)
  refine ⟨k0.cells, k0.zero, k0.tables.1, fun j => ?_, r1, o1.trans (by simp), r3, r2, o2.trans (by simp), o3⟩
  have s := k0.tables.cp_get j
  exact ⟨by have := s.1; rw [ag j] at this; exact this, s.2.1, (ag j).le⟩

/-! ### The states of a run -/

section
variable (χ : Fin Q → ℕ) (N g : ℕ)

/-- **The whole states after the single events of an assignment** `q = (h, y)`: after the deletion, if the cell `h` is not empty, and after the insertion of `y`. -/
noncomputable def eventStatesW (q : ℕ × ℤ) (T : WSt c Q (cubeScores partsT c hS) (cubeDict partsT c)) : List (WSt c Q (cubeScores partsT c hS) (cubeDict partsT c)) :=
  if (T.A[q.1]!).isSome then
    let T1 := (eventW (cubeRowBuilder partsT c hS Q) χ N g q.1 none false T).val
    [T1, (eventW (cubeRowBuilder partsT c hS Q) χ N g q.1 (some q.2) true T1).val]
  else [(eventW (cubeRowBuilder partsT c hS Q) χ N g q.1 (some q.2) true T).val]

/-- The last of them is the state after the assignment. -/
theorem eventStatesW_last (q : ℕ × ℤ) (T : WSt c Q (cubeScores partsT c hS) (cubeDict partsT c)) : (assignW (cubeRowBuilder partsT c hS Q) χ N g q T).val.1 ∈ eventStatesW χ N g q T := by
  unfold eventStatesW assignW
  simp only [val_bind, val_ite, val_pure]
  split_ifs
  · exact List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)
  · exact List.mem_singleton.2 rfl

/-- **All whole states of a run**: `T0`, and the states after every single event of the first `t` assignments. -/
noncomputable def statesW (T0 : WSt c Q (cubeScores partsT c hS) (cubeDict partsT c)) (adv : List ℕ → ℕ × ℤ) : ℕ → List (WSt c Q (cubeScores partsT c hS) (cubeDict partsT c))
  | 0 => [T0]
  | t+1 => statesW T0 adv t ++ eventStatesW χ N g (adv (runW (cubeRowBuilder partsT c hS Q) χ N g T0 adv t).val.2) (runW (cubeRowBuilder partsT c hS Q) χ N g T0 adv t).val.1

variable (T0 : WSt c Q (cubeScores partsT c hS) (cubeDict partsT c)) (adv : List ℕ → ℕ × ℤ)

theorem statesW_run : ∀ {t i : ℕ}, i ≤ t → (runW (cubeRowBuilder partsT c hS Q) χ N g T0 adv i).val.1 ∈ statesW χ N g T0 adv t
  | 0, i, h => by obtain rfl := Nat.le_zero.1 h; exact List.mem_singleton.2 rfl
  | t+1, i, h => by
    unfold statesW
    rcases Nat.lt_or_ge t i with h1 | h1
    · obtain rfl : i = t+1 := by omega
      refine List.mem_append_right _ ?_
      simp only [runW, val_bind, val_pure]
      exact eventStatesW_last χ N g _ _
    · exact List.mem_append_left _ (statesW_run h1)
end

/-! ### Every outcome -/

variable {T0 : WSt c Q (cubeScores partsT c hS) (cubeDict partsT c)} {adv : List ℕ → ℕ × ℤ}

theorem KeptW.mono {E' : ℕ} (hE : E ≤ E') {T : WSt c Q (cubeScores partsT c hS) (cubeDict partsT c)} (h : KeptW b E A T) : KeptW b E' A T :=
  { h with cp := fun j => (h.cp j).mono hE, job := fun j j1 j2 => (h.job j j1 j2).mono hE }

theorem eventStatesW_kept (hA : Small c.n c.U A) (hb : 2 * (c.M + c.Y) + 3 ≤ b) (hQ : Q ≤ b) (h2S : 2 ≤ c.S) (χ : Fin Q → ℕ) (N g : ℕ) {q : ℕ × ℤ} (h1 : 1 ≤ q.1) (h2 : q.1 ≤ c.n) (h3 : |q.2| ≤ c.U) {T : WSt c Q (cubeScores partsT c hS) (cubeDict partsT c)}
    (hT : KeptW b E A T) : ∀ T' ∈ eventStatesW χ N g q T, ∃ A', Small c.n c.U A' ∧ KeptW b (E+2) A' T' := by
  have e0 := hT.cells.2 q.1 h1 h2
  unfold eventStatesW
  intro T' m
  split_ifs at m with h
  · rw [e0] at h
    have l1 : Legal c.n c.U A q.1 none false := ⟨h1, h2, Or.inr ⟨rfl, h, rfl⟩⟩
    have a1 := l1.small hA
    have l2 : Legal c.n c.U (Function.update A q.1 none) q.1 (some q.2) true := ⟨h1, h2, Or.inl ⟨rfl, Function.update_self .., q.2, rfl, h3⟩⟩
    have k1 := eventW_kept hA hb hQ h2S χ N g l1 hT
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, a1, k1.mono (by omega)⟩
    · obtain rfl := List.mem_singleton.1 m
      exact ⟨_, l2.small a1, eventW_kept a1 hb hQ h2S χ N g l2 k1⟩
  · rw [e0] at h
    have l2 : Legal c.n c.U A q.1 (some q.2) true := ⟨h1, h2, Or.inl ⟨rfl, by simpa using h, q.2, rfl, h3⟩⟩
    obtain rfl := List.mem_singleton.1 m
    exact ⟨_, l2.small hA, (eventW_kept hA hb hQ h2S χ N g l2 hT).mono (by omega)⟩

/-- **All states, for every outcome**: after `t` assignments there were at most `2t` events. -/
theorem statesW_kept (hA : Small c.n c.U A) (hb : 2 * (c.M + c.Y) + 3 ≤ b) (hQ : Q ≤ b) (h2S : 2 ≤ c.S) (χ : Fin Q → ℕ) (N g : ℕ) (hadv : IsAdv c.n c.U adv) (hT : KeptW b 0 A T0) :
    ∀ t, ∀ T ∈ statesW χ N g T0 adv t, ∃ A', Small c.n c.U A' ∧ KeptW b (2 * t) A' T
  | 0, T, h => by obtain rfl := List.mem_singleton.1 h; exact ⟨A, hA, hT⟩
  | t+1, T, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨A', h1, h2⟩ := statesW_kept hA hb hQ h2S χ N g hadv hT t T h
      exact ⟨A', h1, h2.mono (by omega)⟩
    · obtain ⟨A', h1, h2⟩ := statesW_kept hA hb hQ h2S χ N g hadv hT t _ (statesW_run χ N g T0 adv le_rfl)
      obtain ⟨g1, g2, g3⟩ := hadv (runW (cubeRowBuilder partsT c hS Q) χ N g T0 adv t).val.2
      exact eventStatesW_kept h1 hb hQ h2S χ N g g1 g2 g3 h2 T h

end RangeLIS.PaperText.Cube.Whole.Sizes
