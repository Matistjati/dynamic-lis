import RangeLIS.Short.AdvanceGroup

/-!
# Short proof: one name passes all groups

**Paper:** `lem:advance`: "For each source `i` alone we follow `ΔF^f_i` on the whole range from its first cut on, by lem:group-intervals with one interval and without neighbours."

`GiOk`: what the program `gi` does for one question (this is all that the desk needs of lem:group-intervals).  `dat u D i f`: the names before `i` are at the date `D`, and `i` itself in the groups before `f`.  `groups_spec`: the induction over the groups; the time is `≲ k` for each.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.BelowHalf.Store (Vec Splits)
open DynLIS.CubeOuter (Price lg)

/-- One question of the desk, about the name `i` and all ends: the answer is the change of the profile by at most `7 k` pieces. -/
def GiOk (gi : Intervals) (Λ n : ℕ) (s : ASt) (C : Calc) (W : Truth) (u D : ℕ) (X : Parts) : Prop := ∀ (f : ℕ) (i : ℤ) (A : List Piece), 1 ≤ f → f ≤ C.t → C.fst (f - 1) ≤ i → i ≤ C.i₁ → Splits (C.gap u D (f - 1) i) C.I.e C.I.d A →
  let R := gi (s.station n (C.I.own W u D).length X f) [⟨i, C.I.d, C.I.e, none, none, A⟩]
  ∃ Q, R.val = [Q] ∧ Splits (C.gap u D f i) C.I.e C.I.d Q ∧ Q.length ≤ 7 * (C.I.own W u D).length ∧ R.cost ≤ Λ * ((C.I.own W u D).length + A.length)

/-- The dates while the name `i` is in front of the group `f`. -/
def dat (u D : ℕ) (i : ℤ) (f : ℕ) : ℕ → ℤ → ℕ := fun f' j => if j < i ∨ (j = i ∧ f' < f) then D else u

theorem dat_step (u D : ℕ) (i : ℤ) (f : ℕ) : upd (dat u D i f) f i D = dat u D i (f + 1) := by
  funext f' j
  unfold upd dat
  split_ifs <;> first | rfl | (exfalso; omega)

/-- What is known of the change at the cut in front of the group `f`. -/
def Known (κ : ℕ) (C : Calc) (W : Truth) (u D f : ℕ) (i : ℤ) : Option (List Piece) → Prop
  | none => i < C.fst (f - 1)
  | some A => C.fst (f - 1) ≤ i ∧ Splits (C.gap u D (f - 1) i) C.I.e C.I.d A ∧ A.length ≤ 13 * κ * (C.I.own W u D).length

/-- **The first cut of a name.** -/
theorem enter_step : ∃ P : Price, ∀ (n a ω κ : ℕ) (s : ASt) (C : Calc) (W : Truth) (u D : ℕ) (X : Parts) (src : ℕ → List PaperText.Below.Pt) (f : ℕ) (i : ℤ) (V : Dic Vec) (T : Dic TRec) (dc : ℕ → ℕ) (dt : ℕ → ℤ → ℕ),
    Moves n ω κ s C W u D X src → 1 ≤ f → f ≤ C.t → C.fst f ≤ i → i < C.fst (f - 1) → dt f i = u →
    GainsAt s a V C dt → Terms n κ a s T C W X.group (fun _ _ => True) dc dt →
    let Q := rowRunsT (X.enter f).flat i s.d s.I.d s.I.e []
    let V' := s.gainT f i Q.val V
    (Splits (C.gap u D f i) C.I.e C.I.d Q.val ∧ Q.val.length ≤ 13 * κ * (C.I.own W u D).length) ∧
      GainsAt s (a + 60 * ((n + 1) * (C.I.own W u D).length)) V'.val C (upd dt f i D) ∧ Terms n κ (a + 60 * ((n + 1) * (C.I.own W u D).length)) s T C W X.group (fun _ _ => True) dc (upd dt f i D) ∧ Q.cost + V'.cost ≤ 50 * (κ + 1) ^ 5 * (P.unit n κ + 1) * (C.I.own W u D).length := by
  obtain ⟨P, h⟩ := gain_spec
  refine ⟨P, fun n cl ω κ s C W u D X src f i V T dc dt m f1 f2 i1 i2 hdt hV hT => ?_⟩
  have de : C.I.d ≤ C.I.e := m.calc_.place.1.labels.2.1
  have k1 := m.some_
  have o := m.small
  have i3 : i ≤ C.i₁ := by have a := first_le m.calc_ (Nat.zero_le (f - 1)) (by omega); rw [m.first] at a; omega
  have va := m.vary f2 i1 i3 de
  have e := (m.parts.enter f f2).flat trivial
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have hh := m.size.heights
  rw [m.size.p] at hh
  have a := rowRuns_spec e i1 (Int.le_sub_one_of_lt i2) s.d C.I.d C.I.e [] C.I.e le_rfl de le_rfl (by exact_mod_cast hh) le_rfl (by simp only [Splits]; omega)
  dsimp only at a ⊢
  rw [m.size.same.2]
  generalize rowRunsT (X.enter (g + 1)).flat i s.d C.I.d C.I.e [] = Q at a
  obtain ⟨a1, a2, a3⟩ := a
  have a1 : Splits (C.gap u D (g + 1) i) C.I.e C.I.d Q.val := a1
  have a₃ := h n cl (3 * (C.I.own W u D).length) s V (g + 1) i (C.gap u D (g + 1) i) (fun z => C.F u (g + 1) i z - C.F C.I.D₀ (g + 1) i z) Q.val (by rw [m.size.same.2]; exact de) (by rw [m.size.same.2]; exact m.range) (m.size.row m.calc_ f2 i1 i3)
    (by have := hV.2 _ f2 i i1 i3; rw [hdt] at this; rw [m.size.same.2]; exact this) (by rw [m.size.same.2]; exact a1) hV.1 (by rw [m.size.same.2]; exact gap_abs m f2 i1 i3)
  dsimp only at a₃
  rw [m.size.same.2] at a₃
  generalize s.gainT (g + 1) i Q.val V = V' at a₃
  obtain ⟨c1, c2, cz, c3⟩ := a₃
  have rg := m.range
  have t2 := (clock_group (n := n) (a := cl) (v := 0) (show Q.val.length ≤ n + 1 by have := splits_few Q.val _ a1 (by omega); omega) (Nat.zero_le _) k1).2
  have b1 : 2 * s.d * vary (C.gap u D (g + 1) i) C.I.d C.I.e ≤ 2 * κ * (C.I.own W u D).length := by
    calc _ ≤ 2 * s.d * (6 * (C.I.own W u D).length) := Nat.mul_le_mul_left _ va
      _ = 2 * (6 * s.d) * (C.I.own W u D).length := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have b2 : Q.val.length ≤ 1 + 2 * κ * (C.I.own W u D).length := by
    simp only [List.length_nil] at a2
    have b1 := b1; unfold Calc.gap at b1; omega
  have b3 : Q.cost ≤ (ω + 1) * (1 + 2 * κ * (C.I.own W u D).length) := a3.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left b1 1))
  set k := (C.I.own W u D).length
  have kk : k ≤ κ * k := Nat.le_mul_of_pos_left _ (by omega)
  clear rg
  refine ⟨⟨a1, ?_⟩, ⟨cz.imp fun _ q => by rw [m.size.same.2]; exact q.later t2, fun f' hf' j j1 j2 => ?_⟩, (hT.congr fun f' f1' f2' j j1 j2 => ?_).later (Nat.le_add_right _ _), ?_⟩
  all_goals clear t2
  · have : 13 * κ * k = 13 * (κ * k) := by ring
    have : 2 * κ * k = 2 * (κ * k) := by ring
    omega
  · by_cases q : f' = g + 1 ∧ j = i
    · obtain ⟨rfl, rfl⟩ := q
      refine c1.congr fun z _ _ => ?_
      simp only [upd, and_self, if_true, Calc.gap]; ring
    · have := hV.2 f' hf' j j1 j2
      simp only [upd, if_neg q]
      exact c2 _ _ (m.size.row m.calc_ hf' j1 j2) (fun w => q (m.size.row_inj m.calc_ hf' j1 j2 f2 i1 i3 w)) this
  · unfold upd
    refine if_neg fun q => ?_
    rw [q.1, q.2] at j1; omega
  · have u3 : P.unit n 0 ≤ P.unit n κ := by unfold Price.unit; exact Nat.mul_le_mul_left _ (by omega)
    set p := P.unit n κ
    set y := κ + 1 with ey
    have y2 : y ^ 2 ≤ y ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have w0 : 4 * y * k = 2 * κ * k + 2 * (κ * k) + 4 * k := by rw [ey]; ring
    have w : 1 + 2 * κ * k + 1 ≤ 4 * y * k := by omega
    calc _ ≤ y * (4 * y * k) + (2 * y * (p + 1)) * (4 * y * k) := Nat.add_le_add (b3.trans (Nat.mul_le_mul (by omega) (by omega))) (c3.trans (Nat.mul_le_mul (by nlinarith) (by omega)))
      _ = y ^ 2 * (4 * k + 8 * (p + 1) * k) := by ring
      _ ≤ y ^ 5 * (50 * (p + 1) * k) := Nat.mul_le_mul y2 (by nlinarith)
      _ = _ := by ring

/-- **One name through all groups.** -/
theorem groups_spec : ∃ P : Price, ∀ (gi : Intervals) (Λ n ω κ : ℕ) (s : ASt) (C : Calc) (W : Truth) (u D : ℕ) (X : Parts) (src : ℕ → List PaperText.Below.Pt) (i : ℤ) (dc : ℕ → ℕ),
    Moves n ω κ s C W u D X src → GiOk gi Λ n s C W u D X → C.fst C.t ≤ i → i ≤ C.i₁ →
    ∀ (m a f : ℕ) (O : Option (List Piece)) (V : Dic Vec) (T : Dic TRec), f + m = C.t + 1 → 1 ≤ f → Known κ C W u D f i O → GainsAt s a V C (dat u D i f) → Terms n κ a s T C W X.group (fun _ _ => True) dc (dat u D i f) →
    let r := s.groupsT gi n (C.I.own W u D).length X i m f O V T
    (∃ A, r.val.1 = some A ∧ Splits (C.gap u D C.t i) C.I.e C.I.d A ∧ A.length ≤ 13 * κ * (C.I.own W u D).length) ∧
      GainsAt s (a + m * (60 * ((n + 1) * (C.I.own W u D).length))) r.val.2.1 C (dat u D i (C.t + 1)) ∧ Terms n κ (a + m * (60 * ((n + 1) * (C.I.own W u D).length))) s r.val.2.2 C W X.group (fun _ _ => True) dc (dat u D i (C.t + 1)) ∧
      r.cost ≤ m * ((14 * (κ + 1) * Λ + 301 * (κ + 1) ^ 5 * (P.unit n κ + 1)) * (C.I.own W u D).length) + 1 := by
  obtain ⟨P₁, h₁⟩ := group_step
  obtain ⟨P₂, h₂⟩ := enter_step
  obtain ⟨P, hP⟩ : DynLIS.CubeBlock.K3.Cheap fun n κ => P₁.unit n κ + P₂.unit n κ := by cheap
  refine ⟨P, fun gi Λ n ω κ s C W u D X src i dc mv hgi i1 i2 m => ?_⟩
  have pr := hP n κ
  beta_reduce at pr
  have k1 := mv.some_
  have o := mv.small
  set k := (C.I.own W u D).length with ek
  set y := κ + 1 with ey
  set p := P.unit n κ with ep
  set B := (14 * y * Λ + 301 * y ^ 5 * (p + 1)) * k with eB
  have yk : 1 ≤ y ^ 5 * (p + 1) * k := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)) k1
  have eB' : B = 14 * y * Λ * k + 301 * (y ^ 5 * (p + 1) * k) := by rw [eB]; ring
  have dself : ∀ f, dat u D i f f i = u := fun f => by unfold dat; exact if_neg (by omega)
  induction m with
  | zero =>
    intro cl f O V T hf f1 hO hV hT
    obtain rfl : f = C.t + 1 := by omega
    simp only [ASt.groupsT, val_bind, cost_bind, val_pure, cost_pure, cost_tick]
    refine ⟨?_, hV.later (Nat.le_add_right _ _), hT.later (Nat.le_add_right _ _), by omega⟩
    cases O with
    | none => simp only [Known, Nat.add_sub_cancel] at hO; omega
    | some A => simp only [Known, Nat.add_sub_cancel] at hO; exact ⟨A, rfl, hO.2⟩
  | succ m ih =>
    intro cl f O V T hf f1 hO hV hT
    have f2 : f ≤ C.t := by omega
    have eB2 : (m + 1) * B = m * B + B := by ring
    have cl2 : cl + 60 * ((n + 1) * k) + m * (60 * ((n + 1) * k)) = cl + (m + 1) * (60 * ((n + 1) * k)) := by ring
    have cl3 : cl + m * (60 * ((n + 1) * k)) ≤ cl + (m + 1) * (60 * ((n + 1) * k)) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ m)) _
    cases O with
    | none =>
      have hO : i < C.fst (f - 1) := hO
      by_cases c : C.fst f ≤ i
      · have a := h₂ n cl ω κ s C W u D X src f i V T dc _ mv f1 f2 c hO (dself f) hV hT
        dsimp only at a
        rw [dat_step] at a
        simp only [ASt.groupsT, mv.size.same.1, if_pos c, val_bind, cost_bind, cost_tick]
        generalize rowRunsT (X.enter f).flat i s.d s.I.d s.I.e [] = Q at a
        generalize s.gainT f i Q.val V = V' at a
        obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := a
        have b := ih _ (f + 1) (some Q.val) V'.val T (by omega) (by omega) ⟨by rw [Nat.add_sub_cancel]; exact c, by rw [Nat.add_sub_cancel]; exact a1, a2⟩ a3 a4
        dsimp only at b
        generalize s.groupsT gi n k X i m (f + 1) (some Q.val) V'.val T = R at b
        obtain ⟨b1, b2, b3, b4⟩ := b
        rw [← ek, cl2] at b2 b3
        refine ⟨b1, b2, b3, ?_⟩
        clear cl2 cl3
        have : Q.cost + V'.cost ≤ 50 * (y ^ 5 * (p + 1) * k) := a5.trans (by
          calc _ ≤ 50 * y ^ 5 * (p + 1) * k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
            _ = _ := by ring)
        omega
      · simp only [ASt.groupsT, mv.size.same.1, if_neg c, val_bind, cost_bind, cost_tick]
        have b := ih cl (f + 1) none V T (by omega) (by omega) (by simp only [Known, Nat.add_sub_cancel]; omega) (hV.congr fun f' _ j j1 _ => ?_) (hT.congr fun f' f1' _ j j1 _ => ?_)
        · dsimp only at b
          generalize s.groupsT gi n k X i m (f + 1) none V T = R at b
          obtain ⟨b1, b2, b3, b4⟩ := b
          exact ⟨b1, b2.later cl3, b3.later cl3, by clear cl2 cl3; omega⟩
        · unfold dat
          by_cases q : f' = f ∧ j = i
          · rw [q.1, q.2] at j1; omega
          · split_ifs <;> first | rfl | (exfalso; omega)
        · unfold dat
          by_cases q : f' = f ∧ j = i
          · rw [q.1, q.2] at j1; omega
          · split_ifs <;> first | rfl | (exfalso; omega)
    | some A =>
      obtain ⟨g1, g2, g3⟩ := hO
      have q := hgi f i A f1 f2 g1 i2 g2
      dsimp only at q
      simp only [ASt.groupsT, mv.size.same.2, val_bind, cost_bind, cost_tick]
      rw [← ek] at q
      generalize gi (s.station n k X f) [⟨i, C.I.d, C.I.e, none, none, A⟩] = G at q
      obtain ⟨Q, q1, q2, q3, q4⟩ := q
      simp only [q1, List.headD_cons]
      have a := h₁ n cl ω κ s C W u D X src f i A Q V T dc _ mv f1 f2 g1 i2 g2 q2 g3 (q3.trans (Nat.mul_le_mul_right _ (by omega))) (dself f) hV hT
      dsimp only at a
      rw [dat_step] at a
      generalize s.marksT (X.group f) f i T = T₁ at a
      generalize s.jumpsT (X.group f) f i A T₁.val = T₂ at a
      generalize s.gainT f i Q V = V' at a
      obtain ⟨a1, a2, a3⟩ := a
      have b := ih _ (f + 1) (some Q) V'.val T₂.val (by omega) (by omega) ⟨by rw [Nat.add_sub_cancel]; exact (first_le mv.calc_ (by omega) f2).trans g1, by rw [Nat.add_sub_cancel]; exact q2, q3.trans (Nat.mul_le_mul_right _ (by omega))⟩ a1 a2
      dsimp only at b
      generalize s.groupsT gi n k X i m (f + 1) (some Q) V'.val T₂.val = R at b
      obtain ⟨b1, b2, b3, b4⟩ := b
      rw [← ek, cl2] at b2 b3
      refine ⟨b1, b2, b3, ?_⟩
      clear cl2 cl3
      have c1 : G.cost ≤ 14 * y * Λ * k := q4.trans (by
        have e : 14 * y * k = 13 * κ * k + κ * k + 14 * k := by rw [ey]; ring
        have g3' : A.length ≤ 13 * κ * k := g3
        calc _ ≤ Λ * (14 * y * k) := Nat.mul_le_mul_left _ (by omega)
          _ = _ := by ring)
      have c2 : T₁.cost + T₂.cost + V'.cost ≤ 300 * (y ^ 5 * (p + 1) * k) := a3.trans (by
        calc _ ≤ 300 * y ^ 5 * (p + 1) * k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
          _ = _ := by ring)
      omega

end RangeLIS.Short
