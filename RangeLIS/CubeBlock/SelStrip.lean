module

public import RangeLIS.CubeBlock.SelZone

/-!
# The shared selector: the repair after one point more or less in the strip

`fix_does`. A stretch is entered if a row edge of the point is inside (`hot`, at most two for each level) or a moved cell.
* Not entered: nothing that it stores has changed (`Zone.still`).
* Hot: all entries anew, each from the scores of its own source (`anew_does`).
* Otherwise all rows are below the point and all columns above the point see the stretch; outside these columns no test changed, and inside a test
  can begin only at the first of them or right after a new cell in the box of the point (`patch_does`).
Steps: each moved cell, each cell of the box, and for a hot stretch each source, is paid once for each level.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.multiGoal false

namespace DynLIS.CubeBlock.K5

open WaveLIS DirectLIS CubeOuter RangeLIS RangeLIS.Steps K3

variable {μ : Type} {S S' : Shelf} {n κ : ℕ} {o : Eyes} {g : Base} {M : MapOps μ} {invM : ℕ → μ → (ℤ → ℤ) → Prop} {PM : Price} {a b : ℤ} {z : Point}
  {d : Edit}

theorem Moved.left {mv : List (ℤ × ℤ × ℤ)} (h : Moved S' S mv a b) (hab : (a + b) / 2 ≤ b) :
    Moved S' S (mv.filter fun z => decide (z.1 < (a + b) / 2)) a ((a + b) / 2) := by
  intro e c c'
  rw [List.mem_filter, h e c c', decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨h1, _⟩, h3⟩, h4⟩ => ⟨⟨h1, h4⟩, h3⟩, fun ⟨⟨h1, h4⟩, h3⟩ => ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩⟩

theorem Moved.right {mv : List (ℤ × ℤ × ℤ)} (h : Moved S' S mv a b) (hab : a ≤ (a + b) / 2) :
    Moved S' S (mv.filter fun z => decide ((a + b) / 2 < z.1)) ((a + b) / 2 + 1) b := by
  intro e c c'
  rw [List.mem_filter, h e c c', decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨_, h2⟩, h3⟩, h4⟩ => ⟨⟨by omega, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨⟨by omega, h2⟩, h3⟩, by omega⟩⟩

/-- The new cells at the box of `z` of the row edges inside `a … b`, by column. -/
structure Boxed (S : Shelf) (z : Point) (box : Cells) (a b : ℤ) : Prop where
  order : box.Pairwise fun p q => p.2 ≤ q.2
  mem : ∀ e c, (e, c) ∈ box ↔ (a ≤ e ∧ e < b) ∧ IsE S.X S.Y c ∧ RowAt S.P z e ∧ ColAt S.Q z c ∧ raw (mat S.P S.Q S.Z) e c = 1

theorem Boxed.left {box : Cells} (h : Boxed S z box a b) (hab : (a + b) / 2 ≤ b) :
    Boxed S z (box.filter fun z => decide (z.1 < (a + b) / 2)) a ((a + b) / 2) := by
  refine ⟨h.order.filter _, fun e c => ?_⟩
  rw [List.mem_filter, h.mem e c, decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨h1, _⟩, h3⟩, h4⟩ => ⟨⟨h1, h4⟩, h3⟩, fun ⟨⟨h1, h4⟩, h3⟩ => ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩⟩

theorem Boxed.right {box : Cells} (h : Boxed S z box a b) (hab : a ≤ (a + b) / 2) :
    Boxed S z (box.filter fun z => decide ((a + b) / 2 < z.1)) ((a + b) / 2 + 1) b := by
  refine ⟨h.order.filter _, fun e c => ?_⟩
  rw [List.mem_filter, h.mem e c, decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨_, h2⟩, h3⟩, h4⟩ => ⟨⟨by omega, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨⟨by omega, h2⟩, h3⟩, by omega⟩⟩

theorem kids_does (hM : MapGood M invM PM) {T : Node μ} (hT : Ok S' (invM g.N) T a b) (_ : a < b) :
    Does (kids M g T) (1 + PM.unit g.N 0) fun K => Ok S' (invM g.N) K.2.1 a ((a + b) / 2) ∧ Ok S' (invM g.N) K.2.2 ((a + b) / 2 + 1) b ∧
      ∃ F, invM g.N K.1 F ∧ (T ≠ .flat → ∀ (i : ℕ) p t, S'.src[i]? = some p → IsV S'.X S'.Y t → Sees S' p t a b → (F i ≤ t ↔ Wins S' i t a b)) := by
  cases T with
  | flat => exact Does.tick (Does.out ((const_does hM g.N 0).imp fun θ h =>
      ⟨fun e h1 h2 => hT e h1 (by omega), fun e h1 h2 => hT e (by omega) h2, _, h, fun h => absurd rfl h⟩))
  | fork θ l r =>
    obtain ⟨_, h2, h3, F, h4, h5⟩ := hT
    exact Does.le (c := 1 + 0) (Does.tick (Does.ret ⟨h2, h3, F, h4, fun _ => h5⟩)) (by omega)

/-- The steps of one stretch and one of the things that are paid for. -/
def fixC (PM : Price) (n κ : ℕ) : ℕ := frameC n κ + PM.unit n 0 + 5 * turn PM n (2 * envC PM n κ) + 16

/-- A table repaired in a stretch below the point. -/
theorem below_does (hU : Use S n κ o g) (hM : MapGood M invM PM) (hK : CornerStmt) (hL : LaterStmt) (hE : EventStmt) (h1 : UnitStmt)
    (hC : S.Coherent) (hz : Zone S' S z) (hd : Edges S z d) (ha : -S.X ≤ a) (hb : b ≤ S.Y) {l r : Node μ} (hT : Halves S (invM g.N) l r a b)
    (hR : ∀ w, a ≤ w → w ≤ b → DynLIS.Dom (vertex S.P w) z) {box : Cells} (hx : Boxed S z box a b) {I J : ℤ × ℤ} (hF : Frame S a b I J)
    (hI : I.1 ≤ I.2) (hJ : J.1 ≤ J.2) {θ : μ} {F : ℤ → ℤ} (hθ : invM g.N θ F)
    (hW : ∀ (i : ℕ) p t, S'.src[i]? = some p → IsV S'.X S'.Y t → Sees S' p t a b → (F i ≤ t ↔ Wins S' i t a b)) :
    Does (patch M (wins M o l r a b) (d.c₁ :: (box.filter fun z => decide (d.c₁ ≤ z.2 ∧ z.2 < d.c₂)).map fun z => z.2 + 1) d.c₁ d.c₂ I J θ)
      ((box.length + 4) * turn PM g.N (2 * envC PM g.N κ)) fun θ' => ∃ F', invM g.N θ' F' ∧ Tells F' (WinsZ S a b) I.1 I.2 J.1 J.2 := by
  have hab := hT.lt
  have hn := hU.many
  have hi₁ := hF.i₁
  obtain ⟨c0, cc, c3⟩ := hd.range
  -- all columns above the point see the stretch
  have inJ : ∀ t, IsV S.X S.Y t → z ≤ vertex S.Q t → J.1 ≤ t ∧ t ≤ J.2 := by
    intro t ht hzt
    obtain ⟨p, hp, e⟩ := hF.source le_rfl hI
    have s1 := hF.sees hp e le_rfl hI le_rfl hJ
    exact ((hF.iff _ p t hp ht).1 fun w w1 w2 => ⟨(s1 w w1 w2).1, by
      have := hR w w1 w2
      rw [Prod.le_def] at hzt ⊢; exact ⟨this.1.le.trans hzt.1, this.2.le.trans hzt.2⟩⟩).2
  have j1 := inJ d.c₁ ⟨c0, by omega⟩ ((hd.col _ ⟨c0, by omega⟩).2 ⟨le_rfl, cc⟩)
  have j2 := inJ d.c₂ ⟨by omega, c3⟩ ((hd.col _ ⟨by omega, c3⟩).2 ⟨cc, le_rfl⟩)
  have old : Tells F (WinsZ S' a b) I.1 I.2 J.1 J.2 := hF.tells fun i p t hi ht hs => by
    rw [WinsZ, Int.toNat_natCast]
    exact hW i p t (by rw [hz.same.src]; exact hi) (by rw [hz.same.X, hz.same.Y]; exact ht) (hz.same.sees.2 hs)
  refine (patch_does hM (n := g.N) (κ := 2 * envC PM g.N κ) (q := wins M o l r a b) (W := WinsZ S a b) (W' := WinsZ S' a b) (I := I) (J := J)
    (c₁ := d.c₁) (c₂ := d.c₂) (hF.decides hU hM hK hT ha hb) (hF.upCol hL hU.good ha hb) (hF.upSrc hL hU.good hC ha hb) hF.i₀ hI (by omega)
    j1.1 j2.2 cc (fun i t i1 i2 t1 t2 ht => ?_) (events_order hx.order _ _) (by simp) (events_range cc) (fun i t i1 i2 t1 t2 ht => ?_) hθ old).le
      (Nat.mul_le_mul_right _ ?_)
  · -- outside these columns no value changed
    have hv := hF.isV t1 t2
    have eq : ∀ w, a ≤ w → w ≤ b → val S i.toNat w t = val S' i.toNat w t := by
      intro w w1 w2
      have : mat S.P S.Q S.Z w t = mat S.P S.Q S'.Z w t := by
        by_contra h
        have := (hd.col t hv).1 (hz.change w t ⟨by omega, by omega⟩ hv h).2
        omega
      simp only [val, hz.f, hz.same.P, hz.same.Q, this]
    exact wins_congr fun w w' w1 w2 w3 => by rw [eq w w1 (by omega), eq w' (by omega) w3]
  · -- inside them a test begins only right after a cell of the box
    obtain ⟨p, hp, _⟩ := hF.source i1 i2
    have ve : IsE S.X S.Y t := ⟨by omega, by omega⟩
    refine (wins_step hE hU.good (lt_of_get hp) ⟨ha, by omega⟩ ⟨by omega, hb⟩ ve fun e h2 h3 => ?_).1
    refine ((h1 S.X S.Y S.P S.Q S.Z hz.grid.1 hU.good.cutP hU.good.cutQ hU.good.under).1 e t ⟨by omega, by omega⟩ ve).resolve_right fun h4 => ?_
    refine ht (List.mem_cons_of_mem _ (mem_after.2 ⟨e, ?_, ?_⟩))
    · rw [add_sub_cancel_right]
      exact (hx.mem e t).2 ⟨⟨h2, h3⟩, ve, .inl (hR e h2 h3.le), .inl ((hd.col t ⟨by omega, by omega⟩).2 ⟨t1, t2.le⟩), h4⟩
    · simp only [add_sub_cancel_right, decide_eq_true_eq]; omega
  · have := List.length_filter_le (fun z : ℤ × ℤ => decide (d.c₁ ≤ z.2 ∧ z.2 < d.c₂)) box
    simp only [List.length_cons, List.length_map]; omega

theorem fix_does (hU : Use S n κ o g) (hM : MapGood M invM PM) (hK : CornerStmt) (hL : LaterStmt) (hE : EventStmt) (h1 : UnitStmt) (hB : LabelStmt)
    (hC : S.Coherent) (hz : Zone S' S z) (hd : Edges S z d) : ∀ (k : ℕ) (mv : List (ℤ × ℤ × ℤ)) (box : Cells) (T : Node μ)
      (a b : ℤ), Moved S' S mv a b → Boxed S z box a b → Ok S' (invM g.N) T a b → -S.X ≤ a → a ≤ b → b ≤ S.Y → b - a < 2 ^ k →
      Does (fix M o g d mv box T a b) (k * (ends d.x d.y a b * (S.src.length + 1) + mv.length + box.length) * fixC PM g.N κ + 1)
        fun T' => Ok S (invM g.N) T' a b := by
  have hS := hU.good
  have hn := hU.many
  have hw := hU.wide
  -- a stretch that is not entered
  have stay : ∀ (k : ℕ) (mv : List (ℤ × ℤ × ℤ)) (box : Cells) (T : Node μ) (a b : ℤ), Moved S' S mv a b → Ok S' (invM g.N) T a b →
      -S.X ≤ a → b ≤ S.Y → ¬ (a < b ∧ (hot d.x d.y a b = true ∨ mv.isEmpty = false)) →
      Does (fix M o g d mv box T a b) (k + 1) fun T' => Ok S (invM g.N) T' a b := by
    intro k mv box T a b hm hT ha hb h
    rw [fix]
    refine Does.le (c := 1 + 0) (Does.tick (Does.no h (Does.ret ?_))) (by omega)
    have hc : ¬ hot d.x d.y a b = true := fun hc => h ⟨by simp only [hot, decide_eq_true_eq] at hc; omega, .inl hc⟩
    rcases mv with - | ⟨⟨e, c, c'⟩, mv⟩
    · exact Ok.still hz.same T a b hT (hz.still h1 hS hd ha hb hc hm)
    · have := ((hm e c c').1 (by simp)).1
      exact absurd ⟨by omega, .inr rfl⟩ h
  intro k
  induction k with
  | zero =>
    intro mv box T a b hm _ hT ha _ hb hlt
    rw [pow_zero] at hlt
    exact (stay 0 mv box T a b hm hT ha hb fun h => by omega).le (by omega)
  | succ k ih =>
    intro mv box T a b hm hx hT ha hab hb hlt
    by_cases h : a < b ∧ (hot d.x d.y a b = true ∨ mv.isEmpty = false)
    swap
    · exact (stay 0 mv box T a b hm hT ha hb h).le (by omega)
    obtain ⟨j, hj, k1, k2, m1, m2⟩ := halve h.1 hlt
    obtain rfl : k = j := by omega
    have hmv : hot d.x d.y a b = true ∨ mv ≠ [] := h.2.imp_right fun h => by rintro rfl; simp at h
    have hc := hot_iff d.x d.y a b
    have hE1 : 1 ≤ ends d.x d.y a b * (S.src.length + 1) + mv.length + box.length := by
      rcases hmv with h | h
      · have := Nat.mul_le_mul (hc.1 h) (Nat.le_add_left 1 S.src.length); omega
      · have := List.length_pos_of_ne_nil h; omega
    rw [fix]
    apply Does.le
    · apply Does.tick
      apply Does.yes h
      step Does.filter _ mv with ml rfl
      step Does.filter _ mv with mr rfl
      step Does.filter _ box with bl rfl
      step Does.filter _ box with br rfl
      step kids_does hM hT h.1 with K ⟨okl, okr, F, hF, old⟩
      step ih _ _ _ _ _ (hm.left (by omega)) (hx.left (by omega)) okl ha m1 (by omega) k1 with l okl
      step ih _ _ _ _ _ (hm.right m1) (hx.right m1) okr (by omega) m2 hb k2 with r okr
      apply frame_does hU ha hab hb
      intro I J hFr
      refine Does.ite (d := 0)
        (c := 2 * box.length + 2 + (ends d.x d.y a b * (S.src.length + 1) + mv.length + box.length + 4) * turn PM g.N (2 * envC PM g.N κ))
        (fun hIJ => ?_) fun hIJ =>
          Does.ret ⟨h.1, okl, okr, F, hF, hFr.fork (F := F) fun h => absurd h hIJ⟩
      have hi₁ := hFr.i₁; have hi₀ := hFr.i₀; have hj₀ := hFr.j₀; have hj₁ := hFr.j₁
      by_cases hh : hot d.x d.y a b = true
      · rw [ite_eq_left hh]
        have e : I.1 + ((I.2 + 1 - I.1).toNat : ℤ) - 1 = I.2 := by omega
        refine (Does.out ((anew_does hM (n := g.N) (κ := 2 * envC PM g.N κ) (q := wins M o l r a b) (W := WinsZ S a b) (i₁ := I.1) (i₂ := I.2)
          (c₁ := J.1) (c₂ := J.2) (hFr.decides hU hM hK ⟨h.1, okl, okr⟩ ha hb) (hFr.upCol hL hS ha hb) hi₀ (by omega) (by omega) (by omega) (by omega)
          (I.2 + 1 - I.1).toNat I.1 K.1 F le_rfl (by omega) hF).imp
            fun θ' ⟨F', f1, f2, _⟩ => ⟨h.1, okl, okr, F', f1, hFr.fork fun _ => by rwa [e] at f2⟩)).le ?_
        have := Nat.mul_le_mul_right (S.src.length + 1) (hc.1 hh)
        exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_add_left _ _)
      · rw [ite_eq_right hh]
        have hmv := hmv.resolve_left hh
        have hf : T ≠ .flat := by
          rintro rfl
          exact hmv (hz.not_flat hB hS hd ha hb hh hm fun e e1 e2 => by have := (hT e e1 e2).2; rwa [hz.same.P] at this)
        have hl := List.length_filter_le (fun z : ℤ × ℤ => decide (d.c₁ ≤ z.2 ∧ z.2 < d.c₂)) box
        apply Does.le
        · step Does.filter _ box with cc rfl
          step Does.map _ _ with ev rfl
          exact Does.out ((below_does hU hM hK hL hE h1 hC hz hd ha hb ⟨h.1, okl, okr⟩ (fun w => hz.moved_inside h1 hS hd ha hb hh hm hmv) hx hFr
            hIJ.1 hIJ.2 hF (old hf)).imp fun θ' ⟨F', f1, f2⟩ => ⟨h.1, okl, okr, F', f1, hFr.fork fun _ => f2⟩)
        · have := Nat.mul_le_mul_right (turn PM g.N (2 * envC PM g.N κ))
            (show box.length + 4 ≤ ends d.x d.y a b * (S.src.length + 1) + mv.length + box.length + 4 by omega)
          omega
    · have hs1 := filter_split (fun z : ℤ × ℤ × ℤ => decide (z.1 < (a + b) / 2)) (fun z => decide ((a + b) / 2 < z.1)) (by simp; omega) mv
      have hs2 := filter_split (fun z : ℤ × ℤ => decide (z.1 < (a + b) / 2)) (fun z => decide ((a + b) / 2 < z.1)) (by simp; omega) box
      have hs3 := Nat.mul_le_mul_right (S.src.length + 1) (ends_split d.x d.y m1 m2)
      rw [Nat.add_mul] at hs3
      have hsum : ∀ u v w G : ℕ, u + v ≤ w → k * u * G + k * v * G ≤ k * w * G := fun u v w G h => by
        rw [← Nat.add_mul, ← Nat.mul_add]; gcongr
      have t1 := hsum _ _ _ (fixC PM g.N κ) (show
        (ends d.x d.y a ((a + b) / 2) * (S.src.length + 1) + (mv.filter fun z => decide (z.1 < (a + b) / 2)).length +
            (box.filter fun z => decide (z.1 < (a + b) / 2)).length) +
          (ends d.x d.y ((a + b) / 2 + 1) b * (S.src.length + 1) + (mv.filter fun z => decide ((a + b) / 2 < z.1)).length +
            (box.filter fun z => decide ((a + b) / 2 < z.1)).length) ≤ ends d.x d.y a b * (S.src.length + 1) + mv.length + box.length by omega)
      have hx1 : 2 * mv.length + 4 * box.length ≤ 4 * (ends d.x d.y a b * (S.src.length + 1) + mv.length + box.length) := by omega
      rw [Nat.max_zero]
      generalize ends d.x d.y a b * (S.src.length + 1) + mv.length + box.length = m at *
      have t2 : (k + 1) * m * fixC PM g.N κ = k * m * fixC PM g.N κ + m * fixC PM g.N κ := by ring
      have t4 : m * fixC PM g.N κ = m * (frameC g.N κ + PM.unit g.N 0) + 5 * (m * turn PM g.N (2 * envC PM g.N κ)) + 16 * m := by
        unfold fixC; ring
      have t5 : frameC g.N κ + PM.unit g.N 0 ≤ m * (frameC g.N κ + PM.unit g.N 0) := Nat.le_mul_of_pos_left _ hE1
      have t6 : turn PM g.N (2 * envC PM g.N κ) ≤ m * turn PM g.N (2 * envC PM g.N κ) := Nat.le_mul_of_pos_left _ hE1
      rw [t2, Nat.add_mul m 4]
      omega

end DynLIS.CubeBlock.K5
