import RangeLIS.Short.AdvanceTerm
import RangeLIS.Short.AdvanceEach
import RangeLIS.Short.AdvanceCount

/-!
# Short proof: the marked terms

**Paper:** `lem:advance`: "something changes for name `i` only if the term is marked or if `ΔF^{f-1}_i` jumps inside of `Ξ`."

`RecOk`: the record of a term is right; the name `i` has the scores of the date `dt i` and the weights `w · i`; (D3) is that of the date `dc`.  `marks_spec`: the scores of the name `i` go from `u` to `D` in all terms; only the marked ones are touched.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Low (Near)
open DynLIS.CubeOuter (Price lg)

structure RecOk (n κ a : ℕ) (W : Truth) (J : Place) (i₀ i₁ : ℤ) (dc : ℕ) (dt : ℤ → ℕ) (w : Pass.Term → ℤ → ℤ → ℤ) (τ : TermView) (r : TRec) : Prop where
  fits : r.Fits n κ a τ i₀ i₁
  now : ∀ i, i₀ ≤ i → i ≤ i₁ → r.At κ a τ W J (dt i) i (w τ.box i)
  cols : r.Cols κ τ W J dc

theorem RecOk.later {n κ a a' : ℕ} {W : Truth} {J : Place} {i₀ i₁ : ℤ} {dc : ℕ} {dt : ℤ → ℕ} {w : Pass.Term → ℤ → ℤ → ℤ} {τ : TermView} {r : TRec} (h : RecOk n κ a W J i₀ i₁ dc dt w τ r) (l : a ≤ a') : RecOk n κ a' W J i₀ i₁ dc dt w τ r :=
  ⟨h.fits.later l, fun i x y => (h.now i x y).later l, h.cols⟩

/-- All records of the group are right. -/
def Held (s : ASt) (T : Dic TRec) (G : GView) (f : ℕ) (Q : TermView → TRec → Prop) : Prop := ∀ j τ, (G.term j).val = some τ → ∃ r, s.Has T f τ.box r ∧ Q τ r

theorem Held.imp {s : ASt} {T : Dic TRec} {G : GView} {f : ℕ} {Q Q' : TermView → TRec → Prop} (h : Held s T G f Q) (l : ∀ τ r, Q τ r → Q' τ r) : Held s T G f Q' := fun j τ e => by
  obtain ⟨r, a, b⟩ := h j τ e
  exact ⟨r, a, l τ r b⟩

section
variable {W : Truth} {J : Place} {u D ω κ a n : ℕ} {τ : TermView}

theorem term_now (h : τ.Good W J u D ω ω ω ω True) (l : ω ≤ κ) : TermMode false τ W J u D (seen W J u D τ.box.X₀ τ.box.C₁) κ (ω * seen W J u D τ.box.X₀ τ.box.C₁) (ω * seen W J u D τ.box.X₀ τ.box.C₁) := by
  unfold TermMode
  cases b : τ.body with
  | ord s => exact mode_now ((h.ord s b).larger l l le_rfl le_rfl) le_rfl
  | high ls =>
    obtain ⟨-, -, a, g, -⟩ := h.high ls b
    exact ⟨a.trans l, fun x hx => ⟨mode_now ((g x hx).fst.larger l l le_rfl le_rfl) le_rfl, mode_now ((g x hx).snd.larger l l le_rfl le_rfl) le_rfl⟩⟩

theorem term_after (h : τ.Good W J u D ω ω ω ω True) (l : ω ≤ κ) (l1 : 1 ≤ κ) : TermMode true τ W J D D 0 κ 0 0 := by
  unfold TermMode
  cases b : τ.body with
  | ord s => exact mode_after (h.ord s b) l l1
  | high ls =>
    obtain ⟨-, -, a, g, -⟩ := h.high ls b
    exact ⟨a.trans l, fun x hx => ⟨mode_after (g x hx).fst l l1, mode_after (g x hx).snd l l1⟩⟩

theorem near_zero {S : BelowHalf.Meet.Shape} {A B : BelowHalf.Meet.Mat} (h : Near S 0 A B) : ∀ p z, S.Feas p z → B p z = A p z := by
  obtain ⟨N, p, e⟩ := h
  cases p with
  | refl _ => exact fun p z f => (e p z f).symm

/-- Without an event in its span a term has the same scores at both dates. -/
theorem calm_at (h : τ.Good W J u D ω ω ω ω True) (z : seen W J u D τ.box.X₀ τ.box.C₁ = 0) {r : TRec} {i : ℤ} {N : ℤ → ℤ} (h' : r.At κ a τ W J u i N) : r.At κ a τ W J D i N := by
  unfold TRec.At at h' ⊢
  rename' h' => x
  cases b : τ.body with
  | ord s =>
    rw [b] at x
    cases r with
    | high => exact x.elim
    | ord K => exact Cel.At.congr x (fun _ _ _ => rfl) (near_zero (by have := (h.ord s b).path; rwa [z] at this))
  | high ls =>
    rw [b] at x
    cases r with
    | ord => exact x.elim
    | high Rs =>
      obtain ⟨-, -, -, g, -⟩ := h.high ls b
      dsimp only at x ⊢
      refine List.forall₂_iff_get.2 ⟨x.length_eq, fun q h1 h2 s => ?_⟩
      have x := (List.forall₂_iff_get.1 x).2 q h1 h2 s
      have g := g _ (List.get_mem ls ⟨q, h1⟩)
      exact x.congr h.box.1.x (fun _ _ _ => rfl) (near_zero (by have := g.fst.path; rwa [z] at this)) (near_zero (by have := g.snd.path; rwa [z] at this))
end

theorem picks_same {pick : ℤ → ℤ → Steps (ℤ × ℤ)} {G G' : ℤ → ℤ} {c : ℕ} {l r : ℤ} (h : Picks pick G c l r) (e : ∀ p, l ≤ p → p ≤ r → G' p = G p) : Picks pick G' c l r := fun u v h1 h2 h3 => by
  obtain ⟨⟨a, b⟩, k⟩ := h u v h1 h2 h3
  have m := a.1.1
  exact ⟨⟨High.First.congr (fun p p1 p2 => (e p (by omega) (by omega)).symm) a, b.trans (e _ (h1.trans m.1) (m.2.trans h3)).symm⟩, k⟩

/-- The same for (D3). -/
theorem calm_cols {W : Truth} {J : Place} {u D ω κ : ℕ} {τ : TermView} (h : τ.Good W J u D ω ω ω ω True) (z : seen W J u D τ.box.X₀ τ.box.C₁ = 0) {r : TRec} (a : r.Cols κ τ W J u) : r.Cols κ τ W J D := by
  unfold TRec.Cols at a ⊢
  cases b : τ.body with
  | ord s => rw [b] at a; cases r <;> exact a
  | high ls =>
    rw [b] at a
    cases r with
    | ord => exact a.elim
    | high Rs =>
      obtain ⟨-, -, -, g, -⟩ := h.high ls b
      have bx := h.box
      dsimp only at a ⊢
      refine List.forall₂_iff_get.2 ⟨a.length_eq, fun q h1 h2 s x hx => ?_⟩
      have a := (List.forall₂_iff_get.1 a).2 q h1 h2 s x hx
      have g := g _ (List.get_mem ls ⟨q, h1⟩)
      have e1 := near_zero (by have := g.fst.path; rwa [z] at this)
      have e2 := near_zero (by have := g.snd.path; rwa [z] at this)
      have C1 := bx.2
      exact ⟨picks_same a.1 fun p p1 p2 => by rw [e1 x p (feas_full.2 ⟨hx, p1, p2⟩), e2 p _ (feas_full.2 ⟨⟨p1, p2⟩, le_rfl, C1⟩)], picks_same a.2 fun p p1 p2 => by rw [e1 x p (feas_full.2 ⟨hx, p1, p2⟩), e2 p _ (feas_full.2 ⟨⟨p1, p2⟩, C1, le_rfl⟩)]⟩

theorem total_nil (p : ℤ) : total [] p = 0 := rfl

/-- **The marked terms** for the name `i`. -/
theorem marks_spec : ∃ P : Price, ∀ (n κ a ω : ℕ) (s : ASt) (G : GView) (W : Truth) (J : Place) (u D f : ℕ) (Dom : ℤ → ℤ → Prop) (src : List PaperText.Below.Pt) (i' i i₀ i₁ : ℤ) (T : Dic TRec) (dc : ℕ) (dt : ℤ → ℕ) (w : Pass.Term → ℤ → ℤ → ℤ),
    G.Good W J u D ω ω ω ω True Dom src i' → s.Keys G f → 1 ≤ ω → ω ≤ κ → 6 * s.d + 3 ≤ κ → i₀ ≤ i → i ≤ i₁ → dt i = u → Held s T G f (RecOk n κ a W J i₀ i₁ dc dt w) → T.All (TRec.Sz a i₁) →
    let r := s.marksT G f i T
    Held s r.val G f (RecOk n κ (a + 4 * ((J.own W u D).length + 1)) W J i₀ i₁ dc (Function.update dt i D) w) ∧
      (∀ k < 2 ^ (3 * s.d), (∀ j τ, (G.term j).val = some τ → k ≠ s.termKey f τ.box) → (r.val.getT (3 * s.d) k).val = (T.getT (3 * s.d) k).val) ∧
      r.val.All (TRec.Sz (a + 4 * ((J.own W u D).length + 1)) i₁) ∧ r.cost ≤ 20 * (κ + 1) ^ 4 * (P.unit n κ + 1) * ((J.own W u D).length + 1) := by
  obtain ⟨P, h⟩ := rec_move
  refine ⟨P, fun n κ a ω s G W J u D f Dom src i' i i₀ i₁ T dc dt w hG K o1 l ld i1 i2 hd hT hz => ?_⟩
  set c : TermView → ℕ := fun τ => (κ + 1) * P.unit n κ * (seen W J u D τ.box.X₀ τ.box.C₁ + 0 + ω * seen W J u D τ.box.X₀ τ.box.C₁ + ω * seen W J u D τ.box.X₀ τ.box.C₁ + 1) with ec
  have up : ∀ j, i₀ ≤ j → j ≤ i₁ → j ≠ i → Function.update dt i D j = dt j := fun j _ _ q => Function.update_of_ne q _ _
  have E := each_spec K (fun j => (hG.term j).1) (Z := TRec.Sz (a + 4 * ((J.own W u D).length + 1)) i₁) (hZ := fun _ _ q => q.fits.sz) (m := recT false i []) (c := c) (Q := RecOk n κ a W J i₀ i₁ dc dt w) (Q' := RecOk n κ (a + 4 * ((J.own W u D).length + 1)) W J i₀ i₁ dc (Function.update dt i D) w) G.marked.val T hG.marked.2.1
    (fun j mj τ e r ok => by
      have g := (hG.term j).2.2 τ e
      have q := h n κ a _ _ _ false r τ W J u D i i₀ i₁ (w τ.box i) [] (term_now g l) ok.fits i1 i2 (by have := ok.now i i1 i2; rwa [hd] at this)
      dsimp only at q
      obtain ⟨a1, a2, a3, a4, a5⟩ := q
      have up' : a + 4 * (seen W J u D τ.box.X₀ τ.box.C₁ + ([] : List (Bool × ℤ × ℤ)).length + 1) ≤ a + 4 * ((J.own W u D).length + 1) := by
        have : seen W J u D τ.box.X₀ τ.box.C₁ ≤ (J.own W u D).length := List.length_filter_le _ _
        simp only [List.length_nil]; omega
      refine ⟨⟨a1.later up', fun j j1 j2 => ?_, a4 _ _ ok.cols⟩, a5⟩
      by_cases q : j = i
      · subst q; rw [Function.update_self]; simpa [total_nil] using a2.later up'
      · rw [up j j1 j2 q]; exact (a3 a j _ _ j1 j2 q (ok.now j j1 j2)).later (Nat.le_add_right _ _))
    (fun j τ e => by
      obtain ⟨r, has, b⟩ := hT j τ e
      refine ⟨r, has, ?_⟩
      split_ifs with m
      · exact b
      · have z : seen W J u D τ.box.X₀ τ.box.C₁ = 0 := by
          by_contra q
          exact m ((hG.marked.2.2 j).2 ⟨τ, e, by omega⟩)
        replace b := b.later (Nat.le_add_right a (4 * ((J.own W u D).length + 1)))
        refine ⟨b.fits, fun j j1 j2 => ?_, b.cols⟩
        by_cases q : j = i
        · subst q; rw [Function.update_self]; exact calm_at ((hG.term _).2.2 τ e) z (by have := b.now j j1 j2; rwa [hd] at this)
        · rw [up j j1 j2 q]; exact b.now j j1 j2)
    (hz.imp fun _ q => q.later (Nat.le_add_right _ _))
  have rv : (s.marksT G f i T).val = (s.eachT G f (recT false i []) G.marked.val T).val := by simp only [ASt.marksT, val_bind]
  have rc : (s.marksT G f i T).cost = G.marked.cost + (s.eachT G f (recT false i []) G.marked.val T).cost := by simp only [ASt.marksT, cost_bind]
  dsimp only at E ⊢
  rw [rv, rc]
  generalize s.eachT G f (recT false i []) G.marked.val T = R at E
  obtain ⟨e1, e2, ez, e3⟩ := E
  refine ⟨e1, fun k hk q => e2 k hk fun j _ τ e => q j τ e, ez, ?_⟩
  -- the time
  have S := seen_sum hG
  have one : ∀ j ∈ G.marked.val, 1 ≤ seenOf G W J u D j ∧ costOf G c j ≤ (κ + 1) * P.unit n κ * (2 * ω + 2) * seenOf G W J u D j := fun j hj => by
    obtain ⟨τ, a', b⟩ := (hG.marked.2.2 j).1 hj
    unfold seenOf costOf
    rw [a']
    refine ⟨b, ?_⟩
    dsimp only [c]
    set x := seen W J u D τ.box.X₀ τ.box.C₁
    rw [Nat.mul_assoc ((κ + 1) * P.unit n κ)]
    refine Nat.mul_le_mul_left _ ?_
    have : (2 * ω + 2) * x = 2 * (ω * x) + 2 * x := by ring
    omega
  have len : G.marked.val.length ≤ (J.own W u D).length * (ω * ω) := by
    have := List.card_nsmul_le_sum (G.marked.val.map (seenOf G W J u D)) 1 fun x hx => by obtain ⟨j, a', rfl⟩ := List.mem_map.1 hx; exact (one j a').1
    simp only [List.length_map, smul_eq_mul, mul_one] at this
    exact this.trans S
  have sum : (G.marked.val.map (costOf G c)).sum ≤ (κ + 1) * P.unit n κ * (2 * ω + 2) * ((J.own W u D).length * (ω * ω)) := by
    refine le_trans (List.sum_le_sum fun j hj => (one j hj).2) ?_
    rw [List.sum_map_mul_left]
    exact Nat.mul_le_mul_left _ S
  have mk := hG.marked.1
  set N := (J.own W u D).length
  set p := P.unit n κ
  have w1 : ω * ω ≤ (κ + 1) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have s1 : (κ + 1) * p * (2 * ω + 2) * (N * (ω * ω)) ≤ 2 * (κ + 1) ^ 4 * p * N := by
    calc _ ≤ (κ + 1) * p * (2 * (κ + 1)) * (N * (κ + 1) ^ 2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ w1)
      _ = _ := by ring
  have s2 : N * (ω * ω) * (ω + 6 * s.d + 3) ≤ 2 * (κ + 1) ^ 4 * N := by
    calc _ ≤ N * (κ + 1) ^ 2 * (2 * (κ + 1)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ w1) (by omega)
      _ = 2 * (κ + 1) ^ 3 * N := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have s3 : ω * (1 + N) + 1 ≤ 2 * (κ + 1) ^ 4 * (N + 1) := by
    have : κ + 1 ≤ (κ + 1) ^ 4 := Nat.le_self_pow (by omega) _
    calc _ ≤ κ * (N + 1) + (N + 1) := by rw [Nat.add_comm 1 N]; exact Nat.add_le_add (Nat.mul_le_mul_right _ l) (by omega)
      _ = (κ + 1) * (N + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have s4 := Nat.mul_le_mul_right (ω + 6 * s.d + 3) len
  have t : 20 * (κ + 1) ^ 4 * (p + 1) * (N + 1) = 2 * (κ + 1) ^ 4 * p * N + 2 * (κ + 1) ^ 4 * N + 2 * (κ + 1) ^ 4 * (N + 1) + (18 * (κ + 1) ^ 4 * p * N + 20 * (κ + 1) ^ 4 * p + 16 * (κ + 1) ^ 4 * N + 18 * (κ + 1) ^ 4) := by ring
  rw [t]
  omega

end RangeLIS.Short
