import RangeLIS.Curve.RRuns

/-!
# R3, all runs: one turn of a whole depth is right, and its price

**Paper:** `lem:new-maxima`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins)
open RangeLIS.BelowHalf.Store (Splits)

variable {σ : Type} {S : Shape} {M M' : Mat} {κ φ ρ k V : ℕ} {Q : Screen} {b G G' : Job σ → ℤ → ℤ}

/-- A sum over the next tasks, when the parts of each split task have together at most the share of the task. -/
theorem kids_sum_le {α β γ : Type} (f : α → ℕ) {L : List α} {R : List (Turn α β γ)} (h : List.Forall₂ (fun a t => ∀ x y c, t = Turn.split x y c → f x + f y ≤ f a) L R) :
    ((kids R).map f).sum ≤ (L.map f).sum := by
  induction h with
  | nil => simp [kids]
  | @cons a t L R h _ ih =>
    cases t with
    | done b => simp only [kids, List.map_cons, List.sum_cons]; omega
    | split x y c =>
      have := h x y c rfl
      simp only [kids, List.map_cons, List.sum_cons]; omega

/-- What an interval became, with the reasons. -/
def RunIs (M M' : Mat) (b G G' : Job σ → ℤ → ℤ) (v : Span σ) (r : Turn (Span σ) (List Piece) Unit) : Prop := ∃ h t t', HullIs M M' b G G' v h ∧
  (∀ c ∈ t, ∀ p j, (⟨h.o₁, h.o₂, h.a, h.b⟩ : Box).Has p j → M' p j - M p j = c) ∧ (∀ c ∈ t', ∀ p j, (⟨h.n₁, h.n₂, h.a, h.b⟩ : Box).Has p j → M' p j - M p j = c) ∧ r = runTurn h t t'

theorem RunIs.fits {e : ℕ} (hM : Rising S M) (hM' : Rising S M') {v : Span σ} {r : Turn (Span σ) (List Piece) Unit} (hv : v.In ∧ JobIs S M M' κ e b G G' v.J)
    (hr : RunIs M M' b G G' v r) : Fits (SpanOk G G') (fun _ => appendL) v r := by
  obtain ⟨h, t, t', hh, ht, ht', rfl⟩ := hr
  obtain ⟨v0, vJ⟩ := hv
  unfold Span.In at v0
  have hb := vJ.good.box
  have ea := hh.ea
  have eb := hh.eb
  unfold runTurn
  split_ifs with c
  · have s : ∀ j, v.a ≤ j → j ≤ v.b → G' v.J j - G v.J j = h.ga := by
      rw [hh.ega]
      rcases c with c | ⟨c1, c2, c3⟩
      · intro j h1 h2; obtain rfl : j = v.a := by omega
        rfl
      · obtain ⟨c₁, rfl⟩ := Option.isSome_iff_exists.1 c1
        obtain ⟨c₂, rfl⟩ := Option.isSome_iff_exists.1 c2
        have o := ht c₁ rfl
        have n := ht' c₂ rfl
        simp only [Box.Has, ea, eb] at o n
        exact certify v0.1 hb.1.2 (rising_box hM hb) (rising_box hM' hb) vJ.old vJ.new v0.2.1 v0.2.2.1 v0.2.2.2 hh.o₁ hh.o₂ hh.n₁ hh.n₂
          (fun p j h1 h2 h3 h4 => o p j ⟨⟨h1, h2⟩, h3, h4⟩) (fun p j h1 h2 h3 h4 => n p j ⟨⟨h1, h2⟩, h3, h4⟩) (by rw [← hh.ega, ← hh.egb]; exact c3)
    show SpanOk G G' v [(h.a, h.b, h.ga)]
    rw [ea, eb]; exact splits_one v0.2.2.1 s
  · intro P P' h1 h2
    simp only [SpanOk, hh.eJ, ea, eb] at h1 h2 ⊢
    rw [val_appendL]
    exact splits_append (by omega) (by omega) h1 h2

/-- The parts of an interval that is split. -/
theorem RunIs.parts {v : Span σ} {r : Turn (Span σ) (List Piece) Unit} (hr : RunIs M M' b G G' v r) (hv : v.In) {x y : Span σ} {c : Unit} (e : r = .split x y c) :
    v.a < v.b ∧ x = ⟨v.J, v.a, (v.a + v.b) / 2⟩ ∧ y = ⟨v.J, (v.a + v.b) / 2 + 1, v.b⟩ := by
  obtain ⟨h, t, t', hh, -, -, rfl⟩ := hr
  unfold runTurn at e
  split_ifs at e with c'
  have ea := hh.ea
  have eb := hh.eb
  unfold Span.In at hv
  simp only [Turn.split.injEq] at e
  rw [← e.1, ← e.2.1, hh.eJ, ea, eb]
  exact ⟨by rw [ea, eb] at c'; omega, rfl, rfl⟩

theorem tot_eq {δ : Type} {R : Job σ → ℤ → δ → Prop} {L : List (Job σ × List ℤ)} {A : List (List δ)} (h : List.Forall₂ (fun x A => List.Forall₂ (R x.1) x.2 A) L A) :
    tot A = (L.map fun x => x.2.length).sum := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [tot, List.map_cons, List.sum_cons] at ih ⊢; rw [ih, h.length_eq]

theorem run_all {L : List (Span σ)} {X : List (Hulls σ)} {R : List (Turn (Span σ) (List Piece) Unit)} (h1 : List.Forall₂ (HullIs M M' b G G') L X)
    (h2 : List.Forall₂ (fun h r => ∃ t t' : Option ℤ, (∀ c ∈ t, ∀ p j, (⟨h.o₁, h.o₂, h.a, h.b⟩ : Box).Has p j → M' p j - M p j = c) ∧
      (∀ c ∈ t', ∀ p j, (⟨h.n₁, h.n₂, h.a, h.b⟩ : Box).Has p j → M' p j - M p j = c) ∧ r = runTurn h t t') X R) : List.Forall₂ (RunIs M M' b G G') L R := by
  induction h1 generalizing R with
  | nil => cases h2; exact List.Forall₂.nil
  | cons h _ ih =>
    cases h2 with
    | cons h' h'' => obtain ⟨t, t', a1, a2, a3⟩ := h'; exact List.Forall₂.cons ⟨_, t, t', h, a1, a2, a3⟩ (ih h'')

/-- The changes between the two ends of all intervals are part of the variation. -/
theorem jumps_le {e : ℕ} {L : List (Span σ)} {X : List (Hulls σ)} (h1 : List.Forall₂ (HullIs M M' b G G') L X) (is : ∀ t ∈ L, t.In ∧ JobIs S M M' κ e b G G' t.J) :
    (X.map fun h => (h.gb - h.ga).natAbs).sum ≤ spanSum G G' L := by
  induction h1 with
  | nil => simp [spanSum]
  | @cons v h L X hh _ ih =>
    have ih := ih fun t ht => is t (List.mem_cons_of_mem _ ht)
    have v0 := (is v List.mem_cons_self).1
    unfold Span.In at v0
    have := jump_le_vary (g := fun j => G' v.J j - G v.J j) v0.2.2.1
    rw [← hh.ega, ← hh.egb] at this
    simp only [spanSum, List.map_cons, List.sum_cons] at ih ⊢; omega

/-- The price of a turn: `T` is at least the number of intervals and `k + φ + ρ + 1`. -/
def runF (D κ : ℕ) : ℕ := 3 * pointsF D κ + 4 * κ + 12

/-- **What is known of the intervals of one depth**, `d` depths to go; `V` bounds the variation of all changes. -/
structure RInv (S : Shape) (M M' : Mat) (κ e : ℕ) (b G G' : Job σ → ℤ → ℤ) (a V φ d : ℕ) (L : List (Span σ)) : Prop where
  is : ∀ t ∈ L, t.In ∧ JobIs S M M' κ e b G G' t.J
  ord : L.Pairwise SpanRel
  short : ∀ t ∈ L, 2 * (t.b - t.a) + 2 ≤ 2 ^ d
  len : L.length ≤ a + (4 * φ + 2 * V)
  sum : spanSum G G' L ≤ V

theorem runs_step (hQ : Q.Good S (fun p j => M' p j - M p j) κ φ ρ) (hk : Masks S k fun p j => M' p j - M p j) (hM : Rising S M) (hM' : Rising S M') {e a d T : ℕ}
    {L : List (Span σ)} (H : RInv S M M' κ e b G G' a V φ (d + 1) L) (hT : a + (4 * φ + 2 * V) + k + φ + ρ + 1 ≤ T) :
    (List.Forall₂ (RunIs M M' b G G') L (runsTurnT Q e L).val ∧ RInv S M M' κ e b G G' a V φ d (kids (runsTurnT Q e L).val)) ∧
      ((runsTurnT Q e L).cost ≤ runF (e + 1) κ * T ∧ (runsTurnT Q e L).val.length ≤ T) ∧ own (runsTurnT Q e L).val ≤ T := by
  -- the groups and the new values
  obtain ⟨g, g0⟩ := groupT_spec (δ := ℤ × ℤ) L H.ord fun t ht => (H.is t ht).1
  have gjob : ∀ x ∈ (groupT L).val, JobIs S M M' κ e b G G' x.1 := fun x hx => by obtain ⟨t, ht, e⟩ := g.job x hx; rw [← e]; exact (H.is t ht).2
  obtain ⟨w1, w2⟩ := manyPoints_spec (top := false) (js := (groupT L).val) hQ hk hM hM' g.ord fun x hx => ⟨(gjob x hx).good, (gjob x hx).new, fun j hj => by
    obtain ⟨t, ht, e, h⟩ := g.mem x hx j hj
    have := (H.is t ht).1
    unfold Span.In at this
    rw [← e]
    exact col_full.2 (by rcases h with rfl | rfl <;> omega), g.sorted x hx⟩
  have w3 := g.answers (fun J j a => (J.prob (b J) (G' J)).Answer M' false j a) _ w1
  have glen := g.len
  have gask := g.asked
  rw [gask] at w2
  have w4 := w2.trans pointsC_le
  have wtot := (tot_eq (R := fun J j a => (J.prob (b J) (G' J)).Answer M' false j a) w1).trans gask
  have wlen := w1.length_eq
  -- the hulls
  obtain ⟨f1, f2⟩ := flatT_spec (manyPointsT Q e false (groupT L).val).val
  obtain ⟨h1, h2⟩ := hullsT_spec L _ H.is w3
  rw [← f1] at h1 h2
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hulls_boxes hM hM' H.is H.ord h1
  have hlen := h1.length_eq
  obtain ⟨t1, t2, t3⟩ := hQ.test ((hullsT L (flatT (manyPointsT Q e false (groupT L).val).val).val).val.map fun h : Hulls σ => (⟨h.o₁, h.o₂, h.a, h.b⟩ : Box))
    (fun x hx => by obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hx; exact b1 h hh) b2
  obtain ⟨t1', t2', t3'⟩ := hQ.test ((hullsT L (flatT (manyPointsT Q e false (groupT L).val).val).val).val.map fun h : Hulls σ => (⟨h.n₁, h.n₂, h.a, h.b⟩ : Box))
    (fun x hx => by obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hx; exact b3 h hh) b4
  obtain ⟨r1, r2, r3, r4⟩ := runTurnT_spec _ _ _ (List.forall₂_map_left_iff.1 t1) (List.forall₂_map_left_iff.1 t1')
  -- the program
  have ec : (runsTurnT Q e L).cost = (groupT L).cost + ((manyPointsT Q e false (groupT L).val).cost + ((flatT (manyPointsT Q e false (groupT L).val).val).cost +
      ((hullsT L (flatT (manyPointsT Q e false (groupT L).val).val).val).cost + ((hullsT L (flatT (manyPointsT Q e false (groupT L).val).val).val).val.length + 1 +
        ((hullsT L (flatT (manyPointsT Q e false (groupT L).val).val).val).val.length + 1 +
          ((Q.test ((hullsT L (flatT (manyPointsT Q e false (groupT L).val).val).val).val.map fun h : Hulls σ => (⟨h.o₁, h.o₂, h.a, h.b⟩ : Box))).cost +
            ((Q.test ((hullsT L (flatT (manyPointsT Q e false (groupT L).val).val).val).val.map fun h : Hulls σ => (⟨h.n₁, h.n₂, h.a, h.b⟩ : Box))).cost +
              (runTurnT (hullsT L (flatT (manyPointsT Q e false (groupT L).val).val).val).val
                (Q.test ((hullsT L (flatT (manyPointsT Q e false (groupT L).val).val).val).val.map fun h : Hulls σ => (⟨h.o₁, h.o₂, h.a, h.b⟩ : Box))).val
                (Q.test ((hullsT L (flatT (manyPointsT Q e false (groupT L).val).val).val).val.map fun h : Hulls σ => (⟨h.n₁, h.n₂, h.a, h.b⟩ : Box))).val).cost))))))) := rfl
  have ev : (runsTurnT Q e L).val = (runTurnT (hullsT L (flatT (manyPointsT Q e false (groupT L).val).val).val).val
      (Q.test ((hullsT L (flatT (manyPointsT Q e false (groupT L).val).val).val).val.map fun h : Hulls σ => (⟨h.o₁, h.o₂, h.a, h.b⟩ : Box))).val
      (Q.test ((hullsT L (flatT (manyPointsT Q e false (groupT L).val).val).val).val.map fun h : Hulls σ => (⟨h.n₁, h.n₂, h.a, h.b⟩ : Box))).val).val := rfl
  rw [← ev] at r1 r3 r4
  rw [List.length_map] at t3 t3'
  rw [g0, r2, f2, wtot, ← wlen] at ec
  generalize (runsTurnT Q e L).cost = C at ec ⊢
  generalize (runsTurnT Q e L).val = R at r1 r3 r4 ⊢
  clear ev w1 w3 f1 t1 t1' b1 b2 b3 b4 g gjob
  generalize (Q.test ((hullsT L (flatT (manyPointsT Q e false (groupT L).val).val).val).val.map fun h : Hulls σ => (⟨h.o₁, h.o₂, h.a, h.b⟩ : Box))) = U at *
  generalize (Q.test ((hullsT L (flatT (manyPointsT Q e false (groupT L).val).val).val).val.map fun h : Hulls σ => (⟨h.n₁, h.n₂, h.a, h.b⟩ : Box))) = U' at *
  generalize (hullsT L (flatT (manyPointsT Q e false (groupT L).val).val).val) = X at *
  have run := run_all h1 r1
  have rlen := run.length_eq
  -- the jumps
  have jumps := jumps_le h1 H.is
  have hsum := H.sum
  have hl := H.len
  have mem := forall₂_mem run
  refine ⟨⟨run, ?_, ?_, ?_, by rw [kids_length]; omega, ?_⟩, ⟨?_, by omega⟩, by omega⟩
  · intro z hz
    obtain ⟨x, y, c, h3, h4⟩ := mem_kids hz
    obtain ⟨v, hv, hr⟩ := mem_forall₂ run h3
    obtain ⟨v0, vJ⟩ := H.is v hv
    obtain ⟨h5, h6, h7⟩ := hr.parts v0 rfl
    unfold Span.In at v0
    rcases h4 with rfl | rfl
    · rw [h6]; exact ⟨⟨v0.1, by simp only; omega⟩, vJ⟩
    · rw [h7]; exact ⟨⟨v0.1, by simp only; omega⟩, vJ⟩
  · refine kids_pairwise H.ord (mem.imp fun v t h x y c hc => ?_)
    obtain ⟨v0, vJ⟩ := H.is v h.1
    obtain ⟨h5, rfl, rfl⟩ := h.2.parts v0 hc
    refine ⟨Or.inl ⟨rfl, by simp only; omega⟩, fun z hz => ?_, fun z hz => ?_⟩
    · rcases hz with ⟨h6, h7⟩ | h6
      · exact ⟨Or.inl ⟨h6, h7⟩, Or.inl ⟨h6, by simp only; omega⟩⟩
      · exact ⟨Or.inr h6, Or.inr h6⟩
    · rcases hz with ⟨h6, h7⟩ | h6
      · exact ⟨Or.inl ⟨h6, by simp only; omega⟩, Or.inl ⟨h6, h7⟩⟩
      · exact ⟨Or.inr h6, Or.inr h6⟩
  · intro z hz
    obtain ⟨x, y, c, h3, h4⟩ := mem_kids hz
    obtain ⟨v, hv, hr⟩ := mem_forall₂ run h3
    obtain ⟨h5, h6, h7⟩ := hr.parts (H.is v hv).1 rfl
    have := halve h5 (H.short v hv)
    rcases h4 with rfl | rfl
    · rw [h6]; exact this.1
    · rw [h7]; exact this.2
  · refine le_trans (kids_sum_le _ (mem.imp fun v t h x y c hc => ?_)) hsum
    obtain ⟨h5, rfl, rfl⟩ := h.2.parts (H.is v h.1).1 hc
    have a1 := vary_add (g := fun j => G' v.J j - G v.J j) (l := v.a) (m := (v.a + v.b) / 2) (h := v.b) (by omega) (by omega)
    have a2 := vary_mono (g := fun j => G' v.J j - G v.J j) (l := (v.a + v.b) / 2) (l' := (v.a + v.b) / 2 + 1) (h := v.b) (h' := v.b) (by omega) le_rfl
    simp only; omega
  · have m1 : pointsF (e + 1) κ * ((groupT L).val.length + 2 * L.length + k + φ + ρ + 1) ≤ pointsF (e + 1) κ * (3 * T) := Nat.mul_le_mul_left _ (by omega)
    have m2 : κ * (X.val.length + 1) ≤ κ * T := Nat.mul_le_mul_left _ (by omega)
    have m3 : L.length * (2 * κ + 1) ≤ T * (2 * κ + 1) := Nat.mul_le_mul_right _ (by omega)
    have m4 : runF (e + 1) κ * T = pointsF (e + 1) κ * (3 * T) + T * (2 * κ + 1) + 2 * (κ * T) + 11 * T := by unfold runF; ring
    rw [m4, ec]
    omega

end RangeLIS.Curve
