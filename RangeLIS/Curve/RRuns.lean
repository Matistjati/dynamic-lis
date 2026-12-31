import RangeLIS.Curve.RGroup

/-!
# R3, all runs of the changes of the maxima: one depth

**Paper:** `lem:new-maxima`.

`RInv` (`RRunsStep.lean`): what is known of the intervals of one depth.  "At most `≲ 1 + k + P` intervals continue per depth, by the flag and variation bounds": an interval is split only if one of its two boxes is flagged (at most `2 φ` in all) or if the change differs at its two ends (at most `4 k`, the variation of all changes together).
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins)
open RangeLIS.BelowHalf.Store (Splits)
open DynLIS.CubeOuter (Price lg)

variable {σ δ : Type} {S : Shape} {M M' : Mat} {κ φ ρ k : ℕ} {Q : Screen} {b G G' : Job σ → ℤ → ℤ}

/-- What is known of a subproblem. -/
structure JobIs (S : Shape) (M M' : Mat) (κ d : ℕ) (b G G' : Job σ → ℤ → ℤ) (J : Job σ) : Prop where
  good : J.Good S M κ d (b J)
  old : Top J.shape (b J) M (G J)
  new : Top J.shape (b J) M' (G' J)

/-- `q` is the least winner of `J` at `j`. -/
def Job.Least (J : Job σ) (M : Mat) (b G : ℤ → ℤ) (j q : ℤ) : Prop := Extreme false {p | Wins J.shape b M G p j} q

/-- What one interval knows of its ends. -/
structure HullIs (M M' : Mat) (b G G' : Job σ → ℤ → ℤ) (t : Span σ) (h : Hulls σ) : Prop where
  eJ : h.J = t.J
  ea : h.a = t.a
  eb : h.b = t.b
  ega : h.ga = G' t.J t.a - G t.J t.a
  egb : h.gb = G' t.J t.b - G t.J t.b
  o₁ : t.J.Least M (b t.J) (G t.J) t.a h.o₁
  o₂ : t.J.Least M (b t.J) (G t.J) t.b h.o₂
  n₁ : t.J.Least M' (b t.J) (G' t.J) t.a h.n₁
  n₂ : t.J.Least M' (b t.J) (G' t.J) t.b h.n₂

theorem hullsT_spec {d : ℕ} : ∀ (L : List (Span σ)) (W : List (ℤ × ℤ)), (∀ t ∈ L, t.In ∧ JobIs S M M' κ d b G G' t.J) →
    Pairs (fun J j a => (J.prob (b J) (G' J)).Answer M' false j a) L W → List.Forall₂ (HullIs M M' b G G') L (hullsT L W).val ∧ (hullsT L W).cost ≤ L.length * (2 * κ + 1) + 1
  | [], _, _, _ => ⟨by simp [hullsT], by simp [hullsT]⟩
  | t :: L, w :: w' :: W, h, ⟨h1, h2, h3⟩ => by
    obtain ⟨g1, g2⟩ := hullsT_spec L W (fun u hu => h u (List.mem_cons_of_mem _ hu)) h3
    obtain ⟨t0, tJ⟩ := h t List.mem_cons_self
    unfold Span.In at t0
    obtain ⟨I, hO, hI⟩ := tJ.good.old
    obtain ⟨a1, a2, -, a3⟩ := hO.ask _ _ _ hI tJ.old t.a (col_full.2 (by omega))
    obtain ⟨b1, b2, -, b3⟩ := hO.ask _ _ _ hI tJ.old t.b (col_full.2 (by omega))
    simp only [hullsT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons]
    refine ⟨List.Forall₂.cons ⟨rfl, rfl, rfl, by rw [h1.1, a1]; rfl, by rw [h2.1, b1]; rfl, a2, b2, h1.2, h2.2⟩ g1, ?_⟩
    have : (L.length + 1) * (2 * κ + 1) = L.length * (2 * κ + 1) + (2 * κ + 1) := by ring
    omega

/-! ### The decision -/

/-- What an interval becomes. -/
def runTurn (h : Hulls σ) (t t' : Option ℤ) : Turn (Span σ) (List Piece) Unit :=
  if h.a = h.b ∨ (t.isSome ∧ t'.isSome ∧ h.ga = h.gb) then .done [(h.a, h.b, h.ga)] else .split ⟨h.J, h.a, (h.a + h.b) / 2⟩ ⟨h.J, (h.a + h.b) / 2 + 1, h.b⟩ ()

theorem runTurnT_spec {A A' : Hulls σ → Option ℤ → Prop} : ∀ (H : List (Hulls σ)) (T T' : List (Option ℤ)), List.Forall₂ A H T → List.Forall₂ A' H T' →
    let r := runTurnT H T T'
    List.Forall₂ (fun h r => ∃ t t', A h t ∧ A' h t' ∧ r = runTurn h t t') H r.val ∧ r.cost = H.length + 1 ∧ own r.val ≤ H.length ∧
      r.val.countP Turn.isSplit ≤ T.countP Option.isNone + T'.countP Option.isNone + (H.map fun h => (h.gb - h.ga).natAbs).sum
  | [], [], [], _, _ => by simp [runTurnT, own]
  | h :: H, t :: T, t' :: T', .cons h1 h2, .cons h3 h4 => by
    obtain ⟨a1, a2, a3, a4⟩ := runTurnT_spec H T T' h2 h4
    simp only [runTurnT, val_bind, cost_bind, cost_tick]
    have e : (if h.a = h.b ∨ (t.isSome ∧ t'.isSome ∧ h.ga = h.gb) then (pure (.done [(h.a, h.b, h.ga)] :: (runTurnT H T T').val) : Steps (List (Turn (Span σ) (List Piece) Unit)))
        else pure (.split ⟨h.J, h.a, (h.a + h.b) / 2⟩ ⟨h.J, (h.a + h.b) / 2 + 1, h.b⟩ () :: (runTurnT H T T').val)) = pure (runTurn h t t' :: (runTurnT H T T').val) := by
      unfold runTurn; split_ifs <;> rfl
    rw [e]
    simp only [val_pure, cost_pure, List.length_cons, List.map_cons, List.sum_cons]
    refine ⟨List.Forall₂.cons ⟨t, t', h1, h3, rfl⟩ a1, by omega, ?_, ?_⟩
    · simp only [own, List.map_cons, List.sum_cons] at a3 ⊢
      unfold runTurn
      split_ifs
      · simp only [List.length_cons, List.length_nil]; omega
      · simp only; omega
    · simp only [List.countP_cons]
      by_cases c : h.a = h.b ∨ (t.isSome ∧ t'.isSome ∧ h.ga = h.gb)
      · have e : runTurn h t t' = .done [(h.a, h.b, h.ga)] := ite_eq_left c
        rw [e]; simp only [Turn.isSplit, Bool.false_eq_true, ↓reduceIte]; omega
      · have e : runTurn h t t' = .split ⟨h.J, h.a, (h.a + h.b) / 2⟩ ⟨h.J, (h.a + h.b) / 2 + 1, h.b⟩ () := ite_eq_right c
        rw [e]
        simp only [not_or, not_and] at c
        cases t with
        | none => simp only [Turn.isSplit, Option.isNone_none, ↓reduceIte]; omega
        | some z =>
          cases t' with
          | none => simp only [Turn.isSplit, Option.isNone_none, ↓reduceIte]; omega
          | some z' =>
            have := c.2 rfl rfl
            simp only [Turn.isSplit, ↓reduceIte]; omega

/-! ### One depth -/

theorem pairwise_map₂ {α β : Type} {r : α → α → Prop} {r' : β → β → Prop} {A : α → β → Prop} (h : ∀ a a' x x', A a x → A a' x' → r a a' → r' x x') :
    ∀ {L : List α} {H : List β}, List.Forall₂ A L H → L.Pairwise r → H.Pairwise r'
  | [], [], _, _ => List.Pairwise.nil
  | a :: L, x :: H, .cons h1 h2, hr => by
    rw [List.pairwise_cons] at hr ⊢
    refine ⟨fun x' hx' => ?_, pairwise_map₂ h h2 hr.2⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx'
    have := (List.forall₂_iff_get.1 h2).2 i (by rw [h2.length_eq]; exact hi) hi
    exact h _ _ _ _ h1 this (hr.1 _ (List.getElem_mem _))

theorem mem_forall₂ {α β : Type} {A : α → β → Prop} {L : List α} {H : List β} (h : List.Forall₂ A L H) {x : β} (hx : x ∈ H) : ∃ a ∈ L, A a x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  exact ⟨_, List.getElem_mem _, (List.forall₂_iff_get.1 h).2 i (by rw [h.length_eq]; exact hi) hi⟩

/-- The variation of the changes on the intervals of a list. -/
def spanSum (G G' : Job σ → ℤ → ℤ) (L : List (Span σ)) : ℕ := (L.map fun t => vary (fun j => G' t.J j - G t.J j) t.a t.b).sum

/-- One turn of the whole list. -/
def runsTurnT (Q : Screen) (d : ℕ) (L : List (Span σ)) : Steps (List (Turn (Span σ) (List Piece) Unit)) := do
  let G ← groupT L
  let W ← manyPointsT Q d false G
  let W' ← flatT W
  let H ← hullsT L W'
  let B ← mapL (fun h : Hulls σ => (⟨h.o₁, h.o₂, h.a, h.b⟩ : Box)) H
  let B' ← mapL (fun h : Hulls σ => (⟨h.n₁, h.n₂, h.a, h.b⟩ : Box)) H
  let T ← Q.test B
  let T' ← Q.test B'
  runTurnT H T T'

/-- The answer for an interval. -/
def SpanOk (G G' : Job σ → ℤ → ℤ) (t : Span σ) (P : List Piece) : Prop := Splits (fun j => G' t.J j - G t.J j) t.b t.a P

/-- The hulls of an ordered list of intervals are ordered boxes of the matrix, for the old and for the new least winners. -/
theorem hulls_boxes {e : ℕ} {L : List (Span σ)} {H : List (Hulls σ)} (hM : Rising S M) (hM' : Rising S M') (is : ∀ t ∈ L, t.In ∧ JobIs S M M' κ e b G G' t.J) (ord : L.Pairwise SpanRel)
    (h : List.Forall₂ (HullIs M M' b G G') L H) :
    ((∀ x ∈ H, (⟨x.o₁, x.o₂, x.a, x.b⟩ : Box).In S) ∧ Ordered (H.map fun h : Hulls σ => (⟨h.o₁, h.o₂, h.a, h.b⟩ : Box))) ∧
      (∀ x ∈ H, (⟨x.n₁, x.n₂, x.a, x.b⟩ : Box).In S) ∧ Ordered (H.map fun h : Hulls σ => (⟨h.n₁, h.n₂, h.a, h.b⟩ : Box)) := by
  have h' := forall₂_mem h
  have one : ∀ t x, (t ∈ L ∧ HullIs M M' b G G' t x) → (t.J.r₀ ≤ x.o₁ ∧ x.o₁ ≤ x.o₂ ∧ x.o₂ ≤ t.J.r₁) ∧ t.J.r₀ ≤ x.n₁ ∧ x.n₁ ≤ x.n₂ ∧ x.n₂ ≤ t.J.r₁ := by
    intro t x ⟨ht, hx⟩
    obtain ⟨t0, tJ⟩ := is t ht
    have hb := tJ.good.box
    unfold Span.In at t0
    exact ⟨⟨(extreme_best tJ.old hx.o₁).1.1, extreme_up hb.1.2 (rising_box hM hb) tJ.old t0.2.2.1 hx.o₁ hx.o₂, (extreme_best tJ.old hx.o₂).1.2⟩,
      (extreme_best tJ.new hx.n₁).1.1, extreme_up hb.1.2 (rising_box hM' hb) tJ.new t0.2.2.1 hx.n₁ hx.n₂, (extreme_best tJ.new hx.n₂).1.2⟩
  have two : ∀ t t' x x', (t ∈ L ∧ HullIs M M' b G G' t x) → (t' ∈ L ∧ HullIs M M' b G G' t' x') → SpanRel t t' → (x.o₂ ≤ x'.o₁ ∧ x.b ≤ x'.a) ∧ x.n₂ ≤ x'.n₁ ∧ x.b ≤ x'.a := by
    intro t t' x x' hx hx' r
    have a1 := one t x hx
    have a2 := one t' x' hx'
    obtain ⟨t0, tJ⟩ := is t hx.1
    obtain ⟨t0', tJ'⟩ := is t' hx'.1
    unfold Span.In at t0 t0'
    have eb := hx.2.eb
    have ea := hx'.2.ea
    rcases r with ⟨r1, r2⟩ | ⟨r1, -⟩
    · have hb := tJ.good.box
      have o1 := hx'.2.o₁
      have n1 := hx'.2.n₁
      rw [← r1] at o1 n1
      exact ⟨⟨extreme_up hb.1.2 (rising_box hM hb) tJ.old r2 hx.2.o₂ o1, by omega⟩, extreme_up hb.1.2 (rising_box hM' hb) tJ.new r2 hx.2.n₂ n1, by omega⟩
    · unfold Job.Before at r1
      omega
  have inn : ∀ x ∈ H, (⟨x.o₁, x.o₂, x.a, x.b⟩ : Box).In S ∧ (⟨x.n₁, x.n₂, x.a, x.b⟩ : Box).In S := fun x hx => by
    obtain ⟨t, ht, hx⟩ := mem_forall₂ h hx
    have a1 := one t x ⟨ht, hx⟩
    obtain ⟨t0, tJ⟩ := is t ht
    unfold Span.In at t0
    have ea := hx.ea
    have eb := hx.eb
    refine ⟨⟨⟨a1.1.2.1, by simp only; omega⟩, fun p j h => tJ.good.box.2 p j ?_⟩, ⟨a1.2.2.1, by simp only; omega⟩, fun p j h => tJ.good.box.2 p j ?_⟩ <;>
      simp only [Box.Has] at h ⊢ <;> omega
  exact ⟨⟨fun x hx => (inn x hx).1, List.pairwise_map.2 (pairwise_map₂ (fun t t' x x' h1 h2 r => (two t t' x x' h1 h2 r).1) h' ord)⟩, fun x hx => (inn x hx).2,
    List.pairwise_map.2 (pairwise_map₂ (fun t t' x x' h1 h2 r => (two t t' x x' h1 h2 r).2) h' ord)⟩

end RangeLIS.Curve
