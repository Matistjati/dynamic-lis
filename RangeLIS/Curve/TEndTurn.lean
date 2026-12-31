import RangeLIS.Curve.TEndOuter

/-!
# T3: one depth of the bisection of the list

**Paper:** `lem:endpoints`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open DynLIS.CubeOuter (Price lg)

variable {L : Fixed} {ht : ℤ → ℤ} {x₀ x₁ z₀ z₁ : ℤ} {A C A' C' : Mat} {κ n : ℕ}

/-- What the turn of one sublist is. -/
structure Halved (L : Fixed) (x₀ x₁ z₀ z₁ : ℤ) (A' C' : Mat) (b x y : Batch) : Prop where
  left : x.Good L x₀ x₁ z₀ z₁ A' C'
  right : y.Good L x₀ x₁ z₀ z₁ A' C'
  order : x.Before y
  below : ∀ z : Batch, z.Before b → z.Before x ∧ z.Before y
  above : ∀ z : Batch, b.Before z → x.Before z ∧ y.Before z
  len : x.qs.length + y.qs.length + 1 = b.qs.length ∧ x.qs.length = b.qs.length / 2

theorem halved (hL : L.Good ht x₀ x₁ z₀ z₁ A C κ n) (rA : Rising (L.shapeA x₀ x₁) A') (rC : Rising (L.shapeC ht z₀ z₁) C') {b : Batch} (hb : b.Good L x₀ x₁ z₀ z₁ A' C') {q : Bid} {D : List Bid}
    (e : b.qs = b.qs.take (b.qs.length / 2) ++ q :: D) {a : ℤ × ℤ} (ha : q.Won A' C' a) :
    Halved L x₀ x₁ z₀ z₁ A' C' b ⟨b.qs.take (b.qs.length / 2), b.l, a.2⟩ ⟨D, a.2, b.r⟩ ∧ Fits (Batch.Ans A' C') solveGlue b (.split ⟨b.qs.take (b.qs.length / 2), b.l, a.2⟩ ⟨D, a.2, b.r⟩ a) := by
  have hlen : (b.qs.take (b.qs.length / 2)).length = b.qs.length / 2 := by rw [List.length_take]; omega
  have hlen2 := congrArg List.length e
  rw [List.length_append, List.length_cons, hlen] at hlen2
  have hs := hb.sorted
  rw [e] at hs
  obtain ⟨s1, s2, s3⟩ := List.pairwise_append.1 hs
  obtain ⟨s4, s5⟩ := List.pairwise_cons.1 s2
  have mC : ∀ p ∈ b.qs.take (b.qs.length / 2), p ∈ b.qs := fun p hp => List.mem_of_mem_take hp
  have mq : q ∈ b.qs := by rw [e]; simp
  have mD : ∀ p ∈ D, p ∈ b.qs := fun p hp => by rw [e]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)
  have hw := hb.won q mq a ha
  refine ⟨⟨⟨fun p hp => hb.full p (mC p hp), fun p hp c hc => ⟨(hb.won p (mC p hp) c hc).1, ?_⟩, s1⟩, ⟨fun p hp => hb.full p (mD p hp), fun p hp c hc => ⟨?_, (hb.won p (mD p hp) c hc).2⟩, s5⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact won_mono hL rA rC (hb.full p (mC p hp)) (hb.full q mq) (s3 p hp q List.mem_cons_self) hc ha
  · exact won_mono hL rA rC (hb.full q mq) (hb.full p (mD p hp)) (s4 p hp) ha hc
  · exact ⟨le_rfl, fun p hp p' hp' => s3 p hp p' (List.mem_cons_of_mem _ hp')⟩
  · exact fun z hz => ⟨⟨hz.1, fun p hp p' hp' => hz.2 p hp p' (mC p' hp')⟩, ⟨hz.1.trans hw.1, fun p hp p' hp' => hz.2 p hp p' (mD p' hp')⟩⟩
  · exact fun z hz => ⟨⟨hw.2.trans hz.1, fun p hp p' hp' => hz.2 p (mC p hp) p' hp'⟩, ⟨hz.1, fun p hp p' hp' => hz.2 p (mD p hp) p' hp'⟩⟩
  · dsimp only; omega
  · intro r r' h1 h2
    unfold Batch.Ans solveGlue at *
    rw [val_appendL, e]
    exact List.rel_append h1 (.cons ha h2)

/-- The turns of all sublists of one depth. -/
theorem roundTurn_spec (hL : L.Good ht x₀ x₁ z₀ z₁ A C κ n) (rA : Rising (L.shapeA x₀ x₁) A') (rC : Rising (L.shapeC ht z₀ z₁) C') : ∀ (B : List Batch) (M : List (ℤ × ℤ)), (∀ b ∈ B, b.Good L x₀ x₁ z₀ z₁ A' C') →
    List.Forall₂ (fun (a : Bid) c => Peak (a.val A' C') a.l a.r c) (B.filterMap Batch.mid) M → let R := roundTurnT B M
    List.Forall₂ (fun b t => Fits (Batch.Ans A' C') solveGlue b t ∧ ∀ x y g, t = Turn.split x y g → Halved L x₀ x₁ z₀ z₁ A' C' b x y) B R.val ∧ R.cost ≤ 4 * B.length + 2 * (B.map fun b => b.qs.length).sum + 1
  | [], _, _, _ => by simp [roundTurnT]
  | b :: B, M, hB, hM => by
    have hb := hB b List.mem_cons_self
    have hB' := fun c hc => hB c (List.mem_cons_of_mem _ hc)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    cases hm : b.mid with
    | none =>
      rw [List.filterMap_cons_none hm] at hM
      obtain ⟨h1, h2⟩ := roundTurn_spec hL rA rC B M hB' hM
      have hD : b.qs.drop (b.qs.length / 2) = [] := by
        unfold Batch.mid at hm; rwa [Option.map_eq_none_iff, List.head?_eq_none_iff] at hm
      have h0 : b.qs = [] := by
        have := List.drop_eq_nil_iff.1 hD
        exact List.eq_nil_of_length_eq_zero (by omega)
      unfold roundTurnT
      simp only [val_bind, cost_bind, cost_tick, val_lenL, cost_lenL, val_dropL, cost_dropL, hD, val_pure, cost_pure]
      refine ⟨.cons ⟨?_, fun _ _ _ h => by cases h⟩ h1, by omega⟩
      show List.Forall₂ _ b.qs []
      rw [h0]; exact .nil
    | some a =>
      rw [List.filterMap_cons_some hm] at hM
      obtain ⟨q, D, e, hD, rfl⟩ := Batch.mid_some hm
      cases hM with
      | @cons _ c _ M hc hM =>
        obtain ⟨h1, h2⟩ := roundTurn_spec hL rA rC B M hB' hM
        have hq : q ∈ b.qs := by rw [e]; simp
        obtain ⟨k1, k2⟩ := halved hL rA rC hb e ((hb.mid hq).2 c hc)
        unfold roundTurnT
        simp only [val_bind, cost_bind, cost_tick, val_lenL, cost_lenL, val_dropL, cost_dropL, hD, val_takeL, cost_takeL, val_pure, cost_pure]
        exact ⟨.cons ⟨k2, fun _ _ _ h => by cases h; exact k1⟩ h1, by omega⟩

theorem forall₂_sum_le {α β : Type} {f : α → ℕ} {g : β → ℕ} : ∀ {K : List α} {R : List β}, List.Forall₂ (fun a b => g b ≤ f a) K R → (R.map g).sum ≤ (K.map f).sum
  | _, _, .nil => le_rfl
  | _, _, .cons h hs => by have := forall₂_sum_le hs; simp only [List.map_cons, List.sum_cons]; omega

theorem forall₂_left {α β : Type} {r : α → β → Prop} : ∀ {K : List α} {R : List β}, List.Forall₂ r K R → List.Forall₂ (fun a b => a ∈ K ∧ r a b) K R
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons ⟨List.mem_cons_self, h⟩ ((forall₂_left hs).imp fun _ _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩)

theorem forall₂_mem_right {α β : Type} {r : α → β → Prop} : ∀ {K : List α} {R : List β}, List.Forall₂ r K R → ∀ b ∈ R, ∃ a ∈ K, r a b
  | _, _, .nil => fun b hb => by simp at hb
  | _, _, .cons h hs => fun b hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨a, ha, h'⟩ := forall₂_mem_right hs b hb; exact ⟨a, List.mem_cons_of_mem _ ha, h'⟩

theorem forall₂_mem_left {α β : Type} {r : α → β → Prop} : ∀ {K : List α} {R : List β}, List.Forall₂ r K R → ∀ a ∈ K, ∃ b ∈ R, r a b
  | _, _, .nil => fun a ha => by simp at ha
  | _, _, .cons h hs => fun a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, h'⟩ := forall₂_mem_left hs a ha; exact ⟨b, List.mem_cons_of_mem _ hb, h'⟩

/-- The sublists of one depth. -/
def SolveInv (L : Fixed) (x₀ x₁ z₀ z₁ : ℤ) (A' C' : Mat) (m d : ℕ) (B : List Batch) : Prop :=
  (∀ b ∈ B, b.Good L x₀ x₁ z₀ z₁ A' C' ∧ 2 * (b.qs.length + 1) ≤ 2 ^ d) ∧ B.Pairwise Batch.Before ∧ (B.map fun b => b.qs.length).sum ≤ m ∧ B.length ≤ 2 * m + 1

/-- The turned sublists satisfy the invariant one depth lower. -/
theorem solve_kids {m d : ℕ} {B : List Batch} (hB : SolveInv L x₀ x₁ z₀ z₁ A' C' m (d + 1) B) {R : List (Turn Batch (List (ℤ × ℤ)) (ℤ × ℤ))}
    (h : List.Forall₂ (fun b t => Fits (Batch.Ans A' C') solveGlue b t ∧ ∀ x y g, t = Turn.split x y g → Halved L x₀ x₁ z₀ z₁ A' C' b x y) B R) : SolveInv L x₀ x₁ z₀ z₁ A' C' m d (kids R) := by
  obtain ⟨h1, h2, h3, h4⟩ := hB
  have s1 : ((kids R).map fun b => b.qs.length).sum ≤ (R.map fun t => match t with | .done _ => 0 | .split x y _ => x.qs.length + y.qs.length).sum :=
    kids_sum _ _ (fun x y c => le_rfl) R
  have s2 : (R.map fun t => (match t with | .done _ => 0 | .split x y _ => x.qs.length + y.qs.length) + (if t.isSplit then 1 else 0)).sum ≤ (B.map fun b => b.qs.length).sum :=
    forall₂_sum_le (h.imp fun b t ht => by
      cases t with
      | done r => simp [Turn.isSplit]
      | split x y g => have := (ht.2 x y g rfl).len.1; simp [Turn.isSplit]; omega)
  have s3 : (R.map fun t : Turn Batch (List (ℤ × ℤ)) (ℤ × ℤ) => if t.isSplit then 1 else 0).sum = R.countP Turn.isSplit := by
    clear s1 s2 h
    induction R with
    | nil => rfl
    | cons t R ih => rw [List.map_cons, List.sum_cons, List.countP_cons, ih]; omega
  rw [List.sum_map_add, s3] at s2
  refine ⟨fun z hz => ?_, ?_, by omega, by rw [kids_length]; omega⟩
  · obtain ⟨x, y, g, k1, k2⟩ := mem_kids hz
    obtain ⟨b, hb, k3⟩ := forall₂_mem_right h _ k1
    have k4 := k3.2 x y g rfl
    have k5 := (h1 b hb).2
    have k6 := k4.len
    have e : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    have k7 : 2 * (b.qs.length / 2 + 1) ≤ 2 ^ d := by
      cases d with
      | zero => rw [zero_add, pow_one] at k5; omega
      | succ d => have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
                  omega
    rcases k2 with rfl | rfl
    · exact ⟨k4.left, by omega⟩
    · exact ⟨k4.right, by omega⟩
  · exact kids_pairwise h2 (h.imp fun b t ht x y g e => ⟨(ht.2 x y g e).order, (ht.2 x y g e).below, (ht.2 x y g e).above⟩)

/-- Joining the answers costs their length. -/
theorem solve_join : ∀ (R : List (Turn Batch (List (ℤ × ℤ)) (ℤ × ℤ))) (M : List (List (ℤ × ℤ))), (joinT solveGlue R M).cost ≤ 2 * R.length + 1 + (M.map List.length).sum
  | [], M => by simp [joinT]
  | .done b :: R, M => by have := solve_join R M; simp [joinT]; omega
  | .split x y g :: R, b :: b' :: M => by have := solve_join R M; simp [joinT, solveGlue]; omega
  | .split x y g :: R, [b] => by simp [joinT]; omega
  | .split x y g :: R, [] => by simp [joinT]

theorem ans_sum {B : List Batch} {M : List (List (ℤ × ℤ))} (h : List.Forall₂ (Batch.Ans A' C') B M) : (M.map List.length).sum ≤ (B.map fun b => b.qs.length).sum :=
  forall₂_sum_le (h.imp fun _ _ h => h.length_eq.ge)

end RangeLIS.Curve
