import RangeLIS.Curve.TEndPick

/-!
# T3: the price of the maxima on ordered intervals of pivots

**Paper:** `lem:endpoints`.

"At most `≲ k` intervals continue at any subdivision depth by (10), and there are only two logarithmic bisections."
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open DynLIS.CubeOuter (Price lg)

variable {L : Fixed} {ht : ℤ → ℤ} {x₀ x₁ z₀ z₁ : ℤ} {A C A' C' : Mat} {κ n φ φ' ρ ρ' : ℕ} {QA QC : Screen}

/-- The tasks of one depth. -/
def PickInv (L : Fixed) (x₀ x₁ z₀ z₁ : ℤ) (N : ℕ) (d : ℕ) (K : List Bid) : Prop :=
  (∀ a ∈ K, a.In L x₀ x₁ z₀ z₁ ∧ 2 * (a.r - a.l) + 2 ≤ 2 ^ d) ∧ K.Pairwise Bid.Before ∧ K.length ≤ N

theorem forall₂_map_same {α β γ : Type} {r : β → γ → Prop} (f : α → β) {L : List α} {M : List γ} : List.Forall₂ r (L.map f) M ↔ List.Forall₂ (fun a => r (f a)) L M := List.forall₂_map_left_iff

/-- One depth of `bidsT`. -/
theorem pick_step (hL : L.Good ht x₀ x₁ z₀ z₁ A C κ n) (hA : QA.Good (L.shapeA x₀ x₁) (fun x p => A' x p - A x p) κ φ ρ) (hC : QC.Good (L.shapeC ht z₀ z₁) (fun p j => C' p j - C p j) κ φ' ρ')
    {N d : ℕ} (hN : 2 * (φ + φ') ≤ N) {K : List Bid} (hK : PickInv L x₀ x₁ z₀ z₁ N (d + 1) K) :
    List.Forall₂ (Fits (fun a b => Peak (a.val A' C') a.l a.r b) fun _ => betterT) K (pickRoundT L QA QC K).val ∧ PickInv L x₀ x₁ z₀ z₁ N d (kids (pickRoundT L QA QC K).val) ∧
      (pickRoundT L QA QC K).cost ≤ 9 * (κ + 1) * (N + 1) + 2 * ρ + 2 * ρ' ∧ (pickRoundT L QA QC K).val.length ≤ N := by
  obtain ⟨h1, h2, h3⟩ := hK
  have oA : Ordered (K.map fun a : Bid => (⟨a.x, a.x, a.l, a.r⟩ : Box)) := List.pairwise_map.2 (h2.imp fun h => ⟨h.1.1, h.2⟩)
  have oC : Ordered (K.map fun a : Bid => (⟨a.l, a.r, a.j, a.j⟩ : Box)) := List.pairwise_map.2 (h2.imp fun h => ⟨h.2, h.1.2⟩)
  have pA : OrderedPts (K.map fun a : Bid => (a.x, a.l)) := List.pairwise_map.2 (h2.imp_of_mem fun ha _ h => ⟨h.1.1, (h1 _ ha).1.le.trans h.2⟩)
  have pC : OrderedPts (K.map fun a : Bid => (a.l, a.j)) := List.pairwise_map.2 (h2.imp_of_mem fun ha _ h => ⟨(h1 _ ha).1.le.trans h.2, h.1.2⟩)
  obtain ⟨u1, u2, u3⟩ := hA.test _ (fun b hb => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    refine ⟨⟨le_rfl, (h1 a ha).1.le⟩, fun p j hp => ?_⟩
    unfold Box.Has at hp; dsimp only at hp
    rw [show p = a.x by omega]; exact (h1 a ha).1.feasA hL hp.2.1 hp.2.2) oA
  obtain ⟨v1, v2, v3⟩ := hC.test _ (fun b hb => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    refine ⟨⟨(h1 a ha).1.le, le_rfl⟩, fun p j hp => ?_⟩
    unfold Box.Has at hp; dsimp only at hp
    rw [show j = a.j by omega]; exact (h1 a ha).1.feasC hL hp.1.1 hp.1.2) oC
  obtain ⟨y1, y2⟩ := hA.points _ (fun b hb => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    exact (h1 a ha).1.feasA hL le_rfl (h1 a ha).1.le) pA
  obtain ⟨z1, z2⟩ := hC.points _ (fun b hb => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    exact (h1 a ha).1.feasC hL le_rfl (h1 a ha).1.le) pC
  rw [List.map_map] at y1 z1
  rw [forall₂_map_same] at u1 v1
  simp only [List.length_map] at u3 v3 y2 z2
  have hU : List.Forall₂ (fun (a : Bid) (u : Option ℤ) => ∀ c ∈ u, ∀ p, a.l ≤ p → p ≤ a.r → A' a.x p - A a.x p = c) K (QA.test (K.map fun a : Bid => (⟨a.x, a.x, a.l, a.r⟩ : Box))).val :=
    u1.imp fun a u h c hc p q1 q2 => h c hc a.x p ⟨⟨le_rfl, le_rfl⟩, q1, q2⟩
  have hV : List.Forall₂ (fun (a : Bid) (v : Option ℤ) => ∀ c ∈ v, ∀ p, a.l ≤ p → p ≤ a.r → C' p a.j - C p a.j = c) K (QC.test (K.map fun a : Bid => (⟨a.l, a.r, a.j, a.j⟩ : Box))).val :=
    v1.imp fun a u h c hc p q1 q2 => h c hc p a.j ⟨⟨q1, q2⟩, le_rfl, le_rfl⟩
  obtain ⟨t1, t2, t3⟩ := pickTurn_spec hL K _ _ _ _ (fun a ha => (h1 a ha).1) hU hV y1 z1
  have hval : (pickRoundT L QA QC K).val = (pickTurnT L K (QA.test (K.map fun a : Bid => (⟨a.x, a.x, a.l, a.r⟩ : Box))).val (QC.test (K.map fun a : Bid => (⟨a.l, a.r, a.j, a.j⟩ : Box))).val
      (QA.points (K.map fun a : Bid => (a.x, a.l))).val (QC.points (K.map fun a : Bid => (a.l, a.j))).val).val := rfl
  have hcost : (pickRoundT L QA QC K).cost = 4 * (K.length + 1) + (QA.test (K.map fun a : Bid => (⟨a.x, a.x, a.l, a.r⟩ : Box))).cost + (QC.test (K.map fun a : Bid => (⟨a.l, a.r, a.j, a.j⟩ : Box))).cost +
      (QA.points (K.map fun a : Bid => (a.x, a.l))).cost + (QC.points (K.map fun a : Bid => (a.l, a.j))).cost + (pickTurnT L K (QA.test (K.map fun a : Bid => (⟨a.x, a.x, a.l, a.r⟩ : Box))).val
      (QC.test (K.map fun a : Bid => (⟨a.l, a.r, a.j, a.j⟩ : Box))).val (QA.points (K.map fun a : Bid => (a.x, a.l))).val (QC.points (K.map fun a : Bid => (a.l, a.j))).val).cost := by
    simp only [pickRoundT, cost_bind, val_bind, cost_mapL, val_mapL]; ring
  rw [hval, hcost]
  refine ⟨t1.imp fun _ _ h => h.1, ⟨fun z hz => ?_, ?_, ?_⟩, ?_, by rw [← t1.length_eq]; exact h3⟩
  · obtain ⟨x, y, g, h4, h5⟩ := mem_kids hz
    obtain ⟨a, ha, h6⟩ : ∃ a ∈ K, a.l < a.r ∧ x = ⟨a.x, a.j, a.l, (a.l + a.r) / 2⟩ ∧ y = ⟨a.x, a.j, (a.l + a.r) / 2 + 1, a.r⟩ := by
      have : ∀ {K : List Bid} {R : List (Turn Bid (ℤ × ℤ) Unit)}, List.Forall₂ (fun a t => Fits (fun (a : Bid) b => Peak (a.val A' C') a.l a.r b) (fun _ => betterT) a t ∧
          ∀ y z g, t = Turn.split y z g → a.l < a.r ∧ y = ⟨a.x, a.j, a.l, (a.l + a.r) / 2⟩ ∧ z = ⟨a.x, a.j, (a.l + a.r) / 2 + 1, a.r⟩) K R → Turn.split x y g ∈ R →
          ∃ a ∈ K, a.l < a.r ∧ x = ⟨a.x, a.j, a.l, (a.l + a.r) / 2⟩ ∧ y = ⟨a.x, a.j, (a.l + a.r) / 2 + 1, a.r⟩ := by
        intro K R h hm
        induction h with
        | nil => simp at hm
        | cons h _ ih =>
          rcases List.mem_cons.1 hm with rfl | hm
          · exact ⟨_, List.mem_cons_self, h.2 _ _ _ rfl⟩
          · obtain ⟨a, ha, h'⟩ := ih hm; exact ⟨a, List.mem_cons_of_mem _ ha, h'⟩
      exact this t1 h4
    obtain ⟨h7, h8⟩ := h1 a ha
    obtain ⟨w1, w2⟩ := halve h6.1 h8
    have := h7.l; have := h7.r
    rcases h5 with rfl | rfl
    · rw [h6.2.1]; exact ⟨⟨h7.x, h7.j, h7.l, by dsimp only; omega, by dsimp only; omega⟩, w1⟩
    · rw [h6.2.2]; exact ⟨⟨h7.x, h7.j, by dsimp only; omega, h7.r, by dsimp only; omega⟩, w2⟩
  · refine kids_pairwise h2 (t1.imp fun a t h x y g e => ?_)
    obtain ⟨h4, rfl, rfl⟩ := h.2 x y g e
    unfold Bid.Before
    dsimp only
    exact ⟨⟨⟨le_rfl, le_rfl⟩, by omega⟩, fun z hz => ⟨⟨hz.1, hz.2⟩, hz.1, by omega⟩, fun z hz => ⟨⟨hz.1, by omega⟩, hz.1, hz.2⟩⟩
  · rw [kids_length]; omega
  · have e1 : κ * (K.length + 1) ≤ κ * (N + 1) := Nat.mul_le_mul_left _ (by omega)
    have e2 : (κ + 1) * K.length ≤ (κ + 1) * N := Nat.mul_le_mul_left _ h3
    have e3 : 9 * (κ + 1) * (N + 1) = 4 * (κ * (N + 1)) + 4 * (N + 1) + 4 * κ + (κ + 1) * N + 4 * (κ * N) + (κ + 5) + 4 * N := by ring
    have e4 : κ * (N + 1) = κ * N + κ := by ring
    omega

/-- **All maxima on ordered intervals of pivots**, at the date `s`, from the solver of the date `v`. -/
theorem bidsT_spec (hL : L.Good ht x₀ x₁ z₀ z₁ A C κ n) (hA : QA.Good (L.shapeA x₀ x₁) (fun x p => A' x p - A x p) κ φ ρ) (hC : QC.Good (L.shapeC ht z₀ z₁) (fun p j => C' p j - C p j) κ φ' ρ')
    {K : List Bid} (h1 : ∀ a ∈ K, a.In L x₀ x₁ z₀ z₁) (h2 : K.Pairwise Bid.Before) : let r := bidsT L QA QC K
    List.Forall₂ (fun a b => Peak (a.val A' C') a.l a.r b) K r.val ∧ r.cost ≤ 75 * (κ + 1) * lg n * (K.length + φ + φ' + ρ + ρ' + 1) := by
  intro r
  set N := K.length + 2 * (φ + φ') with hN
  have hinv : PickInv L x₀ x₁ z₀ z₁ N (L.d + 1) K := by
    refine ⟨fun a ha => ⟨h1 a ha, ?_⟩, h2, by omega⟩
    have h3 := h1 a ha
    have := (hL.lo a.x h3.x.1 h3.x.2).1.1; have := (hL.hi a.j h3.j.1 h3.j.2).1.2; have := h3.l; have := h3.r; have := hL.axis
    have e : (2 : ℤ) ^ (L.d + 1) = 2 * 2 ^ L.d := by ring
    omega
  have key := batch_price (Ok := fun (a : Bid) b => Peak (a.val A' C') a.l a.r b) (glue := fun _ : Unit => betterT) (Inv := PickInv L x₀ x₁ z₀ z₁ N) (C := 9 * (κ + 1) * (N + 1) + 2 * ρ + 2 * ρ') (N := N) (J := 2 * N + 1)
    (fun K hK => by
      cases K with
      | nil => rfl
      | cons a K =>
        have := (hK.1 a List.mem_cons_self).2; have := (hK.1 a List.mem_cons_self).1.le
        rw [pow_zero] at *; omega)
    (fun d K _ hK => by
      obtain ⟨k1, k2, k3, k4⟩ := pick_step hL hA hC (N := N) (by omega) hK
      exact ⟨k1, k2, k3, k4, fun A _ => (joinT_one (fun _ b b' => by unfold betterT; simp only [cost_bind, cost_tick]; split_ifs <;> simp) _ A).trans (by omega)⟩) (L.d + 1) K hinv
  refine ⟨key.1, key.2.trans ?_⟩
  have hd := hL.depth
  have hz : 1 ≤ lg n := by unfold lg; omega
  set S := K.length + φ + φ' + ρ + ρ' + 1 with hS
  have e1 : 9 * (κ + 1) * (N + 1) + 2 * ρ + 2 * ρ' + N + (2 * N + 1) + 2 ≤ 24 * (κ + 1) * S - 5 * (κ + 1) := by
    have a1 : 9 * (κ + 1) * (N + 1) ≤ 9 * (κ + 1) * (2 * S - 1) := Nat.mul_le_mul_left _ (by omega)
    have a2 : 9 * (κ + 1) * (2 * S - 1) + 9 * (κ + 1) = 18 * ((κ + 1) * S) := by
      have : 2 * S - 1 + 1 = 2 * S := by omega
      calc _ = 9 * (κ + 1) * (2 * S - 1 + 1) := by ring
        _ = _ := by rw [this]; ring
    have a3 : 1 * S ≤ (κ + 1) * S := Nat.mul_le_mul_right _ (by omega)
    have a4 : 24 * (κ + 1) * S = 24 * ((κ + 1) * S) := by ring
    omega
  have e2 : (L.d + 1) * (9 * (κ + 1) * (N + 1) + 2 * ρ + 2 * ρ' + N + (2 * N + 1) + 2) ≤ (lg n + 2) * (24 * (κ + 1) * S - 5 * (κ + 1)) := Nat.mul_le_mul (by omega) e1
  have e3 : (lg n + 2) * (24 * (κ + 1) * S - 5 * (κ + 1)) ≤ 3 * lg n * (24 * (κ + 1) * S) := Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
  have e4 : 1 * 1 ≤ (κ + 1) * lg n * S := Nat.mul_le_mul (Nat.mul_pos (by omega) hz) (by omega)
  have e5 : 3 * lg n * (24 * (κ + 1) * S) = 72 * ((κ + 1) * lg n * S) := by ring
  have e6 : 75 * (κ + 1) * lg n * S = 75 * ((κ + 1) * lg n * S) := by ring
  omega

end RangeLIS.Curve
