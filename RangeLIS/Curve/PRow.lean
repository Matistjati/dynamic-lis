import RangeLIS.Curve.PHalf

/-!
# P4, (15): `rowGood` and `rowPointsGood`

**Paper:** `lem:row`.

"There are `O(log b)` depths. … So each group is paid once for each depth" — `turn_step` is one depth, `rowT_spec` the whole search.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open Steps
open RangeLIS.BelowHalf.Store (Splits)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {ν : Type} [Inhabited ν] {R : Row} {Note : ℕ → ℤ → ℤ → ν → Prop} {κ κ₀ φ D N₀ : ℕ}

/-! ### The price of a search whose answers are joined with their middle -/

theorem joinT_mid {α δ : Type} : ∀ (R : List (Turn α (List δ) δ)) (A : List (List δ)), (joinT (fun w b b' => appendL b (w :: b')) R A).cost ≤ 2 * R.length + 1 + tot A
  | [], A => by simp [joinT]
  | .done b :: R, A => by
    have := joinT_mid R A
    simp only [joinT, val_bind, cost_bind, cost_pure, cost_tick, List.length_cons]; omega
  | .split x y g :: R, b :: b' :: A => by
    have := joinT_mid R A
    simp only [tot] at this
    simp only [joinT, val_bind, cost_bind, cost_pure, cost_tick, cost_appendL, tot, List.map_cons, List.sum_cons, List.length_cons]; omega
  | .split x y g :: R, [b] => by simp [joinT]; omega
  | .split x y g :: R, [] => by simp [joinT]; omega

theorem batch_mid {α δ : Type} {turn : List α → Steps (List (Turn α (List δ) δ))} {Ok : α → List δ → Prop} {Inv : ℕ → List α → Prop} {C N Z : ℕ} (h0 : ∀ L, Inv 0 L → L = [])
    (hs : ∀ d L, L ≠ [] → Inv (d + 1) L → (List.Forall₂ (Fits Ok fun w b b' => appendL b (w :: b')) L (turn L).val ∧ Inv d (kids (turn L).val)) ∧ (turn L).cost ≤ C ∧ (turn L).val.length ≤ N)
    (hz : ∀ d L A, Inv d L → List.Forall₂ Ok L A → tot A ≤ Z) :
    ∀ d L, Inv d L → (batchT turn (fun w b b' => appendL b (w :: b')) d L).cost ≤ d * (C + 3 * N + 3 + Z) + 1
  | 0, L, _ => by simp [batchT]
  | d + 1, [], _ => by simp [batchT]
  | d + 1, a :: L, h => by
    obtain ⟨⟨-, h2⟩, h3, h4⟩ := hs d _ (List.cons_ne_nil a L) h
    have h5 := batch_mid h0 hs hz d _ h2
    have h6 := hz _ _ _ h2 (batch_ok h0 (fun d L hL hI => (hs d L hL hI).1) d _ h2)
    obtain ⟨h7, h8⟩ := kidsT_spec (turn (a :: L)).val
    have h9 := joinT_mid (turn (a :: L)).val (batchT turn (fun w b b' => appendL b (w :: b')) d (kids (turn (a :: L)).val)).val
    simp only [batchT, val_bind, cost_bind, cost_tick, h7, h8]
    have e1 : (d + 1) * (C + 3 * N + 3 + Z) = d * (C + 3 * N + 3 + Z) + (C + 3 * N + 3 + Z) := by ring
    omega

/-! ### One depth -/

/-- The turn of one depth, as in `rowT`. -/
def depthT (C : Crew ν) (g d : ℕ) (B : List Block) : Steps (List (Turn Block (List (Way ν)) (Way ν))) := do
  let H ← traverseL halfT B
  let X ← somesT H
  let M ← mapL Prod.fst X
  let W ← passT C d g 0 M
  blockTurnT B H W

/-- A right answer to a request. -/
def Req.Ok (R : Row) (Note : ℕ → ℤ → ℤ → ν → Prop) (q : Req) (w : Way ν) : Prop := WayOk R Note 0 R.g q.i (q.j₀, q.j₁) w

/-- The state of the search with `d` depths to go. -/
structure Search (R : Row) (Z d : ℕ) (B : List Block) : Prop where
  ok : ∀ b ∈ B, BlockOk R b
  order : B.Pairwise (Block.Before R.g)
  short : ∀ b ∈ B, 2 * b.reqs.length + 2 ≤ 2 ^ d
  size : (B.map fun b => b.reqs.length + 1).sum ≤ Z

theorem Search.zero {Z : ℕ} {B : List Block} (h : Search R Z 0 B) : B = [] := by
  cases B with
  | nil => rfl
  | cons b B => have := h.short b List.mem_cons_self; simp at this

theorem Search.length {Z d : ℕ} {B : List Block} (h : Search R Z d B) : B.length ≤ Z ∧ (B.map fun b => b.reqs.length).sum + B.length ≤ Z := by
  have := h.size
  rw [List.sum_map_add] at this
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at this
  omega

/-- The price of one depth. -/
def depthC (d κ κ₀ φ D Z g : ℕ) (PG V : ℕ → ℕ) : ℕ := (∑ t ∈ Finset.range g, groupC d κ φ D Z (PG t)) + groupC d κ φ D Z 0 + (κ₀ * Z + ∑ t ∈ Finset.range (g + 1), V t) + (g + 12) * (Z + 1)

theorem mids_ok {B : List Block} {H : List (Option (Mid × List Req × List Req))} (hs : List.Forall₂ (fun b h => BlockOk R b ∧ HalfOk R.g b h) B H) :
    (∀ x ∈ H.filterMap id, ∃ b ∈ B, BlockOk R b ∧ HalfOk R.g b (some x)) ∧ (H.filterMap id).length ≤ B.length := by
  induction hs with
  | nil => exact ⟨fun x hx => by simp at hx, le_rfl⟩
  | @cons b h B H h1 _ ih =>
    cases h with
    | none => exact ⟨fun x hx => by obtain ⟨b', h2, h3⟩ := ih.1 x hx; exact ⟨b', List.mem_cons_of_mem _ h2, h3⟩, ih.2.trans (Nat.le_succ _)⟩
    | some y =>
      show (∀ x ∈ y :: H.filterMap id, _) ∧ (y :: H.filterMap id).length ≤ _
      refine ⟨fun x hx => ?_, by simpa using ih.2⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨b, List.mem_cons_self, h1⟩
      · obtain ⟨b', h2, h3⟩ := ih.1 x hx; exact ⟨b', List.mem_cons_of_mem _ h2, h3⟩

/-- "one ordered list per depth": the middle requests are fewer than the requests. -/
theorem mids_few {B : List Block} {H : List (Option (Mid × List Req × List Req))} (hs : List.Forall₂ (fun b h => BlockOk R b ∧ HalfOk R.g b h) B H) : (H.filterMap id).length ≤ (B.map fun b => b.reqs.length).sum := by
  induction hs with
  | nil => exact le_rfl
  | @cons b h B H h1 _ ih =>
    rw [List.map_cons, List.sum_cons]
    cases h with
    | none => exact ih.trans (Nat.le_add_left _ _)
    | some y =>
      show (y :: H.filterMap id).length ≤ _
      rcases h1.2 with ⟨-, h⟩ | ⟨A, q, B', c, h2, -⟩
      · exact absurd h (by simp)
      · have := congrArg List.length h2
        rw [List.length_append, List.length_cons] at this
        rw [List.length_cons]; omega

theorem mids_order (hR : R.Good D) {B : List Block} {H : List (Option (Mid × List Req × List Req))} (hs : List.Forall₂ (fun b h => BlockOk R b ∧ HalfOk R.g b h) B H) (ord : B.Pairwise (Block.Before R.g)) :
    (H.filterMap id).Pairwise fun x y => x.1.Before y.1 := by
  induction hs with
  | nil => exact .nil
  | @cons b h B H h1 h2 ih =>
    rw [List.pairwise_cons] at ord
    cases h with
    | none => exact ih ord.2
    | some y =>
      show (y :: H.filterMap id).Pairwise _
      rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, ih ord.2⟩
      obtain ⟨z, hz, e⟩ := List.mem_filterMap.1 hx
      obtain rfl : z = some x := e
      obtain ⟨b', hb', h3⟩ := forall₂_right (p := fun z => ∃ b' ∈ B, BlockOk R b' ∧ HalfOk R.g b' z) (fun a b h => ⟨a, h.1, h.2⟩) (forall₂_mem h2) _ hz
      exact HalfOk.before h1.1 h3.1 (ord.1 b' hb') hR h1.2 h3.2

theorem depth_step {C : Crew ν} {c PG V : ℕ → ℕ} (hR : R.Good D) (hC : C.Fine R Note κ κ₀ φ D N₀ c PG V) (hc : ∀ k < R.g, c k ≤ D) {d Z : ℕ} (hZ : Z ≤ N₀ + 1) (hd : R.e - R.d < 2 ^ d) {h : ℕ} {B : List Block} (hB : Search R Z (h + 1) B) :
    (List.Forall₂ (Fits (fun b a => List.Forall₂ (Req.Ok R Note) b.reqs a) fun w b b' => appendL b (w :: b')) B (depthT C R.g d B).val ∧ Search R Z h (kids (depthT C R.g d B).val)) ∧
      (depthT C R.g d B).cost ≤ depthC d κ κ₀ φ D Z R.g PG V ∧ (depthT C R.g d B).val.length ≤ Z := by
  set H := B.map fun b => (halfT b).val with hH
  have hs : List.Forall₂ (fun b h => BlockOk R b ∧ HalfOk R.g b h) B H := List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun b hb => ⟨hB.ok b hb, (halfT_spec (hB.ok b hb)).1⟩)
  set M := (H.filterMap id).map Prod.fst with hM
  -- the middle requests are right, in order, and not more than the blocks
  have mids := mids_ok hs
  have ordM : M.Pairwise Mid.Before := List.pairwise_map.2 (mids_order hR hs hB.order)
  have okM : ∀ x ∈ M, MidOk R 0 R.g x := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, -, h1, h2⟩ := mids.1 y hy
    exact (h2.mid hR h1).1
  obtain ⟨l1, l2⟩ := hB.length
  have few := mids_few hs
  obtain ⟨p1, p2⟩ := passT_spec hR hC hc (b := Z) hd R.g 0 M (Nat.zero_add _) (by have := mids.2; rw [hM, List.length_map]; omega) (by rw [hM, List.length_map]; exact mids.2.trans l1) okM ordM
  obtain ⟨t1, t2⟩ := blockTurnT_spec B H (passT C d R.g 0 M).val (hs.imp fun _ _ h => h.2) p1
  have ev : (depthT C R.g d B).val = (blockTurnT B H (passT C d R.g 0 M).val).val := by
    simp only [depthT, val_bind, val_traverseL, (somesT_spec _).1, val_mapL]; rfl
  have ec : (depthT C R.g d B).cost = ((B.map fun b => (halfT b).cost).sum + B.length + 1) + ((B.length + 1) + (((H.filterMap id).length + 1) + ((passT C d R.g 0 M).cost + (B.length + 1)))) := by
    have e1 : (somesT H).cost = B.length + 1 := by rw [(somesT_spec H).2, hH, List.length_map]
    have e2 : (depthT C R.g d B).cost = (traverseL halfT B).cost + ((somesT H).cost + (((H.filterMap id).length + 1) + ((passT C d R.g 0 M).cost + (blockTurnT B H (passT C d R.g 0 M).val).cost))) := by
      simp only [depthT, cost_bind, val_traverseL, (somesT_spec _).1, val_mapL, cost_mapL]; rfl
    rw [e2, e1, t2, cost_traverseL]
  set T := (blockTurnT B H (passT C d R.g 0 M).val).val with hT
  have t1' : List.Forall₂ (fun b t => BlockOk R b ∧ TurnedOk R Note b t) B T := (forall₂_mem t1).imp fun b t h => ⟨hB.ok b h.1, h.2⟩
  rw [ev]
  refine ⟨⟨t1.imp fun b t h => ?_, ?_, ?_, ?_, ?_⟩, ?_, by rw [← t1.length_eq]; exact l1⟩
  · rcases h with ⟨h1, rfl⟩ | ⟨A, q, B', w, h1, -, rfl, h2⟩
    · change List.Forall₂ _ b.reqs []; rw [h1]; exact .nil
    · intro a a' ha ha'
      show List.Forall₂ _ b.reqs (a ++ w :: a')
      rw [h1]
      exact List.rel_append ha (.cons h2 ha')
  · intro z hz
    obtain ⟨x, y, w, h1, h2⟩ := mem_kids hz
    obtain ⟨b, h3, h4⟩ := forall₂_right (p := fun t => ∃ b, BlockOk R b ∧ TurnedOk R Note b t) (fun a b h => ⟨a, h⟩) t1' _ h1
    obtain ⟨o1, o2, -⟩ := h4.blocks hR h3
    rcases h2 with rfl | rfl; exacts [o1, o2]
  · exact kids_pairwise hB.order (t1'.imp fun b t h x y w e => by subst e; exact (h.2.blocks hR h.1).2.2)
  · intro z hz
    obtain ⟨x, y, w, h1, h2⟩ := mem_kids hz
    obtain ⟨b, h3, h4⟩ := forall₂_right (p := fun t => ∃ b ∈ B, TurnedOk R Note b t) (fun a b h => ⟨a, h⟩) (forall₂_mem t1) _ h1
    have hs := hB.short b h3
    rcases h4 with ⟨-, q⟩ | ⟨A, q, B', w', e1, e2, e4, -⟩
    · exact absurd q (by simp)
    · obtain ⟨rfl, rfl, rfl⟩ := Turn.split.inj e4
      have e3 := congrArg List.length e1
      rw [List.length_append, List.length_cons] at e3
      have : 2 * (b.reqs.length / 2) + 2 ≤ 2 ^ h := by
        cases h with
        | zero => rw [show (2 : ℕ) ^ (0 + 1) = 2 from rfl] at hs; rw [pow_zero]; omega
        | succ h => rw [pow_succ] at hs ⊢; rw [pow_succ] at hs; omega
      rcases h2 with rfl | rfl <;> dsimp only <;> omega
  · refine le_trans ?_ hB.size
    have key : ∀ {B : List Block} {T : List (Turn Block (List (Way ν)) (Way ν))}, List.Forall₂ (TurnedOk R Note) B T → ((kids T).map fun b => b.reqs.length + 1).sum ≤ (B.map fun b => b.reqs.length + 1).sum := by
      intro B T h
      induction h with
      | nil => exact le_rfl
      | @cons b t B T h _ ih =>
        rcases h with ⟨h1, rfl⟩ | ⟨A, q, B', w, h1, -, rfl, -⟩
        · simp only [kids, List.map_cons, List.sum_cons]; omega
        · have := congrArg List.length h1
          rw [List.length_append, List.length_cons] at this
          simp only [kids, List.map_cons, List.sum_cons]; omega
    exact key t1
  · have q1 : (B.map fun b => (halfT b).cost).sum ≤ 2 * (B.map fun b => b.reqs.length).sum + B.length * (R.g + 4) := by
      refine (List.sum_le_sum fun b hb => (halfT_spec (hB.ok b hb)).2).trans (le_of_eq ?_)
      simp only [add_assoc]
      rw [List.sum_map_add, List.sum_map_mul_left]
      simp only [List.map_const', List.sum_replicate, smul_eq_mul]
    have q2 : B.length * (R.g + 4) ≤ Z * (R.g + 4) := Nat.mul_le_mul_right _ l1
    simp only [Nat.zero_add] at p2
    have q5 : κ₀ * waiting M ≤ κ₀ * Z := Nat.mul_le_mul_left _ (List.countP_le_length.trans (by rw [hM, List.length_map]; exact mids.2.trans l1))
    have q3 : (R.g + 12) * (Z + 1) = Z * (R.g + 4) + 8 * Z + R.g + 12 := by ring
    have q4 := mids.2
    rw [ec, depthC, q3]
    omega

/-! ### The whole search -/

theorem rowT_spec {C : Crew ν} {c PG V : ℕ → ℕ} (hR : R.Good D) {L : List Req} (hC : C.Fine R Note κ κ₀ φ D L.length c PG V) (hc : ∀ k < R.g, c k ≤ D) {d h : ℕ} (hd : R.e - R.d < 2 ^ d) (hh : L.length < 2 ^ h) (hL : R.Reqs L) :
    List.Forall₂ (Req.Ok R Note) L (rowT C R.g d h L).val ∧ (rowT C R.g d h L).cost ≤ (h + 1) * (depthC d κ κ₀ φ D (L.length + 1) R.g PG V + 3 * (L.length + 1) + 3 + (L.length + 1)) + 2 * R.g + 5 := by
  set b₀ : Block := ⟨L, List.replicate (R.g + 1) R.d, List.replicate (R.g + 1) R.e⟩ with hb₀
  have start : Search R (L.length + 1) (h + 1) [b₀] := by
    refine ⟨fun b hb => ?_, List.pairwise_singleton _ _, fun b hb => ?_, by simp [hb₀]⟩
    · obtain rfl := List.mem_singleton.1 hb
      exact ⟨hL.order, hL.mem, fun q hq => hR.under_const (hL.mem q hq).1 (hL.mem q hq).2.2.1, fun q hq => hR.over_const (hL.mem q hq).1 (hL.mem q hq).2.2.2.2⟩
    · obtain rfl := List.mem_singleton.1 hb
      rw [pow_succ]; show 2 * L.length + 2 ≤ _; omega
  have step := fun d' B (_ : B ≠ []) (hB : Search R (L.length + 1) (d' + 1) B) => depth_step hR hC hc le_rfl hd hB
  have ans := batch_ok (fun B hB => Search.zero hB) (fun d' B h1 h2 => (step d' B h1 h2).1) (h + 1) [b₀] start
  have price := batch_mid (fun B hB => Search.zero hB) step (Z := L.length + 1) (fun d' B A hB hA => by
    have h1 := forall₂_sum (f := fun b : Block => b.reqs.length) (g := List.length) (fun b a h => h.length_eq.ge) hA
    exact h1.trans (le_trans (Nat.le_add_right _ _) hB.length.2)) (h + 1) [b₀] start
  have ev : (rowT C R.g d h L).val = (batchT (depthT C R.g d) (fun w b b' => appendL b (w :: b')) (h + 1) [b₀]).val.headD [] := by
    simp only [rowT, val_bind, val_replicateL, hC.ends.1, hC.ends.2]; rfl
  have ec : (rowT C R.g d h L).cost = (R.g + 1 + 1) + ((R.g + 1 + 1) + (batchT (depthT C R.g d) (fun w b b' => appendL b (w :: b')) (h + 1) [b₀]).cost) := by
    simp only [rowT, cost_bind, val_replicateL, cost_replicateL, hC.ends.1, hC.ends.2]; rfl
  constructor
  · rw [ev]
    revert ans
    generalize (batchT (depthT C R.g d) (fun w b b' => appendL b (w :: b')) (h + 1) [b₀]).val = v
    intro ans
    obtain _ | ⟨a, b⟩ := ans
    exact a
  · rw [ec]; omega

end RangeLIS.Curve.Pass
