import RangeLIS.Curve.PPass

/-!
# Blocks of requests and one depth of the outer search

**Paper:** `lem:row`.

"Take the middle request of each block … bound the path height at each cut by the path from the last terminal of the solved left neighbour and that from the first terminal of the solved right neighbour."
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open Steps
open RangeLIS.BelowHalf.Store (Splits)

variable {ν : Type} [Inhabited ν] {R : Row} {Note : ℕ → ℤ → ℤ → ν → Prop} {κ φ D : ℕ}

/-! ### The prescribed intervals -/

theorem cutsT_spec (l : ℤ) (J : ℤ × ℤ) : ∀ (g : ℕ) (X Y : List ℤ), X.length = g + 1 → Y.length = g + 1 →
    let r := cutsT l J X Y
    (∀ t < g, r.val.getD t (0, 0) = (max l (X.getD t 0), Y.getD t 0)) ∧ r.val.getD g (0, 0) = J ∧ (∀ t, g < t → r.val.getD t (0, 0) = (0, 0)) ∧ r.cost = g + 1
  | 0, [x], [y], _, _ => by
    refine ⟨fun t ht => absurd ht (Nat.not_lt_zero t), ?_, fun t ht => ?_, ?_⟩
    · simp [cutsT]
    · obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      simp [cutsT]
    · simp [cutsT]
  | g + 1, x :: x' :: X, y :: Y, hX, hY => by
    obtain ⟨h1, h2, h3, h4⟩ := cutsT_spec l J g (x' :: X) Y (by simpa using hX) (by simpa using hY)
    have ev : (cutsT l J (x :: x' :: X) (y :: Y)).val = (max l x, y) :: (cutsT l J (x' :: X) Y).val := by simp [cutsT]
    have ec : (cutsT l J (x :: x' :: X) (y :: Y)).cost = 1 + (cutsT l J (x' :: X) Y).cost := by simp [cutsT]
    refine ⟨fun t ht => ?_, ?_, fun t ht => ?_, ?_⟩
    · rw [ev]
      match t with
      | 0 => rfl
      | t + 1 => exact h1 t (by omega)
    · rw [ev]; exact h2
    · rw [ev]
      match t with
      | t + 1 => exact h3 t (by omega)
    · rw [ec, h4]; omega

/-- A right block. -/
structure BlockOk (R : Row) (b : Block) : Prop where
  order : b.reqs.Pairwise fun p q => p.i ≤ q.i ∧ p.j₁ ≤ q.j₀
  mem : ∀ q ∈ b.reqs, (R.a R.g ≤ q.i ∧ q.i ≤ R.n₁) ∧ q.l = R.l q.i ∧ R.l q.i ≤ q.j₀ ∧ q.j₀ ≤ q.j₁ ∧ q.j₁ ≤ R.e
  low : ∀ q ∈ b.reqs, R.Under q.i q.j₀ b.low
  high : ∀ q ∈ b.reqs, R.Over q.i q.j₁ b.high

def Block.Before (g : ℕ) (b b' : Block) : Prop := (∀ p ∈ b.reqs, ∀ q ∈ b'.reqs, p.i ≤ q.i ∧ p.j₁ ≤ q.j₀) ∧ ∀ t < g, b.high.getD t 0 ≤ b'.low.getD t 0

/-- What `halfT` returns. -/
def HalfOk (g : ℕ) (b : Block) (h : Option (Mid × List Req × List Req)) : Prop :=
  (b.reqs = [] ∧ h = none) ∨ ∃ A q B' c, b.reqs = A ++ q :: B' ∧ A.length = b.reqs.length / 2 ∧ h = some (⟨q.i, q.l, c, none⟩, A, B') ∧
    (∀ t < g, c.getD t (0, 0) = (max q.l (b.low.getD t 0), b.high.getD t 0)) ∧ c.getD g (0, 0) = (q.j₀, q.j₁) ∧ ∀ t, g < t → c.getD t (0, 0) = (0, 0)

theorem halfT_spec {b : Block} (hb : BlockOk R b) : HalfOk R.g b (halfT b).val ∧ (halfT b).cost ≤ 2 * b.reqs.length + R.g + 4 := by
  cases e : b.reqs.drop (b.reqs.length / 2) with
  | nil =>
    have h0 : b.reqs = [] := by
      have := congrArg List.length e
      rw [List.length_drop, List.length_nil] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    have ev : (halfT b).val = none := by simp only [halfT, val_bind, val_lenL, val_dropL, e]; rfl
    have ec : (halfT b).cost ≤ 2 * b.reqs.length + 3 := by simp only [halfT, cost_bind, val_lenL, val_dropL, e, cost_lenL, cost_takeL, cost_dropL, cost_pure]; omega
    exact ⟨Or.inl ⟨h0, ev⟩, by omega⟩
  | cons q B' =>
    have h0 : b.reqs = b.reqs.take (b.reqs.length / 2) ++ q :: B' := by rw [← e, List.take_append_drop]
    have hq : q ∈ b.reqs := by rw [h0]; simp
    obtain ⟨c1, c2, c3, c4⟩ := cutsT_spec q.l (q.j₀, q.j₁) R.g b.low b.high (hb.low q hq).length (hb.high q hq).length
    have ev : (halfT b).val = some (⟨q.i, q.l, (cutsT q.l (q.j₀, q.j₁) b.low b.high).val, none⟩, b.reqs.take (b.reqs.length / 2), B') := by simp only [halfT, val_bind, val_lenL, val_dropL, val_takeL, e]; rfl
    have ec : (halfT b).cost = (b.reqs.length + 1) + ((b.reqs.length / 2 + 1) + ((b.reqs.length / 2 + 1) + (cutsT q.l (q.j₀, q.j₁) b.low b.high).cost)) := by simp only [halfT, cost_bind, val_lenL, val_dropL, val_takeL, e, cost_lenL, cost_takeL, cost_dropL, cost_pure, add_zero]
    refine ⟨Or.inr ⟨_, q, B', _, h0, ?_, ev, c1, c2, c3⟩, by omega⟩
    rw [List.length_take]; omega

theorem somesT_spec {α : Type} : ∀ L : List (Option α), (somesT L).val = L.filterMap id ∧ (somesT L).cost = L.length + 1
  | [] => ⟨rfl, rfl⟩
  | none :: L => by
    obtain ⟨h1, h2⟩ := somesT_spec L
    exact ⟨by simp only [somesT, val_bind, h1]; rfl, by simp only [somesT, cost_bind, cost_tick, h2, List.length_cons]; omega⟩
  | some a :: L => by
    obtain ⟨h1, h2⟩ := somesT_spec L
    exact ⟨by simp only [somesT, val_bind, val_pure, h1]; rfl, by simp only [somesT, cost_bind, cost_tick, cost_pure, h2, List.length_cons]; omega⟩

/-- A middle request is right at the first cut. -/
theorem HalfOk.mid (hR : R.Good D) {b : Block} (hb : BlockOk R b) {x : Mid × List Req × List Req} (h : HalfOk R.g b (some x)) : MidOk R 0 R.g x.1 ∧ ∃ q ∈ b.reqs, x.1.i = q.i ∧ (∀ t < R.g, x.1.at t = (max q.l (b.low.getD t 0), b.high.getD t 0)) ∧ x.1.at R.g = (q.j₀, q.j₁) ∧ ∀ t, R.g < t → x.1.at t = (0, 0) := by
  rcases h with ⟨-, h⟩ | ⟨A, q, B', c, h1, -, h2, h3, h4, h5⟩
  · exact absurd h (by simp)
  · obtain rfl := Option.some.inj h2
    have hq : q ∈ b.reqs := by rw [h1]; simp
    obtain ⟨m1, m2, m3⟩ := hb.mem q hq
    have u := hb.low q hq
    have o := hb.high q hq
    have br := hR.bracket m1 m3 u o
    refine ⟨⟨m1, m2, fun t ht => ?_, fun t ht ha j s j1 j2 hs => ?_, fun P hP => absurd hP (by simp), fun _ k' hk' => absurd hk' (Nat.not_lt_zero _)⟩, q, hq, rfl, h3, h4, h5⟩
    · show R.l q.i ≤ (c.getD t (0, 0)).1 ∧ (c.getD t (0, 0)).1 ≤ (c.getD t (0, 0)).2 ∧ (c.getD t (0, 0)).2 ≤ R.e
      rcases Nat.lt_or_ge t R.g with q' | q'
      · rw [h3 t q', m2]
        exact ⟨le_max_left _ _, max_le (o.range t ht).1 (br t ht), (o.range t ht).2⟩
      · obtain rfl : t = R.g := le_antisymm ht q'
        rw [h4]; exact m3
    · change (c.getD (t + 1) (0, 0)).1 ≤ j at j1
      change j ≤ (c.getD (t + 1) (0, 0)).2 at j2
      show (c.getD t (0, 0)).1 ≤ s ∧ s ≤ (c.getD t (0, 0)).2
      rw [Nat.zero_add] at ha hs
      have key : R.l q.i ≤ j ∧ b.low.getD (t + 1) 0 ≤ j ∧ j ≤ b.high.getD (t + 1) 0 ∧ j ≤ R.e := by
        rcases Nat.lt_or_ge (t + 1) R.g with q' | q'
        · rw [h3 _ q', m2] at j1 j2
          exact ⟨(le_max_left _ _).trans j1, (le_max_right _ _).trans j1, j2, j2.trans (o.range _ ht).2⟩
        · obtain e : t + 1 = R.g := le_antisymm ht q'
          rw [e] at j1 j2 ⊢
          rw [h4] at j1 j2
          exact ⟨m3.1.trans j1, u.top.trans j1, j2.trans o.top, j2.trans m3.2.2⟩
      rw [h3 t ht, m2]
      exact ⟨max_le hs.1.1.1 (u.step t ht ha j s key.1 key.2.1 key.2.2.2 hs), o.step t ht ha j s key.1 key.2.2.1 key.2.2.2 hs⟩

theorem HalfOk.before {b b' : Block} (hb : BlockOk R b) (hb' : BlockOk R b') (h : b.Before R.g b') {x x' : Mid × List Req × List Req} {D : ℕ} (hR : R.Good D) (hx : HalfOk R.g b (some x)) (hx' : HalfOk R.g b' (some x')) : x.1.Before x'.1 := by
  obtain ⟨-, q, h1, h2, h3, h4, h5⟩ := hx.mid hR hb
  obtain ⟨-, q', k1, k2, k3, k4, k5⟩ := hx'.mid hR hb'
  have := h.1 q h1 q' k1
  refine ⟨by rw [h2, k2]; exact this.1, fun t => ?_⟩
  rcases lt_trichotomy t R.g with c | rfl | c
  · rw [h3 t c, k3 t c]; exact (h.2 t c).trans (le_max_right _ _)
  · rw [h4, k4]; exact this.2
  · rw [h5 t c, k5 t c]

/-! ### The turn of a block -/

/-- `blockTurnT`: an empty block is finished, another one is split at its middle request, with a right answer for it. -/
def TurnedOk (R : Row) (Note : ℕ → ℤ → ℤ → ν → Prop) (b : Block) (t : Turn Block (List (Way ν)) (Way ν)) : Prop :=
  (b.reqs = [] ∧ t = .done []) ∨ ∃ A q B' w, b.reqs = A ++ q :: B' ∧ A.length = b.reqs.length / 2 ∧ t = .split ⟨A, b.low, w.low⟩ ⟨B', w.high, b.high⟩ w ∧ WayOk R Note 0 R.g q.i (q.j₀, q.j₁) w

theorem blockTurnT_spec : ∀ (B : List Block) (H : List (Option (Mid × List Req × List Req))) (W : List (Way ν)), List.Forall₂ (HalfOk R.g) B H →
    List.Forall₂ (fun (x : Mid) w => WayOk R Note 0 R.g x.i (x.at R.g) w) ((H.filterMap id).map Prod.fst) W →
    List.Forall₂ (TurnedOk R Note) B (blockTurnT B H W).val ∧ (blockTurnT B H W).cost = B.length + 1
  | [], [], W, _, _ => ⟨.nil, by simp [blockTurnT]⟩
  | b :: B, none :: H, W, .cons h1 h2, hW => by
    obtain ⟨g1, g2⟩ := blockTurnT_spec B H W h2 hW
    simp only [blockTurnT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, g2, List.length_cons]
    refine ⟨.cons ?_ g1, by omega⟩
    rcases h1 with ⟨h, -⟩ | ⟨A, q, B', c, -, -, h, -⟩
    · exact Or.inl ⟨h, rfl⟩
    · exact absurd h (by simp)
  | b :: B, some x :: H, w :: W, .cons h1 h2, .cons w1 w2 => by
    obtain ⟨g1, g2⟩ := blockTurnT_spec B H W h2 w2
    simp only [blockTurnT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, g2, List.length_cons]
    refine ⟨.cons ?_ g1, by omega⟩
    rcases h1 with ⟨-, h⟩ | ⟨A, q, B', c, h1, h1', h, -, h4, -⟩
    · exact absurd h (by simp)
    · obtain rfl := Option.some.inj h
      have w1 : WayOk R Note 0 R.g q.i (c.getD R.g (0, 0)) w := w1
      rw [h4] at w1
      exact Or.inr ⟨A, q, B', w, h1, h1', rfl, w1⟩
  | b :: B, some x :: H, [], _, hW => by simp at hW

/-! ### The halves are right blocks -/

theorem TurnedOk.blocks (hR : R.Good D) {b : Block} (hb : BlockOk R b) {x y : Block} {w : Way ν} (h : TurnedOk R Note b (.split x y w)) :
    BlockOk R x ∧ BlockOk R y ∧ x.Before R.g y ∧ (∀ z : Block, z.Before R.g b → z.Before R.g x ∧ z.Before R.g y) ∧ ∀ z : Block, b.Before R.g z → x.Before R.g z ∧ y.Before R.g z := by
  rcases h with ⟨-, h⟩ | ⟨A, q, B', w', h1, -, h, hw⟩
  · exact absurd h (by simp)
  · obtain ⟨rfl, rfl, rfl⟩ := Turn.split.inj h
    have hq : q ∈ b.reqs := by rw [h1]; simp
    have hA : ∀ p ∈ A, p ∈ b.reqs := fun p hp => by rw [h1]; exact List.mem_append_left _ hp
    have hB : ∀ p ∈ B', p ∈ b.reqs := fun p hp => by rw [h1]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)
    obtain ⟨m1, m2, m3⟩ := hb.mem q hq
    have ord := hb.order
    rw [h1, List.pairwise_append, List.pairwise_cons] at ord
    obtain ⟨o1, ⟨o2, o3⟩, o4⟩ := ord
    have pl : R.IsPath q.i q.j₀ w.low := isPath_iff.2 hw.low
    have ph : R.IsPath q.i q.j₁ w.high := isPath_iff.2 hw.high
    have r0 : R.l q.i ≤ q.j₀ ∧ q.j₀ ≤ R.e := ⟨m3.1, m3.2.1.trans m3.2.2⟩
    have r1 : R.l q.i ≤ q.j₁ ∧ q.j₁ ≤ R.e := ⟨m3.1.trans m3.2.1, m3.2.2⟩
    have mid : ∀ t ≤ R.g, w.low.getD t 0 ≤ w.high.getD t 0 := hR.path_mono (by omega) m1.1 le_rfl m1.2 hw.low hw.high r0 r1 m3.2.1
    have lo := (hb.low q hq).le pl r0
    have hi := (hb.high q hq).ge ph r1
    refine ⟨⟨o1, fun p hp => hb.mem p (hA p hp), fun p hp => hb.low p (hA p hp), fun p hp => ?_⟩, ⟨o3, fun p hp => hb.mem p (hB p hp), fun p hp => ?_, fun p hp => hb.high p (hB p hp)⟩, ⟨fun p hp s hs => o4 p hp s (List.mem_cons_of_mem _ hs), fun t ht => mid t ht.le⟩,
      fun z hz => ⟨⟨fun p hp s hs => hz.1 p hp s (hA s hs), hz.2⟩, fun p hp s hs => hz.1 p hp s (hB s hs), fun t ht => (hz.2 t ht).trans ((lo t ht.le).trans (mid t ht.le))⟩,
      fun z hz => ⟨⟨fun p hp s hs => hz.1 p (hA p hp) s hs, fun t ht => ((mid t ht.le).trans (hi t ht.le)).trans (hz.2 t ht)⟩, fun p hp s hs => hz.1 p (hB p hp) s hs, hz.2⟩⟩
    · have := o4 p hp q List.mem_cons_self
      exact hR.over_path (hb.mem p (hA p hp)).1.1 this.1 m1.2 pl r0 this.2
    · have := o2 p hp
      exact hR.under_path m1.1 this.1 (hb.mem p (hB p hp)).1.2 ph r1 this.2

end RangeLIS.Curve.Pass
