import RangeLIS.Curve.TCellLegs

/-!
# T3: the raw screen of a high cell from either endpoint of its life

**Paper:** `lem:endpoints`.

**`cell_good`**: "A comparison from that endpoint to any date `s` in its life has a raw screen of price (10) with `≲ k` flags."  The endpoint is `T false`; nothing says that it is the earlier date.
**`two_good`**: "and an ordered point operation at the same price giving values and first contacts on all attaining layers", at both dates.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open DynLIS.CubeOuter (Price lg)

variable {E : List Leg} {x₀ x₁ z₀ z₁ : ℤ} {T : Bool → Mat} {g κ n : ℕ}

/-- Coverage gives one contact. -/
theorem HighCell.hit (h : HighCell E x₀ x₁ z₀ z₁ T g κ n) (d : Bool) {x j : ℤ} (hx : InCell x₀ x₁ z₀ z₁ x j) : ∃ l ∈ E, ∃ p, (l.on d).Hit (T d) x j p := by
  by_contra hc
  have h1 := h.cover d x j hx.1.1 hx.1.2 hx.2.1 hx.2.2
  have h2 : ∀ γ : Fin E.length, ¬ ∃ p, ((E.get γ).on d).Hit (T d) x j p := fun γ hγ => hc ⟨_, List.get_mem E γ, hγ⟩
  have h3 : Nat.card {γ : Fin E.length // ¬ ∃ p, ((E.get γ).on d).Hit (T d) x j p} = E.length := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv h2), Nat.card_eq_fintype_card, Fintype.card_fin]
  have := h.some
  rw [h3] at h1; omega

theorem loads_still : ∀ E : List Leg, loads (E.map fun l => l.on false) = 0
  | [] => rfl
  | l :: E => by
    have := loads_still E
    unfold loads at *
    rw [List.map_cons, List.map_cons, List.sum_cons, this]; rfl

/-- **Values and first contacts at both dates** on an ordered list of pairs. -/
theorem two_good (h : HighCell E x₀ x₁ z₀ z₁ T g κ n) {L : List (ℤ × ℤ)} (hL : ∀ q ∈ L, InCell x₀ x₁ z₀ z₁ q.1 q.2) (ho : OrderedPts L) (hn : L.length ≤ n) : let r := twoT (E.map Prod.fst) L
    List.Forall₂ (fun q (r : Two) => (r.1.1 = T false q.1 q.2 ∧ List.Forall₂ (fun l o => Contact (l.on false) (T false) q.1 q.2 o) E r.1.2) ∧ r.2.1 = T true q.1 q.2 ∧ List.Forall₂ (fun l o => Contact (l.on true) (T true) q.1 q.2 o) E r.2.2) L r.val ∧
      r.cost ≤ 670 * ((κ + 1) * lg n * lg n * ((L.length + 1) * (E.length + 1) + loads E)) := by
  have hin : ∀ q ∈ L, x₀ ≤ q.1 ∧ q.1 ≤ x₁ ∧ z₀ ≤ q.2 ∧ q.2 ≤ z₁ := fun q hq => ⟨(hL q hq).1.1, (hL q hq).1.2, (hL q hq).2⟩
  obtain ⟨a1, a2⟩ := layers_good (T := T false) hin ho hn (E := E.map fun l => l.on false) (fun l hl => by
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl; exact h.on_good hl' false) (fun q hq => by
      obtain ⟨l, hl, p, hp⟩ := h.hit false (hL q hq)
      exact ⟨h.pos false _ _ (hin q hq).1 (hin q hq).2.1 (hin q hq).2.2.1 (hin q hq).2.2.2, Or.inr ⟨_, List.mem_map_of_mem hl, p, hp⟩⟩)
  obtain ⟨b1, b2⟩ := layers_good (T := T true) hin ho hn (E := E) (fun l hl => h.layer l hl) (fun q hq => by
      obtain ⟨l, hl, p, hp⟩ := h.hit true (hL q hq)
      exact ⟨h.pos true _ _ (hin q hq).1 (hin q hq).2.1 (hin q hq).2.2.1 (hin q hq).2.2.2, Or.inr ⟨l, hl, p, hp⟩⟩)
  have e : (E.map fun l => l.on false).map Prod.fst = (E.map Prod.fst).map EndLayer.still := by rw [List.map_map, List.map_map]; rfl
  rw [e] at a1 a2
  rw [loads_still, List.length_map] at a2
  obtain ⟨p1, p2⟩ := pairT_spec a1 b1
  intro r
  have hv : r.val = (pairT (layersT ((E.map Prod.fst).map EndLayer.still) L).val (layersT (E.map Prod.fst) L).val).val := by simp only [r, twoT, val_bind, val_mapL]
  have hc : r.cost = (E.length + 1) + (layersT ((E.map Prod.fst).map EndLayer.still) L).cost + (layersT (E.map Prod.fst) L).cost + (L.length + 1) := by
    simp only [r, twoT, cost_bind, val_mapL, cost_mapL, p2, List.length_map]; ring
  rw [hv, hc]
  refine ⟨p1.imp fun q r k => ⟨⟨k.1.1, List.forall₂_map_left_iff.1 k.1.2⟩, k.2⟩, ?_⟩
  · have hz := lg_one_le n
    set V := (κ + 1) * lg n * lg n with hV
    have b0 : 1 ≤ V := by
      have : (κ + 1) * 1 * 1 ≤ (κ + 1) * lg n * lg n := Nat.mul_le_mul (Nat.mul_le_mul_left _ hz) hz
      omega
    set W := (L.length + 1) * (E.length + 1) with hW
    have w1 : L.length + 1 + E.length ≤ W := by rw [hW]; nlinarith
    have w2 := Nat.mul_le_mul_right W b0
    have w3 : V * (W + 2 * loads E) = V * W + 2 * (V * loads E) := by ring
    have w4 : V * (W + loads E) = V * W + V * loads E := by ring
    have w5 : V * (W + 2 * 0) = V * W := by ring
    rw [w3] at b2; rw [w5] at a2; rw [w4]
    omega

theorem redsOf_le : ∀ E : List Leg, redsOf E ≤ loads E
  | [] => le_rfl
  | l :: E => by
    have := redsOf_le E
    unfold redsOf loads at *
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]; omega

/-- The marked places have another mark, or their boxes form a sublist of bad ones. -/
theorem marked_le {α β : Type} {Bad : α → Prop} {bad low : β → Bool} : ∀ {L : List α} {M : List β}, List.Forall₂ (fun a b => bad b = true → low b = true ∨ Bad a) L M →
    ∃ L' : List α, L'.Sublist L ∧ (∀ a ∈ L', Bad a) ∧ M.countP bad ≤ M.countP low + L'.length
  | _, _, .nil => ⟨[], List.Sublist.refl _, by simp, by simp⟩
  | _, _, .cons (a := a) (b := b) h hs => by
    obtain ⟨L', h1, h2, h3⟩ := marked_le hs
    by_cases hb : bad b = true
    · rcases h hb with hl | ha
      · exact ⟨L', h1.cons _, h2, by rw [List.countP_cons_of_pos hb, List.countP_cons_of_pos hl]; omega⟩
      · refine ⟨a :: L', h1.cons₂ _, fun c hc => ?_, ?_⟩
        · rcases List.mem_cons.1 hc with rfl | hc
          exacts [ha, h2 c hc]
        · rw [List.countP_cons_of_pos hb, List.countP_cons, List.length_cons]; omega
    · exact ⟨L', h1.cons _, h2, by rw [List.countP_cons_of_neg hb, List.countP_cons]; omega⟩

theorem pairT_count {α β : Type} (p : α → Bool) : ∀ (A : List α) (B : List β), (pairT A B).val.countP (fun z => p z.1) ≤ A.countP p
  | [], _ => by simp [pairT]
  | _ :: _, [] => by simp [pairT]
  | a :: A, b :: B => by
    have := pairT_count p A B
    simp only [pairT, val_bind, val_pure, List.countP_cons]; omega

/-- "Genuinely nonconstant boxes number at most `2k`": a box that passes the tests (6) and is flagged has corners with different changes. -/
theorem verdict_few (h : HighCell E x₀ x₁ z₀ z₁ T g κ n) {BS : List Box} (hb : ∀ b ∈ BS, b.In (full x₀ x₁ z₀ z₁)) (ho : Ordered BS) {Z : List (Bool × (Two × Two) × Two × Two)} {P : Box → Prop} {N : ℕ}
    (one : List.Forall₂ (fun (b : Box) (z : Bool × (Two × Two) × Two × Two) => (z.1 = true → P b) ∧ ∀ e e', T true (b.row e) (b.col e') - T false (b.row e) (b.col e') =
      (match e, e' with | false, false => z.2.1.1.gain | true, true => z.2.1.2.gain | false, true => z.2.2.1.gain | true, false => z.2.2.2.gain)) BS Z)
    (hN : Z.countP (fun z => !z.1) ≤ N) : (Z.map fun z : Bool × (Two × Two) × Two × Two => ruling z.1 z.2.1.1.gain z.2.1.2.gain z.2.2.1.gain z.2.2.2.gain).countP Option.isNone ≤ N + g := by
  rw [List.countP_map]
  obtain ⟨L', s1, s2, s3⟩ := marked_le (Bad := fun b => b ∈ BS ∧ ¬ Flat (fun x j => T true x j - T false x j) b)
    (bad := Option.isNone ∘ fun z : Bool × (Two × Two) × Two × Two => ruling z.1 z.2.1.1.gain z.2.1.2.gain z.2.2.1.gain z.2.2.2.gain) (low := fun z => !z.1) ((forall₂_left one).imp fun b z hz hbad => by
      obtain ⟨hbs, _, h2⟩ := hz
      by_cases ht : z.1 = true
      · refine Or.inr ⟨hbs, fun ⟨c, hc⟩ => ?_⟩
        have hbi := (hb b hbs).1
        have cor : ∀ e e', T true (b.row e) (b.col e') - T false (b.row e) (b.col e') = c := fun e e' => hc _ _ (by unfold Box.Has Box.row Box.col; cases e <;> cases e' <;> simp <;> omega)
        have c1 := (h2 false false).symm.trans (cor false false)
        have c2 := (h2 true true).symm.trans (cor true true)
        have c3 := (h2 false true).symm.trans (cor false true)
        have c4 := (h2 true false).symm.trans (cor true false)
        dsimp only at c1 c2 c3 c4
        rw [Function.comp, ruling, c1, c2, c3, c4, if_pos ⟨ht, rfl, rfl, rfl⟩] at hbad
        cases hbad
      · left; simpa using ht)
  have := h.few L' (fun b hb' => ⟨hb b (s2 b hb').1, (s2 b hb').2⟩) (ho.sublist s1)
  omega

/-- **T3, the raw screen from an endpoint of the life.**  Every constant is right on the whole box; at most `4 Σ_γ φ_γ + g` boxes are flagged; the price is `(κ + 1) log²` for each box and layer, and once for the prices of the leg screens. -/
theorem cell_good (h : HighCell E x₀ x₁ z₀ z₁ T g κ n) {BS : List Box} (hb : ∀ b ∈ BS, b.In (full x₀ x₁ z₀ z₁)) (ho : Ordered BS) (hn : BS.length ≤ n) : let r := cellT (E.map Prod.fst) BS
    List.Forall₂ (fun b o => ∀ c ∈ o, ∀ x j, b.Has x j → T true x j - T false x j = c) BS r.val ∧ r.val.countP Option.isNone ≤ 4 * redsOf E + g ∧
      r.cost ≤ 2800 * ((κ + 1) * lg n * lg n * ((BS.length + 1) * (E.length + 1) + loads E)) := by
  classical
  have hB : ∀ b ∈ BS, Cellular x₀ x₁ z₀ z₁ b := fun b hbs => by
    obtain ⟨h1, h2⟩ := hb b hbs
    refine ⟨h1, fun e e' => ?_⟩
    have := h2 (b.row e) (b.col e') (by unfold Box.Has Box.row Box.col; cases e <;> cases e' <;> simp <;> omega)
    unfold full Shape.Feas Shape.Row at this; dsimp only at this; unfold InCell; omega
  have pt : ∀ e e', (∀ q ∈ BS.map (fun b : Box => (b.row e, b.col e')), InCell x₀ x₁ z₀ z₁ q.1 q.2) ∧ OrderedPts (BS.map fun b : Box => (b.row e, b.col e')) := fun e e' => by
    refine ⟨fun q hq => ?_, List.pairwise_map.2 (ho.imp_of_mem fun {b b'} m m' h => ?_)⟩
    · obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hq; exact (hB b hb').2 e e'
    · have h1 := (hB b m).1; have h2 := (hB b' m').1
      unfold Box.row Box.col; dsimp only
      cases e <;> cases e' <;> simp <;> omega
  have tw := fun e e' => two_good h (pt e e').1 (pt e e').2 (by rw [List.length_map]; exact hn)
  obtain ⟨p1, p2⟩ := tw false false
  obtain ⟨q1, q2⟩ := tw true true
  obtain ⟨u1, u2⟩ := tw false true
  obtain ⟨v1, v2⟩ := tw true false
  rw [forall₂_map_same] at p1 q1 u1 v1
  rw [List.length_map] at p2 q2 u2 v2
  obtain ⟨a1, a2⟩ := pairT_spec p1 q1
  obtain ⟨b1, b2⟩ := pairT_spec u1 v1
  obtain ⟨c1, c2⟩ := pairT_spec a1 b1
  obtain ⟨d1, d2⟩ := pairT_spec (show List.Forall₂ (fun b b' : Box => b' = b) BS BS from List.forall₂_same.2 fun _ _ => rfl) a1
  set PQ := (pairT (twoT (E.map Prod.fst) (BS.map fun b : Box => (b.row false, b.col false))).val (twoT (E.map Prod.fst) (BS.map fun b : Box => (b.row true, b.col true))).val) with hPQ
  set UV := (pairT (twoT (E.map Prod.fst) (BS.map fun b : Box => (b.row false, b.col true))).val (twoT (E.map Prod.fst) (BS.map fun b : Box => (b.row true, b.col false))).val) with hUV
  set K := (pairT BS PQ.val).val.map (fun x : Box × Two × Two => (⟨x.1, x.2.1.1.2, x.2.1.2.2, x.2.2.1.2, x.2.2.2.2⟩ : Probe)) with hK
  have k1 : List.Forall₂ (ProbeOk T E) BS K := by
    rw [hK, List.forall₂_map_right_iff]
    exact d1.imp fun b x hx => ⟨hx.1, hx.2.1.1.2, hx.2.1.2.2, hx.2.2.1.2, hx.2.2.2.2⟩
  have k0 : List.Forall₂ (fun (_ : Box) t => t = true → True) BS (BS.map fun _ => true) := by rw [List.forall₂_map_right_iff]; exact List.forall₂_same.2 fun _ _ _ => trivial
  obtain ⟨l1, l2, l3⟩ := legsT_spec hB ho E (fun l hl d => h.on_good hl d) k1 k0
  obtain ⟨z1, z2⟩ := pairT_spec l1 c1
  set ok := legsT (E.map Prod.fst) K (BS.map fun _ => true) with hok
  have hv : (cellT (E.map Prod.fst) BS).val = (pairT ok.val (pairT PQ.val UV.val).val).val.map (fun z : Bool × (Two × Two) × Two × Two => ruling z.1 z.2.1.1.gain z.2.1.2.gain z.2.2.1.gain z.2.2.2.gain) := by
    simp only [cellT, val_bind, val_mapL]; rfl
  have hc : (cellT (E.map Prod.fst) BS).cost = 4 * (BS.length + 1) + (twoT (E.map Prod.fst) (BS.map fun b : Box => (b.row false, b.col false))).cost + (twoT (E.map Prod.fst) (BS.map fun b : Box => (b.row true, b.col true))).cost +
      (twoT (E.map Prod.fst) (BS.map fun b : Box => (b.row false, b.col true))).cost + (twoT (E.map Prod.fst) (BS.map fun b : Box => (b.row true, b.col false))).cost + PQ.cost + UV.cost + (pairT PQ.val UV.val).cost +
      (pairT BS PQ.val).cost + ((pairT BS PQ.val).val.length + 1) + (BS.length + 1) + ok.cost + (pairT ok.val (pairT PQ.val UV.val).val).cost + ((pairT ok.val (pairT PQ.val UV.val).val).val.length + 1) := by
    have e1 : (fun b : Box => (b.row false, b.col false)) = fun b : Box => (b.r₁, b.c₁) := rfl
    have e2 : (fun b : Box => (b.row true, b.col true)) = fun b : Box => (b.r₂, b.c₂) := rfl
    have e3 : (fun b : Box => (b.row false, b.col true)) = fun b : Box => (b.r₁, b.c₂) := rfl
    have e4 : (fun b : Box => (b.row true, b.col false)) = fun b : Box => (b.r₂, b.c₁) := rfl
    rw [hok, hK, hPQ, hUV, e1, e2, e3, e4]
    simp only [cellT, cost_bind, val_mapL, cost_mapL]; ring
  intro r
  have hvr : r.val = _ := hv
  have hcr : r.cost = _ := hc
  -- what one answer says
  have one : List.Forall₂ (fun (b : Box) (z : Bool × (Two × Two) × Two × Two) => (z.1 = true → ∀ l ∈ E, l.Passed T b) ∧ ∀ e e', T true (b.row e) (b.col e') - T false (b.row e) (b.col e') =
      (match e, e' with | false, false => z.2.1.1.gain | true, true => z.2.1.2.gain | false, true => z.2.2.1.gain | true, false => z.2.2.2.gain)) BS (pairT ok.val (pairT PQ.val UV.val).val).val := by
    refine z1.imp fun b z hz => ⟨fun ht => (hz.1 ht).2, fun e e' => ?_⟩
    obtain ⟨_, ⟨h1, h2⟩, h3, h4⟩ := hz
    unfold Two.gain
    cases e <;> cases e' <;> dsimp only
    · rw [h1.1.1, h1.2.1]
    · rw [h3.1.1, h3.2.1]
    · rw [h4.1.1, h4.2.1]
    · rw [h2.1.1, h2.2.1]
  refine ⟨?_, ?_, ?_⟩
  · rw [hvr, List.forall₂_map_right_iff]
    refine (forall₂_left one).imp fun b z hz c hc' => ?_
    obtain ⟨hbs, h1, h2⟩ := hz
    unfold ruling at hc'
    split_ifs at hc' with hcond
    · rw [Option.mem_def, Option.some.injEq] at hc'
      refine box_right h (hb b hbs) (h1 hcond.1) fun e e' => ?_
      rw [h2 e e']
      cases e <;> cases e' <;> dsimp only <;> omega
    · simp at hc'
  · rw [hvr]
    exact verdict_few h hb ho one ((pairT_count (fun t => !t) _ _).trans (l2.trans (le_of_eq (by rw [List.countP_map, List.countP_eq_zero.2 fun b _ => by simp, zero_add]))))
  · rw [hcr]
    have n1 : (pairT BS PQ.val).val.length = BS.length := d1.length_eq.symm
    have n2 : (pairT ok.val (pairT PQ.val UV.val).val).val.length = BS.length := z1.length_eq.symm
    rw [a2, b2, c2, d2, z2, n1, n2]
    have hz := lg_one_le n
    set V := (κ + 1) * lg n * lg n with hV
    have b0 : (κ + 1) * 1 ≤ V := by
      have : (κ + 1) * 1 * 1 ≤ (κ + 1) * lg n * lg n := Nat.mul_le_mul (Nat.mul_le_mul_left _ hz) hz
      omega
    set W := (BS.length + 1) * (E.length + 1) with hW
    have w0 : W = (BS.length + 1) * E.length + (BS.length + 1) := by rw [hW]; ring
    have w1 : (4 * κ + 17) * ((BS.length + 1) * E.length) ≤ 17 * (V * W) := by
      have : (4 * κ + 17) * ((BS.length + 1) * E.length) ≤ (17 * V) * W := Nat.mul_le_mul (by omega) (by omega)
      calc _ ≤ _ := this
        _ = _ := by ring
    have w2 := Nat.mul_le_mul_right W (show 1 ≤ V by omega)
    have w3 := Nat.mul_le_mul_right (loads E) (show 1 ≤ V by omega)
    have w4 : V * (W + loads E) = V * W + V * loads E := by ring
    rw [w4] at p2 q2 u2 v2 ⊢
    omega

end RangeLIS.Curve
