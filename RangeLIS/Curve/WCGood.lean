import RangeLIS.Curve.WCTerms

/-!
# The capture of one group at one date: `Block.Good`, `Slots`, the price

**Paper:** `lem:opening`.

* `Shot.list`: the list, the depth and the two trees of `captureT`, in terms of `takeAll`.
* `Shot.block_good`: the block that O3 gets.
* `Shot.slots`: which term is which.
* `Shot.price`: the steps of the capture, the weight and the number of its terms.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open DynLIS.CubeOuter (lg Price)

variable {B : ℕ} {N : Num} {K : ℕ} {W : Truth} {I : Place} {M : Meaning} {Y : Depth} {T : TermKit} {L : LogKit} {D t : ℕ} {g : Gen} {C : Term}

/-- **What a `Took` of the group must be.** -/
structure IsTook (W : Truth) (I : Place) (M : Meaning) (T : TermKit) (t : ℕ) (c : Took) : Prop where
  list : c.list.toList = itemsOf W I M T t
  h : c.h = depthOf W.n
  exits : c.exits = (Stab.fillT (depthOf W.n) exitsOf (itemsOf W I M T t) 0 .nil).val
  cuts : c.cuts = (Stab.fillT (depthOf W.n) cutsOf (itemsOf W I M T t) 0 .nil).val

theorem is_took (hL : (L.all t).val = M.G.V (I.loc W t)) : IsTook W I M T t (captureT W.n L T t).val := by
  obtain ⟨a, b, c, d⟩ := capture_val (n := W.n) (L := L) (T := T) (t := t)
  rw [hL] at a c d
  exact ⟨a, b, c, d⟩

variable {c : Took}

theorem IsTook.size (k : IsTook W I M T t c) : (blockT c).N = (itemsOf W I M T t).length := by
  rw [← k.list, Array.length_toList]; rfl

theorem IsTook.slot (k : IsTook W I M T t c) {m : ℕ} (h : m < (blockT c).N) : (itemsOf W I M T t)[m]? = some (slotT c m) := by
  have h' : m < c.list.size := h
  rw [← k.list, Array.getElem?_toList, Array.getElem?_eq_getElem h']
  unfold slotT
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h']; rfl

theorem IsTook.slot_mem (k : IsTook W I M T t c) {m : ℕ} (h : m < (blockT c).N) : slotT c m ∈ itemsOf W I M T t := List.mem_of_getElem? (k.slot h)

theorem IsTook.slot_of (k : IsTook W I M T t c) {m : ℕ} {x : Item} (h : (itemsOf W I M T t)[m]? = some x) : m < (blockT c).N ∧ slotT c m = x := by
  have h1 : m < (blockT c).N := by rw [k.size]; exact (List.getElem?_eq_some_iff.1 h).1
  exact ⟨h1, Option.some.inj ((k.slot h1).symm.trans h)⟩

/-! ### The two trees -/

theorem Shot.layers_le (h : Shot B N K W I M Y T D t) : ∀ g ∈ M.G.V (I.loc W t), ∀ C ∈ g.terms, T.high C = true → (T.stand C).length ≤ K := fun g hg C hC hf => by
  have := (h.high g hg C hC hf).few.1; omega

theorem Shot.ends_ok (h : Shot B N K W I M Y T D t) (hK : 1 ≤ K) (k : IsTook W I M T t c) (hl : M.G.levels ≤ K) {j : ℤ} (h1 : I.d ≤ j) (h2 : j ≤ I.e) :
    ((blockT c).ends j).val.Nodup ∧ (∀ m, m ∈ ((blockT c).ends j).val ↔ m < (blockT c).N ∧ (slotT c m).1.dom.c₁ ≤ j ∧ j ≤ (slotT c m).1.dom.c₂) ∧
      ((blockT c).ends j).val.length ≤ 2 * K ^ 3 ∧ ((blockT c).ends j).cost ≤ 2 * lg W.n + 1 + 2 * K ^ 3 := by
  obtain ⟨d1, d2, -⟩ := depth_spec W.n
  have pw : ((W.n : ℕ) : ℤ) < 2 ^ depthOf W.n := by exact_mod_cast d1
  have hll := h.place.labels
  obtain ⟨a1, a2, a3, a4⟩ := Stab.fill_spec exitsOf (itemsOf W I M T t) (k := depthOf W.n) (y := j) (by omega) (by omega)
  have e : (blockT c).ends j = Stab.askT (depthOf W.n) 0 (Stab.fillT (depthOf W.n) exitsOf (itemsOf W I M T t) 0 .nil).val j := by
    change Stab.askT c.h 0 c.exits j = _; rw [k.h, k.exits]
  rw [← e] at a1 a2 a3 a4
  have b : ((blockT c).ends j).val.length ≤ 2 * K ^ 3 := by
    rw [a3]
    refine (all_count hK (M.G.V (I.loc W t)) h.layers_le fun C => decide (C.dom.c₁ ≤ j ∧ j ≤ C.dom.c₂)).trans ?_
    refine (Nat.mul_le_mul_left _ ((ends_few h.good (I.loc W t) j).trans (Nat.mul_le_mul hl (show K + 1 ≤ 2 * K by omega)))).trans (le_of_eq (by ring))
  refine ⟨a1, fun m => (a2 m).trans ⟨?_, ?_⟩, b, a4.trans (by omega)⟩
  · rintro ⟨x, x1, x2⟩
    obtain ⟨u1, u2⟩ := k.slot_of x1
    rw [u2]; exact ⟨u1, x2⟩
  · rintro ⟨u1, u2⟩; exact ⟨_, k.slot u1, u2⟩

theorem Shot.cuts_ok (h : Shot B N K W I M Y T D t) (hK : 1 ≤ K) (k : IsTook W I M T t c) (hl : M.G.levels ≤ K) {x : ℤ} (h1 : I.d < x) (h2 : x ≤ I.e) :
    ((blockT c).across x).val.Nodup ∧ (∀ m, m ∈ ((blockT c).across x).val ↔ m < (blockT c).N ∧ (slotT c m).1.dom.r₁ < x ∧ x ≤ (slotT c m).1.dom.r₂) ∧
      ((blockT c).across x).val.length ≤ 2 * K ^ 3 ∧ ((blockT c).across x).cost ≤ 2 * lg W.n + 1 + 2 * K ^ 3 := by
  obtain ⟨d1, d2, -⟩ := depth_spec W.n
  have pw : ((W.n : ℕ) : ℤ) < 2 ^ depthOf W.n := by exact_mod_cast d1
  have hll := h.place.labels
  obtain ⟨a1, a2, a3, a4⟩ := Stab.fill_spec cutsOf (itemsOf W I M T t) (k := depthOf W.n) (y := x) (by omega) (by omega)
  have e : (blockT c).across x = Stab.askT (depthOf W.n) 0 (Stab.fillT (depthOf W.n) cutsOf (itemsOf W I M T t) 0 .nil).val x := by
    change Stab.askT c.h 0 c.cuts x = _; rw [k.h, k.cuts]
  rw [← e] at a1 a2 a3 a4
  have b : ((blockT c).across x).val.length ≤ 2 * K ^ 3 := by
    rw [a3]
    refine (all_count hK (M.G.V (I.loc W t)) h.layers_le fun C => decide (C.dom.r₁ + 1 ≤ x ∧ x ≤ C.dom.r₂)).trans ?_
    refine (Nat.mul_le_mul_left _ ((cuts_few h.good (I.loc W t) x).trans (Nat.mul_le_mul hl (show K + 1 ≤ 2 * K by omega)))).trans (le_of_eq (by ring))
  refine ⟨a1, fun m => (a2 m).trans ⟨?_, ?_⟩, b, a4.trans (by omega)⟩
  · rintro ⟨x', x1, x2⟩
    obtain ⟨u1, u2⟩ := k.slot_of x1
    rw [u2]; exact ⟨u1, by unfold cutsOf at x2; dsimp only at x2; omega⟩
  · rintro ⟨u1, u2⟩; exact ⟨_, k.slot u1, by unfold cutsOf; dsimp only; omega⟩

/-- **The block that O3 gets.** -/
theorem Shot.block_good (h : Shot B N K W I M Y T D t) (hK : 1 ≤ K) (k : IsTook W I M T t c) (hl : M.G.levels ≤ K) {P₁ P₂ : Price} (h1 : Low.PlainGood P₁) (h2 : Low.LayerGood P₂) {κ : ℕ}
    (k1 : P₁.unit W.n (K + 1) ≤ κ) (k2 : P₂.unit W.n K ≤ κ) (k3 : 2 * lg W.n + 1 + 2 * K ^ 3 ≤ κ) :
    (blockT c).Good (meansT c) (fun m => candOf (slotT c m).2.2) (I.score W t) I.d I.e κ κ (fun m => sizeOf' (slotT c m).2.2) (2 * W.n) := by
  have it := fun {m : ℕ} (hm : m < (blockT c).N) => h.item_good h1 h2 (k.slot_mem hm) k1 k2
  have sp : ∀ m < (blockT c).N, (slotT c m).1.dom.Proper ∧ I.d ≤ (slotT c m).1.dom.r₁ ∧ (slotT c m).1.dom.c₂ ≤ I.e := fun m hm => by
    obtain ⟨g, hg, hC⟩ := mem_term (k.slot_mem hm); exact h.span hg hC
  refine ⟨fun m hm => (it hm).1, fun m hm => ?_, fun j j1 j2 => ?_, fun x x1 x2 => ?_, fun m hm x j a hc => ?_, fun x j x1 x2 x3 => ?_⟩
  · obtain ⟨-, e1, e2, e3, e4⟩ := it hm
    obtain ⟨⟨⟨p1, p2⟩, p3, p4⟩, p5, p6⟩ := sp m hm
    change (_ ≤ (opsOf _).x₀ ∧ (opsOf _).x₁ ≤ _) ∧ _ ≤ (opsOf _).z₀ ∧ (opsOf _).z₁ ≤ _
    rw [e1, e2, e3, e4]; omega
  · obtain ⟨-, b2, b3, b4⟩ := h.ends_ok hK k hl j1 j2
    refine ⟨fun m => (b2 m).trans (and_congr_right fun hm => ?_), by omega, by omega⟩
    obtain ⟨-, e1, e2, e3, e4⟩ := it hm
    change _ ↔ (opsOf _).z₀ ≤ _ ∧ _ ≤ (opsOf _).z₁
    rw [e3, e4]
  · obtain ⟨b1, b2, b3, b4⟩ := h.cuts_ok hK k hl x1 x2
    refine ⟨b1, fun m => (b2 m).trans (and_congr_right fun hm => ?_), by omega, by omega⟩
    obtain ⟨-, e1, e2, e3, e4⟩ := it hm
    change _ ↔ (opsOf _).x₀ < _ ∧ _ ≤ (opsOf _).x₁
    rw [e1, e2]
  · obtain ⟨-, e1, e2, e3, e4⟩ := it hm
    have := h.item_offer (k.slot_mem hm) hc
    change ((opsOf _).z₀ ≤ _ ∧ _ ≤ (opsOf _).z₁) ∧ _
    rw [e3, e4]; exact this
  · obtain ⟨y, hy, y1, y2⟩ := h.item_cover x1 x2 x3
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hy
    obtain ⟨u1, u2⟩ := k.slot_of hm
    obtain ⟨-, e1, e2, e3, e4⟩ := it u1
    refine ⟨m, u1, ?_, by rw [u2]; exact y2⟩
    change (opsOf _).x₀ ≤ _ ∧ _ ≤ (opsOf _).x₁
    rw [e1, e2, u2]; exact y1

/-! ### Which term is which -/

theorem pick_spec (i γ : ℕ) : ∀ E : List ℕ, (pickT c i γ E).cost ≤ E.length + 1 ∧ ((∃ m ∈ E, (slotT c m).1.name = i ∧ (slotT c m).2.1 = γ) → (pickT c i γ E).val ∈ E ∧ (slotT c (pickT c i γ E).val).1.name = i ∧ (slotT c (pickT c i γ E).val).2.1 = γ)
  | [] => ⟨le_rfl, fun ⟨m, hm, _⟩ => absurd hm List.not_mem_nil⟩
  | m :: E => by
    obtain ⟨a1, a2⟩ := pick_spec i γ E
    simp only [pickT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, List.length_cons]
    split_ifs with q
    · exact ⟨by omega, fun _ => ⟨List.mem_cons_self, q⟩⟩
    · refine ⟨by omega, fun ⟨m', hm, q'⟩ => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact absurd q' q
      · obtain ⟨b1, b2⟩ := a2 ⟨m', hm, q'⟩; exact ⟨List.mem_cons_of_mem _ b1, b2⟩

/-- The seat of an item: its term and its layer. -/
theorem Shot.seat_ok (h : Shot B N K W I M Y T D t) (hK : 1 ≤ K) (k : IsTook W I M T t c) (hl : M.G.levels ≤ K) (hg : g ∈ M.G.V (I.loc W t)) (hC : C ∈ g.terms) {x : Item} (hx : x ∈ itemsOf W I M T t) (e : x.1 = C) :
    ((seatT c C x.2.1).val < (blockT c).N ∧ (seatT c C x.2.1).cost ≤ 2 * lg W.n + 2 + 4 * K ^ 3) ∧ (slotT c (seatT c C x.2.1).val).1 = C ∧ (slotT c (seatT c C x.2.1).val).2.1 = x.2.1 := by
  obtain ⟨⟨⟨p1, p2⟩, p3, p4⟩, p5, p6⟩ := h.span hg hC
  obtain ⟨-, b2, b3, b4⟩ := h.ends_ok hK k hl (j := C.dom.c₁) (by omega) (by omega)
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hx
  obtain ⟨u1, u2⟩ := k.slot_of hm
  obtain ⟨q1, q2⟩ := pick_spec (c := c) C.name x.2.1 ((blockT c).ends C.dom.c₁).val
  obtain ⟨r1, r2, r3⟩ := q2 ⟨m, (b2 m).2 ⟨u1, by rw [u2, e]; exact ⟨le_rfl, p2⟩⟩, by rw [u2, e], by rw [u2]⟩
  have v : (seatT c C x.2.1).val = (pickT c C.name x.2.1 ((blockT c).ends C.dom.c₁).val).val := rfl
  have co : (seatT c C x.2.1).cost = ((blockT c).ends C.dom.c₁).cost + (pickT c C.name x.2.1 ((blockT c).ends C.dom.c₁).val).cost := rfl
  rw [v, co]
  have s1 := ((b2 _).1 r1).1
  obtain ⟨g', hg', hC'⟩ := mem_term (k.slot_mem s1)
  exact ⟨⟨s1, by omega⟩, (h.good.terms _ _ g' hg' g hg _ hC' C hC r2).2, r3⟩

/-- **`Slots`.** -/
theorem Shot.slots (h : Shot B N K W I M Y T D t) (hK : 1 ≤ K) (k : IsTook W I M T t c) (hl : M.G.levels ≤ K) {κ : ℕ} (k1 : K + 1 ≤ κ) (k3 : 2 * lg W.n + 2 + 4 * K ^ 3 ≤ κ) :
    Slots κ W I M Y T (blockT c) (meansT c) (slotT c) (seatT c) t := by
  refine ⟨fun g hg C hC hf => ?_, fun g hg C hC hf γ l hl' hp => ?_, fun m hm => ?_⟩
  · obtain ⟨⟨a1, a2⟩, a3⟩ := h.seat_ok hK k hl hg hC (x := flatItem W.n (depthOf W.n) T t C) (mem_all.2 ⟨g, hg, C, hC, Or.inl ⟨hf, rfl⟩⟩) rfl
    exact ⟨⟨a1, a2.trans k3⟩, a3⟩
  · obtain ⟨⟨a1, a2⟩, a3⟩ := h.seat_ok hK k hl hg hC (x := layerItem T t C γ l) (mem_all.2 ⟨g, hg, C, hC, Or.inr ⟨hf, γ, l, hl', hp, rfl⟩⟩) rfl
    exact ⟨⟨a1, a2.trans k3⟩, a3⟩
  · have hx := k.slot_mem hm
    have tm : (blockT c).term m = opsOf (slotT c m).2.2 := rfl
    have mn : meansT c m = isOf (slotT c m).2.2 := rfl
    rw [tm, mn]
    generalize slotT c m = x at hx
    obtain ⟨g, hg, C, hC, ⟨hf, rfl⟩ | ⟨γ, l, hf, hl', hp, rfl⟩⟩ := item hx
    · obtain ⟨f1, f2⟩ := h.flat_fits hg hC hf
      exact ⟨⟨g, hg, hC⟩, ⟨hf, rfl, rfl, rfl, rfl, rfl⟩, _, f1, ⟨f2.slab, f2.first, f2.drops.move k1 fun _ _ _ => rfl, f2.far⟩, fun s w => Iff.rfl⟩
    · obtain ⟨f1, f2, eA, eC⟩ := h.layer_fits hg hC hf hl' hp
      exact ⟨⟨g, hg, hC⟩, ⟨hf, rfl, rfl, rfl, rfl, rfl⟩, l, hl', rfl, rfl, f1.move (by omega) (fun _ _ _ => rfl) fun _ _ _ => rfl, fun s w =>
        ⟨Low.Layered.Is.move f2 (fun x p q => (eA x p q).symm) fun p j q => (eC p j q).symm, Low.Layered.Is.move f1 eA eC⟩⟩

end RangeLIS.Curve.Ind
