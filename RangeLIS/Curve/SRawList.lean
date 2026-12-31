import RangeLIS.Curve.SRawWords
import RangeLIS.Curve.SBis
import RangeLIS.Curve.SProg

/-!
# S4, one raw factor: ranges of an ordered list, screen calls, joined lists

**Paper:** `lem:flags`, `lem:term-tests`.

* `near_spec`: "Find the sublist meeting the cell … by two bisections per axis": the program reads exactly the places that meet the term (`nearL`), for `log b` and their number.
* `straddle_axes`: at most four of them are not contained.
* `askT_spec`: one call of a screen; `gather_*`: the results of many terms.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps

variable {α β ι : Type}

/-! ### Numbered places -/

/-- The members with their numbers. -/
def enumL (L : List α) : List (ℕ × α) := L.zipIdx.map fun x => (x.2, x.1)

theorem mem_enum {L : List α} {x : ℕ × α} : x ∈ enumL L ↔ L[x.1]? = some x.2 := by
  obtain ⟨i, a⟩ := x
  simp only [enumL, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨b, k⟩, h, rfl, rfl⟩; exact List.mk_mem_zipIdx_iff_getElem?.1 h
  · intro h; exact ⟨(a, i), List.mk_mem_zipIdx_iff_getElem?.2 h, rfl, rfl⟩

theorem enum_get {L : List α} {i : ℕ} (h : i < L.length) : (i, L[i]) ∈ enumL L := mem_enum.2 (List.getElem?_eq_getElem h)

theorem enum_of {L : List α} {x : ℕ × α} (h : x ∈ enumL L) : x.2 ∈ L := List.mem_of_getElem? (mem_enum.1 h)

theorem enum_snd (L : List α) : (enumL L).map Prod.snd = L := by
  rw [enumL, List.map_map]; exact List.zipIdx_map_fst 0 L

theorem enum_sorted (L : List α) : (enumL L).Pairwise fun x y => x.1 < y.1 := by
  have h : ((enumL L).map Prod.fst).Pairwise (· < ·) := by
    rw [enumL, List.map_map]
    have : (Prod.fst ∘ fun x : α × ℕ => (x.2, x.1)) = Prod.snd := rfl
    rw [this, List.zipIdx_map_snd]; exact List.pairwise_lt_range'
  exact List.pairwise_map.1 h

theorem enum_pair {L : List α} {R : α → α → Prop} (h : L.Pairwise R) : (enumL L).Pairwise fun x y => R x.2 y.2 := by
  rw [← enum_snd L] at h; exact List.pairwise_map.1 h

theorem enum_count (L : List α) (q : α → Bool) : ((enumL L).filter fun x => q x.2).length = L.countP q := by
  conv_rhs => rw [← enum_snd L, List.countP_map, List.countP_eq_length_filter]
  rfl

theorem sorted_ext : ∀ {A B : List (ℕ × α)}, A.Pairwise (fun x y => x.1 < y.1) → B.Pairwise (fun x y => x.1 < y.1) → (∀ x, x ∈ A ↔ x ∈ B) → A = B
  | [], [], _, _, _ => rfl
  | [], b :: B, _, _, h => absurd ((h b).2 List.mem_cons_self) List.not_mem_nil
  | a :: A, [], _, _, h => absurd ((h a).1 List.mem_cons_self) List.not_mem_nil
  | a :: A, b :: B, hA, hB, h => by
    rw [List.pairwise_cons] at hA hB
    have e : a = b := by
      rcases List.mem_cons.1 ((h a).1 List.mem_cons_self) with e | e
      · exact e
      rcases List.mem_cons.1 ((h b).2 List.mem_cons_self) with e' | e'
      · exact e'.symm
      · have := hA.1 b e'; have := hB.1 a e; omega
    subst e
    refine congrArg _ (sorted_ext hA.2 hB.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
    · rcases List.mem_cons.1 ((h x).1 (List.mem_cons_of_mem _ hx)) with e | e
      · have := hA.1 x hx; rw [e] at this; exact absurd this (lt_irrefl _)
      · exact e
    · rcases List.mem_cons.1 ((h x).2 (List.mem_cons_of_mem _ hx)) with e | e
      · have := hB.1 x hx; rw [e] at this; exact absurd this (lt_irrefl _)
      · exact e

/-- A range of places that is given by a condition. -/
theorem seg_filter {L : List α} (q : α → Bool) {lo hi : ℕ} (h : ∀ (i : ℕ) (hi' : i < L.length), q L[i] = true ↔ lo ≤ i ∧ i < hi) (hl : lo ≤ L.length) (hh : hi ≤ L.length) :
    (segT L.toArray lo (hi - lo)).val = ((enumL L).filter fun x => q x.2) ∧ (segT L.toArray lo (hi - lo)).cost ≤ ((enumL L).filter fun x => q x.2).length + 1 := by
  obtain ⟨a, b⟩ := segT_spec L (hi - lo) lo (by omega)
  have e : (segT L.toArray lo (hi - lo)).val = ((enumL L).filter fun x => q x.2) := by
    rw [a]
    refine sorted_ext ?_ ((enum_sorted L).filter _) fun x => ?_
    · rw [List.pairwise_pmap]
      exact (List.pairwise_lt_range' (s := lo) (n := hi - lo) (step := 1)).imp fun h _ _ => h
    · rw [List.mem_pmap, List.mem_filter, mem_enum]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have := List.mem_range'_1.1 hk
        exact ⟨List.getElem?_eq_getElem (by omega), (h k (by omega)).2 (by omega)⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h1
        have := (h x.1 h3).1 (h4 ▸ h2)
        exact ⟨x.1, List.mem_range'_1.2 (by omega), by rw [h4]⟩
  refine ⟨e, b.trans ?_⟩
  rw [← e, a, List.length_pmap, List.length_range']

/-! ### The places that meet a rectangle -/

/-- The box meets `z` in both coordinates. -/
def meets (b z : Box) : Bool := decide ((z.r₁ ≤ b.r₂ ∧ z.c₁ ≤ b.c₂) ∧ b.r₁ ≤ z.r₂ ∧ b.c₁ ≤ z.c₂)

/-- The places whose box at the date `d` meets `z`. -/
def nearL (L : List (Case (Notes ι))) (d : Bool) (z : Box) : List (ℕ × Case (Notes ι)) := (enumL L).filter fun x => meets (x.2.box d) z

/-- All boxes of the list are not empty. -/
def Whole (L : List (Case (Notes ι))) : Prop := ∀ x ∈ L, ∀ d, (x.box d).r₁ ≤ (x.box d).r₂ ∧ (x.box d).c₁ ≤ (x.box d).c₂

theorem near_spec {L : List (Case (Notes ι))} (w : Whole L) (o : L.Pairwise Case.Before) (d : Bool) (z : Box) :
    let r := rangeT L.toArray d z
    (segT L.toArray r.val.1 (r.val.2 - r.val.1)).val = nearL L d z ∧ r.cost + (segT L.toArray r.val.1 (r.val.2 - r.val.1)).cost ≤ 8 * (Nat.log 2 (L.length + 1) + 2) + (nearL L d z).length + 1 := by
  have o' : L.Pairwise fun a b => ((a.box d).r₂ ≤ (b.box d).r₁ ∧ (a.box d).c₂ ≤ (b.box d).c₁) ∧ ((a.box d).r₁ ≤ (a.box d).r₂ ∧ (a.box d).c₁ ≤ (a.box d).c₂) ∧ (b.box d).r₁ ≤ (b.box d).r₂ ∧ (b.box d).c₁ ≤ (b.box d).c₂ :=
    o.imp_of_mem fun ha hb h => ⟨h d, w _ ha d, w _ hb d⟩
  have A := firstA_spec (L := L) (p := fun x => decide (z.r₁ ≤ (x.box d).r₂)) (o'.imp fun h g => by simp only [decide_eq_true_eq] at g ⊢; omega)
  have B := firstA_spec (L := L) (p := fun x => decide (z.c₁ ≤ (x.box d).c₂)) (o'.imp fun h g => by simp only [decide_eq_true_eq] at g ⊢; omega)
  have C := firstA_spec (L := L) (p := fun x => decide (z.r₂ < (x.box d).r₁)) (o'.imp fun h g => by simp only [decide_eq_true_eq] at g ⊢; omega)
  have D := firstA_spec (L := L) (p := fun x => decide (z.c₂ < (x.box d).c₁)) (o'.imp fun h g => by simp only [decide_eq_true_eq] at g ⊢; omega)
  simp only [rangeT, val_bind, val_pure, cost_bind, cost_pure]
  generalize firstA L.toArray (fun x => decide (z.r₁ ≤ (x.box d).r₂)) = a at A ⊢
  generalize firstA L.toArray (fun x => decide (z.c₁ ≤ (x.box d).c₂)) = b at B ⊢
  generalize firstA L.toArray (fun x => decide (z.r₂ < (x.box d).r₁)) = u at C ⊢
  generalize firstA L.toArray (fun x => decide (z.c₂ < (x.box d).c₁)) = v at D ⊢
  obtain ⟨a1, a2, a3⟩ := A; obtain ⟨b1, b2, b3⟩ := B; obtain ⟨c1, c2, c3⟩ := C; obtain ⟨d1, d2, d3⟩ := D
  obtain ⟨s1, s2⟩ := seg_filter (L := L) (fun x => meets (x.box d) z) (lo := max a.val b.val) (hi := min u.val v.val) (fun i hi => by
    have e1 := a2 i hi; have e2 := b2 i hi; have e3 := c2 i hi; have e4 := d2 i hi
    simp only [decide_eq_true_eq] at e1 e2 e3 e4
    simp only [meets, decide_eq_true_eq]
    omega) (by omega) (by omega)
  exact ⟨s1, by unfold nearL; omega⟩

/-- "Contained" is one kind of "meeting". -/
theorem within_meets {b z : Box} (h : b.r₁ ≤ b.r₂ ∧ b.c₁ ≤ b.c₂) (g : within b z = true) : meets b z = true := by
  simp only [within, meets, decide_eq_true_eq] at g ⊢; omega

/-- "Each such boundary is straddled by at most one box", by the coordinates only. -/
theorem straddle_axes {L : List (Case (Notes ι))} (o : L.Pairwise Case.Before) (d : Bool) (z : Box) : L.countP (fun x => meets (x.box d) z && !within (x.box d) z) ≤ 4 := by
  have hB : ∀ i i' : Fin L.length, i < i' → ((L.get i).box d).r₂ ≤ ((L.get i').box d).r₁ ∧ ((L.get i).box d).c₂ ≤ ((L.get i').box d).c₁ := fun i i' h => List.pairwise_iff_getElem.1 o i i' i.2 i'.2 h d
  have p1 := places_one (P := fun i : Fin L.length => ((L.get i).box d).r₁ < z.r₁ ∧ z.r₁ ≤ ((L.get i).box d).r₂) fun i i' hi h h' => by have := (hB i i' hi).1; omega
  have p2 := places_one (P := fun i : Fin L.length => ((L.get i).box d).r₁ ≤ z.r₂ ∧ z.r₂ < ((L.get i).box d).r₂) fun i i' hi h h' => by have := (hB i i' hi).1; omega
  have p3 := places_one (P := fun i : Fin L.length => ((L.get i).box d).c₁ < z.c₁ ∧ z.c₁ ≤ ((L.get i).box d).c₂) fun i i' hi h h' => by have := (hB i i' hi).2; omega
  have p4 := places_one (P := fun i : Fin L.length => ((L.get i).box d).c₁ ≤ z.c₂ ∧ z.c₂ < ((L.get i).box d).c₂) fun i i' hi h h' => by have := (hB i i' hi).2; omega
  have e := places_get L fun x => (meets (x.box d) z && !within (x.box d) z) = true
  simp only [Bool.decide_eq_true] at e
  rw [← e]
  refine (places_mono fun i hi => ?_).trans ((places_or _ _).trans ((add_le_add ((places_or _ _).trans (add_le_add p1 p2)) ((places_or _ _).trans (add_le_add p3 p4))).trans le_rfl))
  simp only [Bool.and_eq_true, Bool.not_eq_true', meets, within, decide_eq_true_eq, decide_eq_false_iff_not] at hi
  omega

theorem near_len {L : List (Case (Notes ι))} (o : L.Pairwise Case.Before) (d : Bool) (z : Box) : (nearL L d z).length ≤ L.countP (fun x => within (x.box d) z) + 4 := by
  rw [nearL, enum_count L fun x => meets (x.box d) z]
  refine le_trans ?_ (Nat.add_le_add_left (straddle_axes o d z) _)
  induction L with
  | nil => simp
  | cons x L ih =>
    have := ih o.of_cons
    simp only [List.countP_cons]
    cases meets (x.box d) z <;> cases within (x.box d) z <;> simp <;> omega

/-! ### One call of a screen -/

theorem missT_spec : ∀ (Y : List (ℕ × α)) (O : List (Option ℤ)), Y.length = O.length → (missT Y O).val.length ≤ O.countP Option.isNone ∧ (missT Y O).cost ≤ Y.length + 1 ∧ ∀ (i : ℕ) (h : i < Y.length) (h' : i < O.length), Y[i].1 ∉ (missT Y O).val → O[i].isNone = false
  | [], [], _ => by simp [missT]
  | x :: Y, o :: O, h => by
    obtain ⟨a, b, c⟩ := missT_spec Y O (by simpa using h)
    have key : (missT (x :: Y) (o :: O)).val = (if o.isNone then x.1 :: (missT Y O).val else (missT Y O).val) := by simp only [missT, val_bind, val_ite, val_pure]
    have key' : (missT (x :: Y) (o :: O)).cost = 1 + (missT Y O).cost := by simp only [missT, cost_bind, cost_tick, cost_ite, cost_pure, ite_self, Nat.add_zero]
    rw [key, key']
    refine ⟨by rw [List.countP_cons]; split_ifs <;> simp <;> omega, by rw [List.length_cons]; omega, fun i h1 h2 hi => ?_⟩
    cases i with
    | zero =>
      by_contra g
      simp only [List.getElem_cons_zero, Bool.not_eq_false] at hi g
      rw [if_pos g] at hi
      exact hi List.mem_cons_self
    | succ i =>
      simp only [List.getElem_cons_succ] at hi ⊢
      refine c i (by simpa using h1) (by simpa using h2) fun g => hi ?_
      split_ifs
      · exact List.mem_cons_of_mem _ g
      · exact g

/-- **One call**: a place that is not returned has a constant on its box. -/
theorem askT_spec {Q : Screen} {S : BelowHalf.Meet.Shape} {D : BelowHalf.Meet.Mat} {κ φ ρ : ℕ} (hQ : Q.Good S D κ φ ρ) (g : α → Box) {Y : List (ℕ × α)} (hin : ∀ x ∈ Y, (g x.2).In S)
    (o : Y.Pairwise fun x y => (g x.2).r₂ ≤ (g y.2).r₁ ∧ (g x.2).c₂ ≤ (g y.2).c₁) :
    ((askT Q g Y).val.length ≤ φ ∧ (askT Q g Y).val.length ≤ Y.length) ∧ (askT Q g Y).cost ≤ (κ + 2) * (Y.length + 1) + ρ ∧ ∀ x ∈ Y, x.1 ∉ (askT Q g Y).val → ∃ c, ∀ p j, (g x.2).Has p j → D p j = c := by
  obtain ⟨t1, t2, t3⟩ := hQ.test (Y.map fun x => g x.2) (fun b hb => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb; exact hin x hx) (List.pairwise_map.2 o)
  have t1 := forall₂_maps t1
  obtain ⟨m1, m2, m3⟩ := missT_spec Y (Q.test (Y.map fun x => g x.2)).val t1.length_eq
  rw [List.length_map] at t3
  simp only [askT, val_bind, val_mapL, cost_bind, cost_mapL]
  refine ⟨⟨m1.trans t2, m1.trans (List.countP_le_length.trans t1.length_eq.ge)⟩, ?_, fun x hx hn => ?_⟩
  · have : (κ + 2) * (Y.length + 1) = κ * (Y.length + 1) + 2 * (Y.length + 1) := by ring
    omega
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < (Q.test (Y.map fun x => g x.2)).val.length := t1.length_eq ▸ hi
    have s := m3 i hi hi' hn
    obtain ⟨c, hc⟩ : ∃ c, (Q.test (Y.map fun x => g x.2)).val[i] = some c := by
      cases e : (Q.test (Y.map fun x => g x.2)).val[i] with
      | none => rw [e] at s; exact absurd s (by simp)
      | some c => exact ⟨c, rfl⟩
    exact ⟨c, (List.forall₂_iff_get.1 t1).2 i hi hi' c (by rw [List.get_eq_getElem, hc]; rfl)⟩

/-! ### Joined lists -/

theorem gather_mem {g : α → Steps (List ℕ)} : ∀ {Z : List α} {i : ℕ}, i ∉ (gatherT g Z).val → ∀ z ∈ Z, i ∉ (g z).val
  | [], _, _, z, hz => absurd hz List.not_mem_nil
  | a :: Z, i, h, z, hz => by
    simp only [gatherT, val_bind, val_appendL, List.mem_append, not_or] at h
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h.1
    · exact gather_mem h.2 z hz

theorem gather_len {g : α → Steps (List ℕ)} {l : α → ℕ} : ∀ {Z : List α}, (∀ z ∈ Z, (g z).val.length ≤ l z) → (gatherT g Z).val.length ≤ (Z.map l).sum
  | [], _ => by simp [gatherT]
  | a :: Z, h => by
    have := gather_len fun z hz => h z (List.mem_cons_of_mem _ hz)
    have := h a List.mem_cons_self
    simp only [gatherT, val_bind, val_appendL, List.length_append, List.map_cons, List.sum_cons]
    omega

theorem gather_cost {g : α → Steps (List ℕ)} {c : α → ℕ} : ∀ {Z : List α}, (∀ z ∈ Z, (g z).cost + (g z).val.length + 2 ≤ c z) → (gatherT g Z).cost ≤ (Z.map c).sum + 1
  | [], _ => by simp [gatherT]
  | a :: Z, h => by
    have := gather_cost fun z hz => h z (List.mem_cons_of_mem _ hz)
    have := h a List.mem_cons_self
    simp only [gatherT, cost_bind, cost_tick, cost_appendL, List.map_cons, List.sum_cons]
    omega

end RangeLIS.Curve
