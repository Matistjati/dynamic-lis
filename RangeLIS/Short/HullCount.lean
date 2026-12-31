import RangeLIS.Short.Hull

/-!
# The short proof, §11.2: the refusals on an ordered list

"Only the present hull has to be tested by the algorithm. The old one is needed in lem:hull (b), where only its two ends are compared with `𝒳`, and otherwise only for counting: along an ordered list of boxes, the boxes `[i₁,i₂] × W°` and `W° × [z₁,z₂]` form ordered lists, too, so by lem:patch-list (a) each patch is not constant on at most two of them."

`Change X k m …`: "one can get from the old to the present state by signed patches of `F` and `σ`, through ordered states, and by adding one constant to all weights", `k` patches of `F` and `m` of `σ`.

An `Item` is one box with everything that the algorithm has in its hands: the ends of both hulls, the answers of the two screens (`none`: flagged), the change of `g` at both corners.  `Item.accept` is the test.

* `accept_right`: a box that is accepted has this change everywhere.
* **`refused_le`**: on an ordered list at most `4 (k + m)` boxes are refused that no screen has flagged.
* **`refused_exact`**: with screens that flag only if the change is not constant, at most `6 (k + m)` boxes are refused.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Curve
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Boxed Edit Top Wins)

variable {X : Axis} {F F' σ σ' g g' : Mat} {k m : ℕ}

/-- `k` signed patches of the weights and `m` of the scores, through ordered states, and one constant that is added to all weights. -/
def Change (X : Axis) (k m : ℕ) (F σ F' σ' : Mat) : Prop := ∃ (ξ : ℤ) (F₁ : Mat), Path X.left k F F₁ ∧ (∀ i s, F' i s = F₁ i s + ξ) ∧ Path X.right m σ σ'

/-- The changes as sums of signed patches; those of `F` and of `g` up to the constant. -/
theorem Change.masks (hX : X.Ok) (C : Change X k m F σ F' σ') (P : Product X F σ g) (P' : Product X F' σ' g') :
    ∃ ξ : ℤ, Masks X.left k (fun i s => F' i s - F i s - ξ) ∧ Masks X.right m (fun s z => σ' s z - σ s z) ∧ Masks X.both (k + m) (fun i z => g' i z - g i z - ξ) := by
  obtain ⟨ξ, F₁, p, e, q⟩ := C
  refine ⟨ξ, p.masks.congr fun i s _ => by rw [e]; ring, q.masks, ?_⟩
  have P₁ : Product X F₁ σ' fun i z => g' i z - ξ := ⟨p.rising.2, P'.scores, fun i h1 h2 =>
    ⟨fun s z f => by have := (P'.top i h1 h2).le s z f; rw [e] at this; omega, fun z hz => by
      obtain ⟨s, f, h⟩ := (P'.top i h1 h2).hit z hz
      rw [e] at h
      exact ⟨s, f, by omega⟩⟩⟩
  exact (product_masks hX P P₁ p q).congr fun i z _ => by ring

/-! ### Hulls along a list -/

/-- "the boxes `[i₁,i₂] × W` and `W × [z₁,z₂]` form ordered lists, too" -/
theorem hulls_ordered {α : Type} {L : List α} {b : α → Box} {w₁ w₂ : α → ℤ} (P : Product X F σ g) (o : Ordered (L.map b)) (hb : ∀ x ∈ L, (b x).In X.both) (W : ∀ x ∈ L, Hull X F σ g (b x) (w₁ x) (w₂ x)) :
    (Ordered (L.map fun x => onRows (b x) (w₁ x) (w₂ x)) ∧ ∀ c ∈ L.map (fun x => onRows (b x) (w₁ x) (w₂ x)), c.In X.left) ∧
      Ordered (L.map fun x => rowsOn (b x) (w₁ x) (w₂ x)) ∧ ∀ c ∈ L.map (fun x => rowsOn (b x) (w₁ x) (w₂ x)), c.In X.right := by
  have o' := List.pairwise_map.1 o
  have next : L.Pairwise fun x y => ((b x).r₂ ≤ (b y).r₁ ∧ (b x).c₂ ≤ (b y).c₁) ∧ w₂ x ≤ w₁ y := o'.imp_of_mem fun {x y} hx hy h =>
    ⟨h, (W x hx).lst.le P (has_of (hb x hx) (lst_has (hb x hx))) (has_of (hb y hy) (fst_has (hb y hy))) h.1 h.2 (W y hy).fst.1⟩
  refine ⟨⟨List.pairwise_map.2 (next.imp fun h => ⟨h.1.1, h.2⟩), fun c hc => ?_⟩, List.pairwise_map.2 (next.imp fun h => ⟨h.2, h.1.2⟩), fun c hc => ?_⟩
  all_goals
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    have h1 := box_full.1 (hb x hx)
    have h2 := (W x hx).le P (hb x hx)
    have h3 := (W x hx).rows
  · exact box_full.2 ⟨⟨h1.1.1, h2⟩, h1.2.1, h3⟩
  · exact box_full.2 ⟨⟨h2, h1.1.2⟩, h3, h1.2.2⟩

theorem flat_shift {D : Mat} {b : Box} {ξ : ℤ} (h : Flat (fun i s => D i s - ξ) b) : Flat D b := by
  obtain ⟨c, h⟩ := h
  exact ⟨c + ξ, fun p j a => by have := h p j a; simp only at this; omega⟩

theorem nonflat_shift {S : Shape} {α : Type} {L : List α} {b : α → Box} {D : Mat} {ξ : ℤ} {n : ℕ} (h : Masks S n fun i s => D i s - ξ) (o : Ordered (L.map b)) (hb : ∀ c ∈ L.map b, c.In S) (p : α → Bool)
    (hp : ∀ x ∈ L, p x = true → ¬Flat D (b x)) : L.countP p ≤ 2 * n := by
  classical
  have := h.nonflat o hb
  rw [List.countP_map] at this
  refine le_trans (List.countP_mono_left fun x hx px => ?_) this
  simp only [Function.comp_apply, decide_eq_true_eq]
  exact fun f => hp x hx px (flat_shift f)

/-! ### The test -/

/-- One box and what the algorithm knows of it: `w₁ … w₂` the present hull, `o₁ … o₂` the old hull, `tF`, `tσ` the answers of the screens for `ΔF` on `[i₁,i₂] × W` and for `Δσ` on `W × [z₁,z₂]`, `d₁`, `d₂` the change of `g` at the two corners. -/
structure Item where
  box : Box
  (w₁ w₂ o₁ o₂ : ℤ)
  (tF tσ : Option ℤ)
  (d₁ d₂ : ℤ)

/-- **The test of a box**: both screens return a constant, `Δg` is equal at both corners, and (a) or (b) of lem:hull holds with `𝒳 = W`. -/
def Item.accept (I : Item) : Option ℤ :=
  match I.tF, I.tσ with
  | some ξ₁, some ξ₂ => if I.d₁ = I.d₂ ∧ (I.d₁ = ξ₁ + ξ₂ ∨ I.w₂ < I.o₁ ∨ I.o₂ < I.w₁) then some I.d₁ else none
  | _, _ => none

/-- The numbers of the item are right. -/
structure Item.Good (I : Item) (X : Axis) (F σ g F' σ' g' : Mat) : Prop where
  box : I.box.In X.both
  old : Hull X F σ g I.box I.o₁ I.o₂
  new : Hull X F' σ' g' I.box I.w₁ I.w₂
  fam : ∀ c ∈ I.tF, ∀ i s, (onRows I.box I.w₁ I.w₂).Has i s → F' i s - F i s = c
  sco : ∀ c ∈ I.tσ, ∀ s z, (rowsOn I.box I.w₁ I.w₂).Has s z → σ' s z - σ s z = c
  fst : I.d₁ = g' I.box.r₁ I.box.c₁ - g I.box.r₁ I.box.c₁
  lst : I.d₂ = g' I.box.r₂ I.box.c₂ - g I.box.r₂ I.box.c₂

theorem accept_some {I : Item} {c : ℤ} : I.accept = some c ↔ ∃ ξ₁ ξ₂, I.tF = some ξ₁ ∧ I.tσ = some ξ₂ ∧ I.d₁ = I.d₂ ∧ (I.d₁ = ξ₁ + ξ₂ ∨ I.w₂ < I.o₁ ∨ I.o₂ < I.w₁) ∧ I.d₁ = c := by
  unfold Item.accept
  rcases I.tF with _ | a <;> rcases I.tσ with _ | b <;> simp [and_assoc]

/-- **A box that is accepted has a constant change** (lem:hull). -/
theorem accept_right (P : Product X F σ g) (P' : Product X F' σ' g') {I : Item} (G : I.Good X F σ g F' σ' g') {c : ℤ} (h : I.accept = some c) : ∀ i z, I.box.Has i z → g' i z - g i z = c := by
  obtain ⟨ξ₁, ξ₂, h1, h2, h3, h4, rfl⟩ := accept_some.1 h
  exact hull_test P P' G.box G.old G.new (G.fam ξ₁ h1) (G.sco ξ₂ h2) G.fst.symm (by rw [h3]; exact G.lst.symm) h4

/-- Why a box is refused: a flag, or `Δg` is not constant, or `ΔF` or `Δσ` is not constant on the *old* hull. -/
theorem refused_why (P : Product X F σ g) (P' : Product X F' σ' g') {I : Item} (G : I.Good X F σ g F' σ' g') (h : I.accept = none) :
    I.tF = none ∨ I.tσ = none ∨ ¬Flat (fun i z => g' i z - g i z) I.box ∨ ¬Flat (fun i s => F' i s - F i s) (onRows I.box I.o₁ I.o₂) ∨ ¬Flat (fun s z => σ' s z - σ s z) (rowsOn I.box I.o₁ I.o₂) := by
  by_contra c
  push Not at c
  obtain ⟨c1, c2, ⟨e, c3⟩, ⟨η₁, c4⟩, η₂, c5⟩ := c
  obtain ⟨ξ₁, h1⟩ := Option.ne_none_iff_exists'.1 c1
  obtain ⟨ξ₂, h2⟩ := Option.ne_none_iff_exists'.1 c2
  have a := lem_refusal P P' G.box G.old G.new (G.fam ξ₁ h1) c4 (G.sco ξ₂ h2) c5
  have d1 := c3 _ _ (fst_has G.box)
  have d2 := c3 _ _ (lst_has G.box)
  simp only at d1 d2
  have := G.fst
  have := G.lst
  have : I.accept = some I.d₁ := accept_some.2 ⟨ξ₁, ξ₂, h1, h2, by omega, by rw [G.fst]; exact a, rfl⟩
  rw [h] at this
  cases this

theorem count_five {α : Type} (L : List α) (p a b c d e : α → Bool) (h : ∀ x ∈ L, p x = true → a x = true ∨ b x = true ∨ c x = true ∨ d x = true ∨ e x = true) :
    L.countP p ≤ L.countP a + L.countP b + L.countP c + L.countP d + L.countP e := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have ih := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x List.mem_cons_self
    simp only [List.countP_cons]
    by_cases hp : p x = true
    · rw [if_pos hp]
      rcases this hp with q | q | q | q | q <;> rw [if_pos q] <;> omega
    · rw [if_neg hp]; omega

/-- **The refusals of an ordered list**: the flags of the two screens and at most `4 (k + m)` more. -/
theorem refused_le (hX : X.Ok) (C : Change X k m F σ F' σ') (P : Product X F σ g) (P' : Product X F' σ' g') {L : List Item} (o : Ordered (L.map Item.box)) (G : ∀ I ∈ L, I.Good X F σ g F' σ' g') :
    L.countP (fun I => I.accept.isNone) ≤ L.countP (fun I => I.tF.isNone) + L.countP (fun I => I.tσ.isNone) + 4 * (k + m) := by
  classical
  obtain ⟨ξ, mF, mσ, mg⟩ := C.masks hX P P'
  obtain ⟨⟨o1, i1⟩, o2, i2⟩ := hulls_ordered P o (fun I h => (G I h).box) fun I h => (G I h).old
  have n1 := nonflat_shift mg o (fun c hc => by obtain ⟨I, h, rfl⟩ := List.mem_map.1 hc; exact (G I h).box) (fun I => decide (¬Flat (fun i z => g' i z - g i z) I.box)) fun I _ h => of_decide_eq_true h
  have n2 := nonflat_shift mF o1 i1 (fun I => decide (¬Flat (fun i s => F' i s - F i s) (onRows I.box I.o₁ I.o₂))) fun I _ h => of_decide_eq_true h
  have n3 := nonflat_shift (ξ := 0) (mσ.congr fun s z _ => by ring) o2 i2 (fun I => decide (¬Flat (fun s z => σ' s z - σ s z) (rowsOn I.box I.o₁ I.o₂))) fun I _ h => of_decide_eq_true h
  have s1 := count_five L (fun I => I.accept.isNone) (fun I => I.tF.isNone) (fun I => I.tσ.isNone) (fun I => decide (¬Flat (fun i z => g' i z - g i z) I.box))
    (fun I => decide (¬Flat (fun i s => F' i s - F i s) (onRows I.box I.o₁ I.o₂))) (fun I => decide (¬Flat (fun s z => σ' s z - σ s z) (rowsOn I.box I.o₁ I.o₂))) fun I h a => by
      have := refused_why P P' (G I h) (Option.isNone_iff_eq_none.1 a)
      simpa only [Option.isNone_iff_eq_none, decide_eq_true_eq] using this
  omega

/-- **With exact screens at most `6 (k + m)` boxes of an ordered list are refused.** -/
theorem refused_exact (hX : X.Ok) (C : Change X k m F σ F' σ') (P : Product X F σ g) (P' : Product X F' σ' g') {L : List Item} (o : Ordered (L.map Item.box)) (G : ∀ I ∈ L, I.Good X F σ g F' σ' g')
    (tF : ∀ I ∈ L, I.tF = none → ¬Flat (fun i s => F' i s - F i s) (onRows I.box I.w₁ I.w₂)) (tσ : ∀ I ∈ L, I.tσ = none → ¬Flat (fun s z => σ' s z - σ s z) (rowsOn I.box I.w₁ I.w₂)) :
    L.countP (fun I => I.accept.isNone) ≤ 6 * (k + m) := by
  obtain ⟨ξ, mF, mσ, -⟩ := C.masks hX P P'
  obtain ⟨⟨o1, i1⟩, o2, i2⟩ := hulls_ordered P' o (fun I h => (G I h).box) fun I h => (G I h).new
  have n1 := nonflat_shift mF o1 i1 (fun I => I.tF.isNone) fun I h a => tF I h (Option.isNone_iff_eq_none.1 a)
  have n2 := nonflat_shift (ξ := 0) (mσ.congr fun s z _ => by ring) o2 i2 (fun I => I.tσ.isNone) fun I h a => tσ I h (Option.isNone_iff_eq_none.1 a)
  have := refused_le hX C P P' o G
  omega

end RangeLIS.Short
