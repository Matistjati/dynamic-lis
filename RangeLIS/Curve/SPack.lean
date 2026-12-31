import RangeLIS.Curve.STreeDefs

/-!
# S5: repeated boxes

**Paper:** `lem:compress`, `lem:patch-list`.

`packT` joins equal neighbours (`pack_spec`); in an ordered list only a point can be repeated.  The packed list is strictly ordered, so it has at most `2 (rows + columns)` members (`pack_length`).  `unpackT` gives every copy the answer of its box (`unpack_spec`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat)
open Steps

theorem full_feas {r₀ r₁ c₀ c₁ p j : ℤ} : (full r₀ r₁ c₀ c₁).Feas p j ↔ (r₀ ≤ p ∧ p ≤ r₁) ∧ c₀ ≤ j ∧ j ≤ c₁ := by
  simp only [full, Shape.Feas, Shape.Row]; omega

theorem same_iff {a b : Box} : a.same b = true ↔ a = b := by
  cases a; cases b; simp [Box.same]

/-- The order of two boxes. -/
def Before (a b : Box) : Prop := a.r₂ ≤ b.r₁ ∧ a.c₂ ≤ b.c₁

/-- The box is not empty. -/
def Box.Real (b : Box) : Prop := b.r₁ ≤ b.r₂ ∧ b.c₁ ≤ b.c₂

def Box.key (b : Box) : ℤ := b.r₁ + b.r₂ + b.c₁ + b.c₂

theorem key_lt {a b : Box} (ha : a.Real) (hb : b.Real) (h : Before a b) (hn : a ≠ b) : a.key < b.key := by
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb; obtain ⟨h5, h6⟩ := h
  by_contra hc
  unfold Box.key at hc
  apply hn
  cases a; cases b
  simp only [Box.mk.injEq] at *
  omega

/-- All copies. -/
def copies {α : Type} (K : List (α × ℕ)) : List α := K.flatMap fun x => List.replicate x.2 x.1

theorem pack_spec : ∀ L : List Box, (∀ b ∈ L, b.Real) → Ordered L →
    copies (packT L).val = L ∧ (∀ x ∈ (packT L).val, x.1 ∈ L ∧ 1 ≤ x.2 ∧ (x.2 = 1 ∨ x.1.isPoint = true)) ∧ (packT L).val.Pairwise (fun x y => Before x.1 y.1 ∧ x.1.key < y.1.key) ∧ (packT L).cost ≤ L.length + 1
  | [], _, _ => by simp [packT, copies]
  | b :: L, hL, o => by
    rw [Ordered, List.pairwise_cons] at o
    obtain ⟨h1, h2, h3, h4⟩ := pack_spec L (fun x hx => hL x (List.mem_cons_of_mem _ hx)) o.2
    have hb := hL b List.mem_cons_self
    simp only [packT, val_bind, cost_bind, cost_tick]
    generalize (packT L).val = R at h1 h2 h3 ⊢
    cases R with
    | nil =>
      have : L = [] := by rw [← h1]; rfl
      subst this
      rw [List.length_nil] at h4
      simp [copies]; omega
    | cons x R =>
      rw [List.pairwise_cons] at h3
      have hx := h2 x List.mem_cons_self
      have bx := o.1 x.1 hx.1
      dsimp only
      by_cases e : b.same x.1 = true
      · have e' := same_iff.1 e
        simp only [e, if_true, val_pure, cost_pure]
        refine ⟨?_, fun y hy => ?_, ?_, by simp only [List.length_cons]; omega⟩
        · rw [← h1]; simp only [copies, List.flatMap_cons, List.replicate_succ, List.cons_append, e']
        · rcases List.mem_cons.1 hy with rfl | hy
          · refine ⟨List.mem_cons_self, by dsimp only; omega, Or.inr ?_⟩
            -- "only points can be repeated"
            rw [← e'] at bx
            simp only [Box.isPoint, decide_eq_true_eq]
            exact ⟨le_antisymm hb.1 bx.1, le_antisymm hb.2 bx.2⟩
          · have := h2 y (List.mem_cons_of_mem _ hy)
            exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
        · rw [List.pairwise_cons]; dsimp only; rw [e']; exact h3
      · have ne : b ≠ x.1 := fun h => e (same_iff.2 h)
        simp only [e, Bool.false_eq_true, if_false, val_pure, cost_pure]
        refine ⟨?_, fun y hy => ?_, ?_, by simp only [List.length_cons]; omega⟩
        · rw [← h1]; simp [copies]
        · rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨List.mem_cons_self, le_rfl, Or.inl rfl⟩
          · have := h2 y hy
            exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
        · rw [List.pairwise_cons]
          refine ⟨fun y hy => ?_, List.pairwise_cons.2 h3⟩
          have g1 := o.1 y.1 (h2 y hy).1
          refine ⟨g1, ?_⟩
          have g2 := key_lt hb (hL _ (List.mem_cons_of_mem _ hx.1)) bx ne
          rcases List.mem_cons.1 hy with rfl | hy
          · exact g2
          · exact g2.trans (h3.1 y hy).2

/-- A list with increasing keys is not longer than the range of the keys. -/
theorem keys_length {α : Type} (key : α → ℤ) {hi : ℤ} : ∀ (K : List α) (lo : ℤ), lo ≤ hi + 1 → K.Pairwise (fun x y => key x < key y) → (∀ x ∈ K, lo ≤ key x ∧ key x ≤ hi) → (K.length : ℤ) ≤ hi - lo + 1
  | [], lo, h, _, _ => by simp; omega
  | x :: K, lo, _, h1, h2 => by
    rw [List.pairwise_cons] at h1
    have hx := h2 x List.mem_cons_self
    have := keys_length key K (key x + 1) (by omega) h1.2 fun y hy => ⟨by have := h1.1 y hy; omega, (h2 y (List.mem_cons_of_mem _ hy)).2⟩
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

theorem pack_length {r₀ r₁ c₀ c₁ : ℤ} {L : List Box} (hL : ∀ b ∈ L, b.In (full r₀ r₁ c₀ c₁)) (o : Ordered L) {e : ℕ} (he : 2 * (r₁ - r₀) + 2 * (c₁ - c₀) + 1 ≤ 2 ^ e) : (packT L).val.length ≤ L.length ∧ (packT L).val.length ≤ 2 ^ e := by
  obtain ⟨h1, h2, h3, -⟩ := pack_spec L (fun b hb => (hL b hb).1) o
  constructor
  · have : ∀ K : List Pack, (∀ x ∈ K, 1 ≤ x.2) → K.length ≤ (copies K).length := fun K => by
      induction K with
      | nil => intro _; exact le_rfl
      | cons x K ih =>
        intro h
        have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
        have := h x List.mem_cons_self
        simp only [copies, List.flatMap_cons, List.length_append, List.length_replicate, List.length_cons] at *
        omega
    have := this _ fun x hx => (h2 x hx).2.1
    rwa [h1] at this
  · cases L with
    | nil => simp [packT]
    | cons b L =>
      have bd : ∀ y ∈ b :: L, 2 * r₀ + 2 * c₀ ≤ y.key ∧ y.key ≤ 2 * r₁ + 2 * c₁ := fun y hy => by
        obtain ⟨⟨g1, g2⟩, g3⟩ := hL y hy
        have a1 := full_feas.1 (g3 y.r₁ y.c₁ ⟨⟨le_rfl, g1⟩, le_rfl, g2⟩)
        have a2 := full_feas.1 (g3 y.r₂ y.c₂ ⟨⟨g1, le_rfl⟩, g2, le_rfl⟩)
        unfold Box.key; omega
      have := bd b List.mem_cons_self
      have := keys_length (fun x : Pack => x.1.key) (packT (b :: L)).val (2 * r₀ + 2 * c₀) (hi := 2 * r₁ + 2 * c₁) (by omega) (h3.imp fun h => h.2) fun x hx => bd _ (h2 x hx).1
      have : ((packT (b :: L)).val.length : ℤ) ≤ ((2 ^ e : ℕ) : ℤ) := by push_cast; omega
      exact_mod_cast this

/-! ### Unpacking -/

theorem forall₂_replicate {α β : Type} {A : α → β → Prop} {a : α} {b : β} (h : A a b) : ∀ m : ℕ, List.Forall₂ A (List.replicate m a) (List.replicate m b)
  | 0 => List.Forall₂.nil
  | m + 1 => List.Forall₂.cons h (forall₂_replicate h m)

theorem forall₂_append {α β : Type} {A : α → β → Prop} {L L' : List α} {R R' : List β} (h : List.Forall₂ A L R) (h' : List.Forall₂ A L' R') : List.Forall₂ A (L ++ L') (R ++ R') := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact List.Forall₂.cons h ih

theorem unpack_spec {A : Box → Option ℤ → Prop} : ∀ F : List (Pack × Option ℤ), (∀ x ∈ F, A x.1.1 x.2) → (∀ x ∈ F, x.2 = none → x.1.2 = 1) →
    List.Forall₂ A (copies (F.map Prod.fst)) (unpackT F).val ∧ (unpackT F).val.countP Option.isNone ≤ F.countP (fun x => x.2.isNone) ∧ (unpackT F).cost ≤ 2 * (copies (F.map Prod.fst)).length + 3 * F.length + 1
  | [], _, _ => by simp [unpackT, copies]
  | x :: F, h, h' => by
    obtain ⟨h1, h2, h3⟩ := unpack_spec F (fun y hy => h y (List.mem_cons_of_mem _ hy)) fun y hy => h' y (List.mem_cons_of_mem _ hy)
    have hx := h' x List.mem_cons_self
    simp only [unpackT, val_bind, cost_bind, cost_tick, val_appendL, cost_appendL, val_replicateL, cost_replicateL, List.length_replicate, List.map_cons, copies, List.flatMap_cons, List.length_append, List.length_cons, List.countP_append] at *
    refine ⟨forall₂_append (forall₂_replicate (h x List.mem_cons_self) _) h1, ?_, by omega⟩
    rw [List.countP_cons]
    cases e : x.2 with
    | none => rw [hx e]; simp; omega
    | some c => rw [List.countP_replicate]; simp; omega

end RangeLIS.Curve
