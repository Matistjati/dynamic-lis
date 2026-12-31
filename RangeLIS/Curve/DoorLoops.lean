import RangeLIS.Curve.BPts
import RangeLIS.Curve.CLife

/-!
# The small tool: its loops over the terms

**Paper:** `lem:query`, `lem:assignments`.

What the loops of `Little.smallTool` return, as a `filterMap` of the list of terms, and what they cost.  Nothing here speaks of a history.

| program | theorem |
|---|---|
| `wrapsT`, birth of all terms alone | `wraps_spec` |
| `rewrapsT`, the terms that see an event | `rewraps_spec` |
| `shutT`, T3 at the closing date | `shut_spec` |
| `storeL`, the changed terms back in the list | `store_spec` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open RangeLIS.BelowHalf.Store (Table tableGood)

variable {σs σl : Type} {K : Kit σs σl} {q : Site} {s₀ s : ℕ} {D : Few.Quad σs σl} {up : Bool} {z : Point}

/-- What the table has after new entries `f e` for the terms `es`; a term without an entry `f e` keeps its own. -/
structure Puts {α : Type} (es : List Item) (f : Item → Option α) (F F' : ℤ → Option α) : Prop where
  new : ∀ e ∈ es, ∀ x, f e = some x → F' e.id = some x
  same : ∀ e ∈ es, f e = none → F' e.id = F e.id
  off : ∀ i, (∀ e ∈ es, (e.id : ℤ) ≠ i) → F' i = F i

theorem Puts.nil {α : Type} (f : Item → Option α) (F : ℤ → Option α) : Puts [] f F F := ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩

theorem Puts.skip {α : Type} {N : ℕ} {e : Item} {es : List Item} {f : Item → Option α} {F F' : ℤ → Option α} (hl : Listed N (e :: es)) (h : Puts es f F F') (he : f e = none) : Puts (e :: es) f F F' := by
  obtain ⟨-, l2⟩ := hl.tail
  refine ⟨fun x hx y hy => ?_, fun x hx hy => ?_, fun i hi => h.off i fun x hx => hi x (List.mem_cons_of_mem _ hx)⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · rw [he] at hy; cases hy
    · exact h.new x hx y hy
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact h.off _ l2
    · exact h.same x hx hy

theorem Puts.cons {α : Type} {N : ℕ} {e : Item} {es : List Item} {f : Item → Option α} {F F' : ℤ → Option α} {y : α} (hl : Listed N (e :: es)) (he : f e = some y)
    (h : Puts es f (fun i => if i = e.id then some y else F i) F') : Puts (e :: es) f F F' := by
  obtain ⟨-, l2⟩ := hl.tail
  refine ⟨fun x hx w hw => ?_, fun x hx hy => ?_, fun i hi => ?_⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · rw [he, Option.some_inj] at hw; subst hw; rw [h.off _ l2]; exact if_pos rfl
    · exact h.new x hx w hw
  · rcases List.mem_cons.1 hx with rfl | hx
    · rw [he] at hy; cases hy
    · rw [h.same x hx hy]; exact if_neg (l2 x hx)
  · rw [h.off i fun x hx => hi x (List.mem_cons_of_mem _ hx)]; exact if_neg fun c => hi e List.mem_cons_self c.symm

/-- Reading and writing the table of the terms. -/
theorem table_at {α : Type} {N : ℕ} {T : Table α} {F : ℤ → Option α} (hT : Table.Is 0 N T F) {i : ℕ} (hi : i ≤ N) : ((T.get i).val = F i ∧ (T.get i).cost ≤ tableGood.1.unit N 0) ∧
    ∀ x : α, Table.Is 0 N (T.put i x).val (fun j => if j = i then some x else F j) ∧ (T.put i x).cost ≤ tableGood.1.unit N 0 :=
  (tableGood.2 α N 0 N (Int.natCast_nonneg _) (by omega)).2 T F hT i (Int.natCast_nonneg _) (by exact_mod_cast hi)

/-- **All terms alone, at the birth.** -/
theorem wraps_spec {N : ℕ} : ∀ (es : List Item) (T : Table (Small σs σl)) (F : ℤ → Option (Small σs σl)), Table.Is 0 N T F → Listed N es →
    let r := wrapsT q s₀ D es T
    ∃ F', Table.Is 0 N r.val.1 F' ∧ Puts es (fun e => (wrapT q s₀ D e).val) F F' ∧ r.val.2 = es.filterMap (fun e => (wrapT q s₀ D e).val.map fun x => (boxOf e.term, x)) ∧
      r.cost ≤ (es.map fun e => (wrapT q s₀ D e).cost).sum + es.length * (tableGood.1.unit N 0 + 1) + 1
  | [], T, F, hT, _ => ⟨F, hT, .nil _ _, rfl, by simp [wrapsT]⟩
  | e :: es, T, F, hT, hl => by
    have p := (table_at hT (hl.small e List.mem_cons_self)).2
    have ev : wrapsT q s₀ D (e :: es) T = (do
        tick
        let x ← wrapT q s₀ D e
        match x with
        | none => wrapsT q s₀ D es T
        | some x => do
          let T' ← T.put e.id x
          let r ← wrapsT q s₀ D es T'
          return (r.1, (boxOf e.term, x) :: r.2)) := rfl
    dsimp only
    rw [ev]
    simp only [val_bind, cost_bind, cost_tick, List.map_cons, List.sum_cons, List.length_cons, List.filterMap_cons, Nat.add_mul, Nat.one_mul]
    cases hx : (wrapT q s₀ D e).val with
    | none =>
      obtain ⟨F', f1, f2, f3, f4⟩ := wraps_spec es T F hT hl.tail.1
      exact ⟨F', f1, f2.skip hl hx, by simp only [Option.map_none]; exact f3, by simp only; omega⟩
    | some x =>
      obtain ⟨p1, p2⟩ := p x
      obtain ⟨F', f1, f2, f3, f4⟩ := wraps_spec es _ _ p1 hl.tail.1
      refine ⟨F', by simp only [val_bind, val_pure]; exact f1, f2.cons hl hx, ?_, ?_⟩
      · simp only [val_bind, val_pure, Option.map_some]; rw [f3]
      · simp only [cost_bind, cost_pure]; omega

/-- **The terms that see an event.** -/
theorem rewraps_spec {N A : ℕ} : ∀ (es : List Item) (T : Table (Small σs σl)) (F : ℤ → Option (Small σs σl)), Table.Is 0 N T F → Listed N es → (∀ e ∈ es, ∀ x, F e.id = some x → (rewrapT q s up z D e.id x).cost ≤ A) →
    let r := rewrapsT q s up z D es T; let f := fun e : Item => (F e.id).map fun x => (rewrapT q s up z D e.id x).val
    ∃ F', Table.Is 0 N r.val.1 F' ∧ Puts es f F F' ∧ r.val.2 = es.filterMap (fun e => (f e).map fun x => (e.id, x)) ∧ r.cost ≤ es.length * (A + 2 * tableGood.1.unit N 0 + 1) + 1
  | [], T, F, hT, _, _ => ⟨F, hT, .nil _ _, rfl, by simp [rewrapsT]⟩
  | e :: es, T, F, hT, hl, hc => by
    obtain ⟨⟨g1, g2⟩, p⟩ := table_at hT (hl.small e List.mem_cons_self)
    obtain ⟨l1, l2⟩ := hl.tail
    have ev : rewrapsT q s up z D (e :: es) T = (do
        tick
        let x ← T.get e.id
        match x with
        | none => rewrapsT q s up z D es T
        | some x => do
          let x' ← rewrapT q s up z D e.id x
          let T' ← T.put e.id x'
          let r ← rewrapsT q s up z D es T'
          return (r.1, (e.id, x') :: r.2)) := rfl
    dsimp only
    rw [ev]
    simp only [val_bind, cost_bind, cost_tick, g1, List.length_cons, List.filterMap_cons, Nat.add_mul, Nat.one_mul]
    cases hx : F e.id with
    | none =>
      obtain ⟨F', f1, f2, f3, f4⟩ := rewraps_spec es T F hT l1 fun y hy => hc y (List.mem_cons_of_mem _ hy)
      exact ⟨F', f1, f2.skip hl (by rw [hx]; rfl), by simp only [Option.map_none]; exact f3, by simp only; omega⟩
    | some x =>
      obtain ⟨p1, p2⟩ := p (rewrapT q s up z D e.id x).val
      have old : ∀ y ∈ es, (if (y.id : ℤ) = e.id then some (rewrapT q s up z D e.id x).val else F y.id) = F y.id := fun y hy => if_neg (l2 y hy)
      obtain ⟨F', f1, f2, f3, f4⟩ := rewraps_spec es _ _ p1 l1 fun y hy w hw => hc y (List.mem_cons_of_mem _ hy) w (by rw [old y hy] at hw; exact hw)
      have c := hc e List.mem_cons_self x hx
      refine ⟨F', by simp only [val_bind, val_pure]; exact f1, Puts.cons hl (by rw [hx]; rfl) ⟨fun y hy w hw => f2.new y hy w ?_, fun y hy hw => f2.same y hy ?_, f2.off⟩, ?_, ?_⟩
      · beta_reduce; rw [old y hy]; exact hw
      · beta_reduce; rw [old y hy]; exact hw
      · simp only [val_bind, val_pure, Option.map_some]
        rw [f3]
        refine congrArg _ (List.filterMap_congr fun y hy => ?_)
        beta_reduce
        rw [old y hy]
      · simp only [cost_bind, cost_pure]; omega

/-- The solvers of T3 for the present points of one high cell. -/
def lastOf (h : SmallHigh σs σl) : Steps (List Fixed) := do
  let t ← h.P.top
  let Y ← (t.getD .nil).listT []
  let F ← highRetireT h.q h.c Y
  let A ← toArrayL F
  return A.toList

/-- A term with its solvers at the closing date. -/
def shutOf : Small σs σl → Option (Small σs σl)
  | .inl h => some (.inl ⟨h.q, h.c, h.E, h.P, h.turned, (lastOf h).val.toArray⟩)
  | .inr _ => none

/-- **The closing of all high cells.** -/
theorem shut_spec {N : ℕ} {A : Item → ℕ} {T : Table (Small σs σl)} {F : ℤ → Option (Small σs σl)} (hT : Table.Is 0 N T F) : ∀ es : List Item, (∀ e ∈ es, e.id ≤ N) → (∀ e ∈ es, ∀ h, F e.id = some (.inl h) → (lastOf h).cost ≤ A e) →
    let r := shutT es T
    r.val = es.filterMap (fun e => ((F e.id).bind shutOf).map fun x => (e.id, x)) ∧ r.cost ≤ (es.map A).sum + es.length * (tableGood.1.unit N 0 + 1) + 1
  | [], _, _ => ⟨rfl, by simp [shutT]⟩
  | e :: es, hl, hc => by
    obtain ⟨⟨g1, g2⟩, -⟩ := table_at hT (hl e List.mem_cons_self)
    obtain ⟨i1, i2⟩ := shut_spec hT es (fun y hy => hl y (List.mem_cons_of_mem _ hy)) fun y hy => hc y (List.mem_cons_of_mem _ hy)
    have ev : shutT (e :: es) T = (do
        tick
        let x ← T.get e.id
        match x with
        | some (.inl h) => do
          let t ← h.P.top
          let Y ← (t.getD .nil).listT []
          let F ← highRetireT h.q h.c Y
          let A ← toArrayL F
          let r ← shutT es T
          return (e.id, .inl ⟨h.q, h.c, h.E, h.P, h.turned, A⟩) :: r
        | _ => shutT es T) := rfl
    dsimp only
    rw [ev]
    simp only [val_bind, cost_bind, cost_tick, g1, List.length_cons, List.filterMap_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
    match hx : F e.id with
    | none => exact ⟨by simp only [Option.bind_none, Option.map_none]; exact i1, by simp only; omega⟩
    | some (.inr f) => exact ⟨by simp only [Option.bind_some, shutOf, Option.map_none]; exact i1, by simp only; omega⟩
    | some (.inl h) =>
      have c := hc e List.mem_cons_self h hx
      simp only [lastOf, cost_bind] at c
      refine ⟨?_, ?_⟩
      · simp only [val_bind, val_pure, Option.bind_some, shutOf, Option.map_some, lastOf]; rw [i1]
      · simp only [cost_bind, cost_pure]; omega

/-- **The changed terms go back to their places.** -/
theorem store_spec {α : Type} : ∀ (L : List (ℕ × α)) (l : List α), L.Pairwise (fun a b => a.1 ≠ b.1) → let r := Ind.Comp.storeL L l
    r.val.length = l.length ∧ (∀ i, (∀ w ∈ L, w.1 ≠ i) → r.val[i]? = l[i]?) ∧ (∀ w ∈ L, w.1 < l.length → r.val[w.1]? = some w.2) ∧ r.cost = L.length + 1
  | [], l, _ => ⟨rfl, fun _ _ => rfl, fun _ h => absurd h List.not_mem_nil, rfl⟩
  | x :: L, l, hL => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hL
    obtain ⟨a, b, c, d⟩ := store_spec L (l.set x.1 x.2) h2
    simp only [Ind.Comp.storeL, val_bind, cost_bind, cost_tick, List.length_cons]
    rw [List.length_set] at a c
    refine ⟨a, fun i hi => ?_, fun w hw hl => ?_, by omega⟩
    · rw [b i fun w hw => hi w (List.mem_cons_of_mem _ hw)]
      exact List.getElem?_set_ne (hi x List.mem_cons_self)
    · rcases List.mem_cons.1 hw with rfl | hw
      · rw [b _ fun y hy => (h1 y hy).symm]
        exact List.getElem?_set_self hl
      · exact c w hw hl

end RangeLIS.Curve.Little
