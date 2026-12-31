import RangeLIS.Short.SweepFits
import RangeLIS.Short.ClaimsGood

/-!
# Short proof: the terms and layers of one group, numbered (programs)

**Paper:** `lem:sweep`, *Line 1*: "live maxima for the weights `0`: all terms and pivots, before any input".

Each ordinary term and each layer of a high term is an item with a number `0, 1, …`, in the words `Block` of the library.  The items of one term have successive numbers, and a dictionary finds the first of them from the corner `(X₀, C₀)` of the term: two terms of a group cannot have the same corner (`GView.Good.part`).
**A layer without pivots** has a number, too, but it makes no offer (`blankOps`).
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Term
open RangeLIS.Curve.Low (TermOps Ver Block)
open RangeLIS.BelowHalf.Store (Vec)
open Pass (Term)

/-- An item without offers. -/
def blankOps (t : Term) : TermOps Ver where
  x₀ := t.X₀
  x₁ := t.X₁
  z₀ := t.C₀
  z₁ := t.C₁
  start := do let s ← lineStart 0 0; return ⟨s, none⟩
  bump s _ := return s
  offer _ _ := do tick; return none

/-- The height of the pivot `p`. -/
def LayerView.heightT (l : LayerView) (p : ℤ) : Steps ℤ := do tick; return (l.mk' p).2

/-- The layer as a record of the library. -/
def LayerView.rec' (l : LayerView) (d : ℕ) (t : Term) : Low.Layered := layerOf d t l.W l.heightT l.fst.old l.snd.old

def LayerView.ops (l : LayerView) (d : ℕ) (t : Term) : TermOps Ver := if l.ps.size = 0 then blankOps t else (l.rec' d t).ops

/-- The items of a term. -/
def TermView.items (τ : TermView) (d : ℕ) : List (TermOps Ver) := match τ.body with
  | .ord s => [(plainOf d τ.box s.old).ops]
  | .high ls => ls.map fun l => l.ops d τ.box

/-- The number of a corner; `n` bounds the heights. -/
def corner (n : ℕ) (t : Term) : ℕ := t.X₀.toNat * (n + 1) + t.C₀.toNat

/-- Numbers of all items: the array of the items, and for each corner the first number and how many there are. -/
structure Items where
  arr : Array (TermOps Ver)
  at_ : Dic (ℕ × ℕ)

/-- The terms with the names of the list; `2^m` is more than all corners. -/
def itemsT (n m d : ℕ) (V : GView) : List ℕ → Items → Steps Items
  | [], A => do tick; return A
  | j :: L, A => do
    tick
    let τ ← V.term j
    match τ with
    | none => itemsT n m d V L A
    | some τ => do
      let L' ← mapL id (τ.items d)
      let D ← Dic.putT (A.arr.size, L'.length) m (corner n τ.box) A.at_
      let B ← appendL L' []
      itemsT n m d V L ⟨A.arr ++ B.toArray, D⟩

/-- The numbers of the items of those terms of the list that satisfy `p`. -/
def numbersT (n m : ℕ) (V : GView) (D : Dic (ℕ × ℕ)) (p : Term → Bool) : List ℕ → Steps (List ℕ)
  | [] => do tick; return []
  | j :: L => do
    tick
    let r ← numbersT n m V D p L
    let τ ← V.term j
    match τ with
    | none => return r
    | some τ =>
      if p τ.box then do
        let k ← Dic.getT m (corner n τ.box) D
        appendL (List.range' (k.getD (0, 0)).1 (k.getD (0, 0)).2) r
      else return r

/-- **The group as the sweep sees it.** -/
def blockOf (n m : ℕ) (V : GView) (A : Items) : Block Ver where
  N := A.arr.size
  term k := A.arr.getD k (blankOps ⟨0, 0, 0, 0⟩)
  ends z := do
    let L ← V.ends z
    numbersT n m V A.at_ (fun _ => true) L
  across x := do
    let L ← V.sites x
    numbersT n m V A.at_ (fun t => decide (t.X₀ < x)) L

/-- **Line 1 of the sweep**, for one group: number the items.  (The library starts the live maxima, `installT`.) -/
def blockT (n m d : ℕ) (V : GView) : Steps (Block Ver × Items) := do
  let L ← V.all
  let A ← itemsT n m d V L ⟨#[], .nil⟩
  return (blockOf n m V A, A)

/-! ### Numbering is right -/

variable {n m d ω : ℕ} {V : GView}

/-- `s j` is the first number of the term `j`, for the terms of `L`. -/
structure Numbered (n m d : ℕ) (V : GView) (L : List ℕ) (A : Items) (s : ℕ → ℕ) : Prop where
  find : ∀ j ∈ L, ∀ τ, (V.term j).val = some τ → (Dic.getT m (corner n τ.box) A.at_).val = some (s j, (τ.items d).length)
  item : ∀ j ∈ L, ∀ τ, (V.term j).val = some τ → ∀ q (h : q < (τ.items d).length), A.arr[s j + q]? = some (τ.items d)[q]
  onto : ∀ k < A.arr.size, ∃ j ∈ L, ∃ τ, (V.term j).val = some τ ∧ ∃ q < (τ.items d).length, k = s j + q
  one : ∀ j ∈ L, ∀ j' ∈ L, ∀ τ τ', (V.term j).val = some τ → (V.term j').val = some τ' → ∀ q < (τ.items d).length, ∀ q' < (τ'.items d).length, s j + q = s j' + q' → j = j'

/-- The names have different corners. -/
def Corners (n m : ℕ) (V : GView) : Prop := (∀ j τ, (V.term j).val = some τ → corner n τ.box < 2 ^ m) ∧
  ∀ j j' τ τ', (V.term j).val = some τ → (V.term j').val = some τ' → corner n τ.box = corner n τ'.box → j = j'

/-- The price of the numbering. -/
def itemsPrice (V : GView) (d m ω : ℕ) (L : List ℕ) : ℕ := (L.map fun j => ω + m + 5 + 2 * (((V.term j).val.map fun τ => (τ.items d).length).getD 0)).sum + 1

theorem items_spec (hC : Corners n m V) (hω : ∀ j, (V.term j).cost ≤ ω) : ∀ (L L₀ : List ℕ) (A : Items) (s : ℕ → ℕ), (∀ j ∈ L, j ∉ L₀) → L.Nodup → Numbered n m d V L₀ A s →
    (∃ s', Numbered n m d V (L₀ ++ L) (itemsT n m d V L A).val s') ∧ (itemsT n m d V L A).cost ≤ itemsPrice V d m ω L
  | [], L₀, A, s, _, _, h => ⟨⟨s, by rw [List.append_nil]; exact h⟩, by simp [itemsT, itemsPrice]⟩
  | j :: L, L₀, A, s, h0, nd, h => by
    have nd' := List.nodup_cons.1 nd
    have w := hω j
    have next : ∀ x ∈ L, x ∉ L₀ ++ [j] := fun x hx hx' => by
      rcases List.mem_append.1 hx' with hx' | hx'
      · exact h0 x (List.mem_cons_of_mem _ hx) hx'
      · rw [List.mem_singleton] at hx'; exact nd'.1 (hx' ▸ hx)
    have as : L₀ ++ j :: L = (L₀ ++ [j]) ++ L := by simp
    rw [as]
    cases e : (V.term j).val with
    | none =>
      have ev : (itemsT n m d V (j :: L) A).val = (itemsT n m d V L A).val ∧ (itemsT n m d V (j :: L) A).cost = 1 + ((V.term j).cost + (itemsT n m d V L A).cost) := by
        constructor
        · simp only [itemsT, val_bind, e]
        · simp only [itemsT, cost_bind, e, cost_tick]
      have h' : Numbered n m d V (L₀ ++ [j]) A s := by
        have g : ∀ x ∈ L₀ ++ [j], ∀ τ, (V.term x).val = some τ → x ∈ L₀ := fun x hx τ hτ => by
          rcases List.mem_append.1 hx with hx | hx
          · exact hx
          · rw [List.mem_singleton] at hx; subst hx; rw [e] at hτ; exact absurd hτ (by simp)
        exact ⟨fun x hx τ hτ => h.find x (g x hx τ hτ) τ hτ, fun x hx τ hτ => h.item x (g x hx τ hτ) τ hτ,
          fun k hk => by obtain ⟨x, hx, r⟩ := h.onto k hk; exact ⟨x, List.mem_append_left _ hx, r⟩,
          fun x hx y hy τ τ' a b => h.one x (g x hx τ a) y (g y hy τ' b) τ τ' a b⟩
      obtain ⟨a1, a2⟩ := items_spec hC hω L _ A s next nd'.2 h'
      rw [ev.1, ev.2]
      refine ⟨a1, ?_⟩
      unfold itemsPrice at a2 ⊢
      rw [List.map_cons, List.sum_cons, e]; simp only [Option.map_none, Option.getD_none]; omega
    | some τ =>
      set ℓ := (τ.items d).length with eℓ
      obtain ⟨A', hA'⟩ : ∃ A' : Items, A' = ⟨A.arr ++ (τ.items d).toArray, (Dic.putT (A.arr.size, ℓ) m (corner n τ.box) A.at_).val⟩ := ⟨_, rfl⟩
      have ev : (itemsT n m d V (j :: L) A).val = (itemsT n m d V L A').val ∧
          (itemsT n m d V (j :: L) A).cost = 1 + ((V.term j).cost + ((ℓ + 1) + ((Dic.putT (A.arr.size, ℓ) m (corner n τ.box) A.at_).cost + ((ℓ + 1) + (itemsT n m d V L A').cost)))) := by
        rw [hA']
        constructor
        · simp only [itemsT, val_bind, e, val_mapL, List.map_id, val_appendL, List.append_nil, ← eℓ]
        · simp only [itemsT, cost_bind, val_bind, e, cost_tick, val_mapL, cost_mapL, List.map_id, val_appendL, cost_appendL, List.append_nil, ← eℓ]
      have pc := Dic.putT_cost (A.arr.size, ℓ) m (corner n τ.box) A.at_
      have old : ∀ k, k < A.arr.size → A'.arr[k]? = A.arr[k]? := fun k hk => by rw [hA']; simp [Array.getElem?_append, hk]
      have new : ∀ q (h : q < ℓ), A'.arr[A.arr.size + q]? = some (τ.items d)[q] := fun q h => by rw [hA']; simp [Array.getElem?_append, h, eℓ ▸ h]
      have sz : A'.arr.size = A.arr.size + ℓ := by rw [hA']; simp [eℓ]
      have ne : ∀ x ∈ L₀, x ≠ j := fun x hx hj => h0 j List.mem_cons_self (hj ▸ hx)
      have low : ∀ x ∈ L₀, ∀ σ, (V.term x).val = some σ → ∀ q < (σ.items d).length, s x + q < A.arr.size := fun x hx σ hσ q hq => by
        have := h.item x hx σ hσ q hq
        by_contra hc
        rw [Array.getElem?_eq_none (by omega)] at this; exact absurd this (by simp)
      have cases' : ∀ x ∈ L₀ ++ [j], x ∈ L₀ ∨ x = j := fun x hx => by simpa using hx
      have h' : Numbered n m d V (L₀ ++ [j]) A' (fun x => if x = j then A.arr.size else s x) := by
        refine ⟨fun x hx σ hσ => ?_, fun x hx σ hσ q hq => ?_, fun k hk => ?_, fun x hx y hy σ σ' a b q hq q' hq' he => ?_⟩
        · have g := Dic.getT_putT (A.arr.size, ℓ) m (corner n τ.box) (corner n σ.box) A.at_ (hC.1 j τ e) (hC.1 x σ hσ)
          rw [hA']; dsimp only; rw [g]
          rcases cases' x hx with hx | rfl
          · rw [if_neg fun c => ne x hx (hC.2 x j σ τ hσ e c), if_neg (ne x hx)]; exact h.find x hx σ hσ
          · obtain rfl : τ = σ := Option.some.inj (e.symm.trans hσ)
            rw [if_pos rfl, if_pos rfl]
        · beta_reduce
          rcases cases' x hx with hx | rfl
          · rw [if_neg (ne x hx), old _ (low x hx σ hσ q hq)]; exact h.item x hx σ hσ q hq
          · obtain rfl : τ = σ := Option.some.inj (e.symm.trans hσ)
            rw [if_pos rfl]; exact new q hq
        · by_cases c : k < A.arr.size
          · obtain ⟨x, hx, σ, hσ, q, hq, r⟩ := h.onto k c
            exact ⟨x, List.mem_append_left _ hx, σ, hσ, q, hq, by rw [if_neg (ne x hx)]; exact r⟩
          · exact ⟨j, by simp, τ, e, k - A.arr.size, by omega, by rw [if_pos rfl]; omega⟩
        · beta_reduce at he
          rcases cases' x hx with hx1 | hx1 <;> rcases cases' y hy with hy1 | hy1
          · rw [if_neg (ne x hx1), if_neg (ne y hy1)] at he
            exact h.one x hx1 y hy1 σ σ' a b q hq q' hq' he
          · rw [if_neg (ne x hx1), if_pos hy1] at he
            have := low x hx1 σ a q hq; omega
          · rw [if_pos hx1, if_neg (ne y hy1)] at he
            have := low y hy1 σ' b q' hq'; omega
          · rw [hx1, hy1]
      obtain ⟨a1, a2⟩ := items_spec hC hω L _ A' _ next nd'.2 h'
      rw [ev.1, ev.2]
      refine ⟨a1, ?_⟩
      unfold itemsPrice at a2 ⊢
      rw [List.map_cons, List.sum_cons, e]; simp only [Option.map_some, Option.getD_some, ← eℓ]; omega

end RangeLIS.Short
