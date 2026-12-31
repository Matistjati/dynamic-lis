import RangeLIS.Curve.BTree
import RangeLIS.Curve.BHighStand

/-!
# B4, a small triangle: the table of its cells

**Paper:** `lem:small`, `lem:small-lists`.

* `CellIs`: a cell is right until the date `now`: `OrdIs` or `HighIs`.
* `cell_build`, `cell_event`, `CellIs.rest`: one cell.
* `cells_build`, `cells_event`: the loops over the terms; a term that is not in the list keeps its cell.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (Term band)
open RangeLIS.BelowHalf.Piece (Turns Keep)
open RangeLIS.BelowHalf.Store (Table tableGood MaskGood)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ now : ℕ}

/-- The prices of the imported parts: legs, short transfers, masks, trees of T2, T3, R1. -/
structure Parts where
  PL : Price
  PS : Price
  PM : Price
  PE : Price
  PF : Price
  PR : Price

/-- All imports of B4. -/
structure Parts.Good (P : Parts) (K : Kit σs σl) (V : Keep σs σl) : Prop where
  quick : Quick K V P.PL P.PS
  mask : MaskGood P.PM
  edge : EdgeTreeGood P.PE
  fixed : FixedGood P.PF
  rect : RectGood P.PR

/-- The prices of a high cell and of an ordinary term. -/
def Parts.hi (P : Parts) : Price := (highPrice P.PL P.PE P.PF P.PR).1
def Parts.lo (P : Parts) : Price := (ordPrice P.PS P.PM).1

/-- The price of one cell, for one point or one unit of `S`. -/
def Parts.cell (P : Parts) (q : Site) : ℕ := q.unit P.hi 1 + P.lo.unit q.n 0

theorem Parts.slight (P : Parts) : Slight P.cell := (Slight.unit P.hi 1).add (.price P.lo)

/-- **A cell is right until the date `now`.** -/
def CellIs (P : Parts) (K : Kit σs σl) (V : Keep σs σl) (q : Site) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ now : ℕ) (e : Item) : Cell σs σl → Prop
  | .ord o => e.term.kind ≠ .high ∧ o.t = e.term ∧ ∃ date ver, OrdIs V q o Z act s₀ now (P.PM.unit q.n 0) date ver
  | .high c => e.term.kind = .high ∧ c.t = e.term ∧ ∃ k date ver, HighIs K V q c Z act s₀ now k (P.hi.unit q.n 0) date ver

theorem CellIs.rest {P : Parts} {e : Item} {x : Cell σs σl} (h : CellIs P K V q Z act s₀ now e x) (h0 : evT e.term act now = 0) : CellIs P K V q Z act s₀ (now + 1) e x := by
  cases x with
  | ord o => obtain ⟨a, b, date, ver, c⟩ := h; exact ⟨a, b, date, ver, c.rest (b ▸ h0)⟩
  | high c => obtain ⟨a, b, k, date, ver, c⟩ := h; exact ⟨a, b, k, date, ver, c.rest (b ▸ h0)⟩

/-- **The birth of one cell**, `≲ 1 + m`. -/
theorem cell_build {P : Parts} (hP : P.Good K V) (hG : Given q Z act s₀ now) {e : Item} (he : e ∈ (partOf q (Z s₀)).entries) :
    CellIs P K V q Z act s₀ s₀ e (cellBuildT K q s₀ e).val ∧ (cellBuildT K q s₀ e).cost ≤ P.cell q * (e.pts.length + 1) := by
  unfold cellBuildT
  by_cases hk : e.term.kind = .high
  · rw [if_pos (BelowHalf.Kind.isHigh_iff.2 hk)]
    obtain ⟨a, b, c⟩ := high_build hP.quick hP.edge hP.fixed P.PR hG he hk
    exact ⟨⟨hk, a, b⟩, c.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩
  · rw [if_neg (by rwa [BelowHalf.Kind.isHigh_iff])]
    obtain ⟨a, b, c⟩ := ord_build hP.quick hG (term_in hG he) hk P.PM
    exact ⟨⟨hk, a, b⟩, c.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))⟩

/-- **One event of one cell**, `≲ S`. -/
theorem cell_event {P : Parts} (hP : P.Good K V) (hG : Given q Z act s₀ now) {e : Item} (he : e ∈ (partOf q (Z s₀)).entries) {cur : ℕ} (hc : cur < now) {a : Bool × Point} (ha : act cur = some a) (hs : e.term.Sees a.2.2) {x : Cell σs σl}
    (h : CellIs P K V q Z act s₀ cur e x) : CellIs P K V q Z act s₀ (cur + 1) e (cellEventT K q (cur + 1) a.1 a.2 x).val ∧ (cellEventT K q (cur + 1) a.1 a.2 x).cost ≤ P.cell q * q.S := by
  have T := term_in hG he
  have ht := T.takes hG.site
  cases x with
  | ord o =>
    obtain ⟨a1, b, date, ver, c⟩ := h
    obtain ⟨c1, c2, c3⟩ := ord_event hP.quick hP.mask hG (b ▸ ht) (b ▸ T.labels) hc c ha (b ▸ hs)
    exact ⟨⟨a1, c1.trans b, c2⟩, c3.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))⟩
  | high c =>
    obtain ⟨a1, b, k, date, ver, c⟩ := h
    obtain ⟨⟨c1, -⟩, c2, c3⟩ := high_event hP.quick hP.edge P.PF hP.rect hG (b ▸ ht) hc c ha (b ▸ hs)
    exact ⟨⟨a1, c1.trans b, k, c2⟩, c3.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩

/-! ### The loops -/

/-- A list of terms with different numbers in the table. -/
structure Listed (N : ℕ) (es : List Item) : Prop where
  apart : es.Pairwise fun a b => a.id ≠ b.id
  small : ∀ e ∈ es, e.id ≤ N

theorem Listed.tail {N : ℕ} {e : Item} {es : List Item} (h : Listed N (e :: es)) : Listed N es ∧ ∀ e' ∈ es, (e'.id : ℤ) ≠ e.id :=
  ⟨⟨(List.pairwise_cons.1 h.apart).2, fun x hx => h.small x (List.mem_cons_of_mem _ hx)⟩, fun x hx c => (List.pairwise_cons.1 h.apart).1 x hx (by exact_mod_cast c.symm)⟩

theorem cells_build {N C : ℕ} : ∀ (es : List Item) (T : Table (Cell σs σl)) (F : ℤ → Option (Cell σs σl)), Table.Is 0 N T F → Listed N es → (∀ e ∈ es, (cellBuildT K q s₀ e).cost ≤ C * (e.pts.length + 1)) →
    let r := cellsBuildT K q s₀ es T
    ∃ F', Table.Is 0 N r.val F' ∧ (∀ e ∈ es, F' e.id = some (cellBuildT K q s₀ e).val) ∧ (∀ i, (∀ e ∈ es, (e.id : ℤ) ≠ i) → F' i = F i) ∧
      r.cost ≤ C * (es.map fun e => e.pts.length).sum + es.length * (C + tableGood.1.unit N 0 + 1) + 1
  | [], T, F, hT, _, _ => ⟨F, hT, fun e he => absurd he List.not_mem_nil, fun i _ => rfl, by simp [cellsBuildT]⟩
  | e :: es, T, F, hT, hl, hc => by
    obtain ⟨l1, l2⟩ := hl.tail
    have i1 : (e.id : ℤ) ≤ N := by exact_mod_cast hl.small e List.mem_cons_self
    obtain ⟨p1, p2⟩ := ((tableGood.2 (Cell σs σl) N 0 N (Int.natCast_nonneg _) (by omega)).2 T F hT e.id (Int.natCast_nonneg _) i1).2 (cellBuildT K q s₀ e).val
    obtain ⟨F', f1, f2, f3, f4⟩ := cells_build es _ _ p1 l1 fun x hx => hc x (List.mem_cons_of_mem _ hx)
    refine ⟨F', f1, fun x hx => ?_, fun i hi => ?_, ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · rw [f3 _ l2]; exact if_pos rfl
      · exact f2 x hx
    · rw [f3 i fun x hx => hi x (List.mem_cons_of_mem _ hx)]; exact if_neg fun c => hi e List.mem_cons_self c.symm
    · have c1 := hc e List.mem_cons_self
      simp only [cellsBuildT, cost_bind, cost_tick, List.map_cons, List.sum_cons, List.length_cons]
      have e1 : C * (e.pts.length + (es.map fun e => e.pts.length).sum) + (es.length + 1) * (C + tableGood.1.unit N 0 + 1) + 1 =
          C * (e.pts.length + 1) + (tableGood.1.unit N 0 + 1) + (C * (es.map fun e => e.pts.length).sum + es.length * (C + tableGood.1.unit N 0 + 1) + 1) := by ring
      omega

theorem cells_event {N C s : ℕ} {up : Bool} {z : Point} : ∀ (es : List Item) (T : Table (Cell σs σl)) (F : ℤ → Option (Cell σs σl)), Table.Is 0 N T F → Listed N es → (∀ e ∈ es, ∃ x, F e.id = some x ∧ (cellEventT K q s up z x).cost ≤ C) →
    let r := cellsEventT K q s up z es T
    ∃ F', Table.Is 0 N r.val F' ∧ (∀ e ∈ es, ∀ x, F e.id = some x → F' e.id = some (cellEventT K q s up z x).val) ∧ (∀ i, (∀ e ∈ es, (e.id : ℤ) ≠ i) → F' i = F i) ∧
      r.cost ≤ es.length * (C + 2 * tableGood.1.unit N 0 + 1) + 1
  | [], T, F, hT, _, _ => ⟨F, hT, fun e he => absurd he List.not_mem_nil, fun i _ => rfl, by simp [cellsEventT]⟩
  | e :: es, T, F, hT, hl, hc => by
    obtain ⟨l1, l2⟩ := hl.tail
    have i1 : (e.id : ℤ) ≤ N := by exact_mod_cast hl.small e List.mem_cons_self
    obtain ⟨x, x1, x2⟩ := hc e List.mem_cons_self
    obtain ⟨⟨g1, g2⟩, p⟩ := (tableGood.2 (Cell σs σl) N 0 N (Int.natCast_nonneg _) (by omega)).2 T F hT e.id (Int.natCast_nonneg _) i1
    obtain ⟨p1, p2⟩ := p (cellEventT K q s up z x).val
    obtain ⟨F', f1, f2, f3, f4⟩ := cells_event es _ _ p1 l1 fun y hy => by
      obtain ⟨w, w1, w2⟩ := hc y (List.mem_cons_of_mem _ hy)
      exact ⟨w, by rw [if_neg (l2 y hy)]; exact w1, w2⟩
    have ev : cellsEventT K q s up z (e :: es) T = (do
        tick
        let c ← T.get e.id
        match c with
        | none => cellsEventT K q s up z es T
        | some c => do
          let c' ← cellEventT K q s up z c
          let T' ← T.put e.id c'
          cellsEventT K q s up z es T') := rfl
    rw [ev]
    simp only [val_bind, cost_bind, cost_tick, g1, x1]
    refine ⟨F', f1, fun y hy w hw => ?_, fun i hi => ?_, ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · rw [x1, Option.some_inj] at hw; subst hw
        rw [f3 _ l2]; exact if_pos rfl
      · exact f2 y hy w (by rw [if_neg (l2 y hy)]; exact hw)
    · rw [f3 i fun y hy => hi y (List.mem_cons_of_mem _ hy)]; exact if_neg fun c => hi e List.mem_cons_self c.symm
    · rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

end RangeLIS.Curve.Little
