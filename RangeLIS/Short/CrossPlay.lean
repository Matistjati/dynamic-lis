import RangeLIS.Short.CrossGiven

/-!
# Short proof: the state of a crossing unit after `k` commands

**Paper:** `sec:sizes`: a crossing unit "contains … one low calculation … for each layer a leg calculation".

`cross_play`: the state is the list of its rectangles, each with its parts, and each part is played as its own life says (`chairAt`).  `term_at`, `named_at`: the view in these words.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.Curve.Ind (Truth Place Seed)
open Pass (Term)

variable {W : Truth} {r : Life} {E : Env} {B Lw : SMaker} {cells : Given → Steps (List Cell)} {k : ℕ}

theorem mapS_val {α β : Type} (f : α → Steps β) : ∀ l : List α, (stepsT f l).val = l.map fun x => (f x).val
  | [] => rfl
  | x :: l => by simp only [stepsT, val_bind, val_pure, List.map_cons, mapS_val f l]

theorem mapS_cost {α β : Type} (f : α → Steps β) : ∀ l : List α, (stepsT f l).cost = (l.map fun x => (f x).cost).sum + 1
  | [] => rfl
  | x :: l => by simp only [stepsT, cost_bind, cost_pure, List.map_cons, List.sum_cons, mapS_cost f l]; omega

/-- One and the number of pivots. -/
def Cell.count (c : Cell) : ℕ := match c.layers with
  | none => 1
  | some ls => 1 + (ls.map List.length).sum

/-- One layer after `k` commands. -/
def layerAt' (B : SMaker) (W : Truth) (r : Life) (t : Term) (k : ℕ) (ps : List PaperText.Below.Pt) : LayerSt B := ⟨ps.toArray, chairAt B W r (fstG r.G t ps) k, chairAt B W r (sndG r.G t ps) k⟩

/-- One rectangle after `k` commands. -/
def cellAt (B Lw : SMaker) (W : Truth) (r : Life) (k : ℕ) (c : Cell) : CellSt B Lw := ⟨c, c.count, match c.layers with
  | none => .inl (chairAt Lw W r (lowG r.G c.box) k)
  | some ls => .inr (ls.map (layerAt' B W r c.box k))⟩

theorem cellT_val (c : Cell) : (cellT B Lw r.G c).val = cellAt B Lw W r 0 c := by
  have e : ∀ (A : SMaker) (G : Given), chairAt A W r G 0 = newChair A G := fun A G => by simp [chairAt, Chair.run, newChair]
  unfold cellT cellAt Cell.count layerAt'
  simp only [val_bind, cellGivenT_val]
  cases c.layers with
  | none => simp only [val_bind, val_pure, e]; rfl
  | some ls =>
    simp only [val_bind, val_pure, mapS_val, layerT_val, List.map_map, e]
    congr 3

theorem cell_step (h : r.Right W) {c : ℕ × Cmd} (hc : r.cs[k]? = some c) (q : Cell) : ((cellAt B Lw W r k q).step r.G.sd r.G.I.g c.1 c.2).val = cellAt B Lw W r (k + 1) q := by
  unfold CellSt.step cellAt layerAt'
  rw [h.seed]
  cases q.layers with
  | none => simp only [val_bind, val_pure, chairAt_succ hc]
  | some ls =>
    simp only [val_bind, val_pure, mapS_val, List.map_map, chairAt_succ hc]
    congr 2

/-- **The state after `k` commands.** -/
theorem cross_play (h : r.Right W) : ∀ k, r.gplay (crossOf cells B Lw) k = (⟨r.G, ((cells r.G).val.map (cellAt B Lw W r k)).toArray⟩ : CrossState B Lw)
  | 0 => by
    show ((crossOf cells B Lw).birth r.G).val = _
    simp only [crossOf, val_bind, val_pure, mapS_val, cellT_val (W := W)]
    rfl
  | k + 1 => by
    have ih := cross_play h k
    cases hc : r.cs[k]? with
    | none =>
      have e : r.gplay (crossOf cells B Lw) (k + 1) = r.gplay (crossOf cells B Lw) k := by show (match r.cs[k]? with | some c => _ | none => _) = _; rw [hc]
      have e' : ∀ (A : SMaker) (G : Given), chairAt A W r G (k + 1) = chairAt A W r G k := fun A G => by unfold chairAt; rw [List.take_add_one, hc]; simp
      have e2 : cellAt B Lw W r (k + 1) = cellAt B Lw W r k := funext fun q => by unfold cellAt layerAt'; simp only [e']
      rw [e, ih, e2]
    | some c =>
      have e : r.gplay (crossOf cells B Lw) (k + 1) = ((crossOf cells B Lw).act (r.gplay (crossOf cells B Lw) k) c.1 c.2).val.1 := by show (match r.cs[k]? with | some c => _ | none => _) = _; rw [hc]
      rw [e, ih]
      simp only [crossOf, val_bind, val_pure, mapS_val, List.map_map]
      have : ((fun q => (CellSt.step r.G.sd r.G.I.g c.1 c.2 q).val) ∘ cellAt B Lw W r k) = cellAt B Lw W r (k + 1) := funext fun q => cell_step h hc q
      rw [this]
      rfl

/-! ### The view -/

/-- The term of a rectangle after `k` commands. -/
def termAt (B Lw : SMaker) (W : Truth) (r : Life) (k : ℕ) (c : Cell) : TermView := (cellAt B Lw W r k c).view W.n

/-- The state in the words of the view. -/
def stAt (B Lw : SMaker) (cells : Given → Steps (List Cell)) (W : Truth) (r : Life) (k : ℕ) : CrossState B Lw := ⟨r.G, ((cells r.G).val.map (cellAt B Lw W r k)).toArray⟩

theorem st_get (j : ℕ) : (stAt B Lw cells W r k).cells[j]? = ((cells r.G).val[j]?).map (cellAt B Lw W r k) := by unfold stAt; simp

theorem st_size : (stAt B Lw cells W r k).cells.size = (cells r.G).val.length := by unfold stAt; simp

theorem term_at (h : r.Right W) (j : ℕ) : ((stAt B Lw cells W r k).view.term j).val = ((cells r.G).val[j]?).map (termAt B Lw W r k) := by
  have n : (stAt B Lw cells W r k).G.sd.n = W.n := by show r.G.sd.n = W.n; rw [h.seed]; rfl
  unfold CrossState.view termAt
  simp only [val_bind, st_get, n]
  cases (cells r.G).val[j]? <;> simp

theorem term_some (h : r.Right W) {j : ℕ} {τ : TermView} : ((stAt B Lw cells W r k).view.term j).val = some τ ↔ ∃ c, (cells r.G).val[j]? = some c ∧ τ = termAt B Lw W r k c := by
  rw [term_at h, Option.map_eq_some_iff]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, c.symm⟩, fun ⟨a, b, c⟩ => ⟨a, b, c.symm⟩⟩

theorem term_cost (j : ℕ) {ω : ℕ} (many : ∀ c ∈ (cells r.G).val, ∀ ls, c.layers = some ls → ls.length ≤ ω) : ((stAt B Lw cells W r k).view.term j).cost ≤ ω + 2 := by
  unfold CrossState.view
  simp only [cost_bind, val_bind, cost_tick, st_get]
  cases e : (cells r.G).val[j]? with
  | none => simp
  | some c =>
    have hc : c ∈ (cells r.G).val := List.mem_of_getElem? e
    simp only [Option.map_some, cost_bind, cost_pure, mapS_cost, cost_tick, Nat.add_zero]
    unfold cellAt
    cases l : c.layers with
    | none => simp
    | some ls => have := many c hc ls l; simp [Function.comp_def]; omega

theorem cellNums_spec : ∀ (k : ℕ) (l : List ℕ), (cellNums k l).val = List.range k ++ l ∧ (cellNums k l).cost = k + 1
  | 0, l => ⟨rfl, rfl⟩
  | k + 1, l => by
    obtain ⟨h1, h2⟩ := cellNums_spec k (k :: l)
    simp only [cellNums, val_bind, cost_bind, cost_tick, h1, h2, List.range_succ, List.append_assoc, List.singleton_append]
    exact ⟨trivial, by omega⟩

theorem named_val (p : CellSt B Lw → Bool) : ((stAt B Lw cells W r k).named p).val = (List.range (stAt B Lw cells W r k).cells.size).filter fun i => ((stAt B Lw cells W r k).cells[i]?).any p := by
  have up := cellNums_spec (stAt B Lw cells W r k).cells.size []
  rw [List.append_nil] at up
  unfold CrossState.named
  simp only [val_bind, up.1, val_filterL]

theorem named_at (p : CellSt B Lw → Bool) : ((stAt B Lw cells W r k).named p).val.Nodup ∧ ((stAt B Lw cells W r k).named p).cost = 2 * (cells r.G).val.length + 2 ∧
    ∀ j, j ∈ ((stAt B Lw cells W r k).named p).val ↔ ∃ c, (cells r.G).val[j]? = some c ∧ p (cellAt B Lw W r k c) = true := by
  unfold CrossState.named
  have up := cellNums_spec (stAt B Lw cells W r k).cells.size []
  rw [List.append_nil] at up
  simp only [val_bind, cost_bind, up.1, up.2]
  refine ⟨List.nodup_range.filter _, by simp only [cost_filterL, List.length_range, st_size]; omega, fun j => ?_⟩
  rw [val_filterL, List.mem_filter, List.mem_range, st_size, st_get]
  constructor
  · rintro ⟨-, h2⟩
    cases e : (cells r.G).val[j]? with
    | none => rw [e] at h2; cases h2
    | some c => rw [e] at h2; exact ⟨c, rfl, h2⟩
  · rintro ⟨c, e, h2⟩
    exact ⟨(List.getElem?_eq_some_iff.1 e).1, by rw [e]; exact h2⟩

end RangeLIS.Short
