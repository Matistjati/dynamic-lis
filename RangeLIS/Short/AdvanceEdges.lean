import RangeLIS.Short.AdvanceGroup
import RangeLIS.Short.AdvanceColdLayer

/-!
# Short proof: (D3) for the new date

**Paper:** `lem:advance`: "For each marked layer we build the two structures of lem:one-column again."

`edges_spec`: the terms that are not marked have the same legs at both dates; for the marked ones the structures are built anew, in time `≲` the number of their pivots (`layerSum`).
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Low (Near)
open RangeLIS.Curve.Text (L)

/-- The number of pivots of a list of layers. -/
def pivotsOf (ls : List LayerView) : ℕ := (ls.map fun l => l.ps.size).sum

/-- **The marked layers of one term.** -/
theorem colsAll_spec (e : ℕ) : ∃ q, ∀ (n κ : ℕ) (W : Truth) (J : Place) (u D ω : ℕ) (t : Pass.Term) (k : ℕ), t.C₀ ≤ t.C₁ → t.X₁ - t.X₀ ≤ n → ω ≤ L n ^ e → L n ^ q ≤ κ →
    ∀ (ls : List LayerView) (Rs : List LRec), (∀ l ∈ ls, l.Good W J u D ω ω ω ω True t k ∧ l.ps.size ≤ n) → ls.length = Rs.length →
    let r := ASt.colsAllT t ls Rs
    LayersCols κ t W J D ls r.val ∧ List.Forall₂ (fun (R R' : LRec) => R'.one = R.one ∧ R'.two = R.two) Rs r.val ∧ r.cost ≤ L n ^ q * (2 * ls.length + pivotsOf ls + 1) := by
  obtain ⟨q, h⟩ := cols_spec e
  refine ⟨q + 1, fun n κ W J u D ω t k tc tx hω hκ => ?_⟩
  have L6 := Text.six_le n
  have L1 : 1 ≤ L n ^ q := Nat.one_le_pow _ _ (by omega)
  have Lq : L n ^ q * 6 ≤ L n ^ (q + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ L6
  have Lκ : L n ^ q ≤ κ := by omega
  intro ls
  induction ls with
  | nil =>
    intro Rs _ e
    cases Rs with
    | cons => simp at e
    | nil => simp only [ASt.colsAllT, val_bind, cost_bind, val_pure, cost_pure, cost_tick]; exact ⟨.nil, .nil, by simp [pivotsOf]; omega⟩
  | cons l ls ih =>
    intro Rs g e
    cases Rs with
    | nil => simp at e
    | cons R Rs =>
      have i := ih Rs (fun l' q => g l' (List.mem_cons_of_mem _ q)) (by simpa using e)
      dsimp only at i ⊢
      simp only [ASt.colsAllT, val_bind, cost_bind, val_pure, cost_pure, cost_tick, List.length_cons]
      generalize ASt.colsAllT t ls Rs = S at i
      obtain ⟨i1, i2, i3⟩ := i
      have pe : pivotsOf (l :: ls) = l.ps.size + pivotsOf ls := by simp [pivotsOf]
      have ex : L n ^ (q + 1) * (2 * (ls.length + 1) + pivotsOf (l :: ls) + 1) = L n ^ (q + 1) * (2 * ls.length + pivotsOf ls + 1) + L n ^ (q + 1) * (2 + l.ps.size) := by rw [pe]; ring
      obtain ⟨g1, g2⟩ := g l List.mem_cons_self
      have ey : L n ^ q * 6 * (2 + l.ps.size) ≤ L n ^ (q + 1) * (2 + l.ps.size) := Nat.mul_le_mul_right _ Lq
      have ez : L n ^ q * 6 * (2 + l.ps.size) = 6 * (L n ^ q * (1 + l.ps.size)) + 6 * L n ^ q := by ring
      by_cases s : l.ps.size = 0
      · simp only [ASt.colsNewT, if_pos s, val_bind, cost_bind, val_pure, cost_pure, cost_tick]
        exact ⟨.cons (fun w => by omega) i1, .cons ⟨rfl, rfl⟩ i2, by omega⟩
      · have W1 : l.W = l.ps.size := rfl
        have c := h n t l.W _ _ l.fst.new l.snd.new tc tx (by omega) (by omega) g1.fst.rising.2 (fun p j f => ((g1.fst.new trivial) p j f).imp id fun x => x.trans hω) (fun p j f => ((g1.snd.new trivial) p j f).imp id fun x => x.trans hω)
        dsimp only at c
        simp only [ASt.colsNewT, if_neg s, val_bind, cost_bind, val_pure, cost_pure]
        rw [W1] at c
        generalize colsT t (l.ps.size : ℤ) l.fst.new l.snd.new = E at c
        obtain ⟨c1, c2⟩ := c
        rw [Int.toNat_natCast] at c2
        exact ⟨.cons (fun _ x hx => ⟨(c1 x hx).1.dear Lκ, (c1 x hx).2.dear Lκ⟩) i1, .cons ⟨rfl, rfl⟩ i2, by omega⟩

/-- A record whose cells are the same. -/
theorem cells_same {n κ a : ℕ} {W : Truth} {J : Place} {i₀ i₁ : ℤ} {t : Pass.Term} : ∀ {ls : List LayerView} {Rs Rs' : List LRec}, List.Forall₂ (fun (R R' : LRec) => R'.one = R.one ∧ R'.two = R.two) Rs Rs' →
    (LayersFit n κ a t i₀ i₁ ls Rs → LayersFit n κ a t i₀ i₁ ls Rs') ∧ ∀ D i N, LayersAt κ a t W J D i N ls Rs → LayersAt κ a t W J D i N ls Rs'
  | [], _, _, .nil => ⟨fun h => h, fun _ _ _ h => h⟩
  | _ :: _, _, _, .nil => ⟨fun h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
  | [], _, _, .cons _ _ => ⟨fun h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
  | l :: ls, _, _, .cons e es => by
    obtain ⟨y, b⟩ := cells_same (n := n) (κ := κ) (a := a) (W := W) (J := J) (i₀ := i₀) (i₁ := i₁) (t := t) (ls := ls) es
    refine ⟨fun h => ?_, fun D i N h => ?_⟩
    · cases h with | cons x xs => exact .cons ⟨⟨by rw [e.1]; exact x.1.1, by rw [e.2]; exact x.1.2⟩, fun s => ⟨by rw [e.1]; exact (x.2 s).one, by rw [e.2]; exact (x.2 s).two⟩⟩ (y xs)
    · cases h with | cons x xs => exact .cons (fun s => ⟨by rw [e.1]; exact (x s).1, by rw [e.2]; exact (x s).2⟩) (b D i N xs)

/-- **One marked term.** -/
theorem edge_rec (e : ℕ) : ∃ q, ∀ (n κ a : ℕ) (W : Truth) (J : Place) (u D ω : ℕ) (τ : TermView) (r : TRec) (i₀ i₁ : ℤ) (dt : ℤ → ℕ) (w : Pass.Term → ℤ → ℤ → ℤ), τ.Good W J u D ω ω ω ω True → J.e - J.d ≤ n → (∀ ls, τ.body = .high ls → ∀ l ∈ ls, l.ps.size ≤ n) →
    ω ≤ L n ^ e → L n ^ q ≤ κ → RecOk n κ a W J i₀ i₁ u dt w τ r →
    let r' := ASt.edgeRecT τ r
    RecOk n κ a W J i₀ i₁ D dt w τ r'.val ∧ r'.cost ≤ L n ^ q * τ.count := by
  obtain ⟨q, h⟩ := colsAll_spec e
  refine ⟨q + e + 2, fun n κ cl W J u D ω τ r i₀ i₁ dt w g hn hp hω hκ hr => ?_⟩
  have L6 := Text.six_le n
  have hκ' : L n ^ q ≤ κ := (Nat.pow_le_pow_right (by omega) (by omega)).trans hκ
  have f := hr.fits
  have nw := hr.now
  unfold TRec.Fits at f
  unfold TRec.At at nw
  dsimp only
  unfold ASt.edgeRecT TermView.count
  cases b : τ.body with
  | ord s =>
    rw [b] at f nw
    cases r with
    | high => exact f.elim
    | ord K =>
      refine ⟨⟨hr.fits, hr.now, ?_⟩, Nat.zero_le _⟩
      unfold TRec.Cols; rw [b]; trivial
  | high ls =>
    rw [b] at f nw
    cases r with
    | ord => exact f.elim
    | high Rs =>
      obtain ⟨-, l1, l2, g', -⟩ := g.high ls b
      have bx := g.box
      have a := h n κ W J u D ω τ.box _ bx.2 (by have := bx.1.x₀; have := bx.1.x₁; omega) hω hκ' ls Rs (fun l hl => ⟨g' l hl, hp ls b l hl⟩) f.length_eq
      dsimp only at a f nw
      simp only [val_bind, cost_bind, val_pure, cost_pure, add_zero]
      generalize ASt.colsAllT τ.box ls Rs = S at a
      obtain ⟨a1, a2, a3⟩ := a
      obtain ⟨c1, c2⟩ := cells_same (n := n) (κ := κ) (a := cl) (W := W) (J := J) (i₀ := i₀) (i₁ := i₁) (t := τ.box) (ls := ls) a2
      refine ⟨⟨by unfold TRec.Fits; rw [b]; exact c1 f, fun i j1 j2 => by unfold TRec.At; rw [b]; exact c2 _ _ _ (nw i j1 j2), by unfold TRec.Cols; rw [b]; exact a1⟩, ?_⟩
      have ll : ls.length ≤ L n ^ e := l2.trans hω
      have L1 : 1 ≤ L n ^ e := Nat.one_le_pow _ _ (by omega)
      have w3 : 2 * ls.length + pivotsOf ls + 1 ≤ L n ^ e * 36 * (1 + pivotsOf ls) := by nlinarith [Nat.zero_le (pivotsOf ls)]
      calc _ ≤ L n ^ q * (2 * ls.length + pivotsOf ls + 1) := a3
        _ ≤ L n ^ q * (L n ^ e * (L n ^ 2) * (1 + pivotsOf ls)) := Nat.mul_le_mul_left _ (w3.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by nlinarith))))
        _ = _ := by unfold pivotsOf; ring

end RangeLIS.Short
