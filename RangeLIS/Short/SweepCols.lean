import RangeLIS.Short.SweepDesk

/-!
# Short proof: the one-column structures of all layers, and the terms of a group by their corners

**Paper:** `lem:sweep`, *Line 1*: "The structures of lem:one-column cost `≲ 1 + W` as well."

`termsT` puts for each term of a group its record and the structures of its layers into a dictionary.  A layer without pivots gets none (`blank`).
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Term Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf.Meet (Mat)
open DynLIS.CubeOuter (lg)
open Pass (Term)

/-- The questions of lem:one-column to the two columns `C₀` (`false`) and `C₁` (`true`). -/
abbrev Cols := Bool → ℤ → ℤ → ℤ → Steps (ℤ × ℤ)

/-- The two structures of one layer. -/
def colT (t : Term) (l : LayerView) : Steps Cols :=
  if l.ps.size = 0 then do tick; return fun _ _ _ _ => return (0, 0)
  else do
    let U ← buildCol l.fst.old (fun p => l.snd.old p t.C₀) t.X₀ t.X₁ 1 l.W t.C₀
    let V ← buildCol l.fst.old (fun p => l.snd.old p t.C₁) t.X₀ t.X₁ 1 l.W t.C₁
    return fun e => match e with
      | false => pickCol l.fst.old (fun p => l.snd.old p t.C₀) t.X₀ t.X₁ 1 l.W t.C₀ U
      | true => pickCol l.fst.old (fun p => l.snd.old p t.C₁) t.X₀ t.X₁ 1 l.W t.C₁ V

def layerColsT (t : Term) : List LayerView → Steps (List Cols)
  | [] => do tick; return []
  | l :: ls => do
    tick
    let c ← colT t l
    let r ← layerColsT t ls
    return c :: r

def termColsT (τ : TermView) : Steps (List Cols) := match τ.body with
  | .ord _ => do tick; return []
  | .high ls => layerColsT τ.box ls

/-- The element number `q`. -/
def nthT {α : Type} : List α → ℕ → Steps (Option α)
  | [], _ => do tick; return none
  | a :: _, 0 => do tick; return some a
  | _ :: l, q + 1 => do tick; nthT l q

theorem nthT_spec {α : Type} : ∀ (l : List α) (q : ℕ), (nthT l q).val = l[q]? ∧ (nthT l q).cost ≤ l.length + 1
  | [], q => by simp [nthT]
  | a :: l, 0 => by simp [nthT]
  | a :: l, q + 1 => by
    obtain ⟨h1, h2⟩ := nthT_spec l q
    simp only [nthT, val_bind, cost_bind, cost_tick, List.getElem?_cons_succ, List.length_cons]
    exact ⟨h1, by omega⟩

/-- The records of the terms of the list, by their corners. -/
def termsT (n m : ℕ) (V : GView) : List ℕ → Dic (TermView × List Cols) → Steps (Dic (TermView × List Cols))
  | [], D => do tick; return D
  | j :: L, D => do
    tick
    let τ ← V.term j
    match τ with
    | none => termsT n m V L D
    | some τ => do
      let c ← termColsT τ
      let D' ← Dic.putT (τ, c) m (corner n τ.box) D
      termsT n m V L D'

variable {n m ω : ℕ} {V : GView}

theorem terms_spec (hC : Corners n m V) (hω : ∀ j, (V.term j).cost ≤ ω) {c : ℕ} (hc : ∀ j τ, (V.term j).val = some τ → (termColsT τ).cost ≤ c * τ.count) : ∀ (L L₀ : List ℕ) (D : Dic (TermView × List Cols)),
    (∀ j ∈ L₀, ∀ τ, (V.term j).val = some τ → (Dic.getT m (corner n τ.box) D).val = some (τ, (termColsT τ).val)) → let r := termsT n m V L D
      (∀ j ∈ L₀ ++ L, ∀ τ, (V.term j).val = some τ → (Dic.getT m (corner n τ.box) r.val).val = some (τ, (termColsT τ).val)) ∧
        r.cost ≤ L.length * (ω + m + 2) + c * (L.map fun j => (((V.term j).val.map TermView.count).getD 0)).sum + 1
  | [], L₀, D, h => ⟨by rw [List.append_nil]; exact h, by simp [termsT]⟩
  | j :: L, L₀, D, h => by
    have w := hω j
    have as : L₀ ++ j :: L = (L₀ ++ [j]) ++ L := by simp
    rw [as]
    cases e : (V.term j).val with
    | none =>
      have ev : (termsT n m V (j :: L) D).val = (termsT n m V L D).val ∧ (termsT n m V (j :: L) D).cost = 1 + ((V.term j).cost + (termsT n m V L D).cost) := by
        constructor
        · simp only [termsT, val_bind, e]
        · simp only [termsT, cost_bind, e, cost_tick]
      obtain ⟨a1, a2⟩ := terms_spec hC hω hc L (L₀ ++ [j]) D fun x hx τ hτ => by
        rcases List.mem_append.1 hx with hx | hx
        · exact h x hx τ hτ
        · rw [List.mem_singleton] at hx; subst hx; rw [e] at hτ; exact absurd hτ (by simp)
      intro r
      rw [show r.val = _ from ev.1, show r.cost = _ from ev.2]
      refine ⟨a1, ?_⟩
      rw [List.map_cons, List.sum_cons, e, List.length_cons]; simp only [Option.map_none, Option.getD_none, zero_add]
      rw [Nat.add_mul, one_mul]; omega
    | some τ =>
      obtain ⟨D', hD'⟩ : ∃ D', D' = (Dic.putT (τ, (termColsT τ).val) m (corner n τ.box) D).val := ⟨_, rfl⟩
      have ev : (termsT n m V (j :: L) D).val = (termsT n m V L D').val ∧
          (termsT n m V (j :: L) D).cost = 1 + ((V.term j).cost + ((termColsT τ).cost + ((Dic.putT (τ, (termColsT τ).val) m (corner n τ.box) D).cost + (termsT n m V L D').cost))) := by
        rw [hD']
        constructor
        · simp only [termsT, val_bind, e]
        · simp only [termsT, cost_bind, val_bind, e, cost_tick]
      have pc := Dic.putT_cost (τ, (termColsT τ).val) m (corner n τ.box) D
      obtain ⟨a1, a2⟩ := terms_spec hC hω hc L (L₀ ++ [j]) D' fun x hx σ hσ => by
        rw [hD', Dic.getT_putT _ m _ _ D (hC.1 j τ e) (hC.1 x σ hσ)]
        by_cases c : corner n σ.box = corner n τ.box
        · obtain rfl := hC.2 x j σ τ hσ e c
          obtain rfl := Option.some.inj (e.symm.trans hσ)
          rw [if_pos rfl]
        · rw [if_neg c]
          rcases List.mem_append.1 hx with hx | hx
          · exact h x hx σ hσ
          · rw [List.mem_singleton] at hx; subst hx
            exact absurd (by rw [Option.some.inj (e.symm.trans hσ)]) c
      have cc := hc j τ e
      intro r
      rw [show r.val = _ from ev.1, show r.cost = _ from ev.2]
      refine ⟨a1, ?_⟩
      rw [List.map_cons, List.sum_cons, e, List.length_cons]; simp only [Option.map_some, Option.getD_some]
      rw [Nat.add_mul, one_mul, Nat.mul_add c]; omega

/-! ### They are right -/

theorem layerCols_val (t : Term) : ∀ ls : List LayerView, (layerColsT t ls).val = ls.map (fun l => (colT t l).val) ∧ (layerColsT t ls).cost = (ls.map fun l => (colT t l).cost + 1).sum + 1
  | [] => by simp [layerColsT]
  | l :: ls => by
    obtain ⟨h1, h2⟩ := layerCols_val t ls
    simp only [layerColsT, val_bind, cost_bind, val_pure, cost_pure, cost_tick, h1, h2, List.map_cons, List.sum_cons]
    exact ⟨trivial, by omega⟩

/-- **The one-column structures of a term**: `≲ 1 + ω + ψ` time, where `ω` bounds the number of layers. -/
theorem term_cols (a : ℕ) : ∃ e, ∀ (b : ℕ) (W : Truth) (J : Place) (u D κ cφ cρ : ℕ) (fin : Prop) (τ : TermView), W.Ok b → J.Ok W → τ.Good W J u D (L W.n ^ a) κ cφ cρ fin →
    (termColsT τ).cost ≤ L W.n ^ e * τ.count ∧ ∀ ls, τ.body = .high ls → ∀ (q : ℕ) (l : LayerView), ls[q]? = some l → 1 ≤ l.ps.size →
      ∃ c, (termColsT τ).val[q]? = some c ∧ ∀ x, τ.box.Site x → Picks (c false x) (fun p => (l.at_ W J u).fl x p + (l.at_ W J u).sl p τ.box.C₀) (L W.n ^ e) 1 l.W ∧
        Picks (c true x) (fun p => (l.at_ W J u).fl x p + (l.at_ W J u).sl p τ.box.C₁) (L W.n ^ e) 1 l.W := by
  obtain ⟨q₀, H⟩ := col_build a
  refine ⟨q₀ + a + 3, fun b W J u D κ cφ cρ fin τ hW hI h => ?_⟩
  have L6 := Text.six_le W.n
  have hω : 1 ≤ L W.n ^ a := Nat.one_le_pow _ _ (by omega)
  have one : 1 ≤ L W.n ^ q₀ := Nat.one_le_pow _ _ (by omega)
  have big : L W.n ^ q₀ ≤ L W.n ^ (q₀ + a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have fine := term_fine hI h le_rfl
  unfold termColsT
  cases e : τ.body with
  | ord s =>
    refine ⟨?_, fun ls h => absurd h (by simp)⟩
    simp only [cost_bind, cost_tick, cost_pure, add_zero]
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (by have := count_pos τ; omega))
  | high ls =>
    obtain ⟨v1, v2⟩ := layerCols_val τ.box ls
    obtain ⟨-, l1, l2, -⟩ := h.high ls e
    have key : ∀ l ∈ ls, l.ps.size ≠ 0 → (colT τ.box l).cost ≤ 2 * (L W.n ^ q₀ * (1 + l.ps.size)) ∧ ∀ x, τ.box.Site x →
        Picks ((colT τ.box l).val false x) (fun p => (l.at_ W J u).fl x p + (l.at_ W J u).sl p τ.box.C₀) (L W.n ^ q₀) 1 l.W ∧
        Picks ((colT τ.box l).val true x) (fun p => (l.at_ W J u).fl x p + (l.at_ W J u).sl p τ.box.C₁) (L W.n ^ q₀) 1 l.W := fun l hl h0 => by
      have T := layer_rec hW hI h hω le_rfl e hl h0
      have sl := T.slab
      have w1 : (1 : ℤ) ≤ l.W := sl.pivots.1
      have w2 : l.W - 1 ≤ W.n := sl.pivots.2
      have col := fun (z : ℤ) (hz : τ.box.C₀ ≤ z ∧ z ≤ τ.box.C₁) => H W.n τ.box.X₀ τ.box.X₁ 1 l.W z (l.at_ W J u).fl (fun p => (l.at_ W J u).sl p z) l.fst.old (fun p => l.snd.old p z) w1 w2 fine.sites.2.1 T.drops.rising
        (fun x p h1 h2 h3 h4 => T.drops.reads x p (feas_full.2 ⟨⟨h1, h2⟩, h3, h4⟩)) fun p h1 h2 => T.reads p z (feas_full.2 ⟨⟨h1, h2⟩, hz⟩)
      obtain ⟨c1, c2⟩ := col τ.box.C₀ ⟨le_rfl, h.box.2⟩
      obtain ⟨d1, d2⟩ := col τ.box.C₁ ⟨h.box.2, le_rfl⟩
      have ev : colT τ.box l = _ := if_neg h0
      have wc : ∀ {x : ℕ}, (x : ℤ) ≤ L W.n ^ q₀ * (1 + (l.W - 1 + 1)) → x ≤ L W.n ^ q₀ * (1 + l.ps.size) := fun {x} h => by
        zify; refine h.trans (le_of_eq ?_); show _ * (1 + ((l.ps.size : ℤ) - 1 + 1)) = _; ring
      rw [ev]
      simp only [val_bind, cost_bind, val_pure, cost_pure, add_zero]
      have := wc c1; have := wc d1
      exact ⟨by omega, fun x hx => ⟨c2 x hx.1 hx.2, d2 x hx.1 hx.2⟩⟩
    constructor
    · show (layerColsT τ.box ls).cost ≤ _
      have each : ∀ l ∈ ls, (colT τ.box l).cost + 1 ≤ 3 * L W.n ^ q₀ * (1 + l.ps.size) := fun l hl => by
        by_cases h0 : l.ps.size = 0
        · have : (colT τ.box l).cost = 1 := by unfold colT; rw [if_pos h0]; rfl
          rw [this, h0]; omega
        · have := (key l hl h0).1
          nlinarith
      have sum : ∀ l : List LayerView, (∀ x ∈ l, x ∈ ls) → (l.map fun l => (colT τ.box l).cost + 1).sum ≤ 3 * L W.n ^ q₀ * (l.length + (l.map fun l => l.ps.size).sum) := fun l => by
        induction l with
        | nil => simp
        | cons x l ih =>
          intro hl
          have a1 := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
          have a2 := each x (hl x List.mem_cons_self)
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          nlinarith
      have s := sum ls fun _ h => h
      have ec : τ.count = 1 + (ls.map fun l => l.ps.size).sum := by unfold TermView.count; rw [e]
      rw [v2, ec]
      set S := (ls.map fun l => l.ps.size).sum
      have c1 : 3 * L W.n ^ q₀ * (ls.length + S) ≤ 3 * L W.n ^ q₀ * (L W.n ^ a * (1 + S)) := Nat.mul_le_mul_left _ (by nlinarith)
      have c2 : 1 ≤ L W.n ^ q₀ * (L W.n ^ a * (1 + S)) := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc _ ≤ 4 * (L W.n ^ q₀ * (L W.n ^ a * (1 + S))) := by nlinarith
        _ ≤ L W.n ^ 3 * (L W.n ^ q₀ * (L W.n ^ a * (1 + S))) := Nat.mul_le_mul_right _ (by nlinarith [Nat.pow_le_pow_left L6 3])
        _ = _ := by rw [pow_add, pow_add]; ring
    · intro ls' e' q l hq h1
      obtain rfl : ls = ls' := Body.high.inj e'
      obtain ⟨-, k⟩ := key l (List.mem_of_getElem? hq) (by omega)
      refine ⟨(colT τ.box l).val, ?_, fun x hx => ⟨(k x hx).1.dear big, (k x hx).2.dear big⟩⟩
      show (layerColsT τ.box ls).val[q]? = _
      rw [v1, List.getElem?_map, hq]; rfl

end RangeLIS.Short
