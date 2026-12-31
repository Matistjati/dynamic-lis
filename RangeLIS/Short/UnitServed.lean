import RangeLIS.Short.UnitPlace
import RangeLIS.Short.CellsRows

/-!
# Short proof, units, part 2: what a unit of the height tree offers

**Paper:** `sec:sizes`, `lem:suspend` ("In its place stands one ordinary term … its helper is that of the structure for the date `τ₀`").

`Served`: the claims of a part with terms for *one* life, at all its dates: values, not times.  Leaf units and crossing units have it by their contracts (`ViewClaims.served`); **`sole_served`**: the structure for a fixed date has it, too, with one term on all pairs of the unit.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve (full feas_full)
open RangeLIS.Curve.Ind (Place Truth)
open Pass (Term Placed)

variable {b k ω K : ℕ} {W : Truth} {r : Life} {E : Env}

open Classical in
/-- **The claims for one life**; `cF`, `cR`: factors of the flags and of the price in a period. -/
structure Served (M : GMaker) (W : Truth) (r : Life) (ω K cF cR : ℕ) (Dom : ℤ → ℤ → Prop) : Prop where
  view : ∀ k ≤ r.cs.length, (M.view (r.gplay M k)).Good W r.G.I (r.saved k) (r.date k) ω (if r.fin k then ω else K) (if r.fin k then ω else K * cF) (if r.fin k then ω else K * K * cR) (r.fin k) Dom r.G.src r.G.i₀
  first : ∀ j τ, ((M.view (r.gplay M 0)).term j).val = some τ → Fresh W r.G.I r.G.I.D₀ τ
  fresh : ∀ k c, r.cs[k]? = some c → let new := (M.act (r.gplay M k) c.1 c.2).val.2
    new.Nodup ∧ ∀ j τ, ((M.view (r.gplay M (k + 1))).term j).val = some τ →
      if j ∈ new then Fresh W r.G.I (r.saved (k + 1)) τ ∧ ((M.view (r.gplay M k)).term j).val = none
      else ∃ τ₀, ((M.view (r.gplay M k)).term j).val = some τ₀ ∧ Stays τ₀ τ
  plain : ∀ k D v, r.cs[k]? = some (D, .event v) → ∀ j ∈ (M.act (r.gplay M k) D (.event v)).val.2, ∀ τ, ((M.view (r.gplay M (k + 1))).term j).val = some τ → ∃ s, τ.body = .ord s
  narrow : ∀ k ≤ r.cs.length, ∀ j τ ls, ((M.view (r.gplay M k)).term j).val = some τ → τ.body = .high ls → ∀ l ∈ ls, l.ps.size ≤ ω * r.G.N.S
  size : ∀ k ≤ r.cs.length, ((M.view (r.gplay M k)).all.val.map fun j => ((((M.view (r.gplay M k)).term j).val.map TermView.size).getD 0)).sum ≤ K * (1 + (r.G.Z.length + r.events k) / r.G.N.S)

theorem _root_.RangeLIS.Short.ViewClaims.served {M : GMaker} {P : Truth → Life → Prop} {B : Life → ℕ} {y : Life → ℕ → ℕ} {Dom : Given → ℤ → ℤ → Prop} {cF cR : Life → ℕ}
    (H : ViewClaims E ω K M P B y Dom cF cR) (ok : r.Ok W E) (p : P W r) : Served M W r ω K (cF r) (cR r) (Dom r.G) :=
  ⟨H.view W r ok p, H.first W r ok p, H.fresh W r ok p, H.plain W r ok p, H.narrow W r ok p, H.size W r ok p⟩

/-! ### Has an event concerned it? -/

def hitOf : List (ℕ × Cmd) → Bool := fun l => l.foldl (fun x c => match c.2 with | .event _ => true | .finish => x | .renew => false) false

theorem hitOf_succ {c : ℕ × Cmd} (h : r.cs[k]? = some c) : hitOf (r.cs.take (k + 1)) = match c.2 with | .event _ => true | .finish => hitOf (r.cs.take k) | .renew => false := by
  unfold hitOf; rw [List.take_add_one, h]; simp

theorem saved_date (hr : r.Right W) : ∀ {k : ℕ}, k ≤ r.cs.length → r.G.I.D₀ ≤ r.saved k ∧ r.saved k ≤ r.date k
  | 0, _ => ⟨le_rfl, le_rfl⟩
  | k + 1, hk => by
    have hc : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem (by omega)
    have ih := saved_date hr (Nat.le_of_succ_le hk)
    have le := date_le hr hc le_rfl
    rw [saved_succ hc, date_succ hc]
    split_ifs
    · exact ⟨le.1.trans le.2.1, le_rfl⟩
    · exact ⟨ih.1, ih.2.trans le.2.1⟩

theorem hit_iff (hr : r.Right W) : ∀ {k : ℕ}, k ≤ r.cs.length → (hitOf (r.cs.take k) = true ↔ 0 < (r.G.I.own W (r.saved k) (r.date k)).length)
  | 0, _ => by
    have : r.G.I.own W (r.saved 0) (r.date 0) = [] := Place.own_self _
    rw [this]; simp [hitOf]
  | k + 1, hk => by
    have hc : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem (by omega)
    obtain ⟨⟨D', c⟩, hc'⟩ : ∃ c, c = r.cs[k] := ⟨_, rfl⟩
    rw [← hc'] at hc
    have ih := hit_iff hr (Nat.le_of_succ_le hk)
    have le := date_le hr hc le_rfl
    have sd := saved_date hr (Nat.le_of_succ_le hk)
    have nx := dated_next hr hc
    rw [hitOf_succ hc, saved_succ hc, date_succ hc]
    cases c with
    | event v =>
      show true = true ↔ 0 < (r.G.I.own W (r.saved k) D').length
      refine iff_of_true rfl ?_
      rw [Place.own_split sd.2 le.2.1, List.length_append]
      have : r.G.I.own W (r.date k) D' ≠ [] := fun e => by
        have := (own_flat le.2.1).2 e
        rw [show r.G.I.dated W (r.date k) D' = [(D', v)] from nx] at this; cases this
      exact Nat.add_pos_right _ (List.length_pos_iff.2 this)
    | finish =>
      show hitOf _ = true ↔ 0 < (r.G.I.own W (r.saved k) D').length
      rw [ih, Place.own_split sd.2 le.2.1, (own_flat le.2.1).1 (show r.G.I.dated W (r.date k) D' = [] from nx), List.append_nil]
    | renew =>
      show false = true ↔ 0 < (r.G.I.own W D' D').length
      rw [Place.own_self]; simp

/-! ### The structure for a fixed date -/

theorem idle_good {i₀ d e : ℤ} {ω κ φ ρ k : ℕ} {A B : Mat} {fin : Prop} (hκ : 1 ≤ κ) : idleSide.Good (full i₀ (i₀ - 1) d e) A B k ω κ φ ρ fin := by
  have none_ : ∀ p j, ¬ (full i₀ (i₀ - 1) d e).Feas p j := fun p j f => by have := feas_full.1 f; omega
  refine ⟨fun p z f => (none_ p z f).elim, ?_, ⟨fun l h _ => ?_, fun l h _ => ?_⟩, fun _ p z f => (none_ p z f).elim, fun _ b hb => (none_ b.r₁ b.c₁ (hb.2 _ _ ⟨⟨le_rfl, hb.1.1⟩, le_rfl, hb.1.2⟩)).elim⟩
  · have path : ∀ k, Curve.Path (full i₀ (i₀ - 1) d e) k A A := fun k => by
      have r : BelowHalf.Meet.Rising (full i₀ (i₀ - 1) d e) A := fun s t j k rs _ ft _ _ => (none_ t j ft).elim
      induction k with
      | zero => exact .refl r
      | succ k ih => exact .step ih (Curve.Low.OneStep.none fun _ _ _ => rfl) r
    exact ⟨A, path k, fun p j f => (none_ p j f).elim⟩
  · cases l with
    | nil => exact ⟨rfl, by show 0 + 1 ≤ κ * (0 + 1) + ρ; omega⟩
    | cons x l => exact (none_ _ _ (h x List.mem_cons_self)).elim
  · cases l with
    | nil => exact ⟨.nil, Nat.zero_le _, by show 0 + 1 ≤ κ * (0 + 1) + ρ; omega⟩
    | cons x l =>
      have hb := h x List.mem_cons_self
      exact (none_ x.r₁ x.c₁ (hb.2 _ _ ⟨⟨le_rfl, hb.1.1⟩, le_rfl, hb.1.2⟩)).elim

theorem legs_none {G : Given} {i₀ : ℤ} : legShape G.I [] i₀ = full i₀ (i₀ - 1) G.I.d G.I.e := by unfold legShape; simp

/-- The state of a suspended unit. -/
theorem sole_play (A : SMaker) (r : Life) : ∀ k ≤ r.cs.length, r.gplay (soleG A) k = (⟨r.splay A k, hitOf (r.cs.take k), soleBox r.G, decide (r.G.mid ≤ r.G.I.d), (rowsT (soleBox r.G).X₁ r.G.Z).val, r.G.Z.length⟩ : Sole A)
  | 0, _ => rfl
  | k + 1, hk => by
    have hc : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem (by omega)
    have ih := sole_play A r k (Nat.le_of_succ_le hk)
    have e : r.gplay (soleG A) (k + 1) = ((soleG A).act (r.gplay (soleG A) k) r.cs[k].1 r.cs[k].2).val.1 := by
      show (match r.cs[k]? with | some c => _ | none => _) = _
      rw [hc]
    have e' : r.splay A (k + 1) = (A.act (r.splay A k) r.cs[k].1 r.cs[k].2).val := by
      show (match r.cs[k]? with | some c => _ | none => _) = _
      rw [hc]
    rw [e, ih, e', hitOf_succ hc]
    rfl

/-- The pairs of a unit: all pairs, or the pairs of a crossing. -/
def domOf (G : Given) : ℤ → ℤ → Prop := if G.mid ≤ G.I.d then Pairs G.I else Crosses G.I G.mid

theorem dom_box {G : Given} (h : G.I.d ≤ G.I.e) (hm : G.mid ≤ G.I.e) (x z : ℤ) : (domOf G x z → (soleBox G).Site x ∧ (soleBox G).End z) ∧ ((soleBox G).Site x → (soleBox G).End z → x ≤ z → domOf G x z) := by
  unfold domOf soleBox
  split_ifs with q
  · refine ⟨fun h => ⟨⟨h.1, h.2.1.trans h.2.2⟩, h.1.trans h.2.1, h.2.2⟩, fun a b c => ⟨a.1, c, b.2⟩⟩
  · refine ⟨fun h => ⟨⟨h.1.1, by have := h.1.2; dsimp only; omega⟩, h.2.1, h.2.2⟩, fun a b c => ⟨⟨a.1, by have := a.2; dsimp only at this; omega⟩, b.1, b.2⟩⟩

theorem box_in {G : Given} (h : G.I.d ≤ G.I.e) (hm : G.mid ≤ G.I.e) : ((soleBox G).In G.I.d G.I.e ∧ (soleBox G).C₀ ≤ (soleBox G).C₁) ∧ ((soleBox G).X₀ = G.I.d ∧ (soleBox G).C₁ = G.I.e) := by
  unfold soleBox
  split_ifs with q
  · exact ⟨⟨⟨le_rfl, h, le_rfl, le_rfl, le_rfl⟩, h⟩, rfl, rfl⟩
  · exact ⟨⟨⟨le_rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, le_rfl⟩, hm⟩, rfl, rfl⟩

end RangeLIS.Short.Clock
