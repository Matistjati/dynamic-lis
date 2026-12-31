import RangeLIS.Short.FixedFresh

/-!
# lem:fixed, part 7: the common part

**Paper:** `lem:fixed`: "There is a structure that is built in … time, takes … time for each of the following events, and gives at any later date a helper for the change since `τ₀`."

**`play_dated`**: after `k` commands the log is that of the place, and after `finish` the present scores are there.  `BodyOk`: what a body must do.  **`dated_ok`**: then `dated leg X` satisfies the claims of the contract.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Fixed

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L pow_mono six_le)

variable {b : ℕ} {W : Truth} {r : Life} {leg : Bool} {X : Body} {k : ℕ}

/-! ### Lives without `renew` -/

theorem once_saved (o : Once r) (k : ℕ) : r.saved k = r.G.I.D₀ := by
  have : (r.cs.take k).filter (fun c => c.2.isRenew) = [] := List.filter_eq_nil_iff.2 fun c hc e => by
    have := o c (List.mem_of_mem_take hc)
    obtain ⟨D, c⟩ := c
    cases c <;> simp_all [Cmd.isRenew]
  unfold Life.saved; rw [this]; rfl

theorem once_renews (o : Once r) (k : ℕ) : r.renews k = 0 := by
  refine List.countP_eq_zero.2 fun c hc e => ?_
  have := o c (List.mem_of_mem_take hc)
  obtain ⟨D, c⟩ := c
  cases c <;> simp_all [Cmd.isRenew]

/-- The command before the present date, if it was `finish`. -/
theorem fin_cmd (h : r.fin k) : ∃ j D, k ≤ r.cs.length → k = j + 1 ∧ r.cs[j]? = some (D, .finish) := by
  obtain ⟨D, e⟩ := h
  refine ⟨k - 1, D, fun hk => ?_⟩
  have pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | p
    · simp at e
    · exact p
  refine ⟨by omega, ?_⟩
  rw [List.getLast?_eq_getElem?, List.length_take, min_eq_left hk, List.getElem?_take, if_pos (by omega)] at e
  exact e

/-- After `finish` nothing comes. -/
theorem fin_last (h : r.Right W) (o : Once r) {c : ℕ × Cmd} (e : r.cs[k]? = some c) : ¬ r.fin k := fun f => by
  have hk := (List.getElem?_eq_some_iff.1 e).1
  obtain ⟨j, D, q⟩ := fin_cmd f
  obtain ⟨rfl, e'⟩ := q hk.le
  have := (h.finish j D e').2 hk
  exact o _ (List.mem_of_getElem? this) rfl

theorem finishes_succ {c : ℕ × Cmd} (e : r.cs[k]? = some c) : r.finishes (k + 1) = r.finishes k + if c.2.isFinish then 1 else 0 := by
  unfold Life.finishes
  rw [take_one e, List.countP_append, List.countP_singleton]

theorem finishes_le (h : r.Right W) (o : Once r) : ∀ k ≤ r.cs.length, r.finishes k ≤ 1 ∧ (¬ r.fin k → r.finishes k = 0)
  | 0, _ => ⟨by simp [Life.finishes], fun _ => by simp [Life.finishes]⟩
  | k + 1, hk => by
    have ih := finishes_le h o k (by omega)
    have e : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem (by omega)
    have z := ih.2 (fin_last h o e)
    rw [finishes_succ e, z]
    refine ⟨by split_ifs <;> omega, fun f => ?_⟩
    rw [Life.fin_succ e] at f
    generalize r.cs[k] = c at *
    obtain ⟨D, c⟩ := c
    cases c <;> simp_all [Cmd.isFinish]

/-- "If `k ≥ 1` events have concerned the slab". -/
theorem fin_pos (h : r.Right W) (o : Once r) (hk : k ≤ r.cs.length) (f : r.fin k) : 1 ≤ (r.G.I.own W r.G.I.D₀ (r.date k)).length := by
  obtain ⟨j, D, q⟩ := fin_cmd f
  obtain ⟨rfl, e⟩ := q hk
  have := (h.finish j D e).1
  rw [once_saved o] at this
  rw [Life.date_succ e]; exact this

/-! ### The state -/

theorem play_dated (h : r.Right W) (hW : W.Ok b) (o : Once r) (g : Right leg W r.G) : ∀ k ≤ r.cs.length, let s := r.splay (dated leg X) k; let l := (r.G.I.own W r.G.I.D₀ (r.date k)).reverse
    (s.B = baseOf leg W r.G ∧ s.log = l ∧ s.k = l.length) ∧ (r.fin k → s.fin = some ((baseOf leg W r.G).freshT leg l).val) ∧ (¬ r.fin k → s.fin = none)
  | 0, _ => by
    have o' : r.G.I.own W r.G.I.D₀ r.G.I.D₀ = [] := (own_nil_iff le_rfl).1 (Curve.Little.dated_self _)
    intro s l
    have el : l = [] := by simp only [l, Life.date_zero, o', List.reverse_nil]
    rw [el]
    have B : (baseT leg r.G).val = baseOf leg W r.G := (base_ok.choose_spec hW g h.list).1
    refine ⟨⟨?_, rfl, rfl⟩, fun f => (Life.fin_zero f).elim, fun _ => rfl⟩
    rw [← B]; rfl
  | k + 1, hk => by
    obtain ⟨⟨h1, h2, h3⟩, -, -⟩ := play_dated h hW o g k (by omega)
    have e : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem (by omega)
    generalize r.cs[k] = c at e
    obtain ⟨D, c⟩ := c
    have st : r.splay (dated leg X) (k + 1) = ((r.splay (dated leg X) k).act leg D c).val := by simp only [Life.splay, e]; rfl
    have sl := h.saved_le k
    rw [once_saved o] at sl
    rw [Life.fin_succ e, Life.date_succ e]
    dsimp only
    rw [st]
    cases c with
    | event v =>
      obtain ⟨t, rfl, t1, t2, t3⟩ := h.event_step e
      have q : (r.G.I.own W r.G.I.D₀ (t + 1)).reverse = v :: (r.splay (dated leg X) k).log := by
        rw [Place.own_split (sl.2.trans t1) (Nat.le_succ t), Place.own_split sl.2 t1, t2, t3, h2]; simp
      rw [q]
      exact ⟨⟨h1, rfl, by show (r.splay (dated leg X) k).k + 1 = _; rw [h3, List.length_cons, h2]⟩, fun f => by simp at f, fun _ => rfl⟩
    | finish =>
      have q : r.G.I.own W r.G.I.D₀ D = r.G.I.own W r.G.I.D₀ (r.date k) := by
        rw [Place.own_split sl.2 (h.le_succ e), h.calm_step e rfl, List.append_nil]
      rw [q]
      refine ⟨⟨h1, h2, h3⟩, fun _ => ?_, fun f => (f rfl).elim⟩
      rw [← h1, ← h2]; rfl
    | renew => exact (o _ (List.mem_of_getElem? e) rfl).elim

/-! ### The contract of a body -/

/-- The state of the body after `k` commands. -/
def bst (leg : Bool) (X : Body) (r : Life) (k : ℕ) : X.St := (r.splay (dated leg X) k).st

/-- The log, and the price of a command for the body. -/
noncomputable def logAt (W : Truth) (r : Life) (k : ℕ) : List PaperText.Below.Ev := (r.G.I.own W r.G.I.D₀ (r.date k)).reverse

noncomputable def bprice (leg : Bool) (X : Body) (W : Truth) (r : Life) (k : ℕ) : ℕ := match r.cs[k]? with
  | some (D, .event v) => (X.event (baseOf leg W r.G) (bst leg X r k) D v (v :: logAt W r k) ((logAt W r k).length + 1)).cost
  | _ => 0

/-- Points and sources, for the birth. -/
def massOf (r : Life) : ℕ := 1 + r.G.Z.length + r.G.src.length

/-- **What a body must do**, for the lives with `P`. -/
structure BodyOk (leg : Bool) (X : Body) (E : Env) (K Kb : ℕ) (P : Truth → Life → Prop) : Prop where
  birth : ∀ W r, r.Ok W E → Once r → Right leg W r.G → P W r → (X.birth (baseOf leg W r.G)).cost ≤ Kb * massOf r
  run : ∀ W r, r.Ok W E → Once r → Right leg W r.G → P W r → ∀ k ≤ r.cs.length, ∑ i ∈ Finset.range k, bprice leg X W r i ≤ Kb * (r.events k * r.G.N.S)
  screen : ∀ W r, r.Ok W E → Once r → Right leg W r.G → P W r → ∀ k ≤ r.cs.length, ¬ r.fin k → let e := (logAt W r k).length
    1 ≤ e → (X.screen (baseOf leg W r.G) (bst leg X r k) (logAt W r k) e).Good (shapeOf leg r.G) (fun i z => matOf leg W r.G (r.date k) i z - matOf leg W r.G r.G.I.D₀ i z) K (K * r.G.N.g * e) (K * K * r.G.N.g ^ 2 * e)

end RangeLIS.Short.Fixed
