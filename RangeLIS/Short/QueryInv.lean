import RangeLIS.Short.QueryKeep
import RangeLIS.Short.CrossRun

/-!
# lem:query: the invariant

**Paper:** `lem:query`, "Selectors on level 0".

`Inv`: after `k` commands all records are right (`Recs`) for the date `mark` of the last `finish`; all selectors were rebuilt together at a date `z`, less than `ℓ_*` events before the last save.

`Steady`: each event has its own date.  This is so for the outermost group (`root_steady`): every event of the grid is an event of the place.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Query

open Steps
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

/-- The date after `k` commands is the date of the birth and the number of events. -/
def Steady (r : Life) : Prop := ∀ k ≤ r.cs.length, r.date k = r.G.I.D₀ + r.events k

open Classical in
/-- The date of the last `finish`, or of the birth. -/
noncomputable def mark (r : Life) (k : ℕ) : ℕ := if r.fin k then r.date k else r.saved k

/-- The program sees a group, and all claims of a view are true.  `ℓ`: the number `ℓ_*`. -/
structure Sight (E : Env) (b ω K ℓ : ℕ) (A : GMaker) (W : Truth) (r : Life) : Prop where
  claims : ∃ (P : Truth → Life → Prop) (B : Life → ℕ) (y : Life → ℕ → ℕ) (cF cR : Life → ℕ), ViewClaims E ω K A P B y (fun G => Pairs G.I) cF cR ∧ P W r
  ok : r.Ok W E
  hW : W.Ok b
  hω : 1 ≤ ω
  hℓ : 1 ≤ ℓ
  steady : Steady r

variable {E : Env} {b ω K ℓ : ℕ} {A : GMaker} {W : Truth} {r : Life} {k : ℕ}

/-- **The invariant** after `k` commands. -/
def Inv (ω ℓ : ℕ) (A : GMaker) (W : Truth) (r : Life) (k : ℕ) (q : St A.State) : Prop :=
  q.n = W.n ∧ q.ℓ = ℓ ∧ q.count = q.hist.length ∧ (∀ s ∈ q.hist, ∃ i ≤ r.cs.length, s = r.gplay A i) ∧
    ∃ z, z ≤ mark r k ∧ q.cnt + z = r.date k ∧ (¬ r.fin k → mark r k - z < ℓ) ∧ Recs A.view q W r.G.I ω z (mark r k) (A.view (r.gplay A k))

section
variable (H : Sight E b ω K ℓ A W r)
include H

theorem Sight.place : r.G.I.Ok W := H.ok.right.place

theorem Sight.view (hk : k ≤ r.cs.length) : ∃ κ cφ cρ, (A.view (r.gplay A k)).Good W r.G.I (r.saved k) (r.date k) ω κ cφ cρ (r.fin k) (Pairs r.G.I) r.G.src r.G.i₀ := by
  obtain ⟨P, B, y, cF, cR, V, p⟩ := H.claims
  exact ⟨_, _, _, V.view W r H.ok p k hk⟩

theorem Sight.corners (hk : k ≤ r.cs.length) : Corners W.n (2 * L W.n) (A.view (r.gplay A k)) := by
  obtain ⟨κ, cφ, cρ, V⟩ := H.view hk
  exact view_corners H.place V

/-- One command: what stays, and what is new. -/
theorem Sight.next {c : ℕ × Cmd} (hc : r.cs[k]? = some c) {j : ℕ} {τ : TermView} (e : ((A.view (r.gplay A (k + 1))).term j).val = some τ) :
    (((A.view (r.gplay A k)).term j).val = none ∧ j ∈ (A.act (r.gplay A k) c.1 c.2).val.2) ∨ ∃ τ₀, ((A.view (r.gplay A k)).term j).val = some τ₀ ∧ Stays τ₀ τ := by
  classical
  obtain ⟨P, B, y, cF, cR, V, p⟩ := H.claims
  have h := (V.fresh W r H.ok p k c hc).2 j τ e
  split_ifs at h with m
  · exact Or.inl ⟨h.2, m⟩
  · exact Or.inr h

/-- An event makes no high terms. -/
theorem Sight.next_event {D : ℕ} {v : PaperText.Below.Ev} (hc : r.cs[k]? = some (D, .event v)) {j : ℕ} {τ : TermView} (e : ((A.view (r.gplay A (k + 1))).term j).val = some τ) {ls : List LayerView} (hb : τ.body = .high ls) :
    ∃ τ₀, ((A.view (r.gplay A k)).term j).val = some τ₀ ∧ Stays τ₀ τ := by
  rcases H.next hc e with ⟨-, m⟩ | h
  · obtain ⟨P, B, y, cF, cR, V, p⟩ := H.claims
    obtain ⟨s, h⟩ := V.plain W r H.ok p k D v hc j m τ e
    rw [hb] at h; cases h
  · exact h

/-- The date before and after a command. -/
theorem Sight.date {c : ℕ × Cmd} (hc : r.cs[k]? = some c) : c.1 = r.date k + if c.2.event?.isSome then 1 else 0 := by
  have hk := (List.getElem?_eq_some_iff.1 hc).1
  have h1 := H.steady (k + 1) hk
  have h2 := H.steady k hk.le
  rw [Life.date_succ hc, Life.events_succ hc] at h1
  omega
end

/-! ### Marks -/

theorem mark_zero : mark r 0 = r.G.I.D₀ := by unfold mark; rw [if_neg Life.fin_zero, Life.saved_zero]

theorem mark_event (R : r.Right W) {D : ℕ} {v : PaperText.Below.Ev} (hc : r.cs[k]? = some (D, .event v)) : ¬ r.fin k ∧ ¬ r.fin (k + 1) ∧ mark r (k + 1) = mark r k := by
  have h1 : ¬ r.fin k := fun f => by cases (Clock.fin_next R hc).1 f
  have h2 : ¬ r.fin (k + 1) := fun f => by cases (Life.fin_succ hc).1 f
  exact ⟨h1, h2, by unfold mark; rw [if_neg h1, if_neg h2, Life.saved_succ hc]; rfl⟩

theorem mark_finish (R : r.Right W) {D : ℕ} (hc : r.cs[k]? = some (D, .finish)) : ¬ r.fin k ∧ r.fin (k + 1) ∧ mark r k = r.saved k ∧ r.saved (k + 1) = r.saved k ∧ mark r (k + 1) = D ∧ mark r k < D := by
  have h1 : ¬ r.fin k := fun f => by cases (Clock.fin_next R hc).1 f
  have h2 : r.fin (k + 1) := (Life.fin_succ hc).2 rfl
  have e : mark r k = r.saved k := by unfold mark; rw [if_neg h1]
  refine ⟨h1, h2, e, by rw [Life.saved_succ hc]; rfl, by unfold mark; rw [if_pos h2, Life.date_succ hc], ?_⟩
  have p := (R.finish k D hc).1
  have q := seen_le (W := W) (I := r.G.I) (u := r.saved k) (D := D)
  rw [e]
  by_contra no
  have : (r.G.I.own W (r.saved k) D).length = 0 := by
    unfold Place.own PaperText.Below.evsAt
    have z : ((W.es.take D).drop (r.saved k)) = [] := List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
    split_ifs <;> simp [z]
  omega

theorem mark_renew (R : r.Right W) {D : ℕ} (hc : r.cs[k]? = some (D, .renew)) : r.fin k ∧ ¬ r.fin (k + 1) ∧ r.date k = D ∧ mark r k = D ∧ r.saved (k + 1) = D ∧ mark r (k + 1) = D := by
  obtain ⟨h1, h3⟩ := (Clock.fin_next R hc).2 rfl
  have h2 : ¬ r.fin (k + 1) := fun f => by cases (Life.fin_succ hc).1 f
  have e : r.saved (k + 1) = D := by rw [Life.saved_succ hc]; rfl
  exact ⟨h1, h2, h3, by unfold mark; rw [if_pos h1, h3], e, by unfold mark; rw [if_neg h2, e]⟩

end RangeLIS.Short.Query
