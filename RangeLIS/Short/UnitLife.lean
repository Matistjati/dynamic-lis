import RangeLIS.Short.UnitPlay
import RangeLIS.Short.LegView

/-!
# Short proof, units, part 5: the view of a unit

**Paper:** `lem:suspend`, `sec:sizes`.

`Part.work`: the life of the programs that work for the unit now: its own, or that of the structure in its place.  **`unit_view`**: if this life has what its contract says (`Served`), the unit offers right terms at the dates of the *group*, although the unit may be saved earlier: `saved` and `date` of the unit may lie before those of the group, but nothing concerns the unit in between.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)

variable {b u τ D ω K cF cR : ℕ} {W : Truth} {G : Given} {A : Makers} {P : Part} {fin : Prop} {Dom : ℤ → ℤ → Prop}

/-- The programs that work for the unit now. -/
def Part.does (P : Part) : Kind := match P.sus with | none => P.kind | some _ => UPart.fixOf P.kind
/-- Their life until the date `D`. -/
def Part.work (P : Part) (D : ℕ) : Life := match P.sus with | none => ⟨P.G, P.cs, D⟩ | some f => ⟨f.G, f.cs, D⟩

/-- The dates of a life that is told everything until `now`. -/
theorem now_flat {r : Life} (h : r.Right W) : r.G.I.own W (r.date r.cs.length) r.now = [] := by
  have a := evs_take h (k := r.cs.length) le_rfl
  have d := date_now h (k := r.cs.length) le_rfl
  rw [List.take_length, Right.evs h, Place.dated_cut d.1 d.2] at a
  exact (own_flat d.2).1 (List.append_right_eq_self.1 a)

/-- The birth date of a place does not matter for a view. -/
theorem view_place (hW : W.Ok b) {V : GView} {I J : Place} {κ φ ρ : ℕ} {src : List PaperText.Below.Pt} {i₀ : ℤ} (e : I = { J with D₀ := I.D₀ }) (h : V.Good W I τ D ω κ φ ρ fin Dom src i₀) : V.Good W J τ D ω κ φ ρ fin Dom src i₀ := by
  have s : Sub I J := by rw [e]; exact ⟨⟨rfl, rfl, rfl⟩, le_rfl, le_rfl⟩
  have T : ∀ j, (V.term j).cost ≤ ω ∧ (j ∈ V.all.val ↔ (V.term j).val ≠ none) ∧ ∀ σ, (V.term j).val = some σ → σ.Good W J τ D ω κ φ ρ fin :=
    fun j => ⟨(h.term j).1, (h.term j).2.1, fun σ q => ((h.term j).2.2 σ q).widen hW s le_rfl le_rfl le_rfl le_rfl⟩
  obtain ⟨g, a, b, d, e', D₁⟩ := J
  obtain ⟨g', a', b', d', e'', D₂⟩ := I
  cases e
  exact ⟨h.all, T, h.part, h.only, h.tree, h.ends, h.sites, h.marked, h.legs⟩

theorem fin_iff {r : Life} : r.fin r.cs.length ↔ Ended r.cs := by unfold Life.fin Ended; rw [List.take_length]

/-- **The dates of the programs**: right, saved not after `τ`, and nothing in between. -/
structure Dates (W : Truth) (P : Part) (r : Life) (τ D : ℕ) (fin : Prop) : Prop where
  right : r.Right W
  place : r.G.I = { P.G.I with D₀ := r.G.I.D₀ }
  saved : r.saved r.cs.length ≤ τ ∧ r.G.I.own W (r.saved r.cs.length) τ = []
  date : τ ≤ D ∧ r.date r.cs.length ≤ D ∧ r.G.I.own W (r.date r.cs.length) D = []
  fin : P.k ≠ 0 → (r.fin r.cs.length ↔ fin)

theorem Fit.dates (h : Fit u W G τ D fin P) : Dates W P (P.work D) τ D fin := by
  cases hs : P.sus with
  | none =>
    have r : (⟨P.G, P.cs, D⟩ : Life).Right W := by have := h.right; unfold Part.stop at this; rwa [hs] at this
    have e : P.work D = ⟨P.G, P.cs, D⟩ := by unfold Part.work; rw [hs]
    rw [e]
    obtain ⟨-, -, y3, y4⟩ := h.young hs
    exact ⟨r, rfl, h.saved, ⟨h.birth.2.2, (date_now r le_rfl).2, now_flat r⟩, fun k => fin_iff.trans ⟨fun q => (y3 q).1, fun q => ⟨D, y4 q (Nat.pos_of_ne_zero k)⟩⟩⟩
  | some f =>
    obtain ⟨-, o⟩ := h.old f hs
    have e : P.work D = ⟨f.G, f.cs, D⟩ := by unfold Part.work; rw [hs]
    have sv : (⟨f.G, f.cs, D⟩ : Life).saved f.cs.length = τ := by
      unfold Life.saved
      rw [List.take_length, List.filter_eq_nil_iff.2 (fun c hc => ?_)]
      · rw [o.made]; rfl
      · have := o.once.1 c hc; cases q : c.2 <;> simp_all [Cmd.isRenew]
    rw [e]
    refine ⟨o.right, by rw [o.made]; rfl, ⟨sv.le, by rw [show ((⟨f.G, f.cs, D⟩ : Life).saved (⟨f.G, f.cs, D⟩ : Life).cs.length) = τ from sv]; exact Place.own_self _⟩, ⟨o.stop.1.trans o.stop.2, (date_now o.right le_rfl).2, now_flat o.right⟩, fun _ => fin_iff.trans o.ended⟩

/-- The events since the save are the same for both. -/
theorem Dates.same {r : Life} (h : Dates W P r τ D fin) : r.G.I.own W (r.saved r.cs.length) (r.date r.cs.length) = r.G.I.own W τ D := by
  have a := Place.own_split (W := W) (I := r.G.I) h.saved.1 h.date.1
  have b := Place.own_split (W := W) (I := r.G.I) (saved_date h.right le_rfl).2 h.date.2.1
  rw [h.saved.2, List.nil_append] at a
  rw [h.date.2.2, List.append_nil] at b
  rw [← b, a]

theorem upOf_state : (upOf A P τ).κ = P.does ∧ HEq (upOf A P τ).s ((P.work D).gplay (A.maker P.does) (P.work D).cs.length) := by
  cases h : P.sus with
  | none => rw [upOf_none h]; unfold Part.does Part.work; rw [h]; exact ⟨rfl, heq_of_eq (run_play _ _ _ _).symm⟩
  | some f => rw [upOf_some h]; unfold Part.does Part.work; rw [h]; exact ⟨rfl, heq_of_eq (run_play _ _ _ _).symm⟩

/-- The view of the programs. -/
def Part.shows (A : Makers) (P : Part) (D : ℕ) : GView := (A.maker P.does).view ((P.work D).gplay (A.maker P.does) (P.work D).cs.length)

theorem upOf_view : (upOf A P τ).view = if P.k = 0 then (P.shows A D).still else P.shows A D := by
  have e := (upOf_same (A := A) (P := P) (τ := τ)).2.2.1
  unfold UPart.view Part.shows
  rw [e]
  have : (A.maker (upOf A P τ).κ).view (upOf A P τ).s = (A.maker P.does).view ((P.work D).gplay (A.maker P.does) (P.work D).cs.length) := by
    obtain ⟨h1, h2⟩ := upOf_state (A := A) (P := P) (τ := τ) (D := D)
    generalize (upOf A P τ).s = s at h2
    generalize (upOf A P τ).κ = κ at h1 s h2
    subst h1; rw [eq_of_heq h2]
  rw [this]

open Classical in
/-- **A unit offers right terms** at the dates of the group. -/
theorem unit_view (hW : W.Ok b) (h : Fit u W G τ D fin P) (H : Served (A.maker P.does) W (P.work D) ω K cF cR Dom) (hω : 1 ≤ ω) (hK : 1 ≤ K) :
    (upOf A P τ).view.Good W P.G.I τ D ω (if fin then ω else K) (if fin then ω else K * cF) (if fin then ω else K * K * cR) fin Dom (P.work D).G.src (P.work D).G.i₀ := by

  have d := h.dates
  have V := H.view _ le_rfl
  have mv : (P.shows A D).Good W P.G.I τ D ω (if (P.work D).fin (P.work D).cs.length then ω else K) (if (P.work D).fin (P.work D).cs.length then ω else K * cF)
      (if (P.work D).fin (P.work D).cs.length then ω else K * K * cR) ((P.work D).fin (P.work D).cs.length) Dom (P.work D).G.src (P.work D).G.i₀ := by
    have := V.move (pop_flat hW d.saved.1 d.saved.2) (pop_flat hW d.date.2.1 d.date.2.2) d.same
    exact view_place hW d.place this
  rw [upOf_view (D := D)]
  by_cases k : P.k = 0
  · rw [ite_eq_left k]
    have own0 : P.G.I.own W τ D = [] := List.length_eq_zero_iff.1 (by rw [← h.k, k])
    exact mv.quiet own0 (pop_flat hW h.birth.2.2 own0) (by split_ifs <;> assumption)
  · rw [ite_eq_right k]
    simpa only [prop_fin (d.fin k)] using mv

end RangeLIS.Short.Clock
