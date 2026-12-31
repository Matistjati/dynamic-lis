import RangeLIS.Machine.BelowLayers

/-!
# How a state is stored

The types of the structure behind `RangeLIS.Headline.BelowHalf`, with their constants, and four small lemmas for calling a certificate. No theorem about the structure.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

namespace RangeLIS.Machine.Below

open V RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame

/-! ### How a state is stored -/

section
variable (σ : Setting) (fk fK : ℕ) (d₀ d₁ : ℤ → Prop)
open C.DynLIS.CubeBlock C.RangeLIS.BelowHalf C.RangeLIS.BelowHalf.Frame

abbrev stripT := (K6.Strip.ty σ (CellSum.ty σ) fk fK d₀ d₁).at σ.lim
abbrev shortT := K9.Whole.ty σ (stripT σ fk fK d₀ d₁)
abbrev anyT := shortT σ fk fK σ.Half σ.Half
abbrev legT := K9.Face.ty σ (K8.Leg.ty σ (K4.Snap.ty σ) (stripT σ fk fK σ.Half σ.Half) (K5.Sel.ty σ (SegMap.ty σ)) (CellSum.ty σ))
abbrev pieceT := Piece.Inst.ty σ (anyT σ fk fK) (legT σ fk fK)
abbrev geoT := Store.Table.ty σ (Piece.TermGeo.ty σ (anyT σ fk fK) (legT σ fk fK))
abbrev verT := Route.OfPiece.Ver.ty σ (pieceT σ fk fK) (geoT σ fk fK) (Route.Root.ty σ)
abbrev tktT := Route.OfPiece.Tkt.ty σ (pieceT σ fk fK) (geoT σ fk fK) (Route.Root.ty σ) (Piece.Ticket.ty σ (anyT σ fk fK) (legT σ fk fK))
abbrev nameT := Route.OfPiece.Nm.ty σ (Piece.Name.ty σ)
abbrev lowT := Route.Low.ty σ (Route.Root.ty σ) (verT σ fk fK) (tktT σ fk fK) (nameT σ)
abbrev highT := Route.High.ty σ (Route.Root.ty σ) (verT σ fk fK) (nameT σ)
abbrev epochT := Epoch.ty σ (Tri.ty σ (LeafSt.ty σ (shortT σ fk fK d₀ d₁) (legT σ fk fK)) (lowT σ fk fK) (highT σ fk fK))
end

/-- The constants of the two functions inside a state. -/
def fk : ℕ := 8364
def fK : ℕ := 1786667

/-- Where the two functions in the strip of a leaf are asked: at numbers of at most half a word. -/
abbrev dom (σ : Setting) : ℤ → Prop := σ.Half

/-- An epoch in the setting `σ`. -/
abbrev epT (σ : Setting) : Ty Layers.EState := epochT σ fk fK (dom σ) (dom σ)

variable {α : Type}

/-- From a certificate to a run of the machine. -/
theorem run_of {σ : Setting} {K k : ℕ} {u c : V} {e : Steps α} {A : Ty α} [Flat A] (h : Cert σ e.cost K u e c (Ty.steps A) k) (le : e.cost ≤ σ.lim) :
    ∃ v, A.R 0 e.val v ∧ Ev σ c u (V.pair v (V.int e.cost)) (σ.W * (k + K * e.cost)) := by
  obtain ⟨_, ⟨v, rfl, hv⟩, ev⟩ := h le le_rfl
  exact ⟨v, Flat.flat hv, ev⟩

/-- A part of the input. -/
theorem input {σ : Setting} {n K : ℕ} {u : V} {x : α} {A : Ty α} [Free A] [Flat A] (p : List Bool) (hp : V.has p u = true) (h : A.R 0 x (V.at p u)) :
    Cert σ n K u x (path p) A (3 * p.length + 3) :=
  Cert.of_free fun _ => ⟨_, Flat.flat h, (Ev.path p u hp).mono (tm0 σ.one (Nat.add_le_add_left (by decide) _))⟩

end RangeLIS.Machine.Below
