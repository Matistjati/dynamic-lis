import RangeLIS.Machine.BelowAskSeed
import RangeLIS.Machine.BelowSafeDual
import RangeLIS.Machine.BelowSafeDualEvent

/-!
# A query of the n^(4/9) structure fits into words: one cell

A cell (`Piece.Cell`, `PieceTermOps.lean`) is one maximum (`BelowSafeDual*.lean`) whose initial functions come from a selector (`BelowAskSel.lean`, `BelowAskSeed.lean`). `CellOk`: its state after `k` changes, with the bounds of the
counted theory (`Cell.After`, `Cell.Sites`). From these: a new cell (`cell_make`), its answer (`cell_ask`), a change of the weights (`cell_weight`) and of the matrix (`cell_matrix`) are safe.

Not said here: that the results are right or fast, and nothing about the next state; its bounds are in `SizeSel.lean` and `SizeHighCell.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Below.Ask

open RangeLIS RangeLIS.BelowHalf
open C.RangeLIS.BelowHalf

variable {σ : Setting} {Y V W M₀ c₀ : ℤ} {k : ℕ}
variable {X : Piece.Ctx} {c : Piece.Cell} {m m' : ℤ → ℤ → Steps ℤ} {d0 : ℤ → ℤ → Prop} {d1 : ℤ → Prop} {d2 : ℤ → ℤ → Prop} {d3 : ℤ → Prop} {dm dm' : ℤ → ℤ → Prop}

/-- The state of a cell after `k` changes. -/
structure CellOk (Y W M₀ c₀ : ℤ) (k : ℕ) (c : Piece.Cell) : Prop where
  after : c.After (Sel.Seed.bound W M₀ Y c₀) c₀ k
  sites : c.Sites Y

/-- **The maximum of a cell** is in a state for which `BelowSafeDual*.lean` is proved. -/
theorem cell_max (R : Space σ Y V) (hV : Sel.Seed.bound W M₀ Y c₀ + 5 * k + 10 ≤ V) (h : SelOk Y W M₀ X.S X.B X.T d0 d1 d2 d3) (hc : CellOk Y W M₀ c₀ k c) :
    Max.Ok Y V (Sel.Seed.bound W M₀ Y c₀) (5 * k) (X.base c.s c.x0) c.R d3 (fun a => Sel.Seed.weight.Safe σ X.S c.s a d0 d1 d2 d3) (fun _ _ => True) (fun a => Sel.Seed.top.Safe σ X.S X.B X.T c.s a d0 d1 d2 d3)
      (fun _ _ => True) (fun a => Sel.Seed.wit.Safe σ X.S X.B X.T c.s a d0 d1 d2 d3) (fun _ _ => True) (fun a => Sel.Seed.least.Safe σ X.S X.B X.T c.s a a d0 d1 d2 d3)
      (fun a b => True → Sel.Seed.least.Safe σ X.S X.B X.T c.s a b d0 d1 d2 d3) where
  small := Piece.base_small h.small h.frame.x1 hc.after.1 c.x0
  base := ⟨hc.sites.lo, hc.sites.hi, hc.sites.x0, h.frame.x1⟩
  fits := hc.after.2
  ends := hc.sites.ends
  room := hV
  cold := cold_ok R h (by omega) hc.sites.num hc.after.1

/-- **A new cell.** -/
theorem cell_make (R : Space σ Y V) (h : SelOk Y W M₀ X.S X.B X.T d0 d1 d2 d3) {i : ℤ} (hi : |i| ≤ Y) (w : ℤ) : Piece.Cell.make.Safe σ X i w d0 d1 d2 d3 := by
  refine ⟨seed_ok R h hi w, ?_, ?_⟩
  · rintro _ rfl s e
    exact h.safe.adm _ ((seed_in h.frame e).2.2.1.trans (by omega))
  · rintro _ rfl s e _ rfl
    obtain ⟨-, -, l, r⟩ := seed_in h.frame e
    exact Max.start_safe' R (l.trans (by omega)) (r.trans (by omega)) (h.frame.adm _ (l.trans (by omega))) (h.frame.x1.trans (by omega))

/-- **The answer of a cell.** -/
theorem cell_ask (R : Space σ Y V) (hV : Sel.Seed.bound W M₀ Y c₀ + 5 * k + 10 ≤ V) (h : SelOk Y W M₀ X.S X.B X.T d0 d1 d2 d3) (hc : CellOk Y W M₀ c₀ k c)
    (hm : ∀ z x, |z| ≤ Y + 2 → dm z x) (nm : ∀ z x, |(m z x).val| ≤ V) (x : ℤ) : Piece.Cell.ask.Safe σ X m c x d0 d1 d2 d3 dm :=
  Max.ask_safe R (cell_max R hV h hc) hm nm x

/-- **The weights `v … w` change by one.** -/
theorem cell_weight (R : Space σ Y V) (hV : Sel.Seed.bound W M₀ Y c₀ + 5 * k + 10 ≤ V) (h : SelOk Y W M₀ X.S X.B X.T d0 d1 d2 d3) (hc : CellOk Y W M₀ c₀ k c)
    (hm : ∀ z x, |z| ≤ Y + 2 → dm z x) (nm : ∀ z x, |(m z x).val| ≤ V) (up : Bool) {v w : ℤ} (hv : |v| + 2 ≤ V) (hw : |w| + 2 ≤ V) : Piece.Cell.weight.Safe σ X m c up v w d0 d1 d2 d3 dm :=
  Max.edit_safe R (cell_max R hV h hc) hm nm hm nm (Max.weight_safe R (cell_max R hV h hc).base up hv hw)

/-- **The matrix changes** from `m` to `m'`, by one in a mask. -/
theorem cell_matrix (R : Space σ Y V) (hV : Sel.Seed.bound W M₀ Y c₀ + 5 * k + 10 ≤ V) (h : SelOk Y W M₀ X.S X.B X.T d0 d1 d2 d3) (hc : CellOk Y W M₀ c₀ k c)
    (hm : ∀ z x, |z| ≤ Y + 2 → dm z x) (nm : ∀ z x, |(m z x).val| ≤ V) (hm' : ∀ z x, |z| ≤ Y + 2 → dm' z x) (nm' : ∀ z x, |(m' z x).val| ≤ V) (up : Bool) {D : Store.Mask} {n : ℕ} (hn : (n : ℤ) ≤ Y)
    (hD : D.In n V) : Piece.Cell.matrix.Safe σ X m m' c up D d0 d1 d2 d3 dm dm' := by
  have o := cell_max R hV h hc
  refine ⟨Max.clip_safe R o.base hn hD, ?_⟩
  rintro _ rfl
  exact Max.edit_safe R o hm nm hm' nm' (Max.matrix_safe R o.base hn hD up)

end RangeLIS.Machine.Below.Ask
