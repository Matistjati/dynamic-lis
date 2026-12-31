import RangeLIS.PaperText.CProbe

/-! # §"Probe": the least and the greatest row that are best in a layer; the condition of `lem:switch` for the three trees -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

variable {Q : ℕ} {C : View Q} {W p p' : ℕ × ℕ} {D q lo hi x : ℕ}

/-- The least best row of the lower pivot `p` is at most every best row of the higher pivot `p'`. -/
theorem layer_least (hC : IsView C) (h : p ∈ layer C.P0 W D q) (h' : p' ∈ layer C.P0 W D q) (hW : W.2 ≤ C.Y) (hk : p.2 ≤ p'.2)
    (hlo : IsLeast {x | BestIn (legRows C.K W p) (fstVal C.P C.f p) x} lo) (hx : BestIn (legRows C.K W p') (fstVal C.P C.f p') x) : lo ≤ x := by
  by_contra hh; push Not at hh
  have l1 := mem_legRows.1 hlo.1.1
  have x1 := mem_legRows.1 hx.1
  have hxp : x ∈ legRows C.K W p := mem_legRows.2 ⟨x1.1, x1.2.1, x1.2.2.1, by omega⟩
  have hlp : lo ∈ legRows C.K W p' := mem_legRows.2 ⟨l1.1, l1.2.1, l1.2.2.1, by omega⟩
  have a := leg_cross hC h h' hk hh.le (by omega) (by omega)
  have b := hx.2 lo hlp
  have : BestIn (legRows C.K W p) (fstVal C.P C.f p) x := ⟨hxp, fun y hy => (hlo.1.2 y hy).trans (by linarith)⟩
  exact absurd (hlo.2 this) (by omega)

/-- The greatest best row of the higher pivot `p'` is at least every best row of the lower pivot `p`. -/
theorem layer_greatest (hC : IsView C) (h : p ∈ layer C.P0 W D q) (h' : p' ∈ layer C.P0 W D q) (hW : W.2 ≤ C.Y) (hk : p.2 ≤ p'.2)
    (hhi : IsGreatest {x | BestIn (legRows C.K W p') (fstVal C.P C.f p') x} hi) (hx : BestIn (legRows C.K W p) (fstVal C.P C.f p) x) : x ≤ hi := by
  by_contra hh; push Not at hh
  have l1 := mem_legRows.1 hhi.1.1
  have x1 := mem_legRows.1 hx.1
  have hxp : x ∈ legRows C.K W p' := mem_legRows.2 ⟨x1.1, x1.2.1, x1.2.2.1, by omega⟩
  have hlp : hi ∈ legRows C.K W p := mem_legRows.2 ⟨l1.1, l1.2.1, l1.2.2.1, by omega⟩
  have a := leg_cross hC h h' hk hh.le (by omega) (by omega)
  have b := hx.2 hi hlp
  have : BestIn (legRows C.K W p') (fstVal C.P C.f p') x := ⟨hxp, fun y hy => (hhi.1.2 y hy).trans (by linarith)⟩
  exact absurd (hhi.2 this) (by omega)

/-- **"By `lem:winners` these are the least and the greatest row that are best in the layer."** `p` is the least and `p'` the greatest best pivot at `z`; a row
is best in the layer if it is a best row of any best pivot `r` at `z`. Then all of them are in `[lo,hi]`, and `lo`, `hi` are such rows. -/
theorem layer_rows (hC : IsView C) {z : ℕ} (hW : W.2 ≤ C.Y)
    (hp : BestIn ((layer C.P0 W D q).filter (·.2 ≤ z)) (sndVal C.M C.P C.K C.f W z) p)
    (hpl : ∀ r, BestIn ((layer C.P0 W D q).filter (·.2 ≤ z)) (sndVal C.M C.P C.K C.f W z) r → p.2 ≤ r.2)
    (hp' : BestIn ((layer C.P0 W D q).filter (·.2 ≤ z)) (sndVal C.M C.P C.K C.f W z) p')
    (hpg : ∀ r, BestIn ((layer C.P0 W D q).filter (·.2 ≤ z)) (sndVal C.M C.P C.K C.f W z) r → r.2 ≤ p'.2)
    (hlo : IsLeast {x | BestIn (legRows C.K W p) (fstVal C.P C.f p) x} lo) (hhi : IsGreatest {x | BestIn (legRows C.K W p') (fstVal C.P C.f p') x} hi) :
    let best := {x | ∃ r, BestIn ((layer C.P0 W D q).filter (·.2 ≤ z)) (sndVal C.M C.P C.K C.f W z) r ∧ BestIn (legRows C.K W r) (fstVal C.P C.f r) x}
    IsLeast best lo ∧ IsGreatest best hi :=
  ⟨⟨⟨p, hp, hlo.1⟩, fun _ ⟨r, h1, h2⟩ => layer_least hC (mem_filter.1 hp.1).1 (mem_filter.1 h1.1).1 hW (hpl r h1) hlo h2⟩,
    ⟨⟨p', hp', hhi.1⟩, fun _ ⟨r, h1, h2⟩ => layer_greatest hC (mem_filter.1 h1.1).1 (mem_filter.1 hp'.1).1 hW (hpg r h1) hhi h2⟩⟩

/-! ## (eq:crossing) for the trees of a copy

A row is feasible for the columns from some column on: `x ≤ z`, `x < p₂`, `p₂ ≤ z`. For rows `i ≤ i'` and columns `j ≤ j'`, with `i'` feasible at `j`, the scores
satisfy `σ(i,j') + σ(i',j) ≤ σ(i,j) + σ(i',j')`. `C` is any view, so this holds before and after an event (`IsPair.dn`, `IsPair.up`). -/

/-- The tree of a short window: rows `x`, columns `z`. -/
theorem short_crossing (hC : IsView C) {x x' z z' : ℕ} (hx : x ≤ x') (hz : z ≤ z') (h : x' ≤ z) (hY : z' ≤ C.Y) :
    T C.M C.P x z' + T C.M C.P x' z ≤ T C.M C.P x z + T C.M C.P x' z' :=
  (lem_cut_monge hC.P (u := (0, x)) (u' := (0, x')) (v := (C.M, z)) (v' := (C.M, z')) ⟨Nat.zero_le _, by dsimp only; omega⟩ ⟨Nat.zero_le _, by dsimp only; omega⟩
    ⟨le_rfl, by dsimp only; omega⟩ ⟨le_rfl, hY⟩ le_rfl hx le_rfl hz ⟨Nat.zero_le _, h⟩ ⟨Nat.zero_le _, by dsimp only; omega⟩).2

/-- The first tree of a layer: rows `x`, columns the pivots by their keys. This is `leg_cross`, without the weights `f(x)`. -/
theorem first_crossing (hC : IsView C) {x x' : ℕ} (h : p ∈ layer C.P0 W D q) (h' : p' ∈ layer C.P0 W D q) (hk : p.2 ≤ p'.2) (hx : x ≤ x') (hx' : x' < p.2)
    (hW : W.2 ≤ C.Y) : ch C.P (0, x) p' + ch C.P (0, x') p ≤ ch C.P (0, x) p + ch C.P (0, x') p' := by
  have := leg_cross hC h h' hk hx hx'.le (by have := (layer_pts h).2.2; omega)
  unfold fstVal at this; linarith

/-- The second tree of a layer: rows the pivots by their keys, columns `z`. -/
theorem second_crossing (hC : IsView C) {z z' : ℕ} (h : p ∈ layer C.P0 W D q) (h' : p' ∈ layer C.P0 W D q) (hk : p.2 ≤ p'.2) (hz : z ≤ z') (hp : p'.2 ≤ z)
    (hY : z' ≤ C.Y) : ch C.P p (C.M, z') + ch C.P p' (C.M, z) ≤ ch C.P p (C.M, z) + ch C.P p' (C.M, z') := by
  have a := hC.P0.pos p (layer_pts h).1; have b := hC.P0.key p (layer_pts h).1
  have a' := hC.P0.pos p' (layer_pts h').1; have b' := hC.P0.key p' (layer_pts h').1
  exact (lem_cut_monge hC.P (u := p) (u' := p') (v := (C.M, z)) (v' := (C.M, z')) ⟨a.2, b.2⟩ ⟨a'.2, b'.2⟩ ⟨le_rfl, by dsimp only; omega⟩ ⟨le_rfl, hY⟩
    (layer_anti hC.P0 h h' hk) hk le_rfl hz ⟨a'.2, hp⟩ ⟨a.2, by dsimp only; omega⟩).2

end RangeLIS.PaperText.Cube
