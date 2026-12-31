import RangeLIS.Curve.THStand

/-!
# One adoption of a layer: the edge trees, in the form of `AdoptOk`

**Paper:** `lem:adoptions`, `lem:edges`, `lem:endpoints`.

* `adopt_trees`: with the new dates `T'` (the old ones until number `m`, and `T' (m + 1) = D`) the trees are those of T2; every older version is read as before.
* `adopt_price`: the price of an adoption is that of both flanks, plus `≲ 1 + r`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point)
open RangeLIS.Curve.Little (Log Lay)
open DynLIS.CubeOuter (Price lg)

variable {A : Maker} {fx : Fix} {z : Box} {L : Layer A} {N : ℕ} {PE : Price}

theorem adopt_trees {T T' : ℕ → ℕ} {D : ℕ} (h : L.TreesGood fx z T) (hm : StrictMono T') (he : ∀ i ≤ L.trees.size, T' i = T i) (hD : T' (L.trees.size + 1) = D) (hs : L.trees.size + 1 ≤ fx.sd.n) :
    let L' := (L.adoptT fx z D).val
    L'.TreesGood fx z T' ∧ L'.lay = L.lay ∧ L'.trees.size = L.trees.size + 1 ∧ ∀ i ≤ L.trees.size, L'.Like L (T i) ∧ (L'.trees.at_ (T i)).val = (L.trees.at_ (T i)).val ∧ ∀ γ a s, ((L'.stand fx γ).tree a s (T i)).val = ((L.stand fx γ).tree a s (T i)).val := by
  have g := h.redate hm he
  obtain ⟨a1, a2, a3⟩ := trees_adopt g hs hD
  refine ⟨a1, rfl, a2, fun i hi => ?_⟩
  have b := a3 i hi
  have c := g.older a1 hi (by rw [a2]; omega) b.1
  rw [he i hi] at b c
  exact ⟨b.1, b.2, c⟩

/-- **The price of an adoption**, if the new profiles are read at the price `κ`. -/
theorem adopt_price (hE : EdgeTreeGood PE) {T : ℕ → ℕ} {D : ℕ} (h : L.TreesGood fx z T) (hD : T (L.trees.size + 1) = D) (hs : L.trees.size + 1 ≤ fx.sd.n) (hl : LayGood L.lay fx.I.a fx.I.b z fx.sd.n) (hz : Sized fx.I.a fx.I.b z fx.sd.n N) {Z : List Point}
    (hZ : Pts Z fx.I.a fx.I.b z.r₁ z.c₂) {κ : ℕ} (hr : (L.adoptT fx z D).val.LegsRead fx z D Z κ) :
    (L.adoptT fx z D).cost ≤ (L.one.adoptT fx.b D (fun i P => (-i, fx.sd.n - P.2.1, fx.sd.n - P.1, P.2.2)) fun V => do
        let R ← Little.rectsA V
        rectsT z.r₁ z.r₂ 0 L.lay.last R).cost + (L.two.adoptT fx.b D (fun i P => (i, P)) fun V => do
        let R ← Little.rectsC V
        rectsT 0 L.lay.last z.c₁ z.c₂ R).cost + (4 * ((PE.unit fx.sd.n κ + 9) * (L.lay.ps.size + 1)) + Log.price.1.unit fx.sd.n 0) := by
  have p := trees_price (L := (L.adoptT fx z D).val) hE hl hz hZ hr
  obtain ⟨ver, T', -⟩ := h.trees
  obtain ⟨-, -, -, -, -, q⟩ := T'.pushed hs hD (treesT z L.lay ((L.adoptT fx z D).val.readA fx D) ((L.adoptT fx z D).val.readC fx D)).val
  have e : (L.adoptT fx z D).cost = (L.one.adoptT fx.b D (fun i P => (-i, fx.sd.n - P.2.1, fx.sd.n - P.1, P.2.2)) fun V => do
        let R ← Little.rectsA V
        rectsT z.r₁ z.r₂ 0 L.lay.last R).cost + ((L.two.adoptT fx.b D (fun i P => (i, P)) fun V => do
        let R ← Little.rectsC V
        rectsT 0 L.lay.last z.c₁ z.c₂ R).cost + ((treesT z L.lay ((L.adoptT fx z D).val.readA fx D) ((L.adoptT fx z D).val.readC fx D)).cost +
          ((L.trees.push D (treesT z L.lay ((L.adoptT fx z D).val.readA fx D) ((L.adoptT fx z D).val.readC fx D)).val).cost + 0))) := rfl
  have p' : (treesT z L.lay ((L.adoptT fx z D).val.readA fx D) ((L.adoptT fx z D).val.readC fx D)).cost ≤ 4 * ((PE.unit fx.sd.n κ + 9) * (L.lay.ps.size + 1)) := p
  omega

end RangeLIS.Curve.Ind.Tall
