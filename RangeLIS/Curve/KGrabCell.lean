import RangeLIS.Curve.KGrabSum
import RangeLIS.Curve.KBirthProf

/-!
# D4, the birth of a high cell: the cell from its layers

**Paper:** `lem:high-step`.

**`birthOk_of : LayerOk B → BirthOk B`.**

| text | here |
|---|---|
| B3, one layer for each random integer | `seeds_eq`: the program reads the whole random string |
| "one balanced table of the points" at the birth | `shelved_birth` |
| (34), all layers | `birth_cost` with `birth_sum` |
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point Sorted)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.BelowHalf (layersS)
open RangeLIS.BelowHalf.Route (Shelf)
open RangeLIS.Curve.Little (Log)
open RangeLIS.Curve.Sample (bins)
open DynLIS.CubeOuter (Price lg)

variable {A : Maker} {W : Truth} {B : ℕ} {I : Place} {q : Plot} {N : Num} {v : ℕ}

/-- The random string, read entry by entry. -/
theorem seeds_eq (χ : Array ℕ) : (countT χ.size 0).val.map (fun i : ℤ => χ.getD i.toNat 0) = χ.toList := by
  rw [countT_val, List.map_map]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have h : i < χ.size := by simpa using h2
  simp [h]

/-- The value of the birth. -/
theorem birth_val (q : Plot) : (birthT (A := A) q).val = ⟨q.fx, q.dom, q.per, 0, (picks q).map fun P => (layerT q.fx q.dom q.p q.D q.pts P).val,
    (Log.start q.fx.sd.n q.D (Shelf.fill q.fx.I.a q.fx.I.b q.pts).val).val, [], none⟩ := by
  unfold birthT picks
  simp only [val_bind, val_pure, val_mapL, val_traverseL, seeds_eq]

/-- The parts of its cost. -/
theorem birth_cost (q : Plot) : (birthT (A := A) q).cost = (countT q.fx.sd.χ.size 0).cost + ((countT q.fx.sd.χ.size 0).val.length + 1) + (layersS (256 * q.fx.b ^ 6) q.fx.sd.χ.toList q.pts).cost +
    (Little.fullT (layersS (256 * q.fx.b ^ 6) q.fx.sd.χ.toList q.pts).val.2).cost + (traverseL (layerT (A := A) q.fx q.dom q.p q.D q.pts) (picks q)).cost +
      (Shelf.fill q.fx.I.a q.fx.I.b q.pts).cost + (Log.start q.fx.sd.n q.D (Shelf.fill q.fx.I.a q.fx.I.b q.pts).val).cost := by
  unfold birthT picks
  simp only [val_bind, val_pure, val_mapL, cost_bind, cost_pure, cost_mapL, seeds_eq]
  omega

theorem traverse_cost {α β : Type} (f : α → Steps β) : ∀ L : List α, (traverseL f L).cost = (L.map fun x => (f x).cost).sum + L.length + 1
  | [] => rfl
  | x :: L => by
    simp only [traverseL, cost_bind, cost_tick, cost_pure, traverse_cost f L, List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- **The table of the points at the birth**: version `0`. -/
theorem shelved_birth (hW : W.Ok B) (hs : Site W I N q v) : Shelved W I q (Log.start q.fx.sd.n q.D (Shelf.fill q.fx.I.a q.fx.I.b q.pts).val).val q.D ∧
    (Shelf.fill q.fx.I.a q.fx.I.b q.pts).cost ≤ (lg (12 * W.n) + 3) * (q.pts.length + 1) ∧ (Log.start q.fx.sd.n q.D (Shelf.fill q.fx.I.a q.fx.I.b q.pts).val).cost ≤ Log.price.1.unit W.n 0 := by
  have hf : q.fx.sd.n = W.n ∧ q.fx.I = I := by rw [hs.fix]; exact ⟨rfl, rfl⟩
  rw [hf.1, hf.2]
  obtain ⟨hw, hab, -⟩ := hs.place.slab
  have hp := row_birth hW hs
  obtain ⟨f1, f2⟩ := Shelf.fill_spec (n := 12 * W.n) hab (by have := hs.place.slab; have := hW.pos.2; omega) hs.list.2.1 fun z hz => (row_inside hW (hp ▸ hz)).1
  have dm : StrictMono fun i => q.D + i := fun a b h => Nat.add_lt_add_left h _
  obtain ⟨g1, g2, g3⟩ := Log.start_is (n := W.n) dm (Shelf.fill I.a I.b q.pts).val
  simp only [Nat.add_zero] at g1 g2 g3
  have loc : (home I q).loc W q.D = 0 := Place.loc_birth (I := home I q)
  have day : (home I q).date W 0 = q.D := le_antisymm (Place.date_le (I := home I q) le_rfl (Nat.zero_le _)) (Place.date_spec (I := home I q) (D := q.D) le_rfl (Nat.zero_le _)).1
  refine ⟨⟨_, _, g1, by rw [g2, loc], fun i hi => ?_⟩, f2, g3⟩
  obtain rfl : i = 0 := by omega
  refine ⟨day.symm, ?_⟩
  simp only [Nat.add_zero]
  rw [← hp]; exact f1

/-- **The birth of the cell**, from the births of its layers. -/
theorem birthOk_of (B : ℕ) (hL : LayerOk B) : BirthOk B := by
  obtain ⟨e₁, f₁⟩ := hL
  obtain ⟨e₃, f₃⟩ := list_mild
  refine ⟨max e₁ e₃, fun x hx => ?_⟩
  obtain ⟨b₁, g₁⟩ := f₁ x (by omega)
  obtain ⟨b₂, g₂⟩ := birth_mild B x
  refine ⟨max 7 (max b₁ b₂), fun p st k κ₀ K K₁ K' A Z W I q now E => ?_⟩
  have lay := g₁ p st k κ₀ K K₁ K' A Z W I q now (E.less (by omega))
  have hW := E.truth.1
  have hs := E.site
  have hV := env_bins E (Nat.le_max_left 7 _)
  have num := E.big.place.num
  have hS : 1 ≤ st.N.S := by rw [num.same.1]; exact E.big.par.one.1
  have hB : 1 ≤ bins W.n := by have := Nat.one_le_pow 6 (bits W.n) (by have := Logs.seven_le_bits W.n; omega); unfold Sample.bins; omega
  have L1 : 1 ≤ 2 * bits W.n := by have := Logs.seven_le_bits W.n; omega
  have more : birthC B W.n (small W x) ≤ K' := (E.less (show b₂ ≤ _ by omega)).pays (f := fun n => birthC B n ((2 * bits n) ^ x)) (by rw [Nat.mul_one]; exact g₂ W.n 1 le_rfl)
  have pts : Log.price₂.1.unit W.n 0 + 3 * (2 * lg (12 * W.n) + 2) + 1 ≤ small W x := by
    have := f₃ W.n 1 le_rfl
    rw [Nat.one_pow, Nat.mul_one] at this
    exact this.trans (Nat.pow_le_pow_right L1 (by omega))
  obtain ⟨sh, s2, s3⟩ := shelved_birth hW hs
  have loc : (home I q).loc W q.D = 0 := Place.loc_birth (I := home I q)
  have mem : ∀ L ∈ (picks q).map (fun P => (layerT (A := A) q.fx q.dom q.p q.D q.pts P).val), L.Good Z W p k κ₀ B (small W x) I q (tms W I q) q.D ∧ L.two.log.size = 0 := fun L h => by
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 h
    exact ⟨(lay P hP).1, (lay P hP).2.1.2⟩
  beta_reduce
  intro r
  have rv : r.val = _ := birth_val q
  have rc : r.cost = _ := birth_cost q
  -- the layers with their groups
  have price : ∀ P ∈ picks q, ∃ X, (layerT (A := A) q.fx q.dom q.p q.D q.pts P).val.Bill Z W p k κ₀ (tms W I q) q.D X ∧
      (layerT (A := A) q.fx q.dom q.p q.D q.pts P).cost ≤ X + 4 * small W x * bins W.n * (st.N.S + q.p) := fun P hP => by
    obtain ⟨X, x1, x2⟩ := (lay P hP).2.2
    exact ⟨X, x1, x2.trans (Nat.add_le_add_left (layer_price num.one.1 hS hB (by rw [num.same.2]; exact num.roles) (pick_thin hW hs hV hP) hs.list.2.2) X)⟩
  obtain ⟨xs, y1, y2⟩ := lays_bill (f := fun P => (layerT (A := A) q.fx q.dom q.p q.D q.pts P).val) (g := fun P => (layerT (A := A) q.fx q.dom q.p q.D q.pts P).cost) price
  refine ⟨?_, by rw [rv], xs.sum, ⟨xs, by rw [rv]; exact y1, rfl⟩, ?_⟩
  · rw [rv]
    refine ⟨⟨rfl, rfl, rfl⟩, fun L h => ?_, ?_, fun L h => (mem L h).1, fun t h1 h2 => ?_, sh, ?_⟩
    · rw [loc, (mem L h).2]
      exact ⟨by simp, (per_large hs hS).2⟩
    · rw [List.map_map]
      exact (List.map_congr_left fun P hP => (lay P hP).2.1.1).trans (List.map_id _)
    · obtain ⟨a, b⟩ := Shelved.points hW hs hV hs.dates.2.1 sh h1 h2
      exact ⟨a, b.trans (Nat.mul_le_mul_right _ pts)⟩
    · exact (if_neg fun z => by have := z.2; omega).symm
  · -- (34)
    have hQ : (picks q).length = Sample.draws B W.n := (picks_spec hW hs hV).1.trans hW.layers
    have hχ : q.fx.sd.χ.size = Sample.draws B W.n := by rw [← hW.layers, hs.fix]; simp [Truth.seed]
    have hm : q.pts.length ≤ W.n := by have := row_length hW hs q.D; rw [← row_birth hW hs] at this; omega
    obtain ⟨-, -, c1, c2⟩ := countT_spec q.fx.sd.χ.size 0
    have c3 := _root_.RangeLIS.BelowHalf.layersS_cost (B := 256 * q.fx.b ^ 6) hm q.fx.sd.χ.toList
    have c4 := (Little.full_spec (some_draw hW hs hV)).2.2
    have c5 := traverse_cost (layerT (A := A) q.fx q.dom q.p q.D q.pts) (picks q)
    have c6 : (layersS (256 * q.fx.b ^ 6) q.fx.sd.χ.toList q.pts).val.2.length = Sample.draws B W.n := by rw [← (Little.full_spec (some_draw hW hs hV)).1]; exact hQ
    rw [Array.length_toList, hχ] at c3
    rw [c6] at c4
    rw [hQ] at c5 y2
    rw [rc]
    refine (birth_sum hs.list.2.2 hS rfl (by rw [c2, hχ]) (by rw [c1, hχ]) c3 c4.le c5.le y2 s2 s3).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ more) _)

end RangeLIS.Curve.Ind.Tall
