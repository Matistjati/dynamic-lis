import RangeLIS.Curve.RLReweigh
import RangeLIS.Curve.KSizeFindSw
import RangeLIS.Curve.KSizeFindSwap

/-!
# The size of the stored numbers, searches 4: one version of a layer (`LayerSolver`)

**Paper:** `sec:formal`, "The size of the numbers".

| here | says |
|---|---|
| `layerN`, `LayerIn` | all numbers of a version: the switches, the table of the live maxima, their four stores |
| `birth_in` | the first version, `O = 0` |
| `refit_in` | a leg adoption through `c` changes: `O` grows by `50 Z (4 c + 1)` |
| `reweigh_in` | a new family with at most `m` unit intervals for each name: `O` grows by `50 Z (3 m + 1)` |

`Z` bounds the weights and the entries of both legs before and after; `C₀` the initial functions (`BirthIn`); `H` the axes; `V` the pivots.  So `O` is at most (number of versions) × `50 Z (4 n + 1)`.
**Not covered**: `Birth.pick` and `Birth.base` are functions, a predicate cannot see their numbers.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps
open RangeLIS.BelowHalf (Dual.sign Dual.Base Dual.Roots Dual.Is Dual.start)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins)
open RangeLIS.BelowHalf.Store (Cold Vec Table vecGood tableGood Splits)
open DynLIS.CubeOuter (Price lg)

/-! ### What is stored -/

def rootsN (R : Dual.Roots) : List ℤ := vecN R.b ++ (vecN R.G ++ (vecN R.u ++ vecN R.z))

def layerN (s : LayerSolver) : List ℤ := swN s.J ++ tabN rootsN s.L

/-- One live maximum: ranges, sums of tags, values. -/
structure RootsIn (H C₀ O : ℤ) (R : Dual.Roots) : Prop where
  rng : R.b.In H ∧ R.G.In H ∧ R.u.In H ∧ R.z.In H
  fits : R.Fits O (C₀ + O)

structure LayerIn (T H V C₀ O : ℤ) (s : LayerSolver) : Prop where
  sw : SwIn H V s.J
  tab : TabIn T (RootsIn H C₀ O) s.L

/-- The entries on the domain are at most `Z`. -/
def MatIn (S : Shape) (Z : ℤ) (M : Mat) : Prop := ∀ p j, S.Feas p j → |M p j| ≤ Z

/-- What the birth has to say: the axes, the terminals, and the least values of the initial functions. -/
structure BirthIn (H V C₀ : ℤ) (K : Birth) : Prop where
  slab : SlabIn H V K.X
  piv : |K.X.p₀| ≤ H ∧ |K.X.p₁| ≤ H
  ends : (|K.z₀| ≤ C₀ ∧ |K.z₁| ≤ C₀) ∧ |K.z₀| ≤ H ∧ |K.z₁| ≤ H
  base : ∀ i, K.X.i₀ ≤ i → i ≤ K.X.i₁ → BaseLow (K.base i) C₀

variable {T H V C₀ O O' Z : ℤ}

theorem RootsIn.mono {R : Dual.Roots} (h : RootsIn H C₀ O R) (hO : O ≤ O') : RootsIn H C₀ O' R := ⟨h.rng, h.fits.mono hO (by omega)⟩

theorem LayerIn.mono {s : LayerSolver} (h : LayerIn T H V C₀ O s) (hO : O ≤ O') : LayerIn T H V C₀ O' s := ⟨h.sw, h.tab.imp fun _ k => k.mono hO⟩

theorem RootsIn.sized {R : Dual.Roots} (h : RootsIn H C₀ O R) (hC : 0 ≤ C₀) (hH : 0 ≤ H) : Sized (2 * H + C₀ + 2 * O + 3) (rootsN R) := by
  have one : ∀ {v : Vec}, v.In H → v.Fits O (C₀ + O) → Sized (2 * H + C₀ + 2 * O + 3) (vecN v) := fun a b => (vec_sized a b (by omega) hH).mono (by omega)
  exact sized_append.2 ⟨one h.rng.1 h.fits.b, sized_append.2 ⟨one h.rng.2.1 h.fits.G, sized_append.2 ⟨one h.rng.2.2.1 h.fits.u, one h.rng.2.2.2 h.fits.z⟩⟩⟩

theorem TabIn.sized {α : Type} {P : α → Prop} {f : α → List ℤ} {B : ℤ} {t : Table α} (h : TabIn T P t) (hT : T ≤ B) (hf : ∀ x, P x → Sized B (f x)) : Sized B (tabN f t) := by
  obtain ⟨⟨a, b, c⟩, d⟩ := h
  exact sized_cons.2 ⟨a.trans hT, sized_cons.2 ⟨b.trans hT, sized_cons.2 ⟨by rw [abs_of_nonneg (by positivity)]; exact c.trans hT, sized_flat.2 fun x hx => hf x (d x hx)⟩⟩⟩

/-- **All numbers of a version.** -/
theorem LayerIn.sized {s : LayerSolver} (h : LayerIn T H V C₀ O s) (hT : 0 ≤ T) (hH : 0 ≤ H) (hV : 0 ≤ V) (hC : 0 ≤ C₀) (hO : 0 ≤ O) : Sized (T + 2 * H + V + C₀ + 2 * O + 3) (layerN s) :=
  sized_append.2 ⟨(h.sw.sized hH hV).mono (by omega), h.tab.sized (by omega) fun _ k => (k.sized hC hH).mono (by omega)⟩

/-! ### The ranges stay -/

theorem runs_same (C : Cold) (c : ℤ) : ∀ (L : List Piece) (v : Vec), v.In H → (addRunsT C c v L).val.In H
  | [], _, h => h
  | r :: L, v, h => runs_same C c L (v.add C r.1 r.2.1 (c * r.2.2)).val h

theorem all_same (C : Cold) : ∀ (L : List (ℤ × ℤ × ℤ)) (v : Vec), v.In H → (RangeLIS.BelowHalf.Store.setAll C v L).val.In H
  | [], _, h => h
  | r :: L, v, h => all_same C L (v.set C r.1 r.2.1 r.2.2).val h

theorem swap_same {B : Dual.Base} {m : ℤ → ℤ → Steps ℤ} {Q : Screen} {R : Dual.Roots} {ws : List (Bool × ℤ × ℤ)} (h : R.b.In H ∧ R.G.In H ∧ R.u.In H ∧ R.z.In H) :
    let r := (swapT B m Q R ws).val.1; r.b.In H ∧ r.G.In H ∧ r.u.In H ∧ r.z.In H := by
  intro r
  simp only [r, swapT, val_bind, val_pure]
  exact ⟨runs_same _ _ _ _ h.1, runs_same _ _ _ _ h.2.1, all_same _ _ _ h.2.2.1, runs_same _ _ _ _ (runs_same _ _ _ _ h.2.2.2)⟩

/-! ### One name -/

variable {n κ : ℕ} {K : Birth} {W : Origin} {s : LayerSolver} {f A C f' A' C' : Mat} {rf ra rc : Entry}

set_option maxHeartbeats 1000000 in
/-- **One name**, along `nameGood`. -/
theorem name_in {k₁ φ₁ ρ₁ k₂ φ₂ ρ₂ : ℕ} {Q₁ Q₂ : Screen} {i : ℤ} (hK : K.Good W n κ) (hs : s.Is K W f A C) (h1 : rf.Reads K.X.left f κ) (h2 : ra.Reads K.X.right A κ) (h3 : rc.Reads K.right C κ) (i1 : K.X.i₀ ≤ i) (i2 : i ≤ K.X.i₁)
    (q₁ : Q₁.Good K.X.right (change (f i) (f' i) A A') κ φ₁ ρ₁) (p₁ : Path K.X.right k₁ (weighted (f i) A) (weighted (f' i) A')) (q₂ : Q₂.Good K.right (fun p j => C' p j - C p j) κ φ₂ ρ₂) (p₂ : Path K.right k₂ C C')
    (hZ : 1 ≤ Z) (mf : MatIn K.X.left Z f) (mf' : MatIn K.X.left Z f') (mA : MatIn K.X.right Z A) (mA' : MatIn K.X.right Z A') (mC : MatIn K.right Z C) (mC' : MatIn K.right Z C') (hB : BirthIn H V C₀ K)
    (hL : TabIn T (RootsIn H C₀ O) s.L) (hO : O + 50 * Z * (k₂ + 3 * k₁ + 1) ≤ O') {L : Table Dual.Roots} (hL' : TabIn T (RootsIn H C₀ O') L) : TabIn T (RootsIn H C₀ O') (nameT K s rf ra rc Q₁ Q₂ L i).val := by
  obtain ⟨P₁, h₁⟩ := tableGood
  obtain ⟨P₂, h₂⟩ := lineGood
  obtain ⟨P₃, h₃⟩ := runsGood
  have hX := hK.slab
  obtain ⟨F₀, t0, live⟩ := hs.live
  obtain ⟨R, w, G, eR, tW, lR⟩ := live i i1 i2
  obtain ⟨I, g1, g2, g3⟩ := h₂ n κ K.X K.pick W.f W.A f A rf ra s.J hX hK.pick hK.names hK.legs hs.joint hs.names hs.legs h1 h2 i K.X.x₀ K.X.x₁ K.X.p₀ K.X.p₁
    ⟨⟨i1, i2⟩, ⟨le_rfl, hX.pivots.1⟩, le_rfl, hX.sites.1, le_rfl⟩ le_rfl hX.pivots.1 le_rfl
  obtain ⟨W₁, tW₁, -⟩ := exists_top_off hX.sites.1 hX.pivots.1 (f' i) A' (fun _ => 0)
  have r := h₃ (Vec × Sw) n (P₂.unit n κ + κ) φ₁ ρ₁ k₁ K.axes (lineSolver K.pick K.X rf ra s.J i K.X.x₀ K.X.x₁ K.X.p₀ K.X.p₁) Q₁ I A A' (f i) (f' i) w W₁ _
    ⟨hX.sites, ⟨hX.pivots.1, hX.pivots.2, hK.pivots⟩, hX.depth⟩ (g1.mono (by omega)) g2 tW tW₁ (q₁.mono (by omega) le_rfl) p₁
  set g := runsT (lineSolver K.pick K.X rf ra s.J i K.X.x₀ K.X.x₁ K.X.p₀ K.X.p₁) Q₁ K.axes (lineStart K.X.x₀ K.X.x₁).val
  obtain ⟨⟨r0, -⟩, r2, r3⟩ := r
  have r1 : Splits (fun j => W₁ j - w j) K.X.p₁ K.X.p₀ g.val := r0
  obtain ⟨u1, -, u3, -⟩ := unitsT_spec g.val K.X.p₀ 0 r1
  have few : climb g.val 0 ≤ 3 * k₁ := by
    rw [climb_eq r1 hX.pivots.1]
    have a := top_vary hX.sites.1 hX.pivots.1 p₁ tW tW₁
    have b := top_close p₁ tW tW₁ (j := K.X.p₀) ⟨le_rfl, hX.pivots.1⟩
    simp only [sub_zero]; exact Nat.le_trans (Nat.add_le_add b a) (by omega)
  set ws := unitsT K.X.p₁ 0 g.val
  obtain ⟨b1, b2, b3, b4⟩ := hK.axes i
  have eS : full (K.base i).lo (K.base i).hi (K.base i).x0 (K.base i).x1 = K.right := by rw [b1, b2, b3, b4]; rfl
  -- the version of this name
  have e0 : (s.L.get i).val = some R := ((h₁ Dual.Roots n K.X.i₀ K.X.i₁ hX.names.1 hX.names.2).2 _ _ t0 i i1 i2).1.1.trans eR
  have ev : (nameT K s rf ra rc Q₁ Q₂ L i).val = (L.put i (swapT (K.base i) rc Q₂ R ws.val).val.1).val := by
    unfold nameT
    rw [val_bind, e0]; rfl
  have RI := hL.get e0
  have fl : ∀ {x}, K.X.x₀ ≤ x → x ≤ K.X.x₁ → K.X.left.Feas i x := fun a b => feas_full.2 ⟨⟨i1, i2⟩, a, b⟩
  have sW : ∀ p, K.X.p₀ ≤ p → p ≤ K.X.p₁ → |w p| ≤ Z + Z ∧ |W₁ p| ≤ Z + Z := fun p a b =>
    ⟨top_abs tW (fun x c d => mf i x (fl c d)) (fun x q k => mA x q k) a b, top_abs tW₁ (fun x c d => mf' i x (fl c d)) (fun x q k => mA' x q k) a b⟩
  have sB : ∀ p, K.X.p₀ ≤ p → p ≤ K.X.p₁ → |w p| ≤ 2 * Z ∧ |w p + total ws.val p| ≤ 2 * Z := fun p a b => by
    have e := u1 p a b
    have := sW p a b
    refine ⟨this.1.trans (by omega), ?_⟩
    rw [e, show w p + (W₁ p - w p - 0) = W₁ p by ring]; exact this.2.trans (by omega)
  have sw := swap_in (n := n) (κ := κ) (φ := φ₂) (ρ := ρ₂) (k := k₂) (B := K.base i) (M₀ := W.C) (b₀ := W.b i) (G₀ := W.G i) (g₀ := W.g i) (u₀ := W.u i) (by rw [eS]; exact hK.base i i1 i2) (by rw [b1, b2]; exact hX.pivots.2) (by rw [b3, b4]; exact hK.ends.2)
    (R := R) (M := C) (M' := C') (b := w) (G := G) (m := rc) (Q := Q₂) (ws := ws.val) (by rw [eS]; exact lR) (by rw [eS]; exact h3) (by rw [eS]; exact p₂) (by rw [eS]; exact q₂) (Y := 2 * Z) (C₀ := C₀) (O := O) (by omega)
    (by rw [eS]; exact fun p j k => ⟨(mC p j k).trans (by omega), (mC' p j k).trans (by omega)⟩)
    (by rw [b1, b2]; exact sB)
    (by rw [b3, b4]; exact hB.ends.1) (hB.base i i1 i2) RI.fits
  have len : (ws.val.length : ℤ) ≤ 3 * k₁ := by rw [u3]; exact_mod_cast few
  have grow : O + 25 * (2 * Z) * (k₂ + ws.val.length + 1) ≤ O' := by
    have : 25 * (2 * Z) * (k₂ + ws.val.length + 1) ≤ 25 * (2 * Z) * (k₂ + 3 * k₁ + 1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have e : 25 * (2 * Z) * (k₂ + 3 * k₁ + 1) = 50 * Z * (k₂ + 3 * k₁ + 1) := by ring
    omega
  rw [ev]
  exact hL'.put i ⟨swap_same RI.rng, sw.mono grow (by omega)⟩

/-- All names. -/
theorem names_in {Q₁ Q₂ : Screen} (h : ∀ i, K.X.i₀ ≤ i → i ≤ K.X.i₁ → ∀ L, TabIn T (RootsIn H C₀ O') L → TabIn T (RootsIn H C₀ O') (nameT K s rf ra rc Q₁ Q₂ L i).val) :
    ∀ (k : ℕ) (i : ℤ) (L : Table Dual.Roots), K.X.i₀ ≤ i → i + k ≤ K.X.i₁ + 1 → TabIn T (RootsIn H C₀ O') L → TabIn T (RootsIn H C₀ O') (namesT K s rf ra rc Q₁ Q₂ k i L).val
  | 0, _, _, _, _, hL => hL
  | k + 1, i, L, hi, hk, hL => by
    push_cast at hk
    simp only [namesT, val_bind]
    exact names_in h k (i + 1) _ (by omega) (by omega) (h i hi (by omega) L hL)

/-! ### An adoption -/

/-- **R5, a leg adoption**, along `refitGood`. -/
theorem refit_in {c w : ℕ} {ra' : Entry} {VA VC : List Shift} (hK : K.Good W n κ) (hs : s.Is K W f A C) (h1 : rf.Reads K.X.left f κ) (h2 : ra.Reads K.X.right A κ) (h4 : rc.Reads K.right C κ)
    (hv : ∀ v ∈ VA ++ VC, v.2.1 ≤ v.2.2.1) (hv' : ∀ v ∈ VA, K.X.p₀ ≤ v.1 ∧ v.1 ≤ K.X.p₁) (hA : ∀ x p, K.X.right.Feas x p → A' x p = A x p + nameLine VA p x) (hC : ∀ p j, K.right.Feas p j → C' p j = C p j + nameLine VC p j)
    (pA : Path K.X.right c A A') (pC : Path K.right c C C') (hc : 1 ≤ c) (hw : VA.length + VC.length ≤ w * (K.marks * c))
    (hZ : 1 ≤ Z) (mf : MatIn K.X.left Z f) (mA : MatIn K.X.right Z A) (mA' : MatIn K.X.right Z A') (mC : MatIn K.right Z C) (mC' : MatIn K.right Z C') (hB : BirthIn H V C₀ K)
    (hL : LayerIn T H V C₀ O s) (hO : O + 50 * Z * (4 * c + 1) ≤ O') : LayerIn T H V C₀ O' (refitT K s rf ra ra' rc VA VC).val.1 := by
  obtain ⟨P₁, h₁⟩ := rectGood
  obtain ⟨P₂, h₂⟩ := comparisonGood
  set N := n + w * (K.marks * c) with hN
  have hX := hK.slab
  set RA : List Rect := VA.map fun v => (⟨v.2.1, v.2.2.1, v.1, v.1⟩, v.2.2.2) with eA
  set RC : List Rect := VC.map fun v => (⟨v.1, v.1, v.2.1, v.2.2.1⟩, v.2.2.2) with eC
  have lA : RA.length = VA.length := List.length_map ..
  have lC : RC.length = VC.length := List.length_map ..
  have sA : ∀ x p, K.X.right.Feas x p → A' x p - A x p = rectSum RA x p := fun x p k => by
    rw [hA x p k, add_sub_cancel_left]
    simp only [nameLine, rectSum, eA, List.map_map]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp]
    exact if_congr (by omega) rfl rfl
  have sC : ∀ p j, K.right.Feas p j → C' p j - C p j = rectSum RC p j := fun p j k => by
    rw [hC p j k, add_sub_cancel_left]
    simp only [nameLine, rectSum, eC, List.map_map]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp]
    exact if_congr (by omega) rfl rfl
  have a := leg_screen (u := w * (K.marks * c)) h₁ h₂ hX.sites.1 hX.sites.2.1 hX.pivots.1 hX.pivots.2 (rs := RA) (fun x hx => by
    obtain ⟨v, hv1, rfl⟩ := List.mem_map.1 hx
    exact ⟨hv v (List.mem_append_left _ hv1), le_rfl⟩) sA pA hc (by omega)
  have b := leg_screen (u := w * (K.marks * c)) h₁ h₂ hX.pivots.1 hX.pivots.2 hK.ends.1 hK.ends.2 (rs := RC) (fun x hx => by
    obtain ⟨v, hv1, rfl⟩ := List.mem_map.1 hx
    exact ⟨le_rfl, hv v (List.mem_append_right _ hv1)⟩) sC pC hc (by omega)
  rw [← hN] at a b
  set IA := rectsT K.X.x₀ K.X.x₁ K.X.p₀ K.X.p₁ RA
  set IC := rectsT K.X.p₀ K.X.p₁ K.z₀ K.z₁ RC
  have a3 := a.2.2
  have b3 := b.2.2
  set S₂ := P₂.unit N 0
  have ev : (refitT K s rf ra ra' rc VA VC).val = (⟨(jointSetT K.pick K.X rf ra' s.J [] VA).val, (namesT K s rf ra rc (sumScreen [IA.val.testT]) (sumScreen [IC.val.testT]) K.names K.X.i₀ s.L).val⟩, IA.val, IC.val) := rfl
  have O0 : O ≤ O' := by have : 0 ≤ 50 * Z * (4 * c + 1) := by positivity
                         omega
  rw [ev]
  refine ⟨jointSet_in hB.slab hL.sw _ fun v hv => ?_, names_in (fun i i1 i2 L hL' => ?_) K.names K.X.i₀ s.L le_rfl (by have := hX.names; unfold Birth.names; omega) (hL.tab.imp fun _ k => k.mono O0)⟩
  · have := hv' v hv; have := hB.slab.pivots
    simp only [abs_le] at *; omega
  · exact name_in (n := n) (κ := κ + S₂) (f' := f) (A' := A') (C' := C') (k₁ := c) (k₂ := c) (φ₁ := 2 * c) (φ₂ := 2 * c) (ρ₁ := S₂ * c) (ρ₂ := S₂ * c) (hK.mono (by omega)) hs (h1.mono (by omega)) (h2.mono (by omega)) (h4.mono (by omega)) i1 i2
      ((a3.mono (by omega) le_rfl).congr fun x p _ => by simp only [change]; ring) (pA.weigh (f i)) (b3.mono (by omega) le_rfl) pC hZ mf mf mA mA' mC mC' hB hL.tab (le_trans (le_of_eq (by ring)) hO) hL'

/-! ### A new family -/

theorem reweighNames_in {m : ℕ} (hK : K.Good W n κ) (hs : s.Is K W f A C) (h1 : rf.Reads K.X.left f κ) (h2 : ra.Reads K.X.right A κ) (h4 : rc.Reads K.right C κ) (hC : Rising K.right C)
    (hZ : 1 ≤ Z) (mf : MatIn K.X.left Z f) (mf' : MatIn K.X.left Z f') (mA : MatIn K.X.right Z A) (mC : MatIn K.right Z C) (hB : BirthIn H V C₀ K) (hL : TabIn T (RootsIn H C₀ O) s.L) (hO : O + 50 * Z * (3 * m + 1) ≤ O') :
    ∀ (U : List (ℤ × List (Bool × ℤ × ℤ))) (L : Table Dual.Roots), TabIn T (RootsIn H C₀ O') L → (∀ u ∈ U, (K.X.i₀ ≤ u.1 ∧ u.1 ≤ K.X.i₁) ∧ ∀ x, f' u.1 x = f u.1 x + total u.2 x) → (∀ u ∈ U, u.2.length ≤ m) →
      TabIn T (RootsIn H C₀ O') (reweighNamesT K s rf ra rc U L).val
  | [], _, hL', _, _ => hL'
  | u :: U, L, hL', hU, hm => by
    obtain ⟨P₁, h₁⟩ := vecGood
    obtain ⟨⟨i1, i2⟩, hf⟩ := hU u List.mem_cons_self
    have hX := hK.slab
    obtain ⟨z1, -⟩ := zeroT_spec h₁ hX.sites.1 hX.sites.2.1
    set P := u.2.map fun x : Bool × ℤ × ℤ => ((x.2.1, x.2.2, Dual.sign x.1) : Piece) with eP
    obtain ⟨w1, -⟩ := addAll_spec h₁ hX.sites.1 hX.sites.2.1 1 P _ _ z1
    set w := ((Stripe.zeroT K.X.x₀ K.X.x₁).val.addAllT 1 P)
    have ew : (fun x => 0 + rSumOf 1 P x) = total u.2 := by funext x; rw [zero_add]; exact sumOf_total u.2 x
    rw [ew] at w1
    have q1 := plusRows_good h₁ (zeroScreen_good K.X.right) (fun p h => row_full.1 h) hX.sites.2.1 w1
    have ef : f' u.1 = fun x => f u.1 x + total u.2 x := funext hf
    have lm := hm u List.mem_cons_self
    have g : O + 50 * Z * ((0 : ℕ) + 3 * (0 + u.2.length : ℕ) + 1) ≤ O' := by
      have : 50 * Z * ((0 : ℕ) + 3 * (0 + u.2.length : ℕ) + 1) ≤ 50 * Z * (3 * m + 1) := mul_le_mul_of_nonneg_left (by push_cast; omega) (by omega)
      omega
    have a1 := name_in (n := n) (κ := κ + (3 * P₁.unit n 0 + 2)) (f' := f') (A' := A) (C' := C) (Q₁ := zeroScreen.plusRows w.val) (Q₂ := zeroScreen) (hK.mono (by omega)) hs
      (h1.mono (by omega)) (h2.mono (by omega)) (h4.mono (by omega)) i1 i2 ((q1.mono (by omega) le_rfl).congr fun x p _ => by simp only [change, hf x]; ring)
      (by rw [ef]; exact weighted_path (.refl hs.legs) (f u.1) u.2) (((zeroScreen_good K.right).mono (by omega) le_rfl).congr fun p j _ => sub_self _) (.refl hC) hZ mf mf' mA mA mC mC hB hL g hL'
    exact reweighNames_in hK hs h1 h2 h4 hC hZ mf mf' mA mC hB hL hO U _ a1 (fun v hv => hU v (List.mem_cons_of_mem _ hv)) fun v hv => hm v (List.mem_cons_of_mem _ hv)

/-- **R5, a new input family**, along `reweighGood`. -/
theorem reweigh_in {m : ℕ} {rf' : Entry} {U : List (ℤ × List (Bool × ℤ × ℤ))} (hK : K.Good W n κ) (hs : s.Is K W f A C) (h1 : rf.Reads K.X.left f κ) (h2 : ra.Reads K.X.right A κ) (h4 : rc.Reads K.right C κ)
    (hU : ∀ u ∈ U, (K.X.i₀ ≤ u.1 ∧ u.1 ≤ K.X.i₁) ∧ ∀ x, f' u.1 x = f u.1 x + total u.2 x) (hm : ∀ u ∈ U, u.2.length ≤ m)
    (hZ : 1 ≤ Z) (mf : MatIn K.X.left Z f) (mf' : MatIn K.X.left Z f') (mA : MatIn K.X.right Z A) (mC : MatIn K.right Z C) (hB : BirthIn H V C₀ K) (hL : LayerIn T H V C₀ O s) (hO : O + 50 * Z * (3 * m + 1) ≤ O') :
    LayerIn T H V C₀ O' (reweighT K s rf rf' ra rc U).val := by
  have hC : Rising K.right C := by obtain ⟨F, -, l⟩ := hs.live; obtain ⟨R, W, G, -, -, k⟩ := l K.X.i₀ le_rfl hK.slab.names.1; exact k.rising
  have O0 : O ≤ O' := by have : 0 ≤ 50 * Z * (3 * m + 1) := by positivity
                         omega
  exact ⟨jointSet_in hB.slab hL.sw _ fun _ h => absurd h List.not_mem_nil, reweighNames_in hK hs h1 h2 h4 hC hZ mf mf' mA mC hB hL.tab hO U s.L (hL.tab.imp fun _ k => k.mono O0) hU hm⟩

/-! ### The birth -/

theorem birthGo_in (hK : K.Good W n κ) (hB : BirthIn H V C₀ K) (hC : 0 ≤ C₀) : ∀ (k : ℕ) (i : ℤ) (L : Table Dual.Roots), TabIn T (RootsIn H C₀ 0) L → TabIn T (RootsIn H C₀ 0) (birthT.go K k i L).val
  | 0, _, _, h => h
  | k + 1, i, L, h => by
    simp only [birthT.go, val_bind]
    refine birthGo_in hK hB hC k (i + 1) _ (h.put i ⟨?_, RangeLIS.BelowHalf.Dual.start_size _ le_rfl⟩)
    obtain ⟨b1, b2, b3, b4⟩ := hK.axes i
    have p : |(K.base i).lo| ≤ H ∧ |(K.base i).hi| ≤ H := by rw [b1, b2]; exact hB.piv
    have z : |(K.base i).x0| ≤ H ∧ |(K.base i).x1| ≤ H := by rw [b3, b4]; exact hB.ends.2
    exact ⟨RangeLIS.BelowHalf.Piece.vec_in p.1 p.2, RangeLIS.BelowHalf.Piece.vec_in z.1 z.2, RangeLIS.BelowHalf.Piece.vec_in p.1 p.2, RangeLIS.BelowHalf.Piece.vec_in p.1 p.2⟩

/-- **The first version.** -/
theorem birth_in (hK : K.Good W n κ) (hB : BirthIn H V C₀ K) (hT : 2 * H + 3 ≤ T) : LayerIn T H V C₀ 0 (birthT K).val := by
  have H0 := hB.slab.pos.1
  have C0 : 0 ≤ C₀ := (abs_nonneg _).trans hB.ends.1.1
  have a := hB.slab.names
  refine ⟨trivial, birthGo_in hK hB C0 _ _ _ (tab_start (a.1.trans (by omega)) (a.2.trans (by omega)) ?_ (by omega))⟩
  simp only [abs_le] at a; omega

end RangeLIS.Curve.Size
