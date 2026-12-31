import RangeLIS.Curve.LTextCost
import RangeLIS.Curve.GBatch
import RangeLIS.Curve.USLayer
import RangeLIS.Curve.USViewDefs

/-!
# The text word for word, §11: thm:ordered-maxima **with the solvers of lem:layer-solvers** (`thm_ordered_maxima_solved`)

**Paper:** `thm:ordered-maxima`.

`thm_ordered_maxima` has the solvers as a contract (`Reads.Good`).  Here every layer has a `LayerSolver` that is right (`LayerSolver.Is`: what `lem_layer_solvers_a`, `_b`, `_c` return) for `ω°` and the legs at its reference, and the whole program is `pointsT`: it finds the layers with a requested end, searches, and gives the answers in the order of the requests.

| the text | here |
|---|---|
| the requests with their intervals and corrections by runs | `L : List Probe`, right in the sense of `Listed Φ M` |
| `ω°`, `ω`, connected by `k` signed patches through ordered families | `Φ.f₀`, `Φ.f₁` in `Family.Good n k` |
| the transfer `T` | `M`, ordered (`Base.raw`) |
| the terms of the slab: high rectangles with their layers, other terms | `G.cells`, `G.lows`; `V` finds those with a given end |
| "`ν` the total variation and length of the corrections" | the sum of `Φ.weight` |
| `Σ_γ (k_γ + P_γ)` and the time of the service for other terms | `B` (`View.Good.load`); `G.w`, `G.w'` for one term |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open Steps
open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.BelowHalf.Store (Vec tableGood)
open RangeLIS.BelowHalf.Dual (Roots)
open RangeLIS.Curve.One (Nums View Stand Family CellS LayerS Base Listed Meets pointsT pointsGood')
open RangeLIS.Curve.High (mx First Legs)
open RangeLIS.Curve.Pass (Probe Hit)
open DynLIS.CubeOuter (lg)
open DynLIS.CubeBlock.K3 (Cheap)

instance liveVerInhabited : Inhabited LiveVer := ⟨(0, 0, Quest.noRoots)⟩

/-- **"Every layer has the solvers of lem:layer-solvers for `ω°`"**, for one layer `Y` of a high rectangle with the box `z`.  `K`, `O`: what was built at the first date; `s`: the present version, right for the family `f = ω°` (each input less its value at the first site) and the legs `A0`, `C0` at the reference.  `Qa`, `Qc`: "the price `P_γ` of screens and values of `α - α°` and `β - β°` on ordered lists, with `≲ k_γ + P_γ` flags"; `w` stands for `k_γ + P_γ`, and at most `min w m` patches lead from the reference to the present legs.  `κ₀`: one reading of the inputs and the legs. -/
def Solved (n κ₀ κ w m : ℕ) (Name : ℤ → Prop) (f : Mat) (leg : Legs) (z : Box) (Y : LayerS LiveVer (Vec × Sw)) : Prop :=
  ∃ (num : ℕ) (K : Birth) (O : Origin) (s : LayerSolver) (rf ra rc : Entry) (R₀ : Roots) (Qa Qc : Screen), Y = ownLayer num K s rf ra rc R₀ Qa Qc ∧ K.Good O n κ₀ ∧ s.Is K O (rooted K.X.x₀ f) leg.A0 leg.C0 ∧
    (rf.Reads K.X.left f κ₀ ∧ ra.Reads K.X.right leg.A0 κ₀ ∧ rc.Reads K.right leg.C0 κ₀) ∧ z = ⟨K.X.x₀, K.X.x₁, K.z₀, K.z₁⟩ ∧ (∀ i, Name i → K.X.i₀ ≤ i ∧ i ≤ K.X.i₁) ∧
    (Qa.Good K.X.right (fun x p => leg.A x p - leg.A0 x p) κ w w ∧ Qc.Good K.right (fun p j => leg.C p j - leg.C0 p j) κ w w) ∧ (∃ c ≤ w, c ≤ m ∧ Path K.X.right c leg.A0 leg.A) ∧ ∃ c ≤ w, c ≤ m ∧ Path K.right c leg.C0 leg.C

/-- The solvers of lem:layer-solvers give what the program needs of a layer. -/
theorem solved_good : ∃ P : DynLIS.CubeOuter.Price, ∀ {n κ₀ κ w m : ℕ} {Name : ℤ → Prop} {f : Mat} {leg : Legs} {z : Box} {Y : LayerS LiveVer (Vec × Sw)}, P.unit n κ₀ ≤ κ → Solved n κ₀ κ w m Name f leg z Y → Y.Good z Name f leg κ w m := by
  obtain ⟨P₁, h₁⟩ : ∃ P, OwnSideGood P := by
    obtain ⟨P, hP⟩ : Cheap fun n κ => jointGood.1.unit n κ + RangeLIS.Curve.lineGood.1.unit n κ := by cheap
    exact ⟨P, ownSide_of jointGood.2 RangeLIS.Curve.lineGood.2 hP⟩
  obtain ⟨P, hP⟩ : Cheap fun n κ => P₁.unit n κ + BelowHalf.Dual.liveGood.1.unit n κ + tableGood.1.unit n 0 + κ := by cheap
  have h := ownLayer_of h₁ BelowHalf.Dual.liveGood.2 tableGood.2 hP
  refine ⟨P, ?_⟩
  rintro n κ₀ κ w m Name f leg z Y hk ⟨num, K, O, s, rf, ra, rc, R₀, Qa, Qc, rfl, h1, h2, ⟨h3, h4, h5⟩, h6, h7, ⟨h8, h9⟩, h10, h11⟩
  exact h n κ₀ κ w m num K O s f leg.A0 leg.C0 leg.A leg.C rf ra rc R₀ Qa Qc z Name h1 h2 h3 h4 h5 h6 h7 hk h8 h9 h10 h11

open Classical in
/-- The answer `h` to the request `p`: "the best sum" `g_i(z)`, the *entrance*, and, "if the pair of the entrance and `z` is in a high rectangle, its first contact in all but `(1 + D) η Q` of the layers of this rectangle". -/
structure Answered (Φ : Family) (G : One.Stand LiveVer (Vec × Sw)) (M : Mat) (D Q : ℕ) (η : ℝ) (p : Pass.Probe) (h : Pass.Hit (Notes ℕ)) : Prop where
  value : h.val = mx (Φ.l p.i) p.j (fun x => Φ.f₁ p.i x + M x p.j)
  entrance : High.First (Φ.l p.i) p.j (fun x => Φ.f₁ p.i x + M x p.j) h.site
  contact : ∀ C ∈ G.cells, C.box.Has h.site p.j → ∀ Y ∈ C.layers, ∀ s, List.lookup Y.name h.note = some s → IsLeast {q | Meets (G.leg Y.name) Y.p₀ Y.p₁ M h.site p.j q} s
  most : ∀ C ∈ G.cells, C.box.Has h.site p.j → ((C.layers.countP fun Y => decide (List.lookup Y.name h.note = none) : ℕ) : ℝ) ≤ (1 + D) * (η * Q)

/-- **thm:ordered-maxima (Ordered maxima), with the solvers of lem:layer-solvers.**  "Let `ℓ` requests be given in order, let `ν` be the total variation and length of the corrections, and let `ω°` and `ω` be connected by `k` signed patches through ordered families.  Suppose that the high rectangles are dense, that `(2 + ⌈log₂(1+ℓ)⌉) η < 1`, and that every layer has the solvers of lem:layer-solvers for `ω°`.  For the pairs in other terms let a service be given that returns the best sum and its least site in a given interval of sites, for ordered lists.  Then all requests are answered in `≲ 1 + ℓ + ν + k + Σ_γ (k_γ + P_γ)` time and the time of that service on `≲ 1` lists of length at most `ℓ`."

`Base` holds what is given for the slab at one date (its part on the layers follows from `Solved`): the terms, the density (at most `η Q` of the `Q` layers miss a pair, `hit`), the family, and for each other term its service (`View.Good.ordinary`).  `N.D` is the number of depths that the program uses, `2 ^ N.D > 2 n + 2`, and `Base.nums.dense` says `(1 + N.D) ⌊η Q⌋ < Q`. -/
theorem thm_ordered_maxima_solved (a : ℕ) : ∃ c b, ∀ (n : ℕ) (N : Nums) (V : One.View LiveVer (Vec × Sw)) (G : One.Stand LiveVer (Vec × Sw)) (Φ : Family) (M : Mat) (k r Q B : ℕ) (η : ℝ) (L' : List Pass.Probe), 0 ≤ η → r ≤ L n ^ a →
    (∀ C ∈ G.cells, C.layers.length = Q) → (∀ C ∈ G.cells, ∀ Y ∈ C.layers, Solved n (L n ^ a) (L n ^ c) (G.w Y.name) G.age Φ.Name Φ.old (G.leg Y.name) C.box Y) →
    ((∀ C ∈ G.cells, ∀ Y ∈ C.layers, Y.Good C.box Φ.Name Φ.old (G.leg Y.name) (L n ^ c) (G.w Y.name) G.age) → Base N V G Φ M n k r (Q - 1) ⌊η * Q⌋₊ (L n ^ c) B) →
    Listed Φ M L' → let A := One.pointsT N V L'
    List.Forall₂ (Answered Φ G M N.D Q η) L' A.val ∧ A.cost ≤ L n ^ b * (1 + L'.length + (L'.map Φ.weight).sum + k + B) := by
  obtain ⟨P, hP⟩ := solved_good
  obtain ⟨R, E, hR⟩ := pointsGood'
  obtain ⟨c, hc⟩ : ∃ c, c = P.c + P.e + a + 1 := ⟨_, rfl⟩
  refine ⟨c, (R.c + R.e + c + 1) + (a + c + 1) * E, ?_⟩
  intro n N V G Φ M k r Q B η L' h0 hr _ hs hB hL A
  have u : P.unit n (L n ^ a) ≤ L n ^ c := by rw [hc]; exact unit_le (a := a) P (lg_le_L n) le_rfl
  obtain ⟨g1, g2⟩ := hR _ _ N V G Φ M n k r (Q - 1) ⌊η * Q⌋₊ (L n ^ c) B L' (hB fun C hC Y hY => hP u (hs C hC Y hY)) hL
  refine ⟨?_, g2.trans ?_⟩
  · refine g1.imp fun p h t => ⟨t.1, t.2.1, fun C hC x Y hY s e => t.2.2.first C hC x Y hY s e, fun C hC x => ?_⟩
    have f := Nat.floor_le (mul_nonneg h0 (Nat.cast_nonneg (α := ℝ) Q))
    refine (Nat.cast_le (α := ℝ).2 (t.2.2.most C hC x)).trans ?_
    push_cast
    rw [add_comm (N.D : ℝ) 1]
    exact mul_le_mul_of_nonneg_left f (by positivity)
  · have v : R.unit n (L n ^ c) ≤ L n ^ (R.c + R.e + c + 1) := unit_le (a := c) R (lg_le_L n) le_rfl
    have w : L n ^ c + r + 1 ≤ L n ^ (a + c + 1) := by
      have six := six_le n
      have p1 := pow_mono n (show a ≤ a + c by omega)
      have p2 := pow_mono n (show c ≤ a + c by omega)
      have p3 := one_le_pow n (a + c)
      calc _ ≤ L n ^ (a + c) * 6 := by omega
        _ ≤ L n ^ (a + c) * L n := Nat.mul_le_mul_left _ six
        _ = _ := (pow_succ _ _).symm
    rw [pow_add _ _ ((a + c + 1) * E), pow_mul _ (a + c + 1) E]
    exact Nat.mul_le_mul (Nat.mul_le_mul v (Nat.pow_le_pow_left w E)) (by omega)

end RangeLIS.Curve.Text
