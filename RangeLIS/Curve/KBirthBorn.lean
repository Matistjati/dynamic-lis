import RangeLIS.Curve.KBirthList
import RangeLIS.Curve.QHServed
import RangeLIS.Curve.WCFits
import RangeLIS.Curve.ANum

/-!
# D4, the birth of a high cell: the static scores of one flank

**Paper:** `lem:high-step`.

"Use one paper 2, static scores, construction on the actual span at birth in each orientation.  It supplies initial direct profiles at **all** the route cuts."

| lemma | content |
|---|---|
| `born_score` | the scores of the points of a place are those of the file, for all pairs in the box of the place |
| `Leg` | what a flank gets at the birth: names `n₀ … n₁` with the vertices `V`, the points `Z` of the slab, the structure `S` |
| `Leg.born` | `S` reads the score from every vertex to every slot of the slab behind it, for `≲ 1` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point Sorted score)
open RangeLIS.PaperText.Below (OneEach SlotInj pl mem_pl pl_sorted ch_eq_score ch)
open RangeLIS.Curve.Low (scores)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock (snapOps snapGood)

variable {W : Truth} {B : ℕ} {J : Place} {t : ℕ}

/-- **The scores of the points of a place.** -/
theorem born_score (hW : W.Ok B) {Z : List Point} (hZ : Sorted Z) (hm : ∀ c, c ∈ Z ↔ c ∈ J.pop W t) {u v : Point} (hu : J.a ≤ u.1 ∧ J.d ≤ u.2) (hv : v.1 ≤ J.b ∧ v.2 ≤ J.e) : score Z u v = (ch (J.file W t) u v : ℤ) := by
  have inj : SlotInj (J.pop W t) := fun c hc d hd e => file_one hW J t c (Finset.mem_filter.1 hc).1 d (Finset.mem_filter.1 hd).1 (Or.inl e)
  have e : Z = pl (J.pop W t) := Logs.sorted_ext hZ (pl_sorted inj) fun c => (hm c).trans mem_pl.symm
  rw [e, ← ch_eq_score inj]
  congr 1
  unfold ch PaperText.Below.btw
  congr 1
  ext c
  rw [Finset.mem_filter, Finset.mem_filter, Place.pop, Finset.mem_filter]
  show (c ∈ J.file W t ∧ (J.a < c.1 ∧ c.1 ≤ J.b) ∧ J.d < c.2 ∧ c.2 ≤ J.e) ∧ (u.1 < c.1 ∧ u.2 < c.2) ∧ (c.1 ≤ v.1 ∧ c.2 ≤ v.2) ↔ c ∈ J.file W t ∧ (u.1 < c.1 ∧ u.2 < c.2) ∧ (c.1 ≤ v.1 ∧ c.2 ≤ v.2)
  constructor
  · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
  · rintro ⟨a, ⟨b, c⟩, d, e⟩; exact ⟨⟨a, ⟨by omega, by omega⟩, by omega, by omega⟩, ⟨b, c⟩, d, e⟩

/-- The doubled coordinates: points even, vertices odd. -/
def even (J : Place) (c : Point) : Point := (2 * (c.1 - J.a), 2 * (c.2 - J.d))
def odd (J : Place) (v : Point) : Point := (2 * (v.1 - J.a) + 1, 2 * (v.2 - J.d) + 1)
def side (J : Place) : ℕ := (2 * (J.b - J.a) + 2 * (J.e - J.d) + 2).toNat

/-- **One leg at the birth of the cell.** -/
structure Leg (W : Truth) (J : Place) (n₀ n₁ : ℤ) (V Z : List Point) (S : DynLIS.CubeBlock.K4.Snap) : Prop where
  place : J.Ok W
  mem : ∀ c, c ∈ Z ↔ c ∈ J.pop W J.D₀
  slots : Z.Pairwise fun c c' => c.1 < c'.1
  names : n₀ ≤ n₁ ∧ (V.length : ℤ) = n₁ - n₀ + 1
  chain : V.Pairwise fun p r => r.1 < p.1 ∧ p.2 < r.2
  inside : ∀ v ∈ V, (J.a ≤ v.1 ∧ v.1 ≤ J.b) ∧ J.d ≤ v.2 ∧ v.2 ≤ J.e
  base : S = (snapOps.build (side J) (V.map (odd J)) (Z.map (even J))).val

namespace Leg

variable {n₀ n₁ : ℤ} {V Z : List Point} {S : DynLIS.CubeBlock.K4.Snap}

/-- The vertex of the name `i`. -/
def pt (V : List Point) (n₀ i : ℤ) : Point := V.toArray.getD (i - n₀).toNat (0, 0)

theorem get (h : Leg W J n₀ n₁ V Z S) {i : ℤ} (h1 : n₀ ≤ i) (h2 : i ≤ n₁) : V[(i - n₀).toNat]? = some (pt V n₀ i) := by
  have := h.names
  have l : (i - n₀).toNat < V.length := by omega
  simp [pt, Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem l]

theorem at_mem (h : Leg W J n₀ n₁ V Z S) {i : ℤ} (h1 : n₀ ≤ i) (h2 : i ≤ n₁) : (J.a ≤ (pt V n₀ i).1 ∧ (pt V n₀ i).1 ≤ J.b) ∧ J.d ≤ (pt V n₀ i).2 ∧ (pt V n₀ i).2 ≤ J.e := h.inside _ (List.mem_of_getElem? (h.get h1 h2))

theorem order (h : Leg W J n₀ n₁ V Z S) {i i' : ℤ} (h1 : n₀ ≤ i) (h2 : i < i') (h3 : i' ≤ n₁) : (pt V n₀ i).2 < (pt V n₀ i').2 ∧ (pt V n₀ i').1 < (pt V n₀ i).1 := by
  obtain ⟨k, e⟩ := List.getElem?_eq_some_iff.1 (h.get h1 (h2.le.trans h3))
  obtain ⟨k', e'⟩ := List.getElem?_eq_some_iff.1 (h.get (h1.trans h2.le) h3)
  have := List.pairwise_iff_getElem.1 h.chain _ _ k k' (by omega)
  rw [e, e'] at this
  exact ⟨this.2, this.1⟩

theorem sorted (h : Leg W J n₀ n₁ V Z S) : Rates.Sorted J.a J.b Z := ⟨h.slots, fun q hq => (Finset.mem_filter.1 ((h.mem q).1 hq)).2.1⟩

theorem heights (h : Leg W J n₀ n₁ V Z S) (hW : W.Ok B) : (Z.map Prod.snd).Nodup :=
  heights_differ (file_one hW J J.D₀) h.slots fun c hc => (Finset.mem_filter.1 ((h.mem c).1 hc)).1

theorem side_le (h : Leg W J n₀ n₁ V Z S) (hW : W.Ok B) : side J ≤ 26 * W.n + 2 := by
  have := h.place.slab; have := h.place.labels; have := hW.pos
  unfold side; omega

/-- The price of one static read. -/
def bornC (n : ℕ) : ℕ := snapGood.1.unit (26 * n + 2) 0

/-- **The direct profiles at the birth**, at all cuts. -/
theorem born (h : Leg W J n₀ n₁ V Z S) (hW : W.Ok B) {i c x : ℤ} (h1 : n₀ ≤ i) (h2 : i ≤ n₁) (hc : (pt V n₀ i).1 ≤ c ∧ c ≤ J.b) (hx : (pt V n₀ i).2 ≤ x ∧ x ≤ J.e) :
    let r := snapOps.read S (i - n₀).toNat (2 * (c - J.a) + 1, 2 * (x - J.d) + 1)
    r.val = scores (J.file W J.D₀) (pt V n₀) c i x ∧ r.cost ≤ bornC W.n := by
  have hs := h.sorted
  have box : ∀ c ∈ Z, (J.a < c.1 ∧ c.1 ≤ J.b) ∧ J.d < c.2 ∧ c.2 ≤ J.e := fun c hc => (Finset.mem_filter.1 ((h.mem c).1 hc)).2
  have of : ∀ c ∈ Z, ∀ c' ∈ Z, (c.1 < c'.1 ↔ (even J c).1 < (even J c').1) ∧ (c.2 < c'.2 ↔ (even J c).2 < (even J c').2) := fun c _ c' _ => by constructor <;> dsimp only [even] <;> omega
  have sd : ((side J : ℕ) : ℤ) = 2 * (J.b - J.a) + 2 * (J.e - J.d) + 2 := by have := h.place.slab; have := h.place.labels; unfold side; omega
  have Zs : Sorted Z := h.slots
  obtain ⟨-, G⟩ := snapGood.2 (side J) (V.map (odd J)) (Z.map (even J)) (List.pairwise_map.2 (Zs.imp fun l => by dsimp only [even]; omega))
    (by rw [List.map_map]; exact List.pairwise_map.2 ((List.pairwise_map.1 (h.heights hW)).imp fun ne e => ne (by simp only [Function.comp, even] at e; omega)))
    (List.pairwise_map.2 (h.chain.imp fun l => by dsimp only [odd]; omega))
    (fun z hz => by
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz; have := box c hc; dsimp only [even]; omega
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz; have := h.inside c hc; dsimp only [odd]; omega)
    (fun z hz p hp => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz; obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp; dsimp only [even, odd]; omega)
  have m := h.at_mem h1 h2
  have g : (V.map (odd J))[(i - n₀).toNat]? = some (odd J (pt V n₀ i)) := by rw [List.getElem?_map, h.get h1 h2]; rfl
  obtain ⟨w1, w2⟩ := G _ _ (2 * (c - J.a) + 1, 2 * (x - J.d) + 1) g ⟨by dsimp only [odd]; omega, by dsimp only [odd]; omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  rw [← h.base] at w1 w2
  refine ⟨w1.trans ?_, w2.trans (DynLIS.CubeBlock.K3.unit_mono _ (h.side_le hW) le_rfl)⟩
  rw [score_relabel (p := pt V n₀ i) (q := (c, x)) Zs of fun d hd => by simp only [DynLIS.Dom, Prod.le_def, even, odd]; omega]
  exact born_score hW Zs h.mem ⟨m.1.1, m.2.1⟩ ⟨hc.2, hx.2⟩

/-- The price of the structure. -/
theorem build_cost (h : Leg W J n₀ n₁ V Z S) (hW : W.Ok B) : (snapOps.build (side J) (V.map (odd J)) (Z.map (even J))).cost ≤ bornC W.n * (Z.length + V.length + 1) := by
  have box : ∀ c ∈ Z, (J.a < c.1 ∧ c.1 ≤ J.b) ∧ J.d < c.2 ∧ c.2 ≤ J.e := fun c hc => (Finset.mem_filter.1 ((h.mem c).1 hc)).2
  have sd : ((side J : ℕ) : ℤ) = 2 * (J.b - J.a) + 2 * (J.e - J.d) + 2 := by have := h.place.slab; have := h.place.labels; unfold side; omega
  have Zs : Sorted Z := h.slots
  obtain ⟨G, -⟩ := snapGood.2 (side J) (V.map (odd J)) (Z.map (even J)) (List.pairwise_map.2 (Zs.imp fun l => by dsimp only [even]; omega))
    (by rw [List.map_map]; exact List.pairwise_map.2 ((List.pairwise_map.1 (h.heights hW)).imp fun ne e => ne (by simp only [Function.comp, even] at e; omega)))
    (List.pairwise_map.2 (h.chain.imp fun l => by dsimp only [odd]; omega))
    (fun z hz => by
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz; have := box c hc; dsimp only [even]; omega
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz; have := h.inside c hc; dsimp only [odd]; omega)
    (fun z hz p hp => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz; obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp; dsimp only [even, odd]; omega)
  rw [List.length_map, List.length_map] at G
  exact G.trans (Nat.mul_le_mul_right _ (DynLIS.CubeBlock.K3.unit_mono _ (h.side_le hW) le_rfl))

end Leg

end RangeLIS.Curve.Ind.Tall
