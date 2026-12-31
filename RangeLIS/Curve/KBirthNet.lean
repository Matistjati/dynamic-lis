import RangeLIS.Curve.KBirthKid
import RangeLIS.Curve.KBirthCuts
import RangeLIS.Curve.QHScreen

/-!
# D4, the birth of a high cell: the tree of one flank

**Paper:** `lem:high-step`.

D3 and P5 together: `cutsOf`, `namesOf`, `depthOf'`, `treeT` are the first steps of `flankT`, with their names.

| lemma | content |
|---|---|
| `Start` | the hypotheses at the birth of one flank |
| `tree_spec` | the tree is right, `width ≤ min(8 A, points)`, different identifiers `< 2 r + g + 1` |
| `role_part` | every role lies in one range of D3 |
| `role_points` | "at most `⌊S² max(1, y/A)/4⌋` initial points apiece" |
| `tree_cost` | `≲ (1 + r + g)` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point)
open RangeLIS.PaperText.Below (bits evsAt)
open RangeLIS.Curve.Pass (top west tableT roleOf)
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Rates (Range divideT cap)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (first)

variable {W : Truth} {B : ℕ}

/-- **One flank at the birth of its cell**, with `r = |V|` names and `p` records in the generation. -/
structure Start (W : Truth) (fx : Fix) (p E : ℕ) (J : Place) (n₀ n₁ : ℤ) (V Z : List Point) (S : DynLIS.CubeBlock.K4.Snap) : Prop where
  leg : Leg W J n₀ n₁ V Z S
  fix : fx.sd = W.seed ∧ fx.b = bits W.n
  nums : 2 ≤ fx.N.S ∧ 1 ≤ fx.N.G ∧ 2 ≤ fx.N.F ∧ fx.N.F ≤ W.n
  few : V.length ≤ fx.N.S ∧ V.length ≤ W.n
  /-- so the starting trees have at most `E` levels -/
  thin : V.length ≤ fx.N.F ^ E
  points : Z.length ≤ p

section
variable (fx : Fix) (p : ℕ) (J : Place) (n₀ n₁ : ℤ) (V Z : List Point)

/-- The ends of the ranges of D3. -/
def cutsOf : List ℤ := (divideT fx.N.S fx.N.G p J.a J.b Z).val.map Range.b

/-- Reading the slot of a name. -/
def slotOf (i : ℤ) : Steps ℤ := do tick; return (V.toArray.getD (i - n₀).toNat (0, 0)).1

/-- The first name at or before a cut. -/
def nameOf (c : ℤ) : Steps ℤ := first n₀ n₁ fun i => do let s ← slotOf n₀ V i; return decide (s ≤ c)

/-- The first names of all cuts. -/
def namesOf : List ℤ := (traverseL (nameOf n₀ n₁ V) (cutsOf fx p J Z)).val

/-- The height of the starting trees. -/
def tallOf : ℕ := (towerT fx.N.F (n₁ + 1 - n₀).toNat fx.b 0 1).val

/-- The tree. -/
def treeT : Steps (Pass.Nest (tallOf fx n₀ n₁ + 1 + 1)) :=
  Pass.layerT (slotOf n₀ V) fx.N.F (tallOf fx n₀ n₁ + 1) J.a ((cutsOf fx p J Z).length - 1) (tableT J.b (cutsOf fx p J Z)).val (tableT n₀ (namesOf fx p J n₀ n₁ V Z)).val n₁

/-- What P5 reads of it. -/
def sight (W : Truth) : Pass.Field := ⟨J.d, J.e, Leg.pt V n₀, J.file W J.D₀, evsAt W.X W.n W.es J.g J.D₀ J.D₀⟩

end

namespace Start

variable {fx : Fix} {p E : ℕ} {J : Place} {n₀ n₁ : ℤ} {V Z : List Point} {S : DynLIS.CubeBlock.K4.Snap}

theorem sizes (H : Start W fx p E J n₀ n₁ V Z S) (hW : W.Ok B) : Z.length ≤ W.n ∧ W.n < 2 ^ bits W.n ∧ n₁ - n₀ ≤ W.n ∧ (n₁ + 1 - n₀).toNat = V.length ∧ 1 ≤ V.length := by
  have h1 := H.leg.names
  have h2 := H.few.2
  have h3 := few_points (H.leg.heights hW) (fun c hc => (Finset.mem_filter.1 ((H.leg.mem c).1 hc)).2.2) H.leg.place.labels.2.1
  have h4 := H.leg.place.labels
  exact ⟨by omega, by have := two_bits W.n; omega, by omega, by omega, by omega⟩

theorem tall (H : Start W fx p E J n₀ n₁ V Z S) (hW : W.Ok B) : let t := tallOf fx n₀ n₁
    V.length ≤ fx.N.F ^ t ∧ t ≤ E ∧ (towerT fx.N.F (n₁ + 1 - n₀).toNat fx.b 0 1).cost ≤ fx.b + 1 := by
  obtain ⟨-, h2, -, h4, -⟩ := H.sizes hW
  have hr : (n₁ + 1 - n₀).toNat ≤ fx.N.F ^ (0 + fx.b) := by
    rw [h4, Nat.zero_add, H.fix.2]
    exact (H.few.2.trans h2.le).trans (Nat.pow_le_pow_left H.nums.2.2.1 _)
  obtain ⟨a1, a2, a3⟩ := towerT_spec fx.b 0 hr
  have a2' : tallOf fx n₀ n₁ = 0 ∨ (0 < tallOf fx n₀ n₁ ∧ fx.N.F ^ (tallOf fx n₀ n₁ - 1) < (n₁ + 1 - n₀).toNat) := a2
  exact ⟨by rw [← h4]; exact a1, tower_le H.nums.2.2.1 a2' (by rw [h4]; exact H.thin), a3⟩

/-- The cuts, and the first names there. -/
theorem split (H : Start W fx p E J n₀ n₁ V Z S) : 0 < (cutsOf fx p J Z).length ∧
    Split Z J.a J.b (cap fx.N.S fx.N.G p) fx.N.G ((cutsOf fx p J Z).length - 1) (tableT J.b (cutsOf fx p J Z)).val := by
  obtain ⟨h1, h2⟩ := cuts_spec (p := p) H.nums.2.1 H.nums.1 H.leg.place.slab.2.1 H.leg.sorted H.points
  have e : (tableT J.b (cutsOf fx p J Z)).val = fun k => (cutsOf fx p J Z).getD k J.b := funext fun k => tableT_val _ _ _
  rw [e]
  unfold cutsOf
  rw [List.length_map]
  exact ⟨h1, h2⟩

theorem slot (H : Start W fx p E J n₀ n₁ V Z S) : (∀ i, n₀ ≤ i → i ≤ n₁ → (slotOf n₀ V i).val = (Leg.pt V n₀ i).1 ∧ (slotOf n₀ V i).cost ≤ 1) ∧
    ∀ i i', n₀ ≤ i → i ≤ i' → i' ≤ n₁ → (Leg.pt V n₀ i').1 ≤ (Leg.pt V n₀ i).1 := by
  refine ⟨fun i _ _ => ⟨rfl, le_rfl⟩, fun i i' h1 h2 h3 => ?_⟩
  rcases h2.eq_or_lt with rfl | h2
  · exact le_rfl
  · exact (H.leg.order h1 h2 h3).2.le

theorem sight_good (H : Start W fx p E J n₀ n₁ V Z S) (hW : W.Ok B) : (sight J n₀ V W).Good n₀ n₁ :=
  have f := Low.file_run (I := J) hW.one hW.run le_rfl
  ⟨f.1, f.2.1, fun _ _ h1 h2 h3 => ⟨(H.leg.order h1 h2 h3).1.le, (H.leg.order h1 h2 h3).2⟩, fun _ h1 h2 => (H.leg.at_mem h1 h2).2⟩

theorem names (H : Start W fx p E J n₀ n₁ V Z S) (hW : W.Ok B) : let g := (cutsOf fx p J Z).length - 1; let cut := (tableT J.b (cutsOf fx p J Z)).val; let a := (tableT n₀ (namesOf fx p J n₀ n₁ V Z)).val
    (a g = n₀ ∧ a 0 ≤ n₁ + 1) ∧ (∀ k < g, cut k < cut (k + 1) ∧ a (k + 1) ≤ a k) ∧ (∀ k ≤ g, ∀ i, a k ≤ i → i ≤ top n₁ a k → west J.a cut k ≤ (Leg.pt V n₀ i).1 ∧ (Leg.pt V n₀ i).1 ≤ cut k) ∧ ∀ k ≤ g, top n₁ a k - a k + 1 ≤ n₁ - n₀ + 1 := by
  intro g cut a
  obtain ⟨h0, h1⟩ := H.split
  refine names_spec h1 H.slot.1 H.slot.2 H.leg.names.1 (fun i a b => (H.leg.at_mem a b).1) (H.sizes hW).2.2.1 fun k hk => ?_
  have hk' : k < (cutsOf fx p J Z).length := by omega
  have e1 : a k = (nameOf n₀ n₁ V ((cutsOf fx p J Z)[k])).val := by
    show (tableT n₀ (namesOf fx p J n₀ n₁ V Z)).val k = _
    rw [tableT_val, namesOf, val_traverseL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk']; rfl
  have e2 : cut k = (cutsOf fx p J Z)[k] := by
    show (tableT J.b (cutsOf fx p J Z)).val k = _
    rw [tableT_val, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']; rfl
  rw [e1, ← e2]; rfl

/-- **The tree of a flank.** -/
theorem tree_spec (H : Start W fx p E J n₀ n₁ V Z S) (hW : W.Ok B) : let r := treeT fx p J n₀ n₁ V Z; let g := (cutsOf fx p J Z).length - 1
    (r.val.Ok (sight J n₀ V W) J.a J.b n₀ n₁ ∧ r.val.Below fx.N.F ∧ r.val.width = g) ∧ ((r.val.roles.map Role.id).Nodup ∧ ∀ x ∈ r.val.roles, (x.id : ℤ) < 2 * (n₁ - n₀ + 1) + g + 1) ∧
      r.cost ≤ Pass.layerGood.1.unit 0 0 * (2 * (g + V.length + 1)) := by
  intro r g
  obtain ⟨h0, h1⟩ := H.split
  obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := H.names hW
  have hr := H.sizes hW
  have cg : (tableT J.b (cutsOf fx p J Z)).val g = J.b := h1.last
  have t1 : (V.length : ℤ) ≤ (fx.N.F : ℤ) ^ tallOf fx n₀ n₁ := by exact_mod_cast (H.tall hW).1
  have nm := H.leg.names
  have L := Pass.layerGood.2 (sight J n₀ V W) (slotOf n₀ V) 1 fx.N.F (tallOf fx n₀ n₁) g J.a (tableT J.b (cutsOf fx p J Z)).val (tableT n₀ (namesOf fx p J n₀ n₁ V Z)).val n₁ H.nums.2.2.1
    (by rw [a1]; exact H.sight_good hW) (by rw [a1]; exact nm.1) a2 (fun i b c => H.slot.1 i (by rw [a1] at b; exact b) c) h1.first a3 a4 fun k hk => (a5 k hk).trans (by omega)
  obtain ⟨⟨l1, l2, l3⟩, ⟨l4, l5⟩, l6⟩ := L
  rw [a1, cg] at l1
  rw [a1] at l5 l6
  refine ⟨⟨l1, l2, l3⟩, ⟨l4, l5⟩, ?_⟩
  have e : (1 + 1 : ℤ) * (g + (n₁ - n₀ + 1) + 1) = 2 * (g + V.length + 1) := by rw [nm.2]; ring
  have l6' : (r.cost : ℤ) ≤ Pass.layerGood.1.unit 0 0 * ((1 + 1 : ℤ) * (g + (n₁ - n₀ + 1) + 1)) := by exact_mod_cast l6
  rw [e] at l6'
  exact_mod_cast l6'

/-- **Every role lies in one range of D3.** -/
theorem role_part (H : Start W fx p E J n₀ n₁ V Z S) (hW : W.Ok B) : let g := (cutsOf fx p J Z).length - 1; let cut := (tableT J.b (cutsOf fx p J Z)).val
    ∀ r ∈ (treeT fx p J n₀ n₁ V Z).val.roles, ∃ k ≤ g, west J.a cut k ≤ r.x ∧ r.y ≤ cut k := by
  intro g cut r hr
  have ok := (H.tree_spec hW).1.1
  obtain ⟨id, kid, e⟩ : ∃ id kid, (treeT fx p J n₀ n₁ V Z).val = .row J.a g cut (tableT n₀ (namesOf fx p J n₀ n₁ V Z)).val n₁ id kid := ⟨_, _, rfl⟩
  rw [e] at ok hr
  rcases Pass.Nest.mem_roles_row.1 hr with ⟨k, hk, rfl⟩ | ⟨k, hk, hr⟩
  · exact ⟨k + 1, hk, le_rfl, le_rfl⟩
  · have := ((ok.2.2 k hk).role r hr).1
    exact ⟨k, hk, this.1, this.2.2⟩

theorem role_points (H : Start W fx p E J n₀ n₁ V Z S) (hW : W.Ok B) {r : Role} (hr : r ∈ (treeT fx p J n₀ n₁ V Z).val.roles) :
    4 * fx.N.G * (Z.filter fun c => decide (r.x < c.1 ∧ c.1 ≤ r.y)).length ≤ max (fx.N.G * fx.N.S ^ 2) p := by
  obtain ⟨k, hk, h1, h2⟩ := H.role_part hW r hr
  have h3 := H.split.2.part k hk
  have h4 : (Z.filter fun c => decide (r.x < c.1 ∧ c.1 ≤ r.y)).length ≤ cap fx.N.S fx.N.G p := by
    refine (List.Sublist.length_le (List.monotone_filter_right _ fun c hc => ?_)).trans h3
    rw [decide_eq_true_eq] at hc ⊢; omega
  exact (Nat.mul_le_mul_left _ h4).trans (Nat.mul_div_le _ _)

end Start

end RangeLIS.Curve.Ind.Tall
