import RangeLIS.Curve.KBirthNet
import RangeLIS.Curve.PCellPass

/-!
# D4, the birth of a high cell: one flank before its groups

**Paper:** `lem:high-step`.

D6: "At birth with a known set of names, first build independent geometry and static profiles."

| lemma | content |
|---|---|
| `coreOf`, `flankT_val` | `flankT` is the flank `coreOf` with the groups of `kidsT` |
| `core_way` | the way of a name |
| `core_score` | **the profiles at the birth**, at every slot behind the vertex |
| `core_geo`, `core_named` | the hypotheses of the groups |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.BelowHalf.Store (Table tableGood vecGood)
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Little (Log)
open DynLIS.CubeOuter (Price lg)

variable {A : Maker} {W : Truth} {B : ℕ}

section
variable (fx : Fix) (p : ℕ) (J : Place) (n₀ n₁ c₀ c₁ : ℤ) (V : List Point) (S : DynLIS.CubeBlock.K4.Snap) (Z : List Point)

/-- One way. -/
def wayT (i : ℤ) : Steps Trail := do let s ← slotOf n₀ V i; trailT fx.b (treeT fx p J n₀ n₁ V Z).val s i

/-- The ways of all names. -/
def waysOf : List Trail := (traverseL (wayT fx p J n₀ n₁ V Z) (countT (n₁ + 1 - n₀).toNat n₀).val).val

/-- The version of the birth. -/
def verOf : Ver := ⟨(zerosT J n₀ (waysOf fx p J n₀ n₁ V Z) (Table.start n₀ n₁).val).val, [], none⟩

/-- **The flank before its groups.** -/
def coreOf : Flank A :=
  ⟨J, n₀, n₁, c₀, c₁, V.toArray, S, _, (treeT fx p J n₀ n₁ V Z).val, (waysOf fx p J n₀ n₁ V Z).toArray, (Table.start 0 (2 * (n₁ + 1 - n₀) + ((cutsOf fx p J Z).length : ℕ))).val,
    (Log.start fx.sd.n J.D₀ (verOf fx p J n₀ n₁ V Z)).val, (Log.start fx.sd.n J.D₀ (0 : ℤ)).val⟩

/-- All groups. -/
def kidsOf : Steps (Table (Kid A)) := let F : Flank A := coreOf fx p J n₀ n₁ c₀ c₁ V S Z; F.kidsT fx Z.toArray F.net.roles F.kids

theorem flankT_val : (flankT (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).val = { coreOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z with kids := (kidsOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).val } := by
  have e := (rolesT_spec (treeT fx p J n₀ n₁ V Z).val []).1
  rw [List.append_nil] at e
  have h : (flankT (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).val = { coreOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z with
      kids := ((coreOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).kidsT fx Z.toArray (rolesT (treeT fx p J n₀ n₁ V Z).val []).val (coreOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).kids).val } := rfl
  rw [h, e]; rfl

end

namespace Start

variable {fx : Fix} {p E : ℕ} {J : Place} {n₀ n₁ c₀ c₁ : ℤ} {V Z : List Point} {S : DynLIS.CubeBlock.K4.Snap} (H : Start W fx p E J n₀ n₁ V Z S) (hW : W.Ok B)
include H hW

/-- The number of ranges behind the first one. -/
theorem wide : let g := (cutsOf fx p J Z).length - 1
    g ≤ 8 * fx.N.G ∧ g ≤ Z.length ∧ g ≤ W.n ∧ (treeT fx p J n₀ n₁ V Z).val.width < 2 ^ fx.b ∧ fx.N.F ≤ 2 ^ fx.b := by
  have h1 := H.split.2.few
  have h2 := H.sizes hW
  have h3 := (H.tree_spec hW).1.2.2
  have h4 := H.nums
  rw [H.fix.2]
  exact ⟨h1.1, h1.2, h1.2.trans h2.1, by rw [h3]; omega, by omega⟩

theorem way_spec {i : ℤ} (h1 : n₀ ≤ i) (h2 : i ≤ n₁) : let N := (treeT fx p J n₀ n₁ V Z).val; let m := tallOf fx n₀ n₁ + 1 + 1
    (wayT fx p J n₀ n₁ V Z i).val = trail N (Leg.pt V n₀ i).1 i ∧ (wayT fx p J n₀ n₁ V Z i).cost ≤ 3 * (N.width + m * fx.N.F) + m * (fx.b + 4) + 5 := by
  intro N m
  have w := H.wide hW
  have t := (H.tree_spec hW).1
  obtain ⟨a1, a2⟩ := trailT_spec w.2.2.2.2 t.1 t.2.1 w.2.2.2.1 (Leg.pt V n₀ i).1 i h1 h2
  have a2' : (trailT fx.b N (Leg.pt V n₀ i).1 i).cost ≤ 3 * (N.width + m * fx.N.F) + m * (fx.b + 4) + 4 := a2
  refine ⟨a1, ?_⟩
  have e : (wayT fx p J n₀ n₁ V Z i).cost = 1 + (trailT fx.b N (Leg.pt V n₀ i).1 i).cost := rfl
  rw [e]; omega

theorem ways_mem : ∀ w ∈ waysOf fx p J n₀ n₁ V Z, w.cuts.size ≤ (treeT fx p J n₀ n₁ V Z).val.width + (tallOf fx n₀ n₁ + 1 + 1) * fx.N.F + 1 := by
  intro w hw
  unfold waysOf at hw
  rw [val_traverseL] at hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
  have := ((countT_spec _ _).2.1 i).1 hi
  rw [(H.way_spec hW this.1 (by have := H.leg.names; omega)).1]
  exact trail_size (H.tree_spec hW).1.2.1 _ _

theorem ways_length : (waysOf fx p J n₀ n₁ V Z).length = V.length := by
  unfold waysOf
  rw [val_traverseL, List.length_map, (countT_spec _ _).2.2.1, (H.sizes hW).2.2.2.1]

/-- **The way of a name.** -/
theorem core_way {i : ℤ} (h1 : n₀ ≤ i) (h2 : i ≤ n₁) : (coreOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).way i = trail (treeT fx p J n₀ n₁ V Z).val (Leg.pt V n₀ i).1 i := by
  rw [← (H.way_spec hW h1 h2).1]
  show (waysOf fx p J n₀ n₁ V Z).toArray.getD (i - n₀).toNat ⟨[], #[]⟩ = _
  unfold waysOf
  rw [val_traverseL]
  exact way_get (fun i => (wayT fx p J n₀ n₁ V Z i).val) h1 h2

/-- The table of the zero profiles. -/
theorem core_prof : ∃ G, Table.Is n₀ n₁ (verOf fx p J n₀ n₁ V Z).prof G ∧ ∀ i, n₀ ≤ i → i ≤ n₁ → G i = some (zeros J (trail (treeT fx p J n₀ n₁ V Z).val (Leg.pt V n₀ i).1 i)) := by
  have hl := H.leg.place.labels
  have hn := H.leg.names
  have hs := H.sizes hW
  obtain ⟨⟨G, g1, -, g3⟩, -⟩ := zerosT_spec (J := J) (n := W.n) (n₀ := n₀) (n₁ := n₁) hl.2.1 (by omega) hn.1 hs.2.2.1 (waysOf fx p J n₀ n₁ V Z) n₀ _ _
    ((tableGood.2 (Array Stripe) W.n n₀ n₁ hn.1 hs.2.2.1).1).1 le_rfl (by rw [H.ways_length hW]; omega) (H.ways_mem hW)
  refine ⟨G, g1, fun i h1 h2 => ?_⟩
  have := g3 (i - n₀).toNat (trail (treeT fx p J n₀ n₁ V Z).val (Leg.pt V n₀ i).1 i) ?_
  · rwa [show n₀ + ((i - n₀).toNat : ℤ) = i by omega] at this
  · have lt : (i - n₀).toNat < (n₁ + 1 - n₀).toNat := by omega
    unfold waysOf
    rw [val_traverseL, countT_val, List.getElem?_map, List.getElem?_map, List.getElem?_range lt]
    show some (wayT fx p J n₀ n₁ V Z (n₀ + ((i - n₀).toNat : ℤ))).val = _
    rw [show n₀ + ((i - n₀).toNat : ℤ) = i by omega, (H.way_spec hW h1 h2).1]

omit H hW in
/-- The price of a direct profile at the birth. -/
def _root_.RangeLIS.Curve.Ind.Tall.readC (n : ℕ) : ℕ := Leg.bornC n + 2 * Log.price.1.unit n 0 + gainC (8 * n + 8 * n * n)

/-- **The profiles at the birth**: the static reads, and the change zero. -/
theorem core_score {tms : ℕ → ℕ} (hm : StrictMono tms) (h0 : tms 0 = J.D₀) (hE : E + 2 ≤ 8 * W.n) {i c x : ℤ} (h1 : n₀ ≤ i) (h2 : i ≤ n₁) (hc : (Leg.pt V n₀ i).1 ≤ c ∧ c ≤ J.b) (hx : (Leg.pt V n₀ i).2 ≤ x ∧ x ≤ J.e) :
    let F : Flank A := coreOf fx p J n₀ n₁ c₀ c₁ V S Z
    ((F.bornT c i x).val = F.kept W J.D₀ c i x ∧ (F.bornT c i x).cost ≤ Leg.bornC W.n) ∧ (F.scoreT J.D₀ c i x).val = F.kept W J.D₀ c i x ∧ (F.scoreT J.D₀ c i x).cost ≤ readC W.n := by
  intro F
  have hl := H.leg.place.labels
  have hs := H.sizes hW
  have b : (F.bornT c i x).val = F.kept W J.D₀ c i x ∧ (F.bornT c i x).cost ≤ Leg.bornC W.n := H.leg.born hW h1 h2 hc hx
  refine ⟨b, ?_⟩
  obtain ⟨l1, l2, -⟩ := Log.start_is (n := W.n) hm (verOf fx p J n₀ n₁ V Z)
  rw [h0] at l1 l2
  have fl : F.log = (Log.start W.n J.D₀ (verOf fx p J n₀ n₁ V Z)).val := by
    show (Log.start fx.sd.n J.D₀ _).val = _
    rw [H.fix.1]; rfl
  obtain ⟨a1, a2⟩ := Little.Log.Is.at_date l1 (Nat.zero_le _)
  rw [h0, ← fl] at a1 a2
  obtain ⟨G, g1, g2⟩ := H.core_prof hW
  have sz : (F.way i).cuts.size ≤ 8 * W.n + 8 * W.n * W.n := by
    rw [H.core_way hW h1 h2]
    have t := (H.tree_spec hW).1
    have e := trail_size (F := fx.N.F) t.2.1 (Leg.pt V n₀ i).1 i
    rw [t.2.2] at e
    have w := (H.wide hW).2.2.1
    have m : (tallOf fx n₀ n₁ + 1 + 1) * fx.N.F ≤ 8 * W.n * W.n := Nat.mul_le_mul (by have := (H.tall hW).2.1; omega) H.nums.2.2.2
    have := hW.pos
    omega
  obtain ⟨z1, z2⟩ := gain_zero (F := F) (v := verOf fx p J n₀ n₁ V Z) (n := 8 * W.n + 8 * W.n * W.n) (G := G) (i := i) hl.2.1 (by show J.e - J.d ≤ _; push_cast; nlinarith) (by show n₁ - n₀ ≤ _; push_cast; nlinarith [hs.2.2.1]) g1 h1 h2
    (fun P hP k X hX => zeros_get hl.2.1 (by rw [g2 i h1 h2, Option.some_inj] at hP; rw [hP]; exact hX)) sz (x := x) ⟨(H.leg.at_mem h1 h2).2.1.trans hx.1, hx.2⟩ c
  have e : F.scoreT J.D₀ c i x = (do
      let u ← F.bornT c i x
      let v ← F.log.at_ J.D₀
      match v with
      | none => return u
      | some v => do let w ← F.gainT v c i x; return u + w) := rfl
  rw [e]
  simp only [val_bind, cost_bind, a1, val_pure, cost_pure, z1, add_zero]
  exact ⟨b.1, by unfold readC; have := b.2; omega⟩

theorem core_geo : Geo (coreOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z) W fx.N.S :=
  ⟨H.leg.place, ⟨H.leg.names.1, (H.sizes hW).2.2.1, by have := H.leg.names; have := H.few.1; show n₁ + 1 - n₀ ≤ _; omega⟩,
    fun _ _ h1 h2 h3 => ⟨(H.leg.order h1 h2 h3).1.le, (H.leg.order h1 h2 h3).2⟩, fun _ h1 h2 => H.leg.at_mem h1 h2⟩

/-- A role with a name. -/
theorem core_named {r : Role} (hr : r ∈ (treeT fx p J n₀ n₁ V Z).val.roles) (hq : r.p ≤ r.q) : Named (coreOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z) r := by
  have ok := (H.tree_spec hW).1.1
  obtain ⟨r1, r2, r3⟩ := ok.role r hr
  refine ⟨⟨r2, hq, r3⟩, r1, fun i h1 h2 => ?_⟩
  exact linked_west (ok.linked i (r2.trans h1) (h2.trans r3)) r ((ok.whole i (r2.trans h1) (h2.trans r3) r).2 ⟨hr, h1, h2⟩)

/-- The initial points of a role, as a number of the text and as a list. -/
theorem core_points (r : Role) (hr : r ∈ (treeT fx p J n₀ n₁ V Z).val.roles) : (((coreOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).spot r).pop W J.D₀).card = (Z.filter fun c => decide (r.x < c.1 ∧ c.1 ≤ r.y)).length := by
  have r1 := ((H.tree_spec hW).1.1.role r hr).1
  have nd : (Z.filter fun c => decide (r.x < c.1 ∧ c.1 ≤ r.y)).Nodup := (H.leg.slots.filter _).imp fun h e => by rw [e] at h; exact lt_irrefl _ h
  rw [← List.toFinset_card_of_nodup nd]
  congr 1
  ext c
  rw [List.mem_toFinset, List.mem_filter, H.leg.mem, Place.pop, Place.pop, Finset.mem_filter, Finset.mem_filter, decide_eq_true_eq]
  show c ∈ J.file W J.D₀ ∧ (r.x < c.1 ∧ c.1 ≤ r.y) ∧ J.d < c.2 ∧ c.2 ≤ J.e ↔ _
  constructor
  · rintro ⟨a, d, c⟩; exact ⟨⟨a, ⟨by omega, by omega⟩, c⟩, d⟩
  · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨a, d, c⟩

end Start

end RangeLIS.Curve.Ind.Tall
