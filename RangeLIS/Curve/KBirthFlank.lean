import RangeLIS.Curve.KBirthCost

/-!
# D4, the birth of a high cell: one flank with its groups

**Paper:** `lem:high-step`.

`flank_born`: the value of `flankT` is a right flank at the date of its birth (`Flank.Good`, `Flank.Own`), its groups have cost `X` (`Flank.Bill`), and the program `X + ≲ (r (1 + g + m F) + points)`.

**Special cases**, all in these statements: a cut before all sources (its roles have no name and no group), a child group without points, one pivot (`n₀ = n₁`), one range (`g = 0`), fewer sources than `F`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Little (Log)

variable {A : Maker} {W : Truth} {B : ℕ}

/-- The state of a group does not depend on the table of the groups. -/
theorem Kid.Is.kids {Y : Spec A} {par : Par} {k : ℕ × ℕ} {κ₀ D : ℕ} {F : Flank A} {tms : ℕ → ℕ} {r : Role} {K : Kid A} {s : Script A} (h : K.Is Y W par k κ₀ F tms D r s) (T : Table (Kid A)) :
    K.Is Y W par k κ₀ { F with kids := T } tms D r s := ⟨h.role, h.place, h.now, h.right, h.state, h.starts, h.lent, h.rank⟩

/-- What the birth of a flank gives. -/
structure Flank.Born (Y : Spec A) (W : Truth) (par : Par) (k : ℕ × ℕ) (κ₀ B κ : ℕ) (fx : Fix) (p : ℕ) (J : Place) (n₀ n₁ c₀ c₁ : ℤ) (V : List Point) (tms : ℕ → ℕ) (F : Flank A) : Prop where
  good : F.Good Y W par k κ₀ B fx.N.F tms J.D₀
  own : F.Own W fx.N p tms κ
  same : F.J = J ∧ (F.n₀ = n₀ ∧ F.n₁ = n₁) ∧ (F.c₀ = c₀ ∧ F.c₁ = c₁) ∧ F.at_ = Leg.pt V n₀
  log : F.log.size = 0 ∧ ∃ ver, F.log.Is W.n tms ver ∧ (ver 0).V = []

namespace Start

variable {fx : Fix} {p E : ℕ} {J : Place} {n₀ n₁ c₀ c₁ : ℤ} {V Z : List Point} {S : DynLIS.CubeBlock.K4.Snap} (H : Start W fx p E J n₀ n₁ V Z S) (hW : W.Ok B)
include H hW

/-- The cuts of a way are behind the vertex. -/
theorem cut_range {i c : ℤ} (h1 : n₀ ≤ i) (h2 : i ≤ n₁) (hc : c ∈ (Leg.pt V n₀ i).1 :: ((treeT fx p J n₀ n₁ V Z).val.route i).map Role.y) : (Leg.pt V n₀ i).1 ≤ c ∧ c ≤ J.b := by
  have ok := (H.tree_spec hW).1.1
  rcases List.mem_cons.1 hc with rfl | hc
  · exact ⟨le_rfl, (H.leg.at_mem h1 h2).1.2⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
    have r1 := (ok.role r ((ok.whole i h1 h2 r).1 hr).1).1
    exact ⟨(linked_west (ok.linked i h1 h2) r hr).trans r1.2.1, r1.2.2⟩

/-- D3: a role with a name is within the rank of the groups. -/
theorem role_rank {par : Par} {k : ℕ × ℕ} (hp : fx.N.S = par.S) (hk : ∀ X', (X' ≤ par.S ^ 2 ∨ 2 * fx.N.G * X' ≤ p) → par.Within X' k) {r : Role} (hr : r ∈ (treeT fx p J n₀ n₁ V Z).val.roles) :
    par.Within (((coreOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).spot r).pop W J.D₀).card k := by
  refine hk _ ?_
  rw [H.core_points hW r hr, ← hp]
  have h := H.role_points hW hr
  have hG := H.nums.2.1
  generalize (Z.filter fun c => decide (r.x < c.1 ∧ c.1 ≤ r.y)).length = X at h ⊢
  rcases le_total (fx.N.G * fx.N.S ^ 2) p with c | c
  · rw [max_eq_right c] at h
    exact Or.inr (by nlinarith)
  · rw [max_eq_left c] at h
    exact Or.inl (Nat.le_of_mul_le_mul_left (by nlinarith) hG)

/-- The log at the birth. -/
theorem core_log {tms : ℕ → ℕ} (hm : StrictMono tms) (h0 : tms 0 = J.D₀) : let F : Flank A := coreOf fx p J n₀ n₁ c₀ c₁ V S Z
    (F.log.Is W.n tms (fun _ => verOf fx p J n₀ n₁ V Z) ∧ F.log.size = 0) ∧ F.evs.Is W.n tms (fun _ => (0 : ℤ)) ∧ F.evs.size = 0 := by
  intro F
  have sn : fx.sd.n = W.n := by rw [H.fix.1]; rfl
  obtain ⟨a1, a2, -⟩ := Log.start_is (n := W.n) hm (verOf fx p J n₀ n₁ V Z)
  obtain ⟨b1, b2, -⟩ := Log.start_is (n := W.n) hm (0 : ℤ)
  rw [h0] at a1 a2 b1 b2
  have e1 : F.log = (Log.start W.n J.D₀ (verOf fx p J n₀ n₁ V Z)).val := by rw [← sn]; rfl
  have e2 : F.evs = (Log.start W.n J.D₀ (0 : ℤ)).val := by rw [← sn]; rfl
  rw [e1, e2]
  exact ⟨⟨a1, a2⟩, b1, b2⟩

variable {Y : Spec A} {par : Par} {k : ℕ × ℕ} {κ₀ κ : ℕ} {tms : ℕ → ℕ}

/-- **The group of a role with a name.** -/
theorem core_kid (hp : fx.N.S = par.S) (hk : ∀ X', (X' ≤ par.S ^ 2 ∨ 2 * fx.N.G * X' ≤ p) → par.Within X' k) (hκ : 1 ≤ κ₀ ∧ readC W.n ≤ κ₀) (hm : StrictMono tms) (h0 : tms 0 = J.D₀) (hE : E + 2 ≤ 8 * W.n)
    {r : Role} (hr : r ∈ (treeT fx p J n₀ n₁ V Z).val.roles) (hq : r.p ≤ r.q) : let F : Flank A := coreOf fx p J n₀ n₁ c₀ c₁ V S Z
    (F.kidT fx Z.toArray r).val.Is Y W par k κ₀ F tms J.D₀ r (fresh F W Z r) := by
  intro F
  have nm := H.core_named (A := A) (c₀ := c₀) (c₁ := c₁) hW hr hq
  have a := (kidT_eq (F := F) (W := W) fx H.leg.slots (H.sizes hW).1 nm.slots.2.1).1
  rw [a, H.fix.1]
  refine kid_is (F := F) (S := fx.N.S) (p := par) (H.core_geo hW) hW nm hp hκ.1 ⟨H.leg.mem, H.leg.slots⟩ (fun i i1 i2 c hc x x1 x2 => ?_) (H.core_log hW hm h0).1.2 h0 (H.role_rank hW hp hk hr)
  have w : (Leg.pt V n₀ i).1 ≤ r.x := nm.west i i1 i2
  have sl : J.a ≤ r.x ∧ r.x ≤ r.y ∧ r.y ≤ J.b := nm.slots
  obtain ⟨-, s1, s2⟩ := H.core_score (A := A) (c₀ := c₀) (c₁ := c₁) hW hm h0 hE (c := c) (nm.names.1.trans i1) (i2.trans nm.names.2.2) (by rcases hc with rfl | rfl <;> omega) ⟨x1, x2⟩
  exact ⟨s1, s2.trans hκ.2⟩

/-- **One flank at its birth.** -/
theorem flank_born (hp : fx.N.S = par.S) (hk : ∀ X', (X' ≤ par.S ^ 2 ∨ 2 * fx.N.G * X' ≤ p) → par.Within X' k) (hκ : 1 ≤ κ₀ ∧ readC W.n ≤ κ₀) (hκ' : Leg.bornC W.n ≤ κ) (hm : StrictMono tms) (h0 : tms 0 = J.D₀)
    (hE : E + 2 ≤ B + 1 ∧ E + 2 ≤ 8 * W.n) : (flankT (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).val.Born Y W par k κ₀ B κ fx p J n₀ n₁ c₀ c₁ V tms := by
  rw [flankT_val]
  have hs := H.sizes hW
  have wd := H.wide hW
  have t := H.tree_spec hW
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ := H.core_log (A := A) (c₀ := c₀) (c₁ := c₁) hW hm h0
  have geo := H.core_geo (A := A) (c₀ := c₀) (c₁ := c₁) hW
  have pos := hW.pos
  have way : ∀ i, n₀ ≤ i → i ≤ n₁ → (coreOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).way i = trail (treeT fx p J n₀ n₁ V Z).val (Leg.pt V n₀ i).1 i := fun i a b => H.core_way hW a b
  refine ⟨⟨⟨H.leg.place, le_rfl, H.leg.place.birth⟩, ⟨H.leg.names.1, hs.2.2.1⟩, geo.order, geo.labels, t.1.1, ⟨t.1.2.1, t.2.1.1⟩, ⟨⟨?_, ?_⟩, ?_⟩, ⟨_, l1⟩, ⟨h0, fun i => ?_⟩, ⟨_, _, l3, h0, ?_⟩, fun m hm' i i1 i2 c hc x x1 x2 => ?_, ?_⟩, ?_, ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, l2, _, l1, rfl⟩
  · show 1 ≤ tallOf fx n₀ n₁ + 1 + 1; omega
  · show tallOf fx n₀ n₁ + 1 + 1 ≤ B + 1; have := (H.tall hW).2.1; omega
  · show (treeT fx p J n₀ n₁ V Z).val.width ≤ 8 * W.n; rw [t.1.2.2]; omega
  · show tms i ≤ J.D₀ ↔ i ≤ (coreOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).log.size
    rw [l2, ← h0, hm.le_iff_le]
  · show (List.range' 1 (coreOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).evs.size).map _ = (J.dated W J.D₀ J.D₀).map _
    rw [l4, Place.dated_birth]; rfl
  · have : m = 0 := Nat.le_zero.1 (hm'.trans l2.le)
    subst this
    rw [h0]
    obtain ⟨-, s1, s2⟩ := H.core_score (A := A) (c₀ := c₀) (c₁ := c₁) hW hm h0 hE.2 i1 i2 (H.cut_range hW i1 i2 hc) ⟨x1, x2⟩
    exact ⟨s1, s2.trans hκ.2⟩
  · obtain ⟨⟨G, g1, g2⟩, -⟩ := H.kids_spec (A := A) (c₀ := c₀) (c₁ := c₁) hW
    have hr := H.kids_range hW
    have ends : (kidsOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).val.lo = 0 ∧ (kidsOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).val.hi = 2 * (n₁ + 1 - n₀) + ((cutsOf fx p J Z).length : ℕ) := ⟨g1.lo_eq, g1.hi_eq⟩
    refine ⟨G, by dsimp only; rw [ends.1, ends.2]; exact hr.2, by dsimp only; rw [ends.1, ends.2]; exact g1, fun r r1 => ⟨⟨by dsimp only; rw [ends.1]; exact Int.natCast_nonneg _, ?_⟩, fun q => ?_, fun q => ?_⟩⟩
    · dsimp only; rw [ends.2]; have := t.2.1.2 r r1; have := H.split.1; omega
    · rw [g2 r r1, ite_eq_left q]
    · exact ⟨_, _, by rw [g2 r r1, ite_eq_right (not_lt.2 q)], (H.core_kid hW hp hk hκ hm h0 hE.2 r1 q).kids _⟩
  · refine ⟨⟨?_, ?_⟩, fun r r1 => ?_, fun i i1 i2 => ?_, fun i i1 i2 c hc x x1 x2 => ?_, ⟨_, l1, fun m hm' => ?_⟩⟩
    · show (treeT fx p J n₀ n₁ V Z).val.width ≤ 8 * fx.N.G; rw [t.1.2.2]; exact wd.1
    · show ((treeT fx p J n₀ n₁ V Z).val.roles.length : ℤ) ≤ 2 * (n₁ - n₀ + 1) + (treeT fx p J n₀ n₁ V Z).val.width + 1
      have := H.roles_few hW; have := H.leg.names; rw [t.1.2.2]; omega
    · show 4 * fx.N.G * (((coreOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).spot r).pop W J.D₀).card ≤ _
      rw [H.core_points hW r r1]; exact H.role_points hW r1
    · have w := way i i1 i2
      constructor
      · show ((coreOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).way i).roles = _; rw [w]; rfl
      · show ((coreOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).way i).cuts.toList = _; rw [w]; rfl
    · have w := way i i1 i2
      replace hc : c ∈ ((coreOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).way i).cuts.toList := hc
      rw [w] at hc
      obtain ⟨s, -⟩ := H.core_score (A := A) (c₀ := c₀) (c₁ := c₁) hW hm h0 hE.2 i1 i2 (H.cut_range hW i1 i2 hc) ⟨x1, x2⟩
      exact ⟨s.1, s.2.trans hκ'⟩
    · have : m = 0 := Nat.le_zero.1 (hm'.trans l2.le)
      subst this
      obtain ⟨G, g1, g2⟩ := H.core_prof hW
      refine ⟨G, g1, fun i i1 i2 => ⟨_, g2 i i1 i2, ?_, fun j X c e1 _ => ⟨fun _ => 0, zeros_get H.leg.place.labels.2.1 e1, fun x _ _ => ?_⟩⟩⟩
      · show _ = ((coreOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).way i).cuts.size
        rw [way i i1 i2, zeros_size]
      · rw [h0]; exact (sub_self _).symm

/-- **What the groups of the flank have cost, and the program.** -/
theorem flank_bill (hp : fx.N.S = par.S) (hk : ∀ X', (X' ≤ par.S ^ 2 ∨ 2 * fx.N.G * X' ≤ p) → par.Within X' k) (hκ : 1 ≤ κ₀ ∧ readC W.n ≤ κ₀) (hm : StrictMono tms) (h0 : tms 0 = J.D₀) (hE : E + 2 ≤ 8 * W.n) :
    ∃ X, (flankT (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).val.Bill Y W par k κ₀ tms J.D₀ X ∧
      (flankT (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).cost ≤ X + flankC W.n fx.b (tallOf fx n₀ n₁ + 1 + 1) * (V.length * (1 + ((cutsOf fx p J Z).length - 1) + (tallOf fx n₀ n₁ + 1 + 1) * fx.N.F) + Z.length + 1) := by
  refine ⟨_, ?_, H.flankT_cost hW⟩
  rw [flankT_val]
  obtain ⟨⟨G, g1, g2⟩, -⟩ := H.kids_spec (A := A) (c₀ := c₀) (c₁ := c₁) hW
  have ends : (kidsOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).val.lo = 0 ∧ (kidsOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).val.hi = 2 * (n₁ + 1 - n₀) + ((cutsOf fx p J Z).length : ℕ) := ⟨g1.lo_eq, g1.hi_eq⟩
  refine ⟨fun r => fresh (coreOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z) W Z r, ⟨G, by dsimp only; rw [ends.1, ends.2]; exact g1, fun r r1 q => ⟨_, by rw [g2 r r1, ite_eq_right (not_lt.2 q)], (H.core_kid hW hp hk hκ hm h0 hE r1 q).kids _⟩⟩, ?_⟩
  rw [H.fix.1]

end Start

end RangeLIS.Curve.Ind.Tall
