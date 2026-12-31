import RangeLIS.Curve.KBirthCore

/-!
# D4, the birth of a high cell: the cost of one flank

**Paper:** `lem:high-step`.

(34), one orientation: `r (1 + g + m F) + points` steps up to powers of the logarithm, and what the groups cost.

| lemma | content |
|---|---|
| `slices_sum` | the points of all roles: each point once for each depth |
| `roles_few` | at most `g + 2 r` roles |
| `flankT_cost` | the sum |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point)
open RangeLIS.BelowHalf.Store (Table tableGood vecGood)
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Pass (tableT)
open RangeLIS.Curve.Rates (Range divideT)
open RangeLIS.Curve.Little (Log)
open DynLIS.CubeOuter (Price lg)

variable {A : Maker} {W : Truth} {B : ℕ}

/-- Counting pairs in both orders. -/
theorem slices_swap (R : List Role) : ∀ Z : List Point, (R.map fun r => (Z.filter fun c => decide (r.x < c.1 ∧ c.1 ≤ r.y)).length).sum = (Z.map fun c => R.countP fun r => decide (r.Holds c.1)).sum
  | [] => by simp
  | c :: Z => by
    rw [List.map_cons, List.sum_cons, ← slices_swap R Z]
    induction R with
    | nil => simp
    | cons r R ih =>
      have e : decide (r.Holds c.1) = decide (r.x < c.1 ∧ c.1 ≤ r.y) := rfl
      rw [List.map_cons, List.sum_cons, List.countP_cons, List.map_cons, List.sum_cons, List.filter_cons, e]
      by_cases h : decide (r.x < c.1 ∧ c.1 ≤ r.y) = true
      · rw [ite_eq_left h, ite_eq_left h, List.length_cons]; omega
      · rw [ite_eq_right h, ite_eq_right h]; omega

/-- **Each point is counted once for each depth.** -/
theorem slices_sum {F : Pass.Field} {h : ℕ} {N : Pass.Nest h} {w y lo hi : ℤ} (ok : N.Ok F w y lo hi) (Z : List Point) : (N.roles.map fun r => (Z.filter fun c => decide (r.x < c.1 ∧ c.1 ≤ r.y)).length).sum ≤ h * Z.length := by
  rw [slices_swap]
  have := List.sum_le_length_nsmul (Z.map fun c => N.roles.countP fun r => decide (r.Holds c.1)) h fun x hx => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx; exact ok.few c.1
  rwa [List.length_map, smul_eq_mul, Nat.mul_comm] at this

/-- The factor of the birth of a flank with `m` levels. -/
def flankC (n b m : ℕ) : ℕ := 60 + 8 * lg n + b + 2 * Pass.layerGood.1.unit 0 0 + 2 * (m * (b + 4) + 6) + 2 * tableGood.1.unit n 0 + 2 * vecGood.1.unit n 0 + 2 * Log.price.1.unit n 0 + 3 * tableGood.1.unit (16 * n) 0 + 16 * m

/-- The arithmetic of the sum. -/
theorem born_flank_sum {r q u g s M l b P tu v L t16 m ρ X Y k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₁₀ k₁₁ k₁₂ k₁₃ k₁₄ k₁₅ : ℕ} (hr : 1 ≤ r) (hu : u = g + 1) (hg : g ≤ q) (hs : s = 1 + g + M) {T : ℕ} (hT : T = r * s + q + 1) (hρ : ρ ≤ g + 2 * r) (hY : Y ≤ m * q)
    (h1 : k₁ ≤ q + 2) (h2 : k₂ = u + 1) (h3 : k₃ ≤ (2 * l + 1 + 1) * (u + 1)) (h4 : k₄ = u + 1) (h5 : k₅ ≤ b + 1) (h6 : k₆ ≤ P * (2 * (g + r + 1))) (h7 : k₇ = r + 1) (h8 : k₈ ≤ (3 * (g + M) + m * (b + 4) + 5 + 1) * (r + 1)) (h9 : k₉ ≤ tu)
    (h10 : k₁₀ ≤ r * ((g + M + 1) * (2 * v + 2) + tu + 3) + 1) (h11 : k₁₁ ≤ L) (h12 : k₁₂ ≤ L) (h13 : k₁₃ ≤ t16) (h14 : k₁₄ ≤ (5 * m + 7) * ρ + 5 * m + 1) (h15 : k₁₅ ≤ X + Y + ρ * (2 * l + 4 + t16) + 1) :
    (r + 1) + (k₁ + ((u + 1) + ((u + 1) + (k₂ + (k₃ + (k₄ + (k₅ + (k₆ + (k₇ + (k₈ + ((r + 1) + (k₉ + (k₁₀ + (k₁₁ + (k₁₂ + (k₁₃ + ((q + 1) + (k₁₄ + (k₁₅ + 0))))))))))))))))))) ≤
      X + (60 + 8 * l + b + 2 * P + 2 * (m * (b + 4) + 6) + 2 * tu + 2 * v + 2 * L + 3 * t16 + 16 * m) * T := by
  have T1 : 1 ≤ T := by omega
  have rs : r ≤ r * s := Nat.le_mul_of_pos_right _ (by omega)
  have a1 : r + q + 1 ≤ T := by omega
  have a2 : u + 1 ≤ 2 * T := by omega
  have a3 : ρ ≤ 2 * T := by omega
  have a4 : r * s ≤ T := by omega
  have pos : ∀ x : ℕ, x ≤ x * T := fun x => Nat.le_mul_of_pos_right _ T1
  have b3 : k₃ ≤ 4 * (l * T) + 4 * T := h3.trans ((Nat.mul_le_mul_left _ a2).trans (le_of_eq (by ring)))
  have b6 : k₆ ≤ 2 * (P * T) := h6.trans ((Nat.mul_le_mul_left P (show 2 * (g + r + 1) ≤ 2 * T by omega)).trans (le_of_eq (by ring)))
  have b8 : k₈ ≤ 6 * T + 2 * ((m * (b + 4) + 6) * T) := by
    have e : 3 * (g + M) + m * (b + 4) + 5 + 1 ≤ 3 * s + (m * (b + 4) + 6) := by omega
    have r2 : r + 1 ≤ 2 * r := by omega
    have := Nat.mul_le_mul_left (m * (b + 4) + 6) (show r ≤ T by omega)
    calc k₈ ≤ (3 * s + (m * (b + 4) + 6)) * (2 * r) := h8.trans (Nat.mul_le_mul e r2)
      _ = 6 * (r * s) + 2 * ((m * (b + 4) + 6) * r) := by ring
      _ ≤ _ := by omega
  have b10 : k₁₀ ≤ 2 * (v * T) + tu * T + 6 * T := by
    have e : r * ((g + M + 1) * (2 * v + 2) + tu + 3) = 2 * (v * (r * s)) + 2 * (r * s) + tu * r + 3 * r := by rw [hs]; ring
    have := Nat.mul_le_mul_left v a4
    have := Nat.mul_le_mul_left tu (show r ≤ T by omega)
    omega
  have b14 : k₁₄ ≤ 15 * (m * T) + 15 * T := by
    have h := Nat.mul_le_mul_left (5 * m + 7) a3
    have := pos m
    rw [show (5 * m + 7) * (2 * T) = 10 * (m * T) + 14 * T by ring] at h
    omega
  have b15 : k₁₅ ≤ X + m * T + 4 * (l * T) + 9 * T + 2 * (t16 * T) := by
    have h := Nat.mul_le_mul_right (2 * l + 4 + t16) a3
    have := Nat.mul_le_mul_left m (show q ≤ T by omega)
    rw [show 2 * T * (2 * l + 4 + t16) = 4 * (l * T) + 8 * T + 2 * (t16 * T) by ring] at h
    omega
  have e : (60 + 8 * l + b + 2 * P + 2 * (m * (b + 4) + 6) + 2 * tu + 2 * v + 2 * L + 3 * t16 + 16 * m) * T =
      60 * T + 8 * (l * T) + b * T + 2 * (P * T) + 2 * ((m * (b + 4) + 6) * T) + 2 * (tu * T) + 2 * (v * T) + 2 * (L * T) + 3 * (t16 * T) + 16 * (m * T) := by ring
  rw [e]
  have := pos b; have := pos tu; have := pos L; have := pos t16
  linarith

namespace Start

variable {fx : Fix} {p E : ℕ} {J : Place} {n₀ n₁ c₀ c₁ : ℤ} {V Z : List Point} {S : DynLIS.CubeBlock.K4.Snap} (H : Start W fx p E J n₀ n₁ V Z S) (hW : W.Ok B)
include H hW

theorem roles_few : (treeT fx p J n₀ n₁ V Z).val.roles.length ≤ ((cutsOf fx p J Z).length - 1) + 2 * V.length := by
  have t := (H.tree_spec hW).1
  have := Pass.rolesFew _ _ _ _ _ _ _ _ t.1 t.2.1 H.leg.names.1
  rw [t.2.2, H.leg.names.2.symm] at this
  omega

/-- The bounds of the table of the groups. -/
theorem kids_range : (0 : ℤ) ≤ 2 * (n₁ + 1 - n₀) + ((cutsOf fx p J Z).length : ℕ) ∧ 2 * (n₁ + 1 - n₀) + ((cutsOf fx p J Z).length : ℕ) - 0 ≤ ((16 * W.n : ℕ) : ℤ) := by
  have := H.leg.names; have := H.sizes hW; have := (H.wide hW).2.2.1; have := hW.pos
  constructor <;> omega

/-- **All groups of the flank.** -/
theorem kids_spec : let F : Flank A := coreOf fx p J n₀ n₁ c₀ c₁ V S Z
    (∃ G, Table.Is 0 (2 * (n₁ + 1 - n₀) + ((cutsOf fx p J Z).length : ℕ)) (kidsOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).val G ∧ ∀ r ∈ F.net.roles, G r.id = if r.q < r.p then none else some (F.kidT fx Z.toArray r).val) ∧
      (kidsOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).cost ≤ ((F.net.roles.filter fun r => decide (r.p ≤ r.q)).map fun r => (fresh F W Z r).spent fx.sd).sum + (F.net.roles.map fun r => (Z.filter fun c => decide (r.x < c.1 ∧ c.1 ≤ r.y)).length).sum +
        F.net.roles.length * (2 * lg W.n + 4 + tableGood.1.unit (16 * W.n) 0) + 1 := by
  intro F
  have t := H.tree_spec hW
  have g0 := H.split.1
  have hr := H.kids_range hW
  obtain ⟨⟨G, g1, g2, g3⟩, g4⟩ := kidsT_spec (F := F) (W := W) fx H.leg.slots (H.sizes hW).1 hr (treeT fx p J n₀ n₁ V Z).val.roles _ _ (((tableGood.2 (Kid A) (16 * W.n) 0 _ hr.1 hr.2).1).1)
    (fun r h => ⟨(t.1.1.role r h).1.2.1, Int.natCast_nonneg _, by have := t.2.1.2 r h; omega⟩) t.2.1.1
  exact ⟨⟨G, g1, g3⟩, g4⟩

omit H hW in
/-- The steps of `flankT`. -/
theorem flankT_steps :
    (flankT (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).cost = (V.length + 1) + ((divideT fx.N.S fx.N.G p J.a J.b Z).cost + (((divideT fx.N.S fx.N.G p J.a J.b Z).val.length + 1) + (((cutsOf fx p J Z).length + 1) + ((tableT J.b (cutsOf fx p J Z)).cost +
      ((traverseL (nameOf n₀ n₁ V) (cutsOf fx p J Z)).cost + ((tableT n₀ (namesOf fx p J n₀ n₁ V Z)).cost + ((towerT fx.N.F (n₁ + 1 - n₀).toNat fx.b 0 1).cost + ((treeT fx p J n₀ n₁ V Z).cost +
      ((countT (n₁ + 1 - n₀).toNat n₀).cost + ((traverseL (wayT fx p J n₀ n₁ V Z) (countT (n₁ + 1 - n₀).toNat n₀).val).cost + (((waysOf fx p J n₀ n₁ V Z).length + 1) + ((Table.start (α := Array Stripe) n₀ n₁).cost +
      ((zerosT J n₀ (waysOf fx p J n₀ n₁ V Z) (Table.start n₀ n₁).val).cost + ((Log.start fx.sd.n J.D₀ (verOf fx p J n₀ n₁ V Z)).cost + ((Log.start fx.sd.n J.D₀ (0 : ℤ)).cost +
      ((Table.start (α := Kid A) 0 (2 * (n₁ + 1 - n₀) + ((cutsOf fx p J Z).length : ℕ))).cost + ((Z.length + 1) + ((rolesT (treeT fx p J n₀ n₁ V Z).val []).cost + (((coreOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).kidsT fx Z.toArray (rolesT (treeT fx p J n₀ n₁ V Z).val []).val (coreOf (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).kids).cost + 0))))))))))))))))))) := rfl

set_option maxHeartbeats 1000000 in
/-- **The cost of one flank.** -/
theorem flankT_cost : let F : Flank A := coreOf fx p J n₀ n₁ c₀ c₁ V S Z; let g := (cutsOf fx p J Z).length - 1; let m := tallOf fx n₀ n₁ + 1 + 1
    (flankT (A := A) fx p J n₀ n₁ c₀ c₁ V S Z).cost ≤ ((F.net.roles.filter fun r => decide (r.p ≤ r.q)).map fun r => (fresh F W Z r).spent fx.sd).sum + flankC W.n fx.b m * (V.length * (1 + g + m * fx.N.F) + Z.length + 1) := by
  intro F g m
  have e := flankT_steps (A := A) (fx := fx) (p := p) (J := J) (n₀ := n₀) (n₁ := n₁) (c₀ := c₀) (c₁ := c₁) (V := V) (Z := Z) (S := S)
  have hs := H.sizes hW
  have wd := H.wide hW
  have t := H.tree_spec hW
  have hl := H.leg.place.labels
  have nm := H.leg.names
  have u1 := H.split.1
  have cl : (cutsOf fx p J Z).length = (divideT fx.N.S fx.N.G p J.a J.b Z).val.length := by unfold cutsOf; exact List.length_map _
  have rf := H.roles_few hW
  have c1 := Rates.divideT_cost fx.N.S fx.N.G p J.a J.b Z
  have c2 := tableT_cost J.b (cutsOf fx p J Z)
  have c3 := (each_spec (nameOf n₀ n₁ V) (cutsOf fx p J Z) fun c _ => (first_name H.slot.1 H.slot.2 nm.1 hs.2.2.1 c).2).2
  have c4 := tableT_cost n₀ (namesOf fx p J n₀ n₁ V Z)
  have c4' : (namesOf fx p J n₀ n₁ V Z).length = (cutsOf fx p J Z).length := by unfold namesOf; rw [val_traverseL, List.length_map]
  have c5 := (H.tall hW).2.2
  have c6 := t.2.2
  have c7 := (countT_spec (n₁ + 1 - n₀).toNat n₀).2.2.2
  have c8 := (each_spec (wayT fx p J n₀ n₁ V Z) (countT (n₁ + 1 - n₀).toNat n₀).val fun i hi => (H.way_spec hW (((countT_spec _ _).2.1 i).1 hi).1 (by have := ((countT_spec _ _).2.1 i).1 hi; omega)).2).2
  have c9 := H.ways_length hW
  have c10 := ((tableGood.2 (Array Stripe) W.n n₀ n₁ nm.1 hs.2.2.1).1).2
  have c11 := (zerosT_spec (J := J) (n := W.n) (n₀ := n₀) (n₁ := n₁) hl.2.1 (by omega) nm.1 hs.2.2.1 (waysOf fx p J n₀ n₁ V Z) n₀ _ _
    ((tableGood.2 (Array Stripe) W.n n₀ n₁ nm.1 hs.2.2.1).1).1 le_rfl (by rw [c9]; omega) (H.ways_mem hW)).2
  have sn : fx.sd.n = W.n := by rw [H.fix.1]; rfl
  have dm : StrictMono fun i => J.D₀ + i := fun a b h => Nat.add_lt_add_left h _
  have c12 := (Log.start_is (n := W.n) dm (verOf fx p J n₀ n₁ V Z)).2.2
  have c13 := (Log.start_is (n := W.n) dm (0 : ℤ)).2.2
  have hr := H.kids_range hW
  have c14 := ((tableGood.2 (Kid A) (16 * W.n) 0 _ hr.1 hr.2).1).2
  have c15 := (rolesT_spec (treeT fx p J n₀ n₁ V Z).val []).2
  have c16 := (H.kids_spec (A := A) (c₀ := c₀) (c₁ := c₁) hW).2
  have c17 := slices_sum t.1.1 Z
  rw [(countT_spec _ _).2.2.1, hs.2.2.2.1] at c8
  rw [hs.2.2.2.1] at c7
  rw [c9, t.1.2.2] at c11
  rw [t.1.2.2] at c8
  simp only [Nat.add_zero] at c12 c13
  unfold flankC
  rw [cl] at c3 c4'
  have c16' : (F.kidsT fx Z.toArray (treeT fx p J n₀ n₁ V Z).val.roles F.kids).cost ≤ _ := c16
  have rf' : F.net.roles.length ≤ _ := rf
  have c17' : (F.net.roles.map fun r => (Z.filter fun c => decide (r.x < c.1 ∧ c.1 ≤ r.y)).length).sum ≤ m * Z.length := c17
  have c3' : (traverseL (nameOf n₀ n₁ V) (cutsOf fx p J Z)).cost ≤ (2 * lg W.n + 1 + 1) * ((cutsOf fx p J Z).length + 1) := by rw [cl]; exact c3
  have c4'' : (tableT n₀ (namesOf fx p J n₀ n₁ V Z)).cost = (cutsOf fx p J Z).length + 1 := by rw [c4, c4', cl]
  have hu : (cutsOf fx p J Z).length = g + 1 := by omega
  rw [(rolesT_spec (treeT fx p J n₀ n₁ V Z).val []).1, List.append_nil, ← cl, c9, sn, hs.2.2.2.1] at e
  rw [hs.2.2.2.1] at c5
  clear c16 rf c17 c3 c4 c4'
  generalize tableGood.1.unit W.n 0 = tu at c10 c11 ⊢
  generalize vecGood.1.unit W.n 0 = v at c11 ⊢
  generalize Log.price.1.unit W.n 0 = L at c12 c13 ⊢
  generalize tableGood.1.unit (16 * W.n) 0 = t16 at c14 c16' ⊢
  generalize Pass.layerGood.1.unit 0 0 = P at c6 ⊢
  have key := born_flank_sum (g := g) (s := 1 + g + m * fx.N.F) (M := m * fx.N.F) (m := m) (ρ := F.net.roles.length) (u := (cutsOf fx p J Z).length) (q := Z.length) (r := V.length) (T := V.length * (1 + g + m * fx.N.F) + Z.length + 1) hs.2.2.2.2 hu wd.2.1 rfl rfl rf' c17' c1 c2 c3' c4'' c5 c6 c7 c8 c10 c11 c12 c13 c14 c15 c16'
  exact (Nat.le_of_eq e).trans key

end Start

end RangeLIS.Curve.Ind.Tall
